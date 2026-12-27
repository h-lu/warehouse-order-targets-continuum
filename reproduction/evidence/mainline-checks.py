"""Exact, finite regression cases for the proof comparisons rewritten here.

All costs are shifted. Each retail lead is one, D_i is uniform on [0,1],
h = 1, P_i = i and H_i = i + 2 (one-based indices), so U_i = 1.
Demand arrays are test inputs, including endpoints. The two simulated plans
need only be feasible. No test computes an optimum or samples a target law.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product


def pos(x):
    return max(0, x)


def norm(x):
    return sum(map(abs, x))


def diff(x, y):
    return tuple(u - v for u, v in zip(x, y, strict=True))


def loss(i, y):
    """Use the cubic integral of the triangular distribution function."""
    a = pos(y)**3 - 2 * pos(y - 1)**3 + pos(y - 2)**3
    return i * (1 - y) + Q(2*i + 2, 6) * a


def marginal(i, y):
    if y <= 1:
        cdf = Q(1, 2) * pos(y)**2
    else:
        cdf = 1 - Q(1, 2) * pos(2 - y)**2
    return (2*i + 2) * cdf - i


@dataclass(frozen=True)
class State:
    r: tuple
    w: Q
    due: tuple

    def b(self):
        return tuple(sum(self.r) - self.w - sum(self.due[:j])
                     for j in range(len(self.due) + 1))


@dataclass(frozen=True)
class Flow:
    q: Q
    out: tuple   # residual W, then the n dispatches


def split_action(s, v, p):
    """Translate a given (v,p) back to physical flows."""
    b = s.b()
    return Flow(b[-1] - p, (sum(v) - b[0],) + diff(s.r, v))


def advance(s, f, demand):
    """Recompute the successor from physical balances, allowing overstock."""
    assert min(s.w, f.q, *s.due, *f.out) >= 0 and sum(f.out) == s.w
    v = diff(s.r, f.out[1:])
    incoming = s.due + (f.q,)
    next_r = tuple(x + d for x, d in zip(v, demand, strict=True))
    nxt = State(next_r, f.out[0] + incoming[0], incoming[1:])
    b = s.b()
    shifted = b[1:] + (b[-1] - f.q,)
    assert nxt.b() == tuple(x + sum(demand) for x in shifted)
    assert sum(v) - b[0] == f.out[0]
    return nxt, v


def charge(f, v):
    return f.out[0] + sum(loss(i, 1 - z) for i, z in enumerate(v, 1))


def allocate(total, caps, first=0):
    """Take a total from nonnegative caps in a cyclic order."""
    assert 0 <= total <= sum(caps)
    result = [0] * len(caps)
    for j in range(len(caps)):
        i = (first + j) % len(caps)
        result[i] = min(total, caps[i])
        total -= result[i]
    assert total == 0
    return tuple(result)


def demand_row(n, t, offset):
    return tuple(Q((t*t + t*(i + 3) + i + offset) % 5, 4) for i in range(n))


def paired_flows(n, lead, offset, empty):
    """Prepare pairs sharing all reference zeros, without rerunning grid tests."""
    r = tuple(Q(1 + ((i + offset) % 4), 4) for i in range(n))
    due = tuple(Q((j + offset) % 3, 4) for j in range(lead - 1))
    start = s = other = State(r, Q(0) if empty else Q(5, 4), due)
    errors = [0] * lead
    rows = []
    for t in range(12):
        phase = (t + offset) % 6
        q = (Q(1, 4), Q(1, 32), 0, 1, Q(3, 2), 0)[phase]
        e = errors[-1] if q == 0 else (Q(1, 4) if phase in (0, 3) else 0)
        qhat = q + errors[-1] - e
        assert qhat >= 0 and (q > 0 or qhat == 0)
        total = min(s.w, sum(s.r))
        if phase == 4:
            total = min(Q(1, 64), total)
        send = allocate(total, s.r, (offset + t) % n)
        f = Flow(q, (s.w - total,) + send)
        allowed = [i for i, x in enumerate(f.out) if x > 0]
        out = [0] * (n + 1)
        if allowed:
            out[allowed[phase % len(allowed)]] = other.w
        else:
            assert other.w == 0
        h = Flow(qhat, tuple(out))
        assert all(u or not v for u, v in zip(f.out, h.out, strict=True))
        demand = demand_row(n, t, offset)
        s, v = advance(s, f, demand)
        other, vhat = advance(other, h, demand)
        assert min(v) >= 0
        d = (f.out[0] - h.out[0],) + diff(vhat, v)
        assert sum(d) == errors[-lead]
        errors.append(e)
        assert diff(other.b(), s.b()) == tuple(errors[-lead:])
        rows.append((f, h, demand, s, v, d, tuple(errors[-lead:])))
    return start, rows


def repair(s, f, h, step, stats):
    order = f.q + step * (f.q - h.q)
    out = tuple(x + step * (x - y) for x, y in zip(f.out, h.out, strict=True))
    stats["order corrections"] += int(order < 0)
    stats["negative proposed outflows"] += sum(x < 0 for x in out)
    proposed = tuple(map(pos, out))
    if sum(proposed) > s.w:
        stats["trims"] += 1
        proposed = diff(proposed, allocate(sum(proposed) - s.w, proposed))
    elif sum(proposed) < s.w:
        stats["residual top-ups"] += 1
        proposed = (proposed[0] + s.w - sum(proposed),) + proposed[1:]
    return Flow(pos(order), proposed), Flow(order, out)


def reverse_comparison():
    stats = Counter()
    for n, lead, offset, empty in product((2, 3), (1, 2, 4), range(6), (False, True)):
        start, rows = paired_flows(n, lead, offset, empty)
        stats["pairs"] += 1
        # For this finite word only, pick steps within the no-repair interval.
        # The calculations below also test two predetermined larger steps.
        limit = Q(1)
        for f, h, *_ in rows:
            for u, v in zip((f.q,) + f.out, (h.q,) + h.out, strict=True):
                if v > u:
                    assert u > 0
                    limit = min(limit, Q(u, v-u))
        for step in (Q(1), Q(1, 3), limit / 2, limit / 8):
            raw = reduced = start
            for f, h, demand, ref, v, d, errors in rows:
                g, proposal = repair(raw, f, h, step, stats)
                p = raw.b()[-1] - g.q
                raw, z = advance(raw, g, demand)
                clipped = tuple(map(pos, z))
                gc = split_action(reduced, clipped, p)
                assert gc.q == g.q
                reduced, vc = advance(reduced, gc, demand)
                assert vc == clipped and reduced.b() == raw.b()
                assert charge(gc, vc) <= charge(g, z)
                terminal = norm(diff(z, v)) + norm(diff(raw.b(), ref.b()))
                assert norm(diff(reduced.r, ref.r)) + norm(diff(reduced.b(), ref.b())) <= terminal
                stats["perturbed dates"] += 1
                if step < limit:
                    assert g == proposal
                    assert diff(z, v) == tuple(-step*x for x in d[1:])
                    assert g.out[0] - f.out[0] == step*d[0]
                    assert diff(raw.b(), ref.b()) == tuple(-step*x for x in errors)
                    assert terminal == step * (norm(d[1:]) + norm(errors))
                    linear = d[0] + sum(marginal(i, 1-x)*d[i] for i, x in enumerate(v, 1))
                    remainder = charge(g, z) - charge(f, v) - step*linear
                    upper = sum((i + 1)*d[i]**2 for i in range(1, n+1))
                    assert 0 <= remainder <= step**2 * upper
                    stats["small-step dates"] += 1
                    stats["small-step retail projections"] += sum(x < 0 for x in z)
    for key in ("order corrections", "negative proposed outflows", "trims",
                "residual top-ups", "small-step retail projections"):
        assert stats[key] > 0, key
    return stats


def near_starts(lead):
    # Include ties, an empty warehouse, and a receipt about to reach stock.
    retail = ((0, 0), (1, 0), (Q(1, 2), Q(1, 4)), (1, 1))
    pipelines = [(0,)*(lead - 1)]
    if lead > 1:
        pipelines.append((Q(1, 2),) + (0,)*(lead - 2))
    for r, w, due in product(retail, (0, Q(1, 2), 1), pipelines):
        s = State(r, w, due)
        if s.b()[-1] >= -1:
            yield s


def coupled_pair(s, h, lead, fixed, stats):
    delta = max(map(abs, diff(s.b(), h.b())))
    gaps = tuple(map(pos, diff(s.r, h.r)))
    if delta > 1 or max(gaps) > 1:
        return
    stats["ordered starts"] += 1
    stats["empty comparator"] += int(h.w == 0)
    bound = delta + sum(gaps)
    cumulative = (0, 0, 0)
    sync_by = None
    for t in range(12 + 4*lead):
        b, bh = s.b(), h.b()
        p = -1 if fixed or t >= 2 else min(b[-1], Q(1, 4))
        phat = min(p, bh[-1])
        if fixed:
            assert phat == p and b[0] <= 2*lead and bh[0] <= 2*lead
        stats["order bound active"] += int(phat < p)
        v = allocate(pos(b[0]), s.r, t % 2)
        cut = tuple(min(x, y) for x, y in zip(v, h.r, strict=True))
        fill = allocate(pos(bh[0] - sum(cut)), diff(h.r, cut))
        vhat = tuple(x + y for x, y in zip(cut, fill, strict=True))
        stats["split cuts"] += int(cut != v)
        stats["split increases"] += int(sum(fill) > 0)
        assert norm(diff(cut, v)) <= sum(gaps) and sum(fill) <= bound
        f = split_action(s, v, p)
        g = split_action(h, vhat, phat)
        # The largest slope of phi on v >= 0 is 3 in this two-store test.
        assert abs(charge(f, v) - charge(g, vhat)) <= 3*(sum(gaps) + bound) + delta
        demand = ((0, 0), (1, 0), (0, 1))[t] if t < 3 else (1, 1)
        s, _ = advance(s, f, demand)
        h, _ = advance(h, g, demand)
        assert max(map(abs, diff(s.b(), h.b()))) <= delta
        cumulative = tuple(x+y for x, y in zip(cumulative, (f.q,) + f.out[1:], strict=True))
        assert abs(s.b()[-1] - h.b()[-1]) <= pos(delta - cumulative[0])
        for i in range(2):
            assert pos(s.r[i] - h.r[i]) <= pos(gaps[i] - cumulative[i+1])
        stats["dates"] += 1
        if sync_by is None and min(cumulative) >= 1:
            sync_by = t + lead + 1
        if t == sync_by:
            assert s == h
            stats["identical terminal states"] += 1
            return
    raise AssertionError("test word too short for agreement")


def coupling(fixed):
    stats = Counter()
    for lead in (1, 2, 4):
        for s, h in product(near_starts(lead), repeat=2):
            coupled_pair(s, h, lead, fixed, stats)
    assert stats["ordered starts"] == stats["identical terminal states"] > 0
    assert stats["empty comparator"] and stats["split cuts"] and stats["split increases"]
    assert bool(stats["order bound active"]) == (not fixed)
    return stats


def fixed_caps():
    stats = Counter()
    for n, lead, offset in product((2, 3), (1, 2, 4), range(6)):
        cap = n*lead
        r = tuple(Q(cap) + i + Q(1, 2) for i in range(n))
        b = (0, 1, -1)[offset % 3]
        s = State(r, sum(r) - b, (0,)*(lead-1))
        h = State((cap,)*n, n*cap - b, s.due)
        stats["paths"] += 1
        for t in range(9):
            assert s.b() == h.b() and s.b()[-1] >= -1 and s.b()[0] <= cap
            sent = allocate(min(s.w, sum(s.r), Q(t, 3)), s.r, t % n)
            v = diff(s.r, sent)
            vhat = tuple(min(cap, x) for x in v)
            f = split_action(s, v, -1)
            g = split_action(h, vhat, -1)
            assert g.q == f.q
            assert charge(g, vhat) <= charge(f, v)
            if vhat != v:
                assert charge(g, vhat) < charge(f, v)
                stats["strict improvements"] += 1
            demand = demand_row(n, t, offset)
            s, _ = advance(s, f, demand)
            h, _ = advance(h, g, demand)
            assert h.b() == s.b()
            assert all(min(x, cap) <= y for x, y in zip(s.r, h.r, strict=True))
            stats["dates"] += 1
    assert stats["strict improvements"] > 0
    return stats


def receipt_domain():
    """The clamped shift is used only to compare values after the first demand."""
    stats = Counter()
    first = ((0, 0), (0, Q(1, 8)), (Q(1, 4), 0), (1, 0), (1, 1))
    endpoints = tuple(product((0, 1), repeat=2))
    for lead in (1, 2, 4):
        a = 1 - 2*lead
        start = State((0, 0), -a - Q(1, 2), (0,)*(lead-1))
        for row, eps in product(first, (Q(-1, 4), Q(1, 4))):
            shift = max(eps, -sum(row))
            raw, _ = advance(start, split_action(start, (0, 0), a+eps), row)
            fixed, _ = advance(start, split_action(start, (0, 0), a), row)
            clamp, _ = advance(start, split_action(start, (0, 0), a+shift), row)
            assert (raw.b()[-1] < a) == (shift != eps)
            assert norm(diff(raw.b(), clamp.b())) == abs(eps - shift)
            assert abs(eps - shift) <= abs(eps) * (sum(row) < abs(eps))
            for rest in product(endpoints, repeat=lead-1):
                s, h = fixed, clamp
                for t in range(1, lead+1):
                    b, bh = s.b(), h.b()
                    assert s.r == h.r
                    assert bh[-1] >= a
                    assert all(x <= 2*(lead-j) for j, x in enumerate(bh))
                    assert diff(bh, b) == tuple(shift if j == lead-t else 0
                                                for j in range(lead))
                    if t == lead:
                        assert sum(s.r) - b[0] >= Q(1, 2)
                        assert b[0] - (b[1] if lead > 1 else a) == sum(row)
                        break
                    v = allocate(pos(b[0]), s.r)
                    f, g = split_action(s, v, a), split_action(h, v, a)
                    assert f.out == g.out
                    s, _ = advance(s, f, rest[t-1])
                    h, _ = advance(h, g, rest[t-1])
                stats["comparisons through receipt"] += 1
                stats["truncated shifts"] += int(eps != shift)
                stats["zero first aggregate"] += int(sum(row) == 0)
    assert stats["truncated shifts"] > 0
    return stats


def main():
    if not __debug__:
        raise SystemExit("Run without optimization. These checks use assertions.")
    for heading, stats in (
        ("opposite perturbation", reverse_comparison()),
        ("coupling with variable orders", coupling(False)),
        ("coupling at fixed p", coupling(True)),
        ("clipping at LA", fixed_caps()),
        ("fixed-order comparison domain", receipt_domain()),
    ):
        print("[" + heading + "]")
        for key, value in sorted(stats.items()):
            print(key, value)
        print()


if __name__ == "__main__":
    main()
