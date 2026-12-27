"""Exact, finite checks on the comparisons made explicit in this edition.

These are algebraic tests on prescribed feasible histories, not optimization
or estimates of infinite-horizon values. They use no earlier program or data.
All periods have unit retail leads. Demand at each of two stores has the
uniform law on [0,1], and H_i=2, P_i=1. Only supplier lead times vary.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from typing import NamedTuple

ZERO = Q(0)
ONE = Q(1)
HALF = Q(1, 2)
PAIR = (ZERO, ZERO)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def retail(y):
    """G(y) for a sum of two unit uniforms, from integrating its CDF."""
    def cube(x):
        return max(ZERO, x) ** 3
    return (cube(y) - 2*cube(y-1) + cube(y-2))/2 + 1 - y


def level(h):
    # F_Y(1)=1/2 and F_Y(2)=1, so G'(1)=1/2 and G'(2)=2.
    return {HALF: ONE, Q(2): Q(2)}[h]


def phi(v, h):
    u = level(h)
    return retail(u-v) - retail(u) + h*v


class Stock(NamedTuple):
    x: tuple
    w: Q
    pipeline: tuple

    def deficits(self, h):
        return tuple(level(h) - x for x in self.x)

    def coordinates(self, h):
        b = sum(self.deficits(h)) - self.w
        return tuple(b - sum(self.pipeline[:j]) for j in range(len(self.pipeline)+1))


class Date(NamedTuple):
    stock: Stock
    v: tuple
    p: Q
    residual: Q
    cost: Q
    physical: Q


def advance(stock, order, ship, demand, h=HALF):
    """Use existing stock only, charge physical and shifted costs separately."""
    require(order >= 0 and min(ship) >= 0 and sum(ship) <= stock.w, "physical action")
    require(min(demand) >= 0 and max(demand) <= 1, "input support")
    b = stock.coordinates(h)
    p = b[-1] - order
    y = tuple(x+s for x, s in zip(stock.x, ship))
    v = tuple(level(h)-a for a in y)
    residual = stock.w - sum(ship)
    cost = h*residual + sum(map(retail, y))
    physical = h*residual + sum(max(2*(x-d), d-x) for x, d in zip(stock.x, demand))
    require(residual == sum(v)-b[0], "residual sign")
    require(cost == 2*retail(level(h)) + sum(phi(a, h) for a in v) - h*b[0],
            "shifted cost identity")
    arrivals = stock.pipeline + (order,)
    nxt = Stock(tuple(a-d for a, d in zip(y, demand)),
                residual + arrivals[0], arrivals[1:])
    require(nxt.coordinates(h) == tuple(a+sum(demand) for a in b[1:]+(p,)),
            "position update")
    return Date(nxt, v, p, residual, cost, physical)


def projection():
    """Compare actual stocks, costs and entry on two distinct physical starts."""
    counts = Counter()
    blocks = (((ONE, Q(1, 4)), (ZERO, HALF), (HALF, ONE), (Q(3, 4), Q(1, 4))),
              ((Q(1, 8), ZERO), (Q(7, 8), ONE), (Q(1, 4), HALF), (ONE, Q(1, 8))))
    for lead, h, block, reduced in product((1, 2, 3), (HALF, Q(2)), blocks, (False, True)):
        u = level(h)
        x = (u, u-Q(1, 6)) if reduced else (u+Q(5, 4), u+Q(9, 8))
        start = Stock(x, Q(2*lead+3), tuple(Q(j, 12) for j in range(1, lead)))
        original = clipped = start
        entered = reduced
        ship = (Q(5, 4), Q(11, 8)) if reduced else (Q(1, 4), Q(1, 12))
        counts["paths"] += 1
        for t, demand in enumerate(block*3):
            before = clipped.deficits(h)
            require(clipped.coordinates(h) == original.coordinates(h), "copied coordinates")
            require(all(i >= j for i, j in zip(before, original.deficits(h))), "entry order")
            if not reduced:
                require(max(original.deficits(h)) < 0, "original always outside")
            if min(before) >= 0:
                if not entered:
                    counts["entries from initial excess"] += 1
                entered = True
            elif entered:
                raise ArithmeticError("exit from reduced domain")
            # Only the fixed initial dispatch or the preceding demand is used here.
            q = sum(ship)
            r = original.deficits(h)
            v = tuple(a-b for a, b in zip(r, ship))
            adjusted = tuple(max(z, min(a, ZERO)) for z, a in zip(v, before))
            new_ship = tuple(a-b for a, b in zip(before, adjusted))
            first = advance(original, q, ship, demand, h)
            second = advance(clipped, q, new_ship, demand, h)
            require(first.v == v and second.v == adjusted and first.p == second.p, "clipping")
            require(first.stock.coordinates(h) == second.stock.coordinates(h), "copied p and b")
            if entered:
                require(adjusted == tuple(max(a, ZERO) for a in v), "positive part")
                counts["reduced dates"] += 1
            dw = second.residual - first.residual
            require(dw == sum(adjusted)-sum(v) == second.stock.w-first.stock.w and dw >= 0,
                    "warehouse stock comparison")
            dc = second.cost - first.cost
            require(dc == sum(phi(a, h)-phi(z, h) for a, z in zip(adjusted, v)) <= 0,
                    "whole shifted comparison")
            if t == 0:
                require(second.physical-first.physical == h*dw > 0, "physical charge increase")
                counts["higher initial physical charges"] += 1
            counts["strict shifted decreases"] += int(dc < 0)
            counts["equal shifted costs"] += int(dc == 0)
            counts["dates"] += 1
            original, clipped, ship = first.stock, second.stock, demand
        require(entered, "comparison entry")
    require(counts["equal shifted costs"] and counts["strict shifted decreases"], "both slopes")
    return counts


def combination(xs, ys, weight):
    return tuple(weight*x + (1-weight)*y for x, y in zip(xs, ys))


def combine_stocks(s, z, weight):
    return Stock(combination(s.x, z.x, weight), weight*s.w+(1-weight)*z.w,
                 combination(s.pipeline, z.pipeline, weight))


def convexity():
    """Pathwise mixture on the reduced graph, across the auxiliary truncation."""
    counts = Counter()
    for lead, weight in product((1, 2, 4), (Q(1, 3), Q(2, 5), Q(3, 5))):
        cutoff = Q(-2*lead)
        left = Stock((HALF, ONE), HALF-cutoff+Q(1, 3), (ZERO,)*(lead-1))
        right = Stock((ONE, Q(1, 4)), Q(3, 4)-cutoff-HALF, (ZERO,)*(lead-1))
        combined = combine_stocks(left, right, weight)
        counts["paths"] += 1
        for t, demand in enumerate(((HALF, Q(1, 8)), (Q(3, 4), Q(2, 3)), PAIR)*3):
            def action(s, fraction):
                last = s.coordinates(HALF)[-1]
                q = last-min(last, cutoff)
                return q, tuple(fraction*r for r in s.deficits(HALF))
            q1, s1 = action(left, Q(1, 4))
            q2, s2 = action(right, Q(3, 4))
            one = advance(left, q1, s1, demand)
            two = advance(right, q2, s2, demand)
            mix = advance(combined, weight*q1+(1-weight)*q2, combination(s1, s2, weight), demand)
            require(min(mix.v + one.v + two.v) >= 0, "reduced actions")
            require(mix.stock == combine_stocks(one.stock, two.stock, weight), "affine successor")
            require(mix.p == weight*one.p+(1-weight)*two.p, "affine p")
            if t == 0:
                require(mix.p < min(combined.coordinates(HALF)[-1], cutoff), "nonconvex cutoff")
                counts["initial failures of the auxiliary bound"] += 1
            require(mix.cost <= weight*one.cost+(1-weight)*two.cost, "cost convexity")
            counts["dates"] += 1
            left, right, combined = one.stock, two.stock, mix.stock
    return counts


def successors():
    """Test the successor inequalities and the two totals in Section 5."""
    counts = Counter()
    r = Q(1, 6)
    shortfalls = [Q(x, 96) for x in (0, 1, 4, 16, 48, 96, 192)]
    current = [Q(x, 48) for x in (0, 1, 4, 8, 12, 24, 42, 46, 48)]
    for lead, e in product((1, 2, 3), (ZERO, Q(1, 24))):
        a = 1 - 2*lead + e
        for past in product(shortfalls, repeat=lead-1):
            z = tuple(a+sum(2-u for u in past[j:]) for j in range(lead-1))
            for demand in product(current, repeat=2):
                b = (z+(a,))[0] + sum(demand)
                require(b <= 1+e-(2-sum(demand)) and b <= min(demand)+e, "generated b")
                # Test the smallest possible successor caps using v_i=0.
                # Symmetric losses give the static deficits b/2 when b>0.
                if b >= r:
                    require(e < b/2 < b-e <= min(demand), "strict static fit")
                    counts["strict fits for large b"] += 1
                elif b > 0:
                    require(sum(x < r for x in demand) <= 1, "only one small cap")
                    if min(demand) < r:
                        counts["one small cap at positive b"] += 1
                    counts["small positive totals"] += 1
                else:
                    counts["nonpositive totals"] += 1
                counts["generated successors"] += 1

    # The following t_i are trial arguments within the stated bounds.
    # We test only the deterministic implication, without solving for t_i.
    for b in map(lambda x: Q(x, 96), (1, 3, 4, 6, 9)):
        for t in product([Q(x, 96) for x in (0, 1, 3, 4)], repeat=2):
            for extra in product((Q(1, 192), Q(1, 16)), repeat=2):
                caps = tuple(b+u for u in extra)
                if sum(t) <= b:
                    require(all(cap > b for cap in caps), "every split of total b fits")
                    counts["T <= b"] += 1
                else:
                    cut = tuple(min(x, y) for x, y in zip(t, caps))
                    require(sum(cut) > b, "slack after clipping")
                    counts["T > b"] += 1
                    counts["slack with an actual cut"] += int(cut != t)
    require(counts["slack with an actual cut"] and counts["one small cap at positive b"],
            "missing cap test")
    return counts


def midpoint():
    """Four plans through receipt and restoration, with nonnegative deficits."""
    counts = Counter()
    kappa, gamma = Q(1, 4), Q(1, 256)
    # On the prescribed receipt interval y in [1/4,1], G''(y)=3y.
    c0, bound = Q(3, 32), 1+HALF
    require(gamma <= min(Q(1, 4), kappa/2) and 8*bound*gamma <= c0, "constants")
    choices = [(ZERO, PAIR), (Q(1, 8), (Q(1, 8), ZERO)),
               (Q(1, 4), (ZERO, Q(1, 4))), (Q(1, 4), PAIR),
               (HALF, (Q(1, 4), Q(1, 4))), (HALF, (Q(1, 4), ZERO)),
               (Q(3, 4), (HALF, Q(1, 4))), (Q(5, 4), (HALF, Q(3, 4))),
               (Q(5, 4), (HALF, HALF))]
    for lead, (q1, ship1), (q2, ship2) in product((1, 3), choices, choices):
        start = Stock((ONE, ONE), ZERO, (ZERO,)*(lead-1))
        s1 = s2 = mid = mod = start
        qmid = (q1+q2)/2
        dp = q2-q1
        z = min(ONE, abs(dp))**2 if max(q1, q2) >= kappa else ZERO
        theta = gamma*z
        require(qmid >= theta, "can defer")
        cuts = PAIR
        counts["pairs"] += 1
        for t in range(lead+2):
            demand = (Q(3, 4*lead),)*2 if t < lead else (Q(1, 8),)*2
            if t == lead:
                u1, u2 = ship1, ship2
            elif t == lead+1:
                u1 = u2 = (Q(1, 16),)*2
            else:
                u1 = u2 = PAIR
            umid = combination(u1, u2, HALF)
            common = Q(1, 4) if t == 1 else ZERO
            one = advance(s1, q1 if t == 0 else common, u1, demand)
            two = advance(s2, q2 if t == 0 else common, u2, demand)
            flow = advance(mid, qmid if t == 0 else common, umid, demand)
            require(flow.stock == combine_stocks(one.stock, two.stock, HALF), "midpoint path")
            if t == 0:
                require(one.p-two.p == dp, "order difference")
            if t == lead:
                short = max(ZERO, theta-flow.residual)
                cut1 = min(umid[0], short)
                cuts = (cut1, short-cut1)
                changed = tuple(u-a for u, a in zip(umid, cuts))
            elif t == lead+1:
                changed = tuple(u+a for u, a in zip(umid, cuts))
            else:
                changed = umid
            qmod = qmid-theta if t == 0 else common + (theta if t == 1 else ZERO)
            edited = advance(mod, qmod, changed, demand)
            require(min(one.v + two.v + flow.v + edited.v) >= 0, "reduced comparison")
            if t == lead:
                dv = tuple(x-y for x, y in zip(one.v, two.v))
                require(mod.coordinates(HALF)[0]-mid.coordinates(HALF)[0] == theta, "b0 sign")
                require(flow.residual >= abs(sum(dv)-dp)/2, "residual bound")
                loss = sum(phi(v+c, HALF)-phi(v, HALF) for v, c in zip(flow.v, cuts))
                require(edited.cost-flow.cost == -HALF*theta+loss, "modified cost")
                require(loss <= bound*sum(cuts) <= bound*theta, "cost of cuts")
                curvature = c0*sum(min(ONE, abs(x))**2 for x in dv)
                require((one.cost+two.cost)/2-flow.cost >= curvature, "midpoint saving")
                if sum(map(abs, dv)) <= abs(dp)/2:
                    require(sum(cuts) == 0, "sufficient residual")
                    counts["small deficit difference"] += 1
                else:
                    require(curvature >= bound*theta, "curvature covers cuts")
                    counts["large deficit difference"] += 1
                require((one.cost+two.cost)/2-edited.cost >= HALF*theta, "net saving")
                counts["positive deferrals"] += int(theta > 0)
                counts["positive cuts"] += int(sum(cuts) > 0)
            else:
                require(flow.cost == edited.cost, "no cost change outside receipt")
            if t == lead+1:
                require(mod.w-mid.w == sum(cuts), "available for restoration")
                require(edited.stock == flow.stock, "terminal equality")
                counts["restored terminal states"] += 1
            s1, s2, mid, mod = one.stock, two.stock, flow.stock, edited.stock
    require(0 < counts["positive cuts"] < counts["positive deferrals"], "both deferral cases")
    return counts


if __name__ == "__main__":
    for label, run in (("Physical and shifted costs", projection),
                       ("Convex combinations of feasible plans", convexity),
                       ("Generated successors and slack", successors),
                       ("Midpoint, deferral and restoration", midpoint)):
        print(f"[{label}]")
        for key, count in sorted(run().items()):
            print(key, count)
        print()
