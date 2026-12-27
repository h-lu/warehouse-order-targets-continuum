"""Offline checks of the declaration and three formulas made explicit in this edition."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
APPROVED = "810de9a3bba48a445db2223d8901e9c556a05f2eab92339f8806b618e21860bd"


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def source(name):
    return (ROOT / name).read_text(encoding="utf-8")


def declaration(tex, pdf):
    body = source(tex)
    check(body.count(r"\author{Haibo Lu\\\normalsize Shanghai Institute of Technology}") == 1
          and body.count("pdfauthor={Haibo Lu}") == 1, f"Byline differs in {tex}")
    lines = [line for line in body.splitlines() if line.startswith("OpenAI ")]
    check(len(lines) == 1 and sha256(lines[0].encode()).hexdigest() == APPROVED,
          f"Declaration differs in {tex}")
    statement, = lines
    pages = subprocess.check_output(["pdftotext", "-layout", pdf, "-"], cwd=ROOT)
    texts = [" ".join(page.split()) for page in pages.decode("utf-8").split("\f")]
    check("Haibo Lu Shanghai Institute of Technology" in texts[0], f"Byline differs in {pdf}")
    paragraph = "Disclosure of AI use " + statement
    check(sum(page.count(paragraph) for page in texts) == 1
          and sum(page.count("OpenAI Codex") for page in texts) == 1,
          f"Declaration differs in {pdf}")
    page, = (i for i, line in enumerate(texts, 1) if paragraph in line)
    print(f"{pdf}    byline on 1, exact declaration on {page} after whitespace normalization")


def tails():
    # Feed full windows through (2.8), then compare the tail with the suffix formula.
    check(r"z_{j,t}=a+\sum_{k=t-L+j}^{t-1}D(k)" in source("paper/receipts.tex"),
          "Check the generated-tail indices in Section 5.2")
    total = empty = 0
    for lead in range(1, 5):
        a = 3 - 8 * lead
        for word in product((0, 3, 8), repeat=lead):
            state = (0,) * lead
            for demand in word:
                state = tuple(x + demand for x in (*state[1:], a))
            tail = tuple(a + sum(word[j:]) for j in range(1, lead))
            check(state[1:] == tail, "Shift and suffix disagree")
            check(len(tail) == lead - 1, "Wrong tail length")
            total += 1
            empty += int(not tail)
    print(f"Section 5.2    {total} full windows, {empty} with empty tail")


def grid():
    # The outer minimum can suppress an order even at an off-grid cap.
    body = source("paper/upper.tex")
    check(r"\min\{\widehat b_{L-1,t},\min\{u\in\mathcal G:u\ge p_t\}\}" in body
          and r"\widehat b_{L-1,t}, & q_t=0" in body, "Check both grid branches")
    total = skips = off_grid = positive = equal = 0
    for size in (2, 3, 4, 5, 7):
        step = 12 // (size - 1)
        points = list(range(-6, 7, step))
        for p, q, old in product(range(-6, 7), range(5), range(step + 1)):
            cap = p + q + old
            ceiling = min(u for u in points if u >= p)
            chosen = min(cap, ceiling) if q else cap
            # Compute the quantity directly using the integer ceiling index.
            index = (p + 6 + step - 1) // step
            amount = max(0, cap - (-6 + index * step)) if q else 0
            error = chosen - p
            check(amount == cap - chosen == q + old - error, "Order quantity mismatch")
            check(0 <= error <= step, "Rounding error outside one mesh")
            check(amount == 0 or chosen in points, "Positive order outside the grid")
            check(q or (not amount and error == old), "Zero order changed")
            total += 1
            skips += int(q == 0)
            positive += int(amount > 0)
            off_grid += int(q > 0 and amount == 0 and cap not in points)
            equal += int(q > 0 and cap == ceiling)
    check(all((positive, skips, off_grid, equal)), "Missing grid boundary case")
    print(f"Section 8.1    {total} inputs, {skips} reference skips, {positive} positive actual orders")
    print(f"               {off_grid} off-grid suppressions, {equal} cap ties at positive reference orders")


def quotient():
    # Only the new quotient, on the quadratic branch printed in the supplement.
    body = source("supplement/lead-time.tex")
    check(r"\frac{G'(U(h_L))-G'(U(h_L)-Z_L)}{Z_L}" in body
          and r"(0<Z_L\le\delta)" in body, "Check numerator, denominator and event")
    delta = Fraction(1, 16)
    total = 0
    for i, j in product(range(5), range(1, 5)):
        x, z = 1 + Fraction(i, 64), Fraction(j, 64)
        check(0 < z <= delta and abs(x - 1) <= delta, "Outside local event")
        slope = ((x*x - 1) - ((x-z)**2 - 1)) / z
        check(slope == 2*x - z and abs(slope - 2) <= 4*delta, "Quotient mismatch")
        total += 1
    print(f"Supplement     {total} rational quotients on the printed quadratic branch, z > 0")


if __name__ == "__main__":
    print("Declaration SHA-256 (paragraph only)", APPROVED)
    declaration("paper/main.tex", "paper/warehouse-targets.pdf")
    declaration("supplement/lead-time.tex", "supplement/lead-time.pdf")
    tails()
    grid()
    quotient()
    print("Finite identity checks only. No historical programs run.")
