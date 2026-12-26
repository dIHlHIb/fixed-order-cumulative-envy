"""Run with python3 -B check.py. Requires only the Python standard library."""

from itertools import product
from pathlib import Path
from construction import instance, lift, separate
from oracle import labelled_opt, replay, static_range, temporal_opt


def equal(actual, expected, case):
    if actual != expected:
        raise AssertionError((case, actual, expected))


def feasible(n, goods, bound):
    """Search exact prefixes, pruning only by nonnegative remaining cost."""
    def visit(t, loads, left):
        if t == len(goods):
            return True
        for i in range(n):
            if i and loads[i-1] == loads[i]:
                continue
            more = list(loads)
            more[i] += goods[t]
            more.sort()
            remaining = left - (more[-1] - more[0])
            if remaining >= 0 and visit(t+1, more, remaining):
                return True
        return False
    return visit(0, [0] * n, bound)


def paper_table():
    values, owners = (3, 2, 1), (0, 1, 2)
    order, c, _ = instance(3, values)
    allocation = lift(3, values, owners)
    spreads = replay(3, order, allocation)
    tex = Path(__file__).with_name("paper.tex").read_text(encoding="utf-8")
    rows = []
    for start, end in [(0, 1), (1, 4), (4, 7), (7, 10), (10, 11)]:
        columns = [order[start:end], ["ABC"[i] for i in allocation[start:end]],
                   spreads[start:end], [sum(spreads[start:end])]]
        row = " & ".join(", ".join(map(str, col)) for col in columns)
        rows.append(row)
    actual = [s.split(chr(92))[0].strip() for s in tex.splitlines()
              if s[:1].isdigit() and " & " in s]
    equal(actual, rows, "paper table")
    equal((c, sum(spreads), temporal_opt(3, order)), (208, 210, 210), "paper example")


def check():
    paper_table()
    cases = witnesses = enumerated = labelled_cases = 0
    # All ordered inputs, including zeros. Second scale exercises a nonminimal U.
    for n, alphabet, maxlen in [(1, 3, 3), (2, 3, 5), (3, 4, 3), (4, 3, 2), (5, 3, 1)]:
        for m in range(1, maxlen+1):
            for a in product(range(alphabet), repeat=m):
                for u in (2 * sum(a) + 1, 5 * sum(a) + 7):
                    case = (n, a, u)
                    order, offset, _ = instance(*case)
                    equal(len(order), n * (m + 1) - 1, case)
                    marked = tuple(range(2*n-2, len(order), n))
                    equal(tuple(order[t] for t in marked), a, case)
                    measured = temporal_opt(n, order)
                    expected = {}
                    for owners in product(range(n), repeat=m):
                        predicted = offset + static_range(n, a, owners)
                        schedule = lift(n, a, owners)
                        equal(tuple(schedule[t] for t in marked), owners, case)
                        equal(sum(replay(n, order, schedule)), predicted, (case, owners))
                        expected[owners] = predicted
                        witnesses += 1
                    equal(measured, min(expected.values()), case)
                    cases += 1
                    if n ** len(order) <= 2500:
                        equal(labelled_opt(n, order, marked), expected, case)
                        enumerated += n ** len(order)
                        labelled_cases += 1
    print(f"{cases} exact optima, {witnesses} prescribed allocations")
    print(f"{enumerated} labelled schedules across {labelled_cases} cases")
    equal(temporal_opt(2, (5, 10, 1, 5, 1)), 15, "Lean yes")
    equal(temporal_opt(2, (7, 14, 1, 7, 2)), 22, "Lean no")
    # Mutating the sharp offset by one separates the answers.
    order, c, _ = instance(2, (1, 1))
    equal(temporal_opt(2, order) <= c - 1, False, "one lower")
    order, c, _ = instance(2, (1, 2))
    equal(temporal_opt(2, order) <= c + 1, True, "one higher")
    for a in [(1, 2, 3), (1, 2, 4), (0, 5, 3), (2**100, 2**100 + 1)]:
        order, c, u = instance(2, a)
        got = temporal_opt(2, order)
        gap = min(static_range(2, a, t) for t in product(range(2), repeat=len(a)))
        equal(got, c + gap, a)
        print(f"n=2, a={a}, U={u}, offset={c}, optimum={got}")
    # Exhaust length 1..3 for two agents and 1..2 for three, entries 1..3.
    # Check both the padding to n bins and the distinct-value perturbation.
    count = 0
    for n in (2, 3):
        for m in range(1, 4 if n == 2 else 3):
            for a in product(range(1, 4), repeat=m):
                yes = any(sum(x*s for x, s in zip(a, signs)) == 0
                          for signs in product((-1, 1), repeat=m))
                padded = tuple(2*x for x in a) + (sum(a),) * (n-2)
                goods, budget, _ = instance(n, padded)
                new, bound, _ = separate(goods, budget)
                equal(len(set(new)), len(new), (n, a))
                equal(min(new) > 0, True, (n, a))
                if n ** len(new) <= 100000:
                    equal(temporal_opt(n, new) <= bound, yes, (n, a))
                else:
                    # Distinct labels defeat load symmetry. Use branch and bound.
                    equal(feasible(n, new, bound), yes, (n, a))
                count += 1
    print(f"{count} end-to-end decisions with distinct values")
    print("All checks passed.")


if __name__ == "__main__":
    check()

