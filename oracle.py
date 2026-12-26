"""Reference optimizers. Neither knows the reduction, scale or offset."""

from itertools import product


def replay(n, goods, recipients):
    """Score directly by maximum pairwise envy at each nonempty prefix."""
    if len(goods) != len(recipients):
        raise ValueError("length mismatch")
    loads = [0] * n
    costs = []
    for v, i in zip(goods, recipients):
        if not 0 <= i < n:
            raise ValueError("recipient outside roster")
        loads[i] += v
        costs.append(max(b - a for a in loads for b in loads))
    return tuple(costs)


def static_range(n, goods, recipients):
    loads = [sum(v for v, j in zip(goods, recipients) if i == j) for i in range(n)]
    return max(loads) - min(loads)


def temporal_opt(n, goods):
    """Shortest paths on sorted load vectors. Try every recipient at every layer."""
    layer = {(0,) * n: 0}
    for v in goods:
        nxt = {}
        for state, cost in layer.items():
            for i in range(n):
                new = list(state)
                new[i] += v
                new.sort()
                key = tuple(new)
                val = cost + new[-1] - new[0]
                if key not in nxt or nxt[key] > val:
                    nxt[key] = val
        layer = nxt
    return min(layer.values())


def labelled_opt(n, goods, marked):
    """No state merging. Minimize separately for every tuple of marked recipients."""
    best = {}
    for owners in product(range(n), repeat=len(goods)):
        key = tuple(owners[t] for t in marked)
        val = sum(replay(n, goods, owners))
        if key not in best or val < best[key]:
            best[key] = val
    return best

