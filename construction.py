"""Exact reduction and a constructive lift of any specified static assignment."""


def instance(n, values, scale=None):
    """Return (fixed order, offset, U), with all inputs and outputs integral."""
    if type(n) is not int or n < 1 or not values:
        raise ValueError("need n >= 1 and at least one value")
    if any(type(x) is not int or x < 0 for x in values):
        raise ValueError("values must be nonnegative integers")
    u = 2 * sum(values) + 1 if scale is None else scale
    if type(u) is not int or u <= 2 * sum(values):
        raise ValueError("scale must exceed twice the sum")
    k = n - 1
    ramp = [j * u for j in range(1, n)]
    order = ramp.copy()
    for value in values[:-1]:
        order.extend([n * u] * k)
        order.append(value)
    order.extend(reversed(ramp))
    order.append(values[-1])
    return tuple(order), (k*k + (len(values)-1)*k*n) * u, u


def lift(n, values, owners):
    """Return zero-based recipients for the expanded stream, in arrival order."""
    if len(owners) != len(values) or any(i not in range(n) for i in owners):
        raise ValueError("one valid recipient per original item required")
    pending = [0] * n
    for v, i in zip(values[:-1], owners[:-1]):
        pending[i] += v
    ranked = sorted(range(n), key=pending.__getitem__)
    # Just before settlement the largest base belongs to ranked[0].
    target = ranked[1:] + ranked[:1]
    turns = (len(values) - 1) % n
    queue = target[turns:] + target[:turns]
    recipients = queue[1:]
    for i in owners[:-1]:
        recipients.extend(queue[:-1])
        recipients.append(i)
        queue = queue[-1:] + queue[:-1]
    if queue != target:
        raise ArithmeticError("rotation mismatch")
    recipients.extend(queue[:-1])
    recipients.append(owners[-1])
    return tuple(recipients)


def separate(order, budget):
    """Make all goods distinct. Return (new order, new budget, multiplier)."""
    length = len(order)
    error = length**3
    multiplier = 2 * error + 1
    new = tuple(multiplier * v + i for i, v in enumerate(order, start=1))
    return new, multiplier * budget + error, multiplier

