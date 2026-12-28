# An exact completion identity for fixed-order cumulative envy

**dIHlHIb · December 2026** · [Paper](paper.pdf) · [TeX](paper.tex) · [Formal proof](Transfer.lean) · [Verification status](STATUS.md)

Goods arrive in a known order. Each goes at once to one of n agents who all value goods identically, and the largest pairwise envy is charged after every arrival.

**The identity.** For n ≥ 2, any nonempty list of goods can be extended to a longer stream, built without knowing who receives the original goods, such that for *every* prescribed assignment of the original goods the cheapest placement of the inserted ones costs exactly one explicit constant plus the final spread of the original loads. A cost charged at every prefix is thereby reduced to the final imbalance.

**A corollary.** Deciding whether cumulative envy fits a budget is weakly NP-complete for every fixed number of agents at least two, even with pairwise distinct positive integer values encoded in binary. For one agent the construction adds no goods and the cost is zero.

## Prior work and what is new

* **Goldberg, Robinson and Teh** ([SAGT 2026, full version](https://arxiv.org/abs/2610.09843)) study this objective. For identical valuations, a fixed order and a constant number of agents they give a pseudopolynomial algorithm and a fully polynomial-time approximation scheme (FPTAS). They [ask on page 14](https://arxiv.org/pdf/2610.09843#page=14) about exact polynomial time and conjecture that there is none. Their hardness proofs let the number of agents grow or let the order be chosen. The [one-step inequality](https://arxiv.org/pdf/2610.09843#page=27) behind the lower bound here is theirs. A small change to their many-agent reduction already gives hardness for each fixed n ≥ 4, and hardness for two agents gives it for every larger n. The paper proves both remarks. The corollary is therefore a short step from known results.
* **Feuerstein et al.** ([Journal of Scheduling, 2017](https://doi.org/10.1007/s10951-016-0484-y)) minimize the sum of the makespans of two machines over scenarios, each a subset of the jobs. With successive prefixes as scenarios, the minimizers agree. To convert a makespan-sum budget to an envy budget, double it and subtract the sum of the prefix totals. Their hardness proof (Theorem 6) uses arbitrary job pairs as scenarios, so it does not cover this case.
* **Dobler and Nöllenburg** ([WADS 2025](https://doi.org/10.4230/LIPIcs.WADS.2025.22)) minimize the sum of absolute prefix sums by choosing the order of given signed numbers. For two agents we choose the signs in a given order.
* **New, as far as a December 2026 search shows,** is the identity for every prescribed assignment and every n. The search also found no earlier proof of the full classification. Unindexed and very recent work may have been missed.

## The construction

The whole sequence and all nonnegative integer values are known. Give each indivisible good to one agent when it arrives. All use the same additive values, so maximum pairwise envy is the highest load minus the lowest. Add this spread over all nonempty prefixes.

Start with any nonempty list of nonnegative integers of length m and sum S. Let n ≥ 1 be the number of agents, k = n − 1, and U any integer greater than 2S.

1. Start with U, 2U, …, kU.
2. Immediately before each original good except the last, insert k copies of nU.
3. Immediately before the last good, insert kU, …, 2U, U.

For each **fixed** choice of recipients for the original goods, the minimum cost over placements of the inserted goods is

```text
U · (k² + (m − 1)kn) + spread of the original loads.
```

A block of k large goods leaves at least one agent untouched. Charging the spreads from just before the block through its end gives a lower bound equal to the block's value. Rotating the base loads achieves that bound. The last group brings all bases back together, leaving only the original spread at the final prefix.

For instance, assigning 3, 2 and 1 to separate agents gives static spread 2. With U = 13, the expanded order is (13, 26, 39, 39, 3, 39, 39, 2, 26, 13, 1). Its optimum is 208 + 2 = **210**. The paper traces every prefix.

The hardness proof starts from Partition (problem SP12 in Garey and Johnson, *Computers and Intractability*). Doubling the entries and adding n − 2 copies of the original sum reduces it to zero final spread. A separate integer perturbation removes all ties between item values while preserving the decision.

## Using the construction

To make a test case with a known completion cost, pass a nonempty list or tuple of nonnegative integers and a same-length sequence of integer owner indices from 0 to n−1. For example, from this directory run the following in Python.

```python
from construction import instance, lift
from oracle import replay

values, owners = (3, 2, 1), (0, 1, 2)
order, offset, scale = instance(3, values)
word = lift(3, values, owners)
assert sum(replay(3, order, word)) == 210
```

The lift requires the prescribed assignment in advance. It does not find the best original assignment or solve arbitrary incoming streams. Use the optimizers only on small inputs. The distinct-value transformation preserves the decision at the transformed budget. The exact offset formula applies before that transformation.

## Reproduce

Run from this directory with Python 3.9 or newer. No dependencies or downloads are needed.

```sh
python3 -B check.py
```

The run takes seconds. It verifies the example table, 1,002 optimum comparisons, 22,848 prescribed allocations, 1,087,830 fully labeled schedules across 812 cases, and 51 end-to-end decisions with distinct values. The cases overlap. Input ranges and the small test data are in [check.py](check.py).

* [construction.py](construction.py) constructs the sequence, lifts a prescribed assignment and implements the distinct-value perturbation.
* [oracle.py](oracle.py) computes optima without using the formula. It merges identical sorted load vectors in one solver and keeps all agent labels in a second, exhaustive solver. Direct replay computes pairwise envy.
* [Transfer.lean](Transfer.lean) uses only Lean 4.19.0 and Std. To check it with the matching toolchain, run `lean -j1 Transfer.lean`. The file prints theorem dependencies.

## Limits and review

Lean 4.19.0 proves the budget equivalences at every size for both prescribed and unrestricted recipients, the boundary examples, and the mathematical reduction from Partition, including positivity and distinctness. The [exact-cost proofs](Minima.lean) turn those thresholds into attained minima. They charge the actual spread at each prefix and cover both prescribed and unrestricted recipients. Run `sh check-lean.sh` for both modules. See the [Lean guide](lean/README.md). Binary encoding, bit bounds, polynomial construction time, membership in NP and the pseudopolynomial algorithm are on paper, as are the two remarks on how close earlier hardness results come. The classification uses the standard NP-completeness of Partition. The Python implementations are unverified.

The hardness result concerns exact optimization with full advance knowledge. Unless P = NP it rules out polynomial time even for two agents. The additive offset does not transfer approximation hardness. The FPTAS in the source remains applicable.

AI systems wrote the proofs, programs and text. Independent AI reviewers re-derived the original proofs. The exact-cost extension by dIHlHIb was also written with AI assistance. An independent AI reader compared the added Lean statements with the text. No human or journal has reviewed this work.

Code is MIT licensed. Text is CC BY 4.0. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).

