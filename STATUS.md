# Verification status

## Statement map

[Transfer.lean](Transfer.lean) imports Std alone. All quantities are natural numbers. The roster in the main statements is `Fin (k+1)`. The original list contains one last good z and any number of earlier goods. The earlier goods are stored newest first. Their chronological order is `ps.reverse`. For the labeled version, each entry of `rs` pairs an agent with a value, also newest first.

| Definition | Interpretation |
|---|---|
| `give`, `zero` | Add one item to exactly one load, or initialize every load to zero. |
| `Fits x t` | Every ordered difference is at most t. This is equivalent to spread at most t. |
| `Run`, `Temporal` | A schedule certifies an upper bound before every arrival. The final bound is charged separately. The initial zero spread can be certified at cost zero. Overestimates never help a budget test. |
| `Pack`, `Static` | Allocate only the original goods, including z, and bound their final spread. |
| `up`, `big`, `down`, `start`, `items` | Increasing staircase, repeated equal goods, decreasing staircase and the assembled order of Theorem 1. |
| `Block`, `Prefix`, `Completion` | A free allocation of the large goods with prescribed handoffs at every original position. `Completion.forget` gives an unrestricted schedule. |
| `offset_eq` | Closed form for the unavoidable cost before the last prefix. |

With U greater than twice the total original value, the following hold.

* `exactCompletion` characterizes **every budget** for a prescribed original assignment by the offset plus a bound on that assignment's final spread.
* `allBudgets` does so for unrestricted schedules, including budgets below the offset.
* `exactTransfer` specializes to offset plus d, equivalent to static spread at most d.
* `exampleYes` and `exampleTight` show that goods (1, 1) with two agents and U = 5 expand to an instance feasible at 15 and infeasible at 14. `exampleNo` shows that (1, 2) with U = 7 is infeasible at 21.

The end-to-end reduction uses a second index convention. In `reduction k xs` there are k + 2 agents, so k counts extra agents beyond the first two. This theorem assumes only a positive input sum. The list elements are naturals.

* `Split` assigns each occurrence to the left or right total, and `Partition` asks for equal totals. `pad` doubles the input and prepends k copies of its sum in newest-first storage. `staticPad` proves the equivalence to zero final spread.
* `separated` and `distinctDecision` prove that the position perturbation preserves length, gives distinct positive values and preserves the budget decision. They use E = N³ and M = 2E + 1.
* `reduce` returns an order and budget. `reduction` proves positivity and distinctness of this order and equivalence of its temporal decision to `Partition xs` for all k. To compare with the chronological input of the Python construction, use the reversed list for xs.

[Minima.lean](Minima.lean) proves the attained minimum-cost identity. `spread_le` equates the maximum pairwise difference test with Fits. `completion_cost_iff` and `temporal_cost_iff` prove that a certificate exists exactly when an actual exact-charge schedule fits the budget. `minimumCompletion` gives the prescribed minimum. `minimumTransfer` gives both unrestricted minima and their exact difference. No tie-breaking assumption is made. In particular the sorted residual order may contain ties.

## Checks and limits

A clean copy passed verification with Lean 4.19.0 on one thread. Run `sh check-lean.sh` at the package root. The nine original and five additional dependency reports use only `propext`, `Classical.choice` and `Quot.sound`. No `native_decide` is used. No `sorry` and no added axiom occurs.

Changed copies were built to test that the proofs depend on the exact constants. Each of these changes made the build fail. None is in the release.

* One more unit of temporal budget in `exactTransfer`.
* One more unit on the static side of `allBudgets`.
* The last good omitted from the final spread in `exactCompletion`.
* A smaller offset in `exactCompletion`, with k·k in place of k·(k+1) per block.
* Repeated goods of value kU in place of (k+1)U.
* Entries tripled in place of doubled in `doubled`.
* Budget 15 in place of 14 in `exampleTight`.

The formalization covers Theorem 1 and the correctness of the mathematical reduction in Theorem 2. Binary encoding, polynomial bit length and running time, NP-completeness of the source problem, membership in NP and the pseudopolynomial bound are outside Lean. No claim of verified software is made. The two remarks in the paper on earlier hardness results are outside Lean as well. The Python tests are finite cross-checks. The paper describes Transfer.lean alone. Its statement that the step from budgets to minima is only on paper is superseded by Minima.lean. The PDF is built from [paper.tex](paper.tex) by running pdfLaTeX twice.

## Review

The proofs, programs and text were produced with heavy use of AI systems. Independent AI reviewers re-derived the original proofs. The new module by dIHlHIb used AI assistance. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work.
