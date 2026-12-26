# Exact completion and attainment

By dIHlHIb. AI systems assisted with the proofs and text. No human or journal review.

Run `sh check-lean.sh` from the package root with Lean 4.19.0. The script builds Transfer.lean and Minima.lean in a fresh temporary directory on one thread and prints the dependencies.

The original goods are stored newest first except for the last good z. Put n = k+1. In Minima.lean, `spread` computes the largest truncated difference over all ordered pairs of agents. `ExactRun` charges it before each good, including zero at the start. `ScheduleCost` adds the final spread. `ExactBlock` and `ExactPrefix` preserve the prescribed recipients at original positions. The two cost equivalences convert the earlier budget certificates to exact schedules without increasing cost.

* `Transfer.minimumCompletion` proves attainment and a lower bound at (k² + length(rs)·k·n)U plus the prescribed final spread.
* `Transfer.minimumTransfer` proves existence of the minimum d of the original final spread, and attainment and optimality at the same offset plus d for unrestricted schedules.

Both require a nonempty original stream and U strictly greater than twice its total. They include n = 1, zero values and ties. They concern the stream before the distinct-value perturbation. The complexity classification remains a paper result.
