# Round 7. Completing the induction

## In plain language

Lean verifies a cubic worst-case freezing time for the scalar model. The construction allows each new contact to delay the next one. The missing step was showing that a different part of the chain could never break or change its neighbours early enough to invalidate those waits.

For example, the person beside an end crowd must hear that crowd and the group farther along the line. If the person moves too close to the crowd, the crowd could hear the farther group as well. If the person moves too far, a link could break. We controlled the first risk by bounding the pull transmitted from the interior. For the second we bounded how much the whole stretch of gaps near the end can lengthen. The two estimates leave just the intended contacts available.

One can add people far away in a separate group to reach any larger population while keeping the same freezing time. The Lean proof verifies this transfer, so its lower bound holds for every sufficiently large population size.

## Technical details

The original [argument](CUBIC_ARGUMENT.md) motivated the proof. The [guide](PROOF_GUIDE.md) gives the exact family and the small changes to the comparison arguments. In particular the upper barrier uses only a lower estimate on cumulative inertia.

* [History](lean/History.lean) stores the rank, start time, earlier contacts, lower and upper comparisons and a stable graph interval. It advances these data through an ordinary step. The positive endpoint pressure implies a change of state.
* [Switch](lean/Switch.lean) uses the geometry of the new state to identify the two changed rows on a half. It recovers the wait, capped pressure and excess bound using the old graph through this last step. It then restores the hypotheses for the next interval. The wait excludes completing all k switches at any time satisfying \(2t\le k^3\).
* [Induction](lean/Induction.lean) includes the cap after activation and gives `chain_delay` for all \(k\ge2\). [Solution](lean/Solution.lean) discharges the last family hypothesis of the transfer theorem.

The fresh build checked all 103 modules and 528 inline dependency reports. An additional fresh import checked all 514 public theorem statements for their dependencies. The [independent review](REVIEW_FINAL.md) also replayed 2,262 project declarations. The reviewer found no extra assumptions, no unverified bridge and no discrepancy with the frozen definitions. Neither experimental observations nor published problem-specific bounds enter the proof.
