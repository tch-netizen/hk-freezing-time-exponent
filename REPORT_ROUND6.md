# Round 6. Can successive switches speed up without limit?

## In plain language

The new Lean checks are conditional on the shape of the chain and a lower bound on the pull it transmits. The cubic lower bound is still open in this project.

The computer runs raised a specific concern. In the larger examples one wait might take about 0.052 times the square of the crowd size, and a later one about 0.050 times that square. If this speeding up continued far enough, the argument for a cubic total could fail. These numbers are observations supplied by the reviewer. They do not occur in the proof.

We checked two parts of the proposed explanation. A new contact sends an extra pull down the line. Enough of it returns to the next potential contact to keep that contact from forming too soon. During the wait, the pull also spreads out. At the instant a new contact becomes possible, the only remaining excess lies close to the centre. The spread and this restriction together make the remaining excess small.

For example, measure the excess in units of the starting allowance. If the chain starts a stage using its full allowance, it has at most **one hundredth** of that allowance left just before the next switch. The new contact costs less than half an allowance. So the next stage can use the original allowance again. This argument allows differences between consecutive waits. It places the same lower limit on each one, regardless of the stage number.

The estimates use very conservative constants and a redesigned chain. They do not predict the observed decimal values. A failure still possible at this point is an unintended change of neighbours, for example the crowd at one end losing contact with the line. Ruling that out is the next task.

## Technical details

The [integer plan](lean/Plan.lean) uses \(q=10^{12}\), \(p=q^{120}k\), \(m=1000qp\), and \(k\) switching sections per half. Write \(T=q^{170}k^2\). In the notation of [the argument](CUBIC_ARGUMENT.md), \(T=\tau m^2\) with \(\tau=q^{170}/(1000q^{121})^2\). No limit or floor is used in the Lean calculation.

* [WindowWait](lean/WindowWait.lean) handles times 0, 1 and 2 by the support of three ordinary rows. For longer times [CompareWindow](lean/CompareWindow.lean) uses the actual old stiffness matrix applied to the actual evolving gaps, including those at the tentative terminal state. [PlanWindow](lean/PlanWindow.lean) constructs the interior interval, allowing it to cross the centre. [StagePulse](lean/StagePulse.lean) combines survival in the harmonic coordinate, return from the stiffness quadratic form, and the paths of lengths three and four. Pressure strictly above \(q\) excludes a switch for every \(t\le T\).
* [Half](lean/Half.lean) gives the exact endpoint correction for the reflecting half and uses the true zero velocity at the centre. [Blocks](lean/Blocks.lean) classifies the rows for any unit geometry with skips restricted to the allowed prefix. [PlanMix](lean/PlanMix.lean) verifies the numerical hypotheses of [Stage](lean/Stage.lean) on that geometry, including the exceptional first column. The product of three factors in the variance bound is at least \(1/(72q^3)\).
* [Clipped](lean/Clipped.lean) requires the ratio test only when the denominator is positive. [Cumulative](lean/Cumulative.lean) treats the four patterns of adjacent rows. [PlanClip](lean/PlanClip.lean) propagates the order with the true endpoint load. The strict inequality at the right gap remains a separate obligation.
* [Intervals](lean/Intervals.lean), theorem `Launch.finish`, uses the same interval for both estimates. The hypotheses give a valid starting state, the graph and floor at times strictly before the end, an ordered tentative pressure, a crossing test and strict right pressure. Its conclusions include \(t>T\) after the first stage, old excess at most \(1/(50q)\) and tentative pressures at most \(q+3/50\). The first stage gets the same cap and excess without a waiting hypothesis. [PlanReset](lean/PlanReset.lean) derives the renewed \(2/q\) budget and the next pulse for a two-row switch. In particular the proof does not replace the initial bound by a slightly larger one at each use.

These are local Lean checks with the frozen declarations. They do not yet supply the full induction, a clean release build or an independent review of an unconditional theorem. No external result or empirical input was used as a premise.
