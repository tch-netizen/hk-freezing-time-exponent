# How to read the freezing-time argument

## Why this chain can be slow

Each person replaces their opinion by the mean of everyone within listening distance, including themselves. People at exactly the same position remain together. This lets us draw a crowd as a single site whose weight is the number of people there. [Weighted](lean/Weighted.lean) proves equality with the individual updates and equivalence of the freezing tests.

Consider three successive sites with populations \(1,c,1\). Before the outer two hear one another, a gap of length \(a\) on the left carries a total pull \(ca\). With the new contact the same gap carries \(ca+a+b\), where \(b\) is the right gap. At the instant of contact almost a whole unit of pull is added to both gaps. This is enough to hold the next potential contact open for many rounds. A long sequence of such contacts allows many waits.

The proof needs no prediction about when, or even whether, the next contact occurs. As long as some section is still open, the leftmost crowd moves. The induction proves that the last section cannot have closed by the chosen deadline.

## Family and timing

Use [Plan](lean/Plan.lean) with integer \(k\ge2\). There are \(k\) possible new contacts per half. The choices are

\[
 q=10^{12},\quad c=2q,\quad d=3q/2,\quad p=q^{120}k,\quad m=1000qp.
\]

The left masses, read in order, are

\[
 (m,1,q,2,3q/4,2,5q/4,1),\quad (d,1)^p,\quad(c,1,d,1)^k.
\]

Here powers mean repetition. Add a central site of mass \(d\) and reflect the list. The radius is one. Starting at the leftmost point, prescribe the lengths of the first two gaps by dividing \(q-1/m\) by the product of the adjacent masses. Use \(q+1/m^2\) for every other left gap and reflect. [PlanStart](lean/PlanStart.lean) checks which labels hear one another initially. [PlanReflection](lean/PlanReflection.lean) and [WireMirror](lean/WireMirror.lean) justify the symmetry at every time.

The [original argument](CUBIC_ARGUMENT.md) gives the mathematical motivation. The checked implementation fixes the parameters above, places a single window across the centre and uses a weaker fixed curvature for the upper comparison. Those choices are detailed below.

## From positions to pressure and back

The pressure at a gap is the sum over all listening pairs straddling it of the distance times the product of the two masses. If \(M_j\) is the mass at a site times the mass it hears, its displacement is the right pressure minus the left pressure divided by \(M_j\). [Cut](lean/Cut.lean), [Stiffness](lean/Stiffness.lean) and [Flow](lean/Flow.lean) prove the identities from the true listening sets.

Let \(K\) convert gap lengths to pressures. On a switched pair it has diagonal \(c+1\) and off-diagonal 1. All other blocks are scalar. First advance the positions, then evaluate pressure on those new gaps using the old \(K\). This is the tentative pressure. Its transition is \(I-KH\) with path conductances \(1/M_j\). [Half](lean/Half.lean) separates the motion of the end crowd from the reflecting operator on the left. [Blocks](lean/Blocks.lean) and [PlanMix](lean/PlanMix.lean) verify the rows and coefficients used later.

The first possible switch on a half is the leftmost unopened section. [PlanClip](lean/PlanClip.lean) propagates the order of \(\min(F-q,0)\). Ratios are tested only where the denominator is positive. [StrictTail](lean/StrictTail.lean) separately proves that the right gap of this section and every gap beyond it have pressure strictly above \(q\). Thus if the two tentative pressures sum to at most \(2q\), the left one is strictly below \(q\), and every earlier one is below \(q\) too.

## Two estimates on the same interval

1. **Wait.** Between consecutive switches keep the old operator up to and including the tentative final pressure. [PlanWindow](lean/PlanWindow.lean) uses a window centred at the middle site with half-length \(q^{100}k+4k+4\). A coordinate with increments \(M_j\) is harmonic there. Its squared distance controls how much mass can escape. [StagePulse](lean/StagePulse.lean) converts survival to return by symmetry after multiplying by \(K\), then uses paths of lengths three and four to reach the preceding disturbance. [WindowWait](lean/WindowWait.lean) handles the first two updates separately. The resulting wait exceeds \(q^{170}k^2\).
2. **Reset.** The positive excess \(E=\sum_i W_i(F_i-q)_+\) uses the reciprocal stiffness row sums \(W_i\). The weights are invariant for the half operator. At a new switch the excess is supported in a suffix of length at most \(4k+2\). [Tail](lean/Tail.lean) runs its indicator under the weighted adjoint. The drop in the weighted square sum controls successive differences. Over the wait, the indicator spreads out enough to bound the remaining excess by one hundredth of the starting allowance. [Intervals](lean/Intervals.lean) gives both estimates at the same time, with an initial-stage case that needs no previous pulse. [PlanActivation](lean/PlanActivation.lean) and [PlanReset](lean/PlanReset.lean) restore \(E\le2/q\) and a pulse of at least \(1/2\) above \(q\).

## Why the chain retains its shape

* [LowerProfile](lean/LowerProfile.lean) and [LowerWire](lean/LowerWire.lean) compare with the pressure obtained by subtracting a tail sum of inertias times \(2q/m^2\) from \(q\). The anchor is the right gap of the last unopened section. Increasing the listening sets can only lower this comparison. The floor keeps the outer crowd moving and prevents its second neighbour from getting too close.
* [Pad](lean/Pad.lean) through [PadStep](lean/PadStep.lean) control the other danger, an end link breaking. The cumulative gap deviation up to gap \(i\) equals the change relative to reference lengths \(q/(w_j w_{j+1})\). A static upper comparison uses \(T_j=j+d^2\max(0,\lfloor(j+1)/2\rfloor-3)\) in its slope prescription. The increments of \(T\) are bounded by the actual inertias, which suffices for the comparison. At the far end of the pad the barrier exceeds \(2/q\), so the excess estimate supplies its boundary condition. At the first two gaps it bounds the second gap by one.
* [PairInfluence](lean/PairInfluence.lean) and [PlanCap](lean/PlanCap.lean) bound the influence of a new contact after one update. [GapBand](lean/GapBand.lean) and [PlanGeometry](lean/PlanGeometry.lean) turn the pressure estimates back into tests on actual distances. Existing contacts persist, and at most the next designated pair per half can be added.

## Closing the induction

[History](lean/History.lean) records the time \(u\) at the last switch, the time \(t\) since then and the count \(r\) of sections that have switched per half. The initial stage has \(u=r=0\). With natural subtraction the time already spent satisfies \((r-1)k^2\le u\). [Switch](lean/Switch.lean) charges every switch after the first more than \(k^2\) updates, so a switch within \(2(u+t+1)\le k^3\) cannot be the last one. [Induction](lean/Induction.lean) advances one physical update at a time. The proof uses no bound on the time until a contact actually occurs.

Finally, let \(A\) be the fixed positive integer `HK.Wire.Plan.factor`. The family has at most \(Ak\) people. At any size \(n\ge3A\), take \(k=\lfloor n/A\rfloor\) and put the extra people together beyond the influence of the entire original group. [Padding](lean/Padding.lean) proves that the first freezing time is unchanged. [CubicTransfer](lean/CubicTransfer.lean) converts \(k^3<2T\) and \(n\le2Ak\) into \(n^3\le2(2A)^3 T\). It combines this with [Counting](lean/Counting.lean), which gives \(T\le194n^3\) for every positive population and radius. These constants are bounds. The construction makes no claim of optimality for the prefactor or for any small population.
