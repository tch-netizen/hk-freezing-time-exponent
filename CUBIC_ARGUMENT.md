# A proposed cubic-delay argument

**Status.** Mathematical argument for review, 15 December 2026. The construction and the induction below are not yet certified as a whole in Lean. The hypotheses of the final Lean reduction are open. No simulation values enter the argument.

## The idea in plain language

Put a very large crowd at each end of a line. Each crowd hears one nearby person, who also hears a smaller crowd almost a full listening distance away. The large crowds move very slowly. Between them place a line of short sections. Each section contains a group with one person on either side. At first the two people can just barely **not** hear each other.

When they come within range they begin pulling directly on each other. Their section can then shorten while still transmitting the same pull as before. This change sends a disturbance along the line. It pushes the next section away from its own switching threshold. The crucial prediction is that a single disturbance prevents another switch on that side for a number of rounds proportional to the square of the end crowd size.

There are two dangers. An end could break loose or acquire a new neighbour. Alternatively, disturbances could build up in the middle and spoil the estimate. To prevent the first, the design includes a long stretch without switches between the end and the first switching section. For the second, we make the region containing the switches a very small fixed fraction of that stretch. Between switches there is enough time for a disturbance to spread. By the time the next switch is possible, any remaining excess pull must be confined to that small region.

The number of switching sections still grows in proportion to the population. If the estimates below hold, there are linearly many delays of quadratic duration, or the system keeps moving indefinitely before reaching the last section. The independently checked cubic upper bound rules out indefinite motion. The very large constants here are chosen to simplify inequalities. They have no bearing on which small examples are slowest.

## 1. A symmetric chain at radius one

Fix an integer \(q=10^{12}\), \(d=3q/2\), \(c=2q\), and \(\lambda=1/(1000q)\). Take a large integer \(m\), \(p=\lfloor\lambda m\rfloor\), and \(r=\lfloor\delta m\rfloor\), where \(0<\delta<\lambda/10\) will be chosen last. Start the left half with the masses

\[
 m,\ 1,\ q,\ 2,\ 3q/4,\ 2,\ 5q/4,\ 1.
\]

Append \((d,1)\) exactly \(p\) times, then \((c,1,d,1)\) exactly \(r\) times. Append one central site of mass \(d\) and mirror the entire left half around it. Thus \(r\) triples of masses \((1,c,1)\) on each side can acquire an additional edge. The repeated sites are distinct labels even when coincident. The total number of labels is bounded by \(A m\) for a fixed positive integer \(A\). This is a redesign of the experimental family.

Index the left sites by \(0,\ldots,N+1\), the last being the fixed centre by reflection. Put \(w_i\) labels at site \(i\). Number gaps from zero and write \(g_i=x_{i+1}-x_i,\ a_i=w_iw_{i+1}\). Initially prescribe \(a_ig_i=q-1/m\) for \(i=0,1\) and \(q+1/m^2\) otherwise. Reflect the gaps. Positions are their partial sums starting from zero. No nonconsecutive pair is initially in range, as checked in §5.

### Algebra of one step

Use \(D_i\) for the total mass heard by site \(i\), including itself, and \(M_i=w_iD_i\). Call the sum of mass products times distances across cut \(i\) its pressure \(F_i\). The graph under consideration consists of consecutive links and the extra edges of the already switched triples. For an ordinary gap \(F_i=a_i g_i\). At the two gaps \(f,g=f+1\) of a switched triple the pressure vector is

\[
 F=K g,\qquad K_{\{f,g\}}=\begin{pmatrix}c+1&1\\1&c+1\end{pmatrix}.
\]

Elsewhere \(K\) is diagonal with entry \(a_i\). The letter \(g\) as a subscript in a pair denotes its right index. Write \(W=K^{-1}{\bf1}\). Its entries are \(1/a_i\) or \(1/(c+2)\) on a switched pair. The only exceptional weight is \(W_0=1/m\). All other weights are between \(1/(3q)\) and \(1/q\).

Cancellation across cuts gives the exact displacement

\[
 v_0=F_0/M_0,\quad v_i=(F_i-F_{i-1})/M_i\quad(1\le i\le N),\quad v_{N+1}=0.
\]

First update \(g_i\) by \(v_{i+1}-v_i\). Compute tentative pressures using the **old** matrix. With \(H\) the path Laplacian on gap indices having conductance \(1/M_i\) between \(i-1,i\), this gives

\[
 \widetilde F=P F-m v_0 e_0,\qquad P=I-KH.
\]

Here \(P{\bf1}={\bf1}\), \(W^TP=W^T\), and \(PK=KP^T\). After the geometry test, a newly switched pair adds its new span \(s=g_f+g_g\le1\) to both tentative pressures. No other pressure changes in that operation. All tests use the closed radius.

The matrix \(P\) is entrywise nonnegative. In an ordinary row \(i\) the off-diagonal coefficients are \(a_i/M_i,\ a_i/M_{i+1}\), with the missing terms omitted at the boundaries. Their sum is below one by comparing the two denominators with \(w_i+w_{i+1}\). For an activated pair put \(D=c+d+2\). Its first row on \(f-1,f,g,g+1\) is

\[
 ((c+1)/D,\ 1-(c+1)/D-1/(c+2),\ 1/(c+2)-1/D,\ 1/D).
\]

The second is its reversal. All four entries are positive. The actual row at zero, after subtracting the load, also has nonnegative diagonal since \(m/M_1+m/M_0<1\).

## 2. Ordering the switches

Maintain that the sequence \(\min(F_i-q,0)\) is nondecreasing toward the centre. Here is a finite row test for the claim. For consecutive rows \(A,B\) of \(P\), their cumulative ratios

\[
 \frac{\sum_{j\le k} A_j}{\sum_{j\le k} B_j}
\]

are nonincreasing where the denominator is positive, ending at one. Before that, a positive numerator with zero denominator is interpreted as infinite. If the negative part of a vector \(u\) is an initial interval ending at \(h\), take the ratio \(L\) at \(h\). On the prefix every cumulative sum of \(A-LB\) is nonnegative. On the tail every entry is nonpositive, by taking successive differences of the ratio inequality. The negative part is a nonnegative combination of negative initial-interval indicators. Hence \(Au\le LBu\), proving the clipped inequality when \(Bu<0\). If the denominator vanishes then \(Bu\ge0\). The cases of an empty prefix or tail follow directly.

For ordinary consecutive rows the two nontrivial ratios are \((1-\beta_i)/\alpha_{i+1}\) and \(1/(1-\beta_{i+1})\), where \(\alpha,\beta\) are left and right coefficients. The first is at least \((w_{i+1}+w_{i+2})/w_{i+2}\), the second at most that value. For rows just before, within and just after an activated pair, respectively, the finite ratios before the final one are

* \((c+2)/(c+1),(c+2)/(c+1),D/(D-1)\),
* \(c+1,c+1,(D-1)/(d+1)\),
* \((d+1)/d,(d+2)/(d+1)\).

There are two ordinary gaps between designated pairs. The endpoint load only decreases the first output. This proves the tentative ordering.

Carry a separate strict invariant at each unopened pair. Initially \(F_g>q\) and all pressures to its right are strictly above \(q\). For an unopened pair \(F_f+F_g>2q\) put \(\alpha=1/(c+2)\) and \(\beta=c/(c+d+1)\). Its ordinary right row gives

\[
 \widetilde F_g-q=\alpha(F_f+F_g-2q)+(1-2\alpha-\beta)(F_g-q)+\beta(F_{g+1}-q)>0.
\]

Here \(1-2\alpha-\beta>0\) because \(d>1\). All rows strictly to the right have positive diagonal and cannot reach past \(g\) while the pair is unopened. Thus only the first unopened pair can switch. On its switching step \(\widetilde F_f<q\), hence every tentative pressure up to \(f\) is strictly below \(q\) by clipped order. Both new pressures exceed \(q\) by §3 and the added span. Clipped order is restored, and all entries from the newly switched pair to the centre are strictly above \(q\). This is also the reason the later pulse argument need only protect the very next pair.

## 3. Preventing an extra link at the end

Use the last designated right gap \(b\) on the left half as an anchor. Until its pair switches \(F_b>q\). We stop the argument at the tentative last switch. For the current graph put

\[
 L_i=q-\frac{2q}{m^2}\sum_{j=i+1}^{b} M_j\quad(0\le i\le b).
\]

This is a lower comparison profile. At interior vertices up to \(b\) its implied velocities are \(2q/m^2\); at the endpoint the implied velocity is at most \(q/m^2\). Thus the actual nonnegative update preserves \(F_i\ge L_i\) up through \(b-1\) when \(F_b\ge q\). No coupled block straddles \(b\) before the last switch. Increasing a degree at a switch only lowers this comparison. Initially \(M_1=m+q+1\) and \(M_2\) is fixed, while the long pad contributes order \(m\) to the sum even at index 1. In particular \(2q\sum_{j=2}^b M_j\ge m\) for large \(m\), by the \(p\) masses \(d\) alone. The initial comparison holds.

For large \(m\), \(N\le3\lambda m\) and \(M_j\le 8q^2\) for all \(j\ge2\). Consequently \(L_i\ge q-B/m\) with \(B=q^2/2\), since \(2q(2+24q^2\lambda)<B\). The anchor itself on the tentative last step is at least \(q-B/m\) by its convex row. Entries beyond it are at least \(q\). Hence \(g_0+g_1\ge(q-B/m)(1/m+1/q)>1\) and \(v_0\ge q/(2m^2)\). The bound also gives \(s\ge1-B/(qm)\) at a switch.

## 4. Preventing a split at the end

Write \(E(F)=\sum W_i(F_i-q)_+\). The induction in §§6–7 will give \(E\le2/q\). This bound suffices to keep \(F_1\le q\), as follows.

Let \(J=6+2p\), the last gap in the initial pad, before any designated pair. Put \(U_i=\sum_{j=0}^i(g_j-q/a_j)\) there. Always \(U_J\le E\). Put \(v_*=q/(2m^2)\). Define an upper comparison by \(V_0=0\), \(V_1=-B/m^2\) and, for \(2\le i\le J\),

\[
 a_i(V_i-V_{i-1})=-qB/m^2 + v_*\sum_{j=2}^i M_j.
\]

For \(1\le i<J\), the update of \(U_i\) is its site averaging operation (site \(i+1\)) minus \(v_0\). Its coefficients are nonnegative. The same operation on \(V\), less \(v_*\), gives exactly \(V_i\). At zero \(U_0\) evolves by adding \((F_1-F_0)/M_1-v_0\), so the nonnegative comparison there holds too. Initially \(U_0<0\) and \(U_i\le -1/(mq)+O_q(1/m^2)+J/(qm^2)\) for \(i\ge1\). The negative slopes in \(V\) last only a fixed number of sites depending on \(q\), so its minimum is at least \(-O_q(1/m^2)\).

For the terminal value, at least \(p/2\) pad gaps have at least \(p/2\) earlier or current sites of mass \(d\). Their stiffness is \(d\). Thus

\[
 V_J\ \ge\ \frac{q d p^2}{8m^2}-O_q(1/m) > 2/q
\]

for sufficiently large \(m\), by the choices of \(q,\lambda\). Consequently \(U_i\le V_i\) throughout. Since \(U_0\ge-B/m^2\) from §3, we get \(F_1=q+q(U_1-U_0)\le q\). In applying this comparison on an update, first use the pressure recurrence to bound the new tentative \(E\), then check the actual geometry.

## 5. Other contacts and persistence

At the initial state and just before every addition require all pressures at most \(q+1/10\). Section 7 supplies this at each addition. Immediately afterwards only the two affected pressures can exceed that bound, and neither exceeds \(q+11/10\). In either affected row their combined coefficient is \(d/(c+d+2)<1/2\); in adjacent rows the incoming coefficient is the same. Consequently after one step all tentative pressures are at most \(q+3/5\). The maximum cannot increase again until another addition. On an activated triple the span is \((F_f+F_g)/(c+2)\). This is at most one at activation by definition, and strictly below one at subsequent tentative steps. Addition at a different triple leaves its pressures unchanged.

Except for gaps 0 and 1, ordinary gaps have reference lengths \(1/2,2/3,2/3,2/5,4/5\) in the transition and \(2/3\) in the pad. The unswitched special gaps have reference length \(1/2\). Actual ordinary gaps differ by a factor between \(1-B/(qm)\) and \(1+11/(10q)\). A switched gap, using the pressure formula and span at most one, lies between \((q-B/m-1)/(2q)\) and \((q+11/10)/(2q)\). Each gap is strictly positive and at most one, with the first two covered by §§3–4. Every two-gap sum outside the designated triples exceeds one. In the transition the tight ordinary sum has reference value \(16/15\). Even beside a switched pair the other gap has reference value \(2/3\). At the centre two ordinary gaps meet. Every longer interval contains a forbidden two-gap pair. These checks justify using precisely the graph described, including at equality.

## 6. A lower bound on time to the next addition

The constants in this section are independent of \(\delta\). We work between successive additions, stopping at the first tentative new contact. The only possibly changing links are the designated ones. Let \(f,g=f+1\) be the pair just switched, and \(i=f+4\) the first gap of the next pair. Take current time zero just after the switch, and keep the old transition matrix until and including the tentative next switch. All pressures are at least \(q-B/m\). At \(g\) the surplus over that floor is at least \(1/2\). We show that \(F_i>q\) for at least \(\lfloor\tau m^2\rfloor\) rounds, for fixed \(\tau>0\). This precludes a switch by clipped order. For the first two steps all rows that can feed \(i\) start strictly above \(q\), by §2. The same is true at step three using the positive entry at \(g\).

Choose a short interval of gap indices \(I=[i-h,i+h]\) with \(h\) within four of \(\epsilon m\), \(0<\epsilon<\lambda/4\). Allow adjusting its left endpoint by at most two places to avoid cutting an activated block. On the right, if necessary extend the analysis across the centre by **reflection**, as described below. Let \(Q\) be the principal submatrix of the full pressure update on \(I\), and \(K_I\) the corresponding stiffness. Then \(Q\) is nonnegative with row sums at most one and \(QK_I=K_IQ^T\). Indeed \(Q=I_{\rm mat}-K_I H_{II}\) because no block is cut. Its quadratic form satisfies \(K_I\ge qI_{\rm mat}\), by the ordinary diagonal entries and the two eigenvalues \(c,c+2\). The old pressure field, shifted by its floor, dominates iterates of \(Q\) on the initial surplus, since contributions from outside \(I\) are nonnegative and the load is outside \(I\).

**Centre convention.** The half-chain has a reflecting right boundary, and the next pair may be closer than \(h\) to it. Equivalently, use the full symmetric chain on both sides of the midpoint, with the usual path conductance through the central site. The centre has zero velocity by symmetry. Take the full interval around \(i\) and move either endpoint outwards at most two sites to enclose whole activated blocks. Both endpoints are far from the exceptional crowds because the pads are longer than \(h\). This gives at most \(3\epsilon m\) indices for large \(m\). Only one initial pulse is needed for a lower bound.

### A short-time survival estimate

Define a coordinate \(z_i=0\), \(z_j-z_{j-1}=M_j\) through the interval and two layers beyond. It is harmonic for the unrestricted pressure rows because \(Hz=0\) there. All local nonzero entries near the interval and all increments are drawn from a finite list determined by \(q\). A single transition changes \(z\) by at most \(16q^2\). Put \(b_j=1-z_j^2/(h-2)^2\), taking \(h\) here as the unadjusted radius. Values outside the interval are nonpositive. Expanding the square and discarding outside terms yields

\[
 Qb\ge b-C{\bf1},\qquad C=(16q^2)^2/(h-2)^2.
\]

Thus \(Q^s{\bf1}\ge Q^s b\ge b-sC{\bf1}\). In row \(i\) at least half the mass survives for \(sC\le1/2\).

### Return to the next gap

For such \(s\), the column \(i\) of \(K_I\) has its single entry \(2q\) at \(i\), since this pair has not yet switched. Consequently

\[
 2q (Q^{2s})_{ii}
 = (Q^s K_I (Q^s)^T)_{ii}
 \ \ge\ q\sum_j ((Q^s)_{ij})^2
 \ \ge\ q/(4|I|).
\]

The three-step path \(i,i-1,i-2,g\) has positive probability, as does its four-step version with an initial self-loop. Let \(\rho>0\) be a common lower bound for both from the finite list of local coefficients. For \(t=2s+3\) or \(2s+4\),

\[
 F_i(t)\ge q-B/m + \rho/(16|I|).
\]

Choose \(\epsilon\) so small that \(\rho/(48\epsilon)>B\); then choose \(\tau>0\) so small that \(sC\le1/2\) for \(s\le \tau m^2\) and large \(m\). Neither choice depends on the number of remaining triples. The strict lower estimate at the next trigger works even at the tentative step. In particular consecutive additions are separated by more than \(\lfloor\tau m^2\rfloor\) rounds. This reasoning uses the lower pressure estimate through the tentative step, not an assumption about how long a graph persists.

## 7. Preventing accumulation of pressure

The argument returns to the left half with reflection. The positive excess vector \(u=(F-q)_+\) satisfies \(\widetilde u\le Pu\) between additions, including at a tentative switch. Its \(W\)-weighted sum \(E\) therefore cannot increase. A switch increases that sum by at most \(2/(c+2)<1/q\), since the affected weights decrease. At the very first switch \(E\le\sum W_i/m^2=o(1)\) before the addition, with all pressures at most \(q+1/m^2\).

We claim that if \(E\le2/q\) just after a switch then \(E\le1/(50q)\) just before the next. There is no need to track the entire length of the intervening stage. Let \(S\) denote the central suffix starting at the first designated gap, of length at most \(4r+2\). At the next tentative switch all positive excess is supported in \(S\), by §2. Define

\[
 P^*_{ij}=W_jP_{ji}/W_i,\qquad \psi_s=(P^*)^s{\bf1}_S.
\]

This is a nonnegative stochastic evolution preserving the weighted sum \(\mu=\sum W_j\psi_s(j)\le (4r+2)/q\). The desired ratio of final to initial positive mass is at most \(\max_j\psi_t(j)\) after \(t\) ordinary updates, by adjointness. We show this maximum is below \(1/100\) once \(t\ge\lfloor\tau m^2\rfloor\).

For \(1\le j<N\) the quantity \(W_jP^*_{jj}P^*_{j,j+1}\) is bounded below by some \(\gamma(q)>0\), independently of \(\delta,m\). Away from index 1 this follows from the finite list and positivity of the diagonal and nearest-neighbour coefficients. At index 1 the coefficient into index zero in \(P\) is \(q/(m+q+1)\) and tends to zero, leaving a positive diagonal limit. The term \(P_{2,1}\) is fixed and positive. Weighted variance in each row gives

\[
 \sum W_j\psi_s(j)^2-\sum W_j\psi_{s+1}(j)^2
 \ \ge\ \gamma\sum_{j=1}^{N-1}(\psi_s(j+1)-\psi_s(j))^2.
\]

The initial square sum equals \(\mu\). Among the first \(\lfloor\tau m^2\rfloor-1\) updates there is one with gradient square sum at most \(2\mu/(\gamma\tau m^2)\) for large \(m\). At that time the minimum on \(1,\ldots,N\) is at most \(3q\mu/N\), and the oscillation on these indices is at most \(\sqrt{2N\mu/(\gamma\tau m^2)}\) by Cauchy–Schwarz. Here \(\lambda m\le N\le3\lambda m\). Choose \(\delta>0\) small enough, after fixing all other constants, that the sum of these two bounds is below \(1/200\) for large \(m\). At the next update even the exceptional index is controlled, because the only entries in column zero of \(P^*\) are \(P^*_{00}=(q+1)/(m+q+1)\) and \(P^*_{10}=q/(m+q+1)\). Its contribution to any row is less than \(1/200\). Further updates cannot increase the maximum. This proves the claim.

In the central suffix every weight is at least \(1/(3q)\). Thus the next tentative maximum there is at most \(q+3/50\), while outside the suffix it is at most \(q\). This supplies the cap in §5 and restores \(E\le2/q\) after the addition.

## 8. Induction and logical conclusion to be formalized

Start with the specified gaps and stop at the first tentative contact of the last pair. In each step compute the old-graph tentative pressures. Apply the lower comparison, clipped order and nonincrease of positive excess. Use the cumulative upper comparison to test the end gap. The caps of §5 and the gap tests then exclude any changed adjacency except the first unopened pair. If it switches, §6 supplies the elapsed-time bound since the preceding addition, and §7 gives the renewed cap and mass bound. Neither argument uses any future step. Reflection keeps the two halves synchronized. The leftmost site moves strictly at each eligible state, so freezing cannot precede the last switch. If no such switch occurs, the invariant gives continued motion, which would contradict the already verified finite deadline.

There are \(r-1\) intervening waits. For all sufficiently large \(m\) their sum exceeds \(\delta\tau m^3/4\). Take a positive integer \(B'\) with \(1/B'<\delta\tau/4\). The construction would give a profile of at most \(A m\) labels with no fixed step at any time \(B't\le m^3\). This is precisely the remaining family hypothesis of [CubicTransfer](lean/CubicTransfer.lean). [Padding](lean/Padding.lean) proves the all-size extension, preserving the actual first time. The verified conditional conclusion is \(\mathrm{GrowthExponent}(3)\land\neg\mathrm{Statement}\). The conditional theorem alone does not establish either conjunct.
