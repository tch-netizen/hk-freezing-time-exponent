# Why the exponent is at most $7/2$

The earlier [quartic argument of Martinsson](https://arxiv.org/pdf/1501.02183v1#page=2) uses an energy that records squared distances up to the confidence radius. A small loss of energy is possible when many labels move together extremely slowly. In that case, there is another quantity to watch. We assign each label a weight that grows as nearby opinions draw closer and use those weights to measure distances between pairs. The two estimates complement each other.

For instance, labels half a radius apart contribute $3/4$ to one another's weights. Labels exactly one radius apart contribute zero, although they still listen to one another. This continuity is useful at a contact change. The weights enter only in the proof. The update always uses the ordinary unweighted mean of the labels in the closed ball.

## 1. Motion, energy and mergers

[HDBase](lean/HDBase.lean), [HDEnergy](lean/HDEnergy.lean), [HDSites](lean/HDSites.lean), [HDScale](lean/HDScale.lean)

Divide the profile by the radius. In one unit-radius round let $x$ and $y$ be the old and new profiles, and put $v_i=x_i-y_i$, $s_i=\|v_i\|$. Let $d_i$ count listeners and $m_i$ count labels at $x_i$. Sums over $i\sim j$ use **ordered** old contacts, including self-pairs. For an edge write $r=x_i-x_j$, $r'=y_i-y_j$ and $w=v_i+v_j$. The averaging equation gives
$$\sum_{j\sim i}(x_i-x_j)=d_i v_i,\qquad s_i\le1.$$

Define
$$E(x)=\sum_{i,j}\min(\|x_i-x_j\|^2,1),\qquad F=E(x)-E(y),\qquad L=\sum_{i\sim j}\|r\|^2.$$

For the new energy, retaining the squared distance on old edges and $1$ on old nonedges gives an upper bound. Expand the difference on each old edge as
$$\|r\|^2-\|r'\|^2=\|w\|^2-2\langle r',w\rangle+4\langle v_i,y_i-x_j\rangle.$$
The second term cancels on reversing the edge. The last term sums to zero in each row. Labels at one position have identical updates. Retaining their pairs gives
$$F\ge\sum_{i\sim j}\|w\|^2\ge\sum_i m_i s_i^2\ge\sum_i s_i^2.$$
When two distinct positions become equal, the number of occupied positions falls. Coincident labels cannot separate, so there are at most $n$ such rounds.

## 2. A moving round must pay for motion or energy

[HDRadial](lean/HDRadial.lean), [HDLocal](lean/HDLocal.lean), [HDNearby](lean/HDNearby.lean), [HDClip](lean/HDClip.lean), [HDSigned](lean/HDSigned.lean), [HDWorkCost](lean/HDWorkCost.lean)

For a vector field $u_i$, pairing the two orientations of each edge gives
$$2\sum_i d_i\langle u_i,v_i\rangle=\sum_{i\sim j}\langle u_i-u_j,r\rangle.$$
Fix a label $k$. Set $u_i=u(x_i-x_k)$ with $u(a)=a/\max(2,\|a\|)$, and call the sum on the left before the factor $2$ the work $W_k$. The following function controls both this field and the cost of moving its argument.
$$\phi(a)=\langle u(a),a\rangle-\|u(a)\|^2.$$
For $\|v\|\le1$ we have $\langle v-u(a),a-2u(a)\rangle\le0$. The second vector is zero inside radius two and a positive multiple of the unit vector $u(a)$ outside. Substitute $v=u(b)$ and expand to get
$$\phi(a)-\phi(b)\ge \langle u(b),a-b\rangle+\|u(a)-u(b)\|^2.$$
Adding the reversed inequality shows that $2\|u_i-u_j\|^2\le\langle u_i-u_j,r\rangle$. Thus each edge contributes nonnegatively to $2W_k$. The same display implies that $\phi$ is $1$-Lipschitz and, by completing the square in $\|u(a)-u(b)\|$, that
$$\phi(a)-\phi(b)\ge\langle u(a),a-b\rangle-\|a-b\|^2/4.$$

Call a label exposed if it hears a label more than $1/2$ away. On a round without mergers, two adjacent unexposed labels must coincide. Otherwise the triangle inequality makes their listener sets identical and they merge. Thus every edge between different positions has an exposed endpoint. For each exposed neighbour $i$ of $k$, choose an edge longer than $1/2$ out of $i$. Both ends lie within two of $x_k$. Its contribution to $2W_k$ is $\|r\|^2/2>1/8$. Different choices of $i$ use different ordered edges. Hence $k$ hears at most $16W_k$ exposed labels, counting itself if exposed. A moving $k$ hears at least one such label, so $W_k\ge1/16$. Counting contacts with an exposed endpoint in either orientation bounds the number $A$ of ordered contacts at unequal positions by $32\sum_k W_k$.

Put $V=\sum_i m_i s_i$. Compare the work using the degrees to the same sum using the multiplicities. Only the $A$ ordered unequal contacts matter. On pairing orientations, twice the sum of the two inner products is
$$\langle u_i+u_j,v_i+v_j\rangle+\langle u_i-u_j,v_i-v_j\rangle.$$
For any $\lambda>0$ the first term times $\lambda$ is at most $1+\lambda^2\|w\|^2$. The second term is at most $(\langle u_i-u_j,r\rangle+s_i^2+s_j^2)/2$ by the field inequality above. Sum over ordered unequal contacts, using $\sum_i d_i s_i^2\le nF$ and $\sum_i m_i\langle u_i,v_i\rangle\le V$. This gives
$$4\lambda(W_k-V)\le A+\lambda W_k+(\lambda^2+\lambda n)F.$$
Since $W_k,V\ge0$, we can weaken this to $\lambda W_k\le2\lambda V+A+(\lambda^2+\lambda n)F$.
Choose $\lambda=64n$. Summing over $k$ and using the bound on $A$ yields $A\le128nV+4160n^2F$. Use this inequality again at a moving label. We obtain the first estimate for each moving, nonmerging round,
$$1\le64V+4096nF.\tag{1}$$

## 3. A test with continuous weights

[HDSpan](lean/HDSpan.lean), [HDFrame](lean/HDFrame.lean), [HDOverlap](lean/HDOverlap.lean), [HDBalance](lean/HDBalance.lean), [HDKernel](lean/HDKernel.lean), [HDTilt](lean/HDTilt.lean)

Unrelated groups can start arbitrarily far apart. In any unit projection an initially empty strip $(a,a+1]$ separates the two sides forever. Indeed, no contact can cross from at most $a$ to strictly greater than $a+1$, and averaging preserves each side. Among the $n$ consecutive strips immediately above a given projected label, at least one is empty. Projecting along the displacement shows that a label moves by at most $n$ from its starting point at any given time.

Group labels according to their sides of all these initial cuts. Two labels in a class start within distance $n$ by applying the strip argument along their difference. Choose one initial point $b_i$ per class. The translated positions $p_i=x_i-b_i$ always satisfy $\|p_i\|\le2n$, and $b_i=b_j$ on every actual contact, including contacts formed later. The true positions still decide all listener sets.

Use the weights and total
$$\mu_i=\sum_j(1-\|x_i-x_j\|^2)_+,\qquad M=\sum_i\mu_i=n^2-E(x).$$
Then $m_i\le\mu_i\le n$ and $n\le M\le n^2$. Primes denote the updated quantities. In particular $M'=M+F$. Multiplying the expansion in §1 by a nonnegative row test $h_i$ and using the old contacts gives
$$\sum_i(\mu'_i-\mu_i)h_i\ge\sum_{i\sim j}
\left[h_i\|w\|^2-(h_i-h_j)\langle r',w\rangle\right].\tag{2}$$
To see the sign, bound each new overlap contribution from below by $1-\|r'\|^2$ on old edges and by zero elsewhere. The last term of the expansion in §1 still cancels by row. Pairing the two orientations in the middle term produces $h_i-h_j$. The same velocity sum $w$ occurs in the energy bound.

Fix $\|z\|\le2n$ and use
$$K(p,z)=32n^2-n\phi(p-z)-\|p-z\|^2,\qquad g_i=n u(p_i-z)+2(p_i-z).$$
Here $0\le K\le32n^2$, $\|g_i\|\le9n$, and the kernel is $9n$-Lipschitz in either argument on the ball. Put $A_z=\sum_i d_i\langle g_i,v_i\rangle$. On a contact, $p_i-p_j=r$. The field inequality gives
$$2\|r\|^2\le c_{ij}:=\langle g_i-g_j,r\rangle,\qquad
\|g_i-g_j\|^2\le4n c_{ij}.$$
Thus $A_z\ge L$. In a nonmerging round, at a moving label $k$ we also have $A_{p_k}\ge n/16$, by retaining the same two-edge neighbourhood as in §2. The translation is common there. All other contributions are nonnegative.

## 4. Paying for changes of position and weight

[HDDefect](lean/HDDefect.lean), [HDTransport](lean/HDTransport.lean), [HDTest](lean/HDTest.lean)

Let $Q_x(z)=\sum_i\mu_i K(p_i,z)$. First move the positions with weights held fixed. The inequality for $\phi$ in §2 gives
$$K(p'_i,z)-K(p_i,z)\ge \langle g_i,v_i\rangle-2n s_i^2.$$
The difference $d_i-\mu_i$ is the sum of $\|r\|^2$ in row $i$. For the corresponding error, pair the two orientations and write
$$\langle g_i,v_i\rangle+\langle g_j,v_j\rangle
=\langle g_j,w\rangle+\langle g_i-g_j,v_i\rangle.$$
The two right-hand terms are at most $1/8+162n^2\|w\|^2$ and $c_{ij}/4+4ns_i^2$, respectively. Multiply by $\|r\|^2\le1$, sum, and use $\sum c_{ij}=2A_z$. This proves
$$\sum_i\mu_i\big(K(p'_i,z)-K(p_i,z)\big)
\ge 3A_z/4-L/16-85n^2 F.$$

Now change the weights in (2) with $h_i=K(p'_i,z)$. On old contacts $\|r'\|\le3$ and $\|r'\|^2\le2\|r\|^2+4(s_i^2+s_j^2)$. The exchange term is at most
$$9n\|r'\|^2\|w\|\le \|r\|^2/16+(s_i^2+s_j^2)/8+6000n^2\|w\|^2.$$
For the latter inequality, apply $ab\le a^2/32+8b^2$ with $a=\|r'\|$ and $b=9n\|r'\|\|w\|$. Summation bounds the cost by $L/16+6001n^2F$. Combining the two changes gives
$$Q_y(z)-Q_x(z)+6086n^2 F\ge A_z/2.\tag{3}$$

## 5. Summing over centers and time

[HDDouble](lean/HDDouble.lean), [HDRate](lean/HDRate.lean), [HDSize](lean/HDSize.lean), [HDFlexible](lean/HDFlexible.lean), [HDBudgetSize](lean/HDBudgetSize.lean), [HDResult](lean/HDResult.lean)

Set $P=\sum_k\mu_k Q_x(p_k)$ and $H=\sum_k\mu_k A_{p_k}$. Advance one copy of the weighted points in $P$ using (3) at every old center. Then use symmetry of $K$ to advance the other copy with new centers. The second sum of works is nonnegative. The two errors scale with $M$ and $M'$ respectively. Since $(M+M')F=(M')^2-M^2$,
$$H/2\le P'-P+6086 n^2\big((M')^2-M^2\big).$$

Fix any real $q\ge n$. In a nonmerging round, at every moving $k$ the inequality $q s_k\le1/16+4q^2s_k^2$ and $A_{p_k}\ge n/16$ apply. A stationary $k$ has zero speed and nonnegative work. Multiply by $m_k$, sum and use $\mu_k\ge m_k$ to obtain
$$nqV\le H+4nq^2 F.$$
By (1), each moving, nonmerging step satisfies $nq/128\le H/2+34nq^2 F$. Therefore, writing $S$ for the number of occupied positions,
$$P+6086n^2M^2+34nq^2 M-(nq/128)S$$
increases by at least $nq/128$ on every moving step. On a merger the last term alone supplies this increase, while the sum of the first three terms is nondecreasing.

For a moving prefix of length $T$, use $0\le P\le32n^2M^2$ and $S_0\le n$ to get
$$(T-n)q\le783104n M_T^2+4352 q^2(M_T-M_0).$$
Choose $q=13\sqrt{nM_T}$, valid because $M_T\ge n$. The coefficient $(783104+4352\cdot169)/13$ is less than $116815$. Hence
$$T\le n+116815 M_T\sqrt{nM_T}\le116816 n^{7/2}.$$

An orbit that never freezes would have a longer moving prefix. Take the least fixed time, and use the radius conjugacy in [HDScale](lean/HDScale.lean) to return to the actual input. At a fixed profile the radial test centered at $x_i$, now with field $a/\|a\|$ and value zero at the origin, has zero work. Its incident-edge contribution forces all contacts to be at distance zero. This identifies $M_T$ with the sum of the squared final group sizes.

## 6. Conditional cubic estimates

* [HDConcentration](lean/HDConcentration.lean) gives $T\le787457n^3$ when $M_T^3\le n^5$. Its calculation uses the earlier choice $q=\sqrt{nM_T}$. The condition holds in particular if each final group has size at most $n^{2/3}$.
* [HDQuadratic](lean/HDQuadratic.lean), [HDQuadraticStep](lean/HDQuadraticStep.lean), [HDStrain](lean/HDStrain.lean) and [HDCompactTime](lean/HDCompactTime.lean) use the test $B-\|p_i\|^2$. When $\|p_i\|^2\le B$ throughout, the sum over time of $L$ is at most $(150B+8n)M_T$. Each moving nonmerger has an edge longer than $1/2$. This gives $T\le633n^3$ for a ball of radius $R\sqrt n$ in the original profile.
* [HDActivity](lean/HDActivity.lean), [HDConcave](lean/HDConcave.lean), [HDSignal](lean/HDSignal.lean) and [HDWakeTime](lean/HDWakeTime.lean) follow the minimum of a concave test over sites hearing a different position. If $J$ counts rounds on which at least one previously isolated site acquires a different neighbour, the unit-radius moving prefix satisfies $T\le195778n^3+288n^2 J$. A linear bound on $J$ would suffice. No such estimate is assumed or established here.

The [audit](lean/HDAudit.lean) imports these branches together. The conditional estimates give no conclusion that every profile satisfies a cubic bound.
