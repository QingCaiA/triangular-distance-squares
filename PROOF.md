# Proof and correspondence with Lean

Throughout, $0<a<b$. All intervals of integer centers below include their left endpoint and exclude their right endpoint unless specified otherwise. The [printed types and definitions](verification/statements.txt) give the precise quantifiers. Every theorem name below is in the namespace `Tri`.

## 1. What is being colored?

[Graph.lean](Tri/Graph.lean) defines `Edge` using both signs of $a,b,a+b$. `Square` requires distinct endpoints and either an edge or a two-edge walk through an integer. Thus a return walk makes no loop. `Proper` gives a function on **all** integers with values in $[0,k)$ and checks every square edge. `Exact` asserts existence and minimality over every natural palette size. No periodicity assumption occurs here.

The positive differences forbidden in the square are

$$D=\{a,b,a+b,b-a,2a,2b,2a+b,a+2b,2(a+b)\}.$$

Some entries may coincide. `square_of_gap` constructs the edges and `gap_of_square` proves exhaustiveness in either orientation. `proper_of_gap` transfers a separation argument back to the graph.

## 2. Seven and nine

Let $s=a+b$ and $B=\{0,\pm a,\pm b,\pm s\}$. Every translate of $B$ is a clique in the square. With seven colors it contains each label exactly once. Fix a color with indicator $f$ and put

$$Tf(x)=\sum_{d\in B} f(x+d).$$

Then $Tf=1$. Commuting translations and the binomial coefficients modulo seven give

$$T^7 f(x)\equiv\sum_{d\in B}f(x+7d)\pmod 7.$$

The left side equals $7^6$. The seven bits on the right are therefore all equal. The formal proof in [Fresh.lean](Tri/Fresh.lean) peels off one translation at a time and expands its seventh power with the rest. This is the prime-tile argument discussed in [Prior work](PRIORITY.md). For the local version `local_seven_shift`, only the equations $Tf(y)=1$ for $x-6s\le y\le x+6s$ are used.

For a primitive pair, $ua+vb=1$ for some integers $u,v$. Periods $7a,7b$ then give period seven for each color. An allowed seven-coloring exists precisely if no member of $D$ is divisible by seven. Necessity uses periodicity and sufficiency uses the residue coloring. Reducing the nine tests modulo seven gives

$$7\nmid a\quad\text{and}\quad (b\equiv2a\pmod7\ \text{or}\ b\equiv4a\pmod7).$$

See [Lower.lean](Tri/Lower.lean), `seven_lower`, `seven_period` and `seven_iff`, followed by [Exact.lean](Tri/Exact.lean), `good_iff`. The finite residue split is discharged by Lean arithmetic proofs.

If $b=3$, then $a=1$ or $a=2$. In both cases $D$ contains every integer from 1 through 8 and no multiple of 9. Nine consecutive vertices form a clique, and reducing modulo 9 supplies the coloring. This is `nine_exact`.

## 3. Where the eighth color suffices

For $q>0$, color $x$ by $\lfloor px/q\rfloor\bmod 8$. It suffices that for every $d\in D$ there exists an integer $j$ with

$$q\le pd-8qj\le 7q.$$

Indeed if the two floors were equal modulo 8, the remainders of the two numerators modulo $q$ would place $pd$ strictly within $q$ of a multiple of $8q$. Both endpoints of the allowed arc are valid. This is `slope_proper` in [Upper.lean](Tri/Upper.lean).

Try $q=s$. Seek the two displacements $pa,pb$ modulo $8s$ in the form $z,s-z$ with

$$3s\le z\le 7s/2.$$

In the order used in $D$, representatives before wrapping are

$$z,\ s-z,\ s,\ s-2z,\ 2z,\ 2s-2z,\ s+z,\ 2s-z,\ 2s.$$

Keep each positive representative and add $8s$ to each negative one. The entire list lies in the allowed arc. This is the private lemma `segment`.

To realize the displacements choose $z=3s+((a-3s)\bmod 8)$. Write $z=a+8j$ and take

$$p=1+8j(u-v),\qquad ua+vb=1.$$

Indeed $pa=z-8sjv$ and $pb=s-z+8sju$. This is `hit_segment`. One can also interchange the roles of $a$ and $b$. The change of sign of $b-a$ is harmless because the arc condition is symmetric.

For $s\ge14$ the first choice works, since a residue modulo eight is at most seven. For $s<14$, the two choices together cover all required pairs except possibly $(3,4)$ and $(1,8)$ when $b\ne3$. The lemma `cover` proves this disjunction by an explicit finite split. Use $p/q=56/15$ and $32/15$, respectively. The two private lemmas `small₁` and `small₂` verify all nine arc inequalities by kernel reduction. No computed palette samples enter the universal argument.

The result is `slope_exists` and `eight_upper`. A shift by $8q$ preserves the color. In the two small certificates the numerator is divisible by eight so a shift by 15 works. [Tri.lean](Tri.lean), `short_period`, proves the resulting existence of a period in $[1,8s]$.

## 4. Passing to arbitrary pairs

[Exact.lean](Tri/Exact.lean), `primitive_exact`, combines the previous cases. Multiplying all steps by a positive integer $g$ preserves colorability in both directions. Restrict a coloring to vertices $gx$ in one direction. In the other direction give vertex $x$ the old color of $\lfloor x/g\rfloor$. The quotient map keeps the displacement of each edge after dividing by $g$ and cannot collapse distinct endpoints of a square edge. See `scale_can`.

The theorem `all_pairs` applies this to $g=\gcd(A,B)$ using the Euclidean proof of Bézout in [Graph.lean](Tri/Graph.lean). The theorem `original` directly specializes to $a=1,b=t\ge3$. It gives the full table in the [README](README.md).

## 5. A local obstruction to near-perfect packing

Assume that the pair is primitive and fails the seven-color test. Let $f$ be the indicator of any independent set in the square. At most one point of each translate of $B$ belongs to the set. Put

$$W=12s+7b=12a+19b.$$

Suppose that $Tf=1$ at every center in $[\ell,\ell+W)$. Set $g(x)=f(\ell+6s+x)$. For $0\le x<7b$ the whole closed interval of radius $6s$ lies inside the translated window. The local seventh-power identity implies

$$g(x)=g(x+7a)=g(x+7b).$$

On $[0,7s)$ the step $+7a$ modulo $7s$ either adds $7a$ or subtracts $7b$. The two equalities give invariance in both cases. The periodic extension of that block therefore has period seven by Bézout. In particular, two indices in that block with the same residue modulo seven carry the same bit. This finite-window argument is [Orbit.lean](Tri/Orbit.lean), `window_period`.

The translate at center $s$ supplies a point $i\in[0,2s]$ with $g(i)=1$. Failure of the seven-color test gives $d\in D$ divisible by seven. Since $0<d\le2s$, both $i$ and $i+d$ lie inside the block. The second point also has bit one, contradicting independence. Hence the original interval must contain a center with zero hits. See [Defect.lean](Tri/Defect.lean), `hits_le` and `local_defect`.

## 6. Quantitative multicoloring bounds

[Multi.lean](Tri/Multi.lean) defines a $q$-fold coloring from $p$ labels by lists of length $q$, without repetition, disjoint across each square edge. Here $p,q$ are integers with $0<q\le p$.

Every label defines a packing. Across $W$ centers each label is absent from at least one neighborhood. At each center precisely $7q$ labels occur among the seven vertices. Counting absent label-center pairs gives

$$p\le W(p-7q),\qquad 7q\le(W-1)(p-7q).$$

[MultiLower.lean](Tri/MultiLower.lean), `multi_lower`, proves the count by interchanging two finite sums. This includes labelings with unused labels.

For an upper construction take $p=2a+3b$, $q=\lfloor p/7\rfloor$ and $m=(3u-2v)q$. Assign to $x$ the $q$ consecutive residues beginning at $mx$ modulo $p$. The generator displacements are $3q,-2q$ modulo $p$. For every forbidden difference the displacement has a representative in $[q,p-q]$, so the two lists are disjoint. This is [MultiUpper.lean](Tri/MultiUpper.lean), `multi_upper`. It needs only primitivity and $0<a<b$.

For $s>21$, $p-7q\le6$ and the size of $q$ give $s(p-7q)\le21q$. For $s\le21$ take one label per vertex using the eight-color construction, or nine when $b=3$. [Tri.lean](Tri.lean), `multi_bounds`, packages the universal lower bound and existential upper bound. These are bounds on feasible ratios. We do not identify the exact infimum.
