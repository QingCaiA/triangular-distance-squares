# Squares of integer distance graphs with steps a, b, a+b

[中文说明](RESULTS.zh-CN.md) · [Proof and theorem map](PROOF.md) · [Prior work and search limits](PRIORITY.md) · [Kernel log](verification/replay.txt)

For any pair of positive integers $a<b$, the square of the integer distance graph with steps $a,b,a+b$ needs exactly seven, eight or nine colors. The classification uses the reduced steps after division by their greatest common divisor.

## Consecutive larger steps

**The first problem in Section 6 of [Benmedjdoub, Sopena and Bouchemakh](https://arxiv.org/pdf/1602.09111#page=12) has the following answer.** Join integers whose absolute difference is in $\{1,t,t+1\}$, with $t\ge 3$. Vertices at graph distance one or two must receive distinct colors.

| Parameter | Minimum number of colors |
|---|---:|
| $t=3$ | 9 |
| $t\equiv 2,4\pmod 7$ | 7 |
| Every other $t\ge 3$ | 8 |

The authors determined the seven-color cases and left the other cases between eight and nine. [`Tri.original`](Tri/Exact.lean) proves the table, including both inequalities, for the whole integer line. The second question in that section, on $\{1,\ldots,m,t\}$, is outside this result.

## A two-parameter classification

Start with **any** positive integers $A<B$ and steps $\{A,B,A+B\}$. Put $g=\gcd(A,B)$, $a=A/g$ and $b=B/g$. Apply the following rules in order.

1. If $b=3$, the answer is **9**.
2. If $7\nmid a$ and $b\equiv 2a$ or $4a\pmod 7$ (with the divisibility condition required for either residue), the answer is **7**.
3. Otherwise the answer is **8**.

[`Tri.all_pairs`](Tri/Exact.lean) covers disconnected graphs as well. For a primitive pair, every seven-coloring has period seven. For $b\ne3$ there is an eight-coloring of period at most $8(a+b)$. The construction uses $\lfloor px/q\rfloor\bmod 8$ with an explicitly chosen rational slope. See [`Tri.slope_exists`](Tri/Upper.lean) and [`Tri.short_period`](Tri.lean). The period bound is a guarantee for this construction. Its optimality is not claimed.

## Lower bounds for multiple colorings

Here $0<a<b$ are coprime and the seven-color test fails. Give each vertex $q>0$ distinct labels from $p$ labels, with disjoint lists at distances one and two. Put $W=12a+19b$.

- Every such assignment satisfies $7q\le (W-1)(p-7q)$.
- Some such assignment satisfies $(a+b)(p-7q)\le 21q$.

Equivalently, every ratio $p/q$ is at least $7+7/(W-1)$, and a ratio at most $7+21/(a+b)$ is attainable. The constants need not be best possible. [`Tri.multi_bounds`](Tri.lean) states the estimates without division. The lower bound allows aperiodic assignments.

The key obstruction is local. For every independent set in the square, **every** interval of $W$ integers contains a center whose closed neighborhood in the original graph misses the set. See [`Tri.local_defect`](Tri/Defect.lean). For an explicit construction valid for all primitive pairs, [`Tri.multi_upper`](Tri/MultiUpper.lean) uses $p=2a+3b$ and $q=\lfloor p/7\rfloor$.

## Verify the proofs

Use Lean **4.36.0**, the accompanying Lake and Python 3.10 or later. The proof imports only the bundled Lean standard library and local modules. No additional Lake packages are needed. With that toolchain installed, from this directory run

```sh
python verify.py
```

The script copies only the inputs into a fresh directory and fails on any unsuccessful check. To update the recorded logs use `python verify.py --record`. The individual Lean commands are

```sh
lake build
lake env lean Statements.lean
lake env lean --run Audit.lean
lake env leanchecker --fresh --verbose Tri
```

| Check | Recorded result |
|---|---|
| [Clean build](verification/build.txt) | 24 Lake jobs, exit 0 |
| [Definitions, statements and axiom queries](verification/statements.txt) | 29 public theorems, exit 0 |
| [Dependency traversal](verification/axioms.txt) | 11 modules, 488 declarations, including 460 theorem declarations with generated auxiliaries |
| [Fresh replay](verification/replay.txt) | Lean kernel, empty starting environment, exit 0 |
| [SHA-256](verification/sha256.txt) | Verification inputs with LF endings |

The proof audit permits only `propext`, `Classical.choice` and `Quot.sound`. The separate `Audit.lean` command walks declaration bodies, including private helpers. Its recursive traversal is an inspection tool outside the proof import graph. Fresh replay uses Lean's own kernel. This is a machine-checked, unrefereed research note. The [priority review](PRIORITY.md) distinguishes earlier mathematics, methods, and formalizations. No claim of worldwide priority is made.
