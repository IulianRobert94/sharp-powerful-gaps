# Large cubes after powerful numbers and sharp bounds for gaps

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

[Paper (PDF)](paper/sharp-powerful-gaps.pdf) · [LaTeX](paper/sharp-powerful-gaps.tex) · [Final Lean declarations](PowerfulNeighbors.lean) · [Verified statements and axioms](verification/lean.txt) · [Source comparison](PRIORITY.md)

A positive integer is $k$-full when every prime in it has exponent at least $k$. A powerful integer is $2$-full. The original [Erdős problem 366](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/366.lean) asks whether a powerful positive integer can have a cube-full successor. **That existence question is left open here.**

## What is proved

Let $N$ run through the powerful positive integers and put $x=N+1$. Let $M$ be the greatest cube dividing $x$, or the greatest cube-full divisor of $x$. In both cases

$$\limsup_{N\to\infty}\frac{\log M}{\log x}=\frac34.$$

Even the restriction $N=15^3w^2$ attains this exponent. In the lower construction $Z^3T=1+15^3w^2$ with $T$ arbitrarily large and $T\le2700Z$. The uncovered factor $T$ might have prime factors to exponent one or two outside $Z$. In the original question every prime in $x$ must occur to exponent at least three.

In a second result, let $A$ be cube-full, $B$ powerful and $K=|A-B|>0$ be $k$-full. Put $Y=\max(A,B)$. For either prescribed order, the exact upper limit of $\log Y/\log K$ as $K$ grows is $1+4/k$ for $k=2,3$ and $1+5/k$ for $k\ge4$. Each rate is attained along perfect power gaps. Common factors are allowed.

| Result | Verification |
|---|---|
| Unit gap and exponent $3/4$, including the bound $T\le2700Z$ | [Lean](ExactForward.lean), Theorem 1 |
| Variable gaps, upper bound $Y\ll_\epsilon K\operatorname{rad}(K)^{5+\epsilon}$ | [Lean](SharpGaps.lean), Theorem 3 |
| Both orders, all $k\ge2$, exact limiting exponents | [Lean](ForwardCube.lean), Theorem 3 |
| Logarithmic improvements at the endpoints, including the number of examples | Paper, Theorem 2, Corollary 4 and Section 5 |
| Simpler proof of an unbounded quotient at a unit gap | [Additional note](LogarithmicGain.md) |

## Reproduce

~~~sh
lake --wfail build
lake env lean PowerfulNeighbors.lean
python3 -B examples.py
~~~

Use Lean 4.36.0 and the pinned Lake manifest. The upper bounds import the proved rational $abc$ inequality from [Sernau's Lean library](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16). The lower constructions do not require it. The final theorem checks give only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The [Python script](examples.py) uses the standard library and checks concrete examples by exact integer arithmetic. It is not a dependency of the formal proof.

OpenAI Codex was used for research, the mathematical proofs, Lean formalization, verification, literature searches and writing.
