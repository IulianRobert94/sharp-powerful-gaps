# An unbounded gain at the sharp unit-gap exponent

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

Local mathematical proof, 26 December 2026. OpenAI Codex assisted as a research and writing tool. The logarithmic strengthening here is separate from the [checked constant-factor bound](ExactForward.lean). No priority claim is made.

## Result

There are infinitely many positive integers $N=15^3w^2$ such that $X=N+1$ has a perfect cube divisor $M$ satisfying

$$M\gg X^{3/4}(\log\log X)^{3/16}.$$

In particular no estimate $M=O(X^{3/4})$ is valid. The exponent in the [unit-gap theorem](PowerfulNeighbors.lean) is a logarithmic growth exponent. The following proof uses elementary arithmetic and finite averaging. It does not require the arithmetic inequality used for the upper bound.

## 1. Two inverse branches

Put

$$F(s)=25s^5+50s^3+45s,\quad S(s)=5s^2+3,\quad R(s)=5s^2-5s+8,\quad Q(s)=R(-s).$$

Write $h_\pm(s)=(8\pm F(s))/16$. We have

$$R(h_\pm(s))=S(s)^3R(s)Q(s)/256,\qquad 4R(s)=5(2s-1)^2+27.$$

Both signs work because $R(1-s)=R(s)$. Every identity follows by polynomial multiplication.

On even $2$-adic integers $F$ is an isometry and a bijection. For even $x,y$ the polynomial $D(x,y)=(F(x)-F(y))/(x-y)$, interpreted on the diagonal as $F'(x)$, is odd. This proves injectivity on even residue classes modulo every power of two, hence bijectivity at every level and on the inverse limit. Define

$$H_\sigma(y)=F^{-1}(\sigma(16y-8)),\qquad \sigma\in\{+1,-1\}.$$

On $B=8+16\mathbb Z_2$, each $H_\sigma$ maps $B$ into itself, and the two images are distinct modulo 32. Indeed $16y-8\equiv24\bmod32$ and for $s\equiv8\bmod16$, $F(s)\equiv45s\bmod32$. Within either branch

$$v_2(H_\sigma(y)-H_\sigma(z))=4+v_2(y-z). \tag{1}$$

Fix $m\ge1$. Let $S_m$ consist of the images of $8$ under all words of length $m$ in the two inverse branches, read from outside in. There are $L=2^m$ such values. If two words have exactly $j<m$ common initial signs, their values differ by an element of valuation $4(j+1)$. For each word there are $2^{m-j-1}$ other words with this common prefix length.

## 2. A long constant prefix

Set $H=H_+$ and $Q_m=16^{m+1}$. The contraction $H$ has a fixed point $\xi\in B$, obtained by iterating from 8. Write $u=1/F'(\xi)$. Since $F'(s)=5(5s^2+3)^2$ we have $u\equiv5\bmod8$. Thus the powers $u^\ell$ give all units congruent to 1 modulo 4 in any full period $Q_m/4$ modulo $Q_m$. Indeed $v_2(u^{2^r}-1)=2+r$ by successive squaring.

For $z\in S_m$ put

$$W_z=\frac{H^m(z)-H^m(8)}{16^m}\pmod{Q_m}.$$

The differences $W_z-W_{z'}$ have the same valuations as $z-z'$ by (1). For $j\ge m$, $H^j(z)$ and $H^j(8)$ are both congruent to $\xi$ modulo $Q_m$. The difference quotient $D$ applied at their next iterates is therefore congruent to $F'(\xi)$ modulo $Q_m$. Dividing differences by 16 at each step gives, with $n=2m+\ell$,

$$H^{m+\ell}(z)\equiv H^{m+\ell}(8)+16^{m+\ell} u^\ell W_z\pmod{16^{n+1}}. \tag{2}$$

The arbitrary word of length $m$ gives distinct residues. The next $m$ iterates make subsequent normalized derivatives independent of that word. The final $\ell$ iterates then dilate the residues by a controllable unit.

## 3. A finite averaging lemma

For all large $m$ some $\ell$ with $Q_m/4\le\ell<Q_m/2$ has the property that

$$\{aW_z/Q_m\bmod1:z\in S_m\},\qquad a\equiv27^{-1}u^\ell\bmod Q_m,$$

meets every circular interval of length $4/\sqrt L$. Here all residues are represented by integers in $[0,Q_m)$.

To prove this, choose $a$ uniformly from the indicated coset modulo $Q_m$ of the group of units congruent to 1 modulo 4. Independently add a uniform shift on the unit circle. Let $C$ count the shifted points in a fixed interval of length $\delta=2/\sqrt L$. Then $\mathbb E C=L\delta$. For two distinct words with prefix of length $j$, the difference of the corresponding dilated points is uniform on a translated equally spaced grid of spacing

$$\Delta_j=4\cdot16^{j+1}/Q_m=4\cdot16^{j-m}.$$

This follows by writing $a=a_0+4t$ with $t$ uniform modulo $Q_m/4$. The first shifted point is uniform independently of the difference. Given this point is inside the fixed interval, the conditional probability of including the second is at most $\delta+\Delta_j$. Hence

$$
\begin{aligned}
 \operatorname{Var} C
 &\le L\delta+L\delta\sum_{j=0}^{m-1}2^{m-j-1}\Delta_j\\
 &\le L\delta\left(1+2\sum_{h=1}^\infty8^{-h}\right)
   =\frac97 L\delta .
\end{aligned}
$$

Consequently $\mathbb P(C=0)\le 9/(7L\delta)<\delta$. If every choice of $a$ had an empty interval of length $2\delta$, the random shift would yield $C=0$ with probability at least $\delta$ for every $a$. This contradiction proves the assertion. This argument can also use finite uniform shifts after rounding interval lengths to multiples of $1/Q_m$.

## 4. An unusually small starting value

Choose $\ell$ as in §3 and put $n=2m+\ell$, $Q'=16^{n+1}$. For each $z$ let $t_z$ be the least nonnegative integer solving

$$14+27t_z\equiv H^{m+\ell}(z)\pmod{Q'}.$$

By (2) the points $t_z/Q'$ are a common translate of the points in §3. Choose one with $0\le t_z/Q'\le4/\sqrt L$. Thus the positive integer $s_0=14+27t_z$ satisfies

$$s_0\equiv14\bmod27,\qquad s_0\ll16^n/\sqrt L.$$

Follow the corresponding $n$ forward branches $s_{i+1}=h_{\sigma_i}(s_i)$. Each $s_i$ is an integer congruent to $8\bmod16$. Indeed the initial congruence is to a genuine inverse trajectory at precision $16^{n+1}$, and applying a forward map loses exactly one power of 16 at each step. The congruence $s_i\equiv14\bmod27$ is preserved since $F(14)\equiv0\bmod27$ and $16\cdot14\equiv8\bmod27$. Also $2s_n\equiv1\bmod5$. Thus $135\mid2s_n-1$, and $w=|2s_n-1|/135$ is a positive integer.

## 5. The gain

Set $U=\prod_{i<n}S(s_i)$, $Z=4U$. Iteration gives

$$R(s_n)=U^3 R(s_0)\cdot 256^{-n}\prod_{i<n}Q(s_i).$$

Since $U$ is odd, $U^3\mid R(s_n)$. Also $3\nmid U$ by the congruence modulo 27, and $16\cdot27\mid R(s_n)$ by the congruences modulo 16 and 27. It follows that

$$T=\frac{R(s_n)}{16\cdot27\,U^3}\in\mathbb N,\qquad Z^3T=15^3w^2+1=X.$$

We have $|s_0|\ge8$ and $|s_{i+1}|\ge 2|s_i|$, so $\prod_{i<n}Q(s_i)/S(s_i)\le\exp(\sum_{i<n}2/|s_i|)\le e^{1/2}$. Consequently

$$\frac TZ=\frac{R(s_0)}{1728\cdot256^n}\prod_{i<n}\frac{Q(s_i)}{S(s_i)}
 \ll L^{-1},\qquad
 \frac{M}{X^{3/4}}=\left(\frac ZT\right)^{3/4}\gg L^{3/4}
 \quad(M=Z^3).$$

Finally $|s_{i+1}|\le 3|s_i|^5$ and $\log |s_0|\ll n$ give $\log\log X\ll n\ll16^m=L^4$. The values $X$ tend to infinity by the lower growth estimate. This proves the claimed gain.

## Scope

The construction leaves a positive factor $T$. It does not certify that $X$ is itself cube-full, the requirement in [Erdős #366](https://www.erdosproblems.com/366). The result rules out a fixed constant in the upper bound at exponent $3/4$ for the largest cube divisor along powerful predecessors.
