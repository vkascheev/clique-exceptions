# Counting two classes of traces in the maximal-clique size problem

**Discussion supplement to [preprint v1](https://github.com/vkascheev/clique-exceptions/releases/tag/preprint-v1) · 30 December 2026**

This note proposes a sharper upper bound for the last exceptional order in each dyadic block. The Lean proofs in this repository cover the original results only. The new argument has been checked by AI agents and remains open to independent review.

Research coordinated by Vladislav Kashcheev. OpenAI Codex agents developed the argument and prepared this supplement on his behalf. No human verification, peer review or priority claim is implied. [LaTeX source](clique-supplement.tex).

## Abstract

We refine the upper estimate for orders at which the maximum number of distinct sizes of maximal cliques of a graph on $`n`$ vertices reaches $`n-\lfloor\log_2 n\rfloor-3`$. The leading upper coefficient in the companion note drops from $`1/3`$ to $`1/6`$. We also obtain a negative second term and an upper coefficient $`1/12`$ along some subsequences. The proof couples two counts before a distinguished vertex enters a chain. After it enters, the variance of the number of unblocked vertices controls gaps in that chain. A second use of fluctuation estimates before its entry rules out equality with a smooth upper bound.

## 1. Statement

All graphs are finite and simple, maximal means inclusion-maximal, and all logarithms are binary. Put $`N=2^m`$, $`\rho=(\log m)/m`$. Write $`q`$ for the number of distinct sizes of maximal cliques of an $`n`$-vertex graph. Define $`E_m`$ as the offsets $`0\le j<N`$ where the maximum possible $`q`$ at $`n=N+j`$ is $`n-m-3`$.

**Theorem.**
For all sufficiently large $`m`$, every graph with $`n=N+j`$, $`0\le j<N`$ and $`q=n-m-3`$ satisfies the strict inequality

```math
z\,2^z<6m,\qquad z=6mj/N.
```

In particular, as $`m\to\infty`$,

```math
j\le \frac{N}{6m}\left(\log m-\log\log m+\log 6+o(1)\right).
```

Moreover $`\liminf_{m\to\infty}\max E_m/(\rho N)\le1/12`$.

The companion note [1] proves a two-value theorem and constructs an initial interval in $`E_m`$ of order $`\rho N`$. The present bound concerns all witnesses, without assuming that $`E_m`$ has no gaps. We do not determine the optimal constant.

## 2. Reduction

It suffices for the first assertion to consider $`j\ge c\rho N`$ with $`c=1/7`$. We keep an arbitrary fixed $`c>0`$ during the reduction for use in the second assertion. Choose a maximum clique $`B`$ of size $`b`$. For an outside vertex $`z`$, let $`D_z`$ be its set of nonneighbors in $`B`$, and write $`D(S)=\bigcup_{z\in S}D_z`$, $`F(S)=B\setminus D(S)`$. Every maximal clique with outside trace $`S`$ is $`S\cup F(S)`$. For each outside clique $`S`$, $`|D(S)|\ge |S|`$. Set aside one isolated vertex if size one occurs. 
We give the parameter details for the reduction to two classes of traces. Use the notation of Section 2 of [1], with $`K=m+1`$, $`e`$ the number of vertices set aside and $`H`$ the remaining outside set of size $`k`$. Put

```math
t=\lceil\log(1/(c\rho))\rceil+2,\quad
 T=m-t,\quad a=\lceil\log(6K)\rceil,\quad
 s=\left\lfloor\frac{T-a}{t+1}\right\rfloor-1\sim1/\rho .
```

For $`R`$ a $`K`$-subset of $`H`$ write $`Q`$ for sizes of maximal cliques of the original graph with outside trace contained in $`R`$. The chain implication (3) of [1] applies at this $`s`$: its proof uses only $`0\le s\le K`$ and $`a+(t+1)(s+1)\le T`$. Thus if $`[b-2^{T-1},b]\subseteq Q`$ and $`\min Q\le s`$, then $`|Q|\le N+2^T`$. We use the implication itself, without assuming the stronger numerical hypotheses of the final bound in that note. Here $`2^t=O_c(m)`$ and $`q>N+2^T+C m`$ for every fixed $`C`$ and all sufficiently large $`m`$.

We recall how the cases in the reduction of [1] apply. The count of missing sizes gives $`k\le K+1`$. For $`k<K`$ trace counting gives $`q\le N+1`$. For $`k=K`$ absence of size two forces all sizes from three to $`b`$ and the chain applies. If size two occurs, a maximal edge meeting $`B`$ leaves at most $`K+1`$ sizes through its outside endpoint, with at most $`N`$ other traces apart from the discarded singleton. For an outside edge the trace count gives $`q\le N+3`$. Thus $`k=K+1`$, $`b=n-m-2-e`$ and all sizes $`2,\ldots,b`$ occur.

A maximal edge meeting $`B`$ is still impossible. Delete its outside endpoint from $`H`$ to obtain $`R`$. Three disjoint missing edges in $`R`$ leave at most $`(3/4)^3 2^K<N`$ traces, while the removed endpoint contributes only sizes up to $`K+2`$. Otherwise removing at most four more vertices makes $`R`$ a clique. The neighborhood in $`R`$ of the deleted endpoint then has at most $`16`$ maximal cliques by trace counting. Among maximal cliques containing the deleted endpoint, only the chosen edge meets $`B`$. Hence at most $`17`$ sizes are lost, so $`\min Q\le19`$ and the chain applies.

Take a maximal edge $`uv`$ in $`H`$, with neighbor counts $`x\le y`$ in $`U_0=H\setminus\{u,v\}`$. Its two neighborhoods are disjoint and

```math
q\le N+2^x+2^y+2.
```

If $`x\ge t`$, convexity gives $`2^x+2^y\le2^t+2^T`$, impossible. If a clique through $`u`$ has order at least $`b-2^{T-1}`$, at least $`b-2^{T-1}-(K+1)`$ vertices of $`B`$ are unavailable to $`v`$. Counting sizes through $`v`$, traces through $`u`$ and traces using neither gives $`q\le N+2^{T-1}+O_c(m)`$, again impossible. Therefore for $`R=H\setminus\{u\}`$ the entire top interval survives and $`\min Q>s`$, since at most $`2^x+2`$ sizes are omitted. All sizes from two to $`s`$ require $`u`$, so $`2^x\ge s-2`$ and $`x\to\infty`$. A missing edge in $`U_0`$ would give $`q\le3N/4+2^x+2^{m-x}+2`$, a contradiction.

Now the geometric counting argument in the subsection *Improving the asymptotic coefficient* of [1] gives

```math
s-1\le 2x+2^x/3+(2/3)2^{4-x}.
```

Indeed, it uses only that $`U_0`$ is a clique and that all sizes from three to $`x`$ require $`u`$, both verified here since $`x<t<s`$. Let $`W`$ be the $`x`$ neighbors of $`u`$ in $`U_0`$. Choose witnesses of orders $`j=3,\ldots,x`$, with traces $`S_j\subseteq W`$ besides $`u`$ and $`p'_j=j-1-|S_j|`$ vertices in $`B`$. Each $`p'_j\ge1`$, since otherwise all of $`W`$ could be included. Stop at the first $`p'_j>1`$ or at the last witness. No earlier $`S_i`$ is contained in $`S_j`$, since the nonempty compatible part in $`B`$ would then coincide with the earlier singleton and determine the same trace. The fraction of subsets of $`W`$ containing $`S_j`$ and no earlier $`S_i`$ is at least $`2^{-|S_j|-(j-3)}=2^{p'_j-1}2^{-(2j-5)}`$. These families are disjoint and an early stop doubles the final term, covering the remainder of the geometric sum. Thus a fraction at least $`(2/3)(1-4^{-(x-2)})`$ can give only sizes at most $`2x`$ through $`u`$. This proves the displayed bound. It follows that $`2^x\ge(3-o(1))/\rho`$ and $`2^y\ge(c-o(1))\rho N`$, as needed below.

## 3. A long chain and its smallest witness

Use $`U=U_0`$ for brevity and let $`V=U\cap N_G(v)`$, $`R=U\cup\{v\}`$, $`d=m-y`$. The letter $`d`$ in what follows denotes this number, not the deficit in [1]. We have

```math
\log(3/\rho)-o(1)\le x\le d\le \log(1/(c\rho))+o(1).
```

For a maximal clique of minimum size $`r`$ among those with trace contained in $`R`$, denote its trace by $`P`$. All sizes $`2,\ldots,r-1`$ require $`u`$, so by the same geometric count as above,

```math
|P|+|F(P)|=r\le 2^x/3+O(x)\le2^d/3+O(d).
```

Let $`q_0`$ count sizes from traces contained in $`U`$ and $`q_v`$ sizes from traces containing $`v`$ and otherwise contained in $`V`$. The two sets of sizes need not be disjoint. Since $`q\le q_0+q_v+2^x+2`$, we have

```math
\lambda:=\frac{q-N-2^x-2}{2^y}
 \le\frac{q_v}{2^y}-\frac{N-q_0}{2^y}\le1,\qquad
 \lambda\ge 3c-o(1),\quad 1-q_0/N=O(2^{-d}).
\tag{1}
```

In particular $`j=\lambda N2^{-d}+O_c(m)`$ and $`d=\log m-\log\log m+O_c(1)`$.

Use the chain underlying (3) of [1]. For clarity, starting with an empty list, after $`i<T`$ vertices choose a size $`b-j'`$ with $`0\le j'\le2^i`$ having no witness with trace contained in the current prefix. There are only $`2^i`$ such traces. The surviving top interval supplies a witness with trace $`S\subseteq R`$. Append its $`s'`$ new vertices in any order. Writing $`L_i`$ for the set of the first $`i`$ entries, the increase in $`|D(L_i)|`$ is at most $`|D(S)|-|D(S\cap L_i)|\le j'+s'`$. Induction at the ends of steps gives $`|D(L_i)|\le2^i-1+i`$, and monotonicity within a step gives, for every prefix,

```math
|D(L_i)|\le 2^i+O(m).
\tag{2}
```

The list reaches length at least $`T=m-O_c(\log m)`$. We discard the first $`\lceil6\log m\rceil`$ positions when counting blocks and split what remains into portions before and after $`v`$, omitting $`v`$ itself. If $`v`$ never appears, the entire list is before $`v`$. All error bounds below are uniform over the indicated prefixes.

## 4. Before the entry of $`v`$

Let $`L=L_l\subseteq U`$ be a prefix before $`v`$, $`w=|L\setminus V|\le d`$. For each vertex of $`B`$ take its mask $`M`$ of nonneighbors in $`U`$, with multiplicities. Put

```math
A_l=\sum_{M\cap L\ne\varnothing}(1-2^{-|M\setminus L|}).
```

For fixed $`Z\subseteq U\setminus L`$, varying the trace in $`L`$ gives at most $`|D(L)\setminus D(Z)|+l+1`$ sizes. Sum over $`Z`$, allowing all subsets even if some give no maximal cliques. A vertex counted in $`D(L)`$ survives outside $`D(Z)`$ with probability $`2^{-|M\setminus L|}`$. Therefore

```math
q_0\le 2^{m-l}\left(|D(L)|-A_l+l+1\right)
 \le 2^{m-l}\left(2^l-A_l+O(m)\right).
\tag{3}
```

In particular $`A_l=O(2^{l-d}+m)`$ and $`|D(L)|\ge(1-O(2^{-d}))2^l-O(m)`$.

If $`v\notin P`$, a last position of $`L`$ outside $`P`$ is impossible for $`l\ge4\log m`$. All vertices of $`D(L)`$ except those in $`D(L_{l-1})\cup F(P)`$ must have a nonneighbor in $`P\setminus L`$. Hence their expected contribution is at most one half, giving $`q_0/N\le3/4+o(1)`$ by (2), a contradiction.

Suppose $`v\in P`$. Here $`H`$ denotes a block length. If the last $`H`$ entries contain $`k`$ vertices of $`P`$, then

```math
\lambda\le 1-2^{-k}+2^{w-H}+O(m2^{d-l}).
\tag{4}
```

Indeed at most $`(1-2^{-k})2^y`$ traces through $`v`$ omit at least one of those $`k`$ entries. For the remaining traces, fix the part in $`V\setminus L`$. Among the vertices of $`B`$ whose membership can vary, at most $`2^{l-H}+O(m)`$ lie in $`D(L_{l-H})\cup F(P)`$. Any other variable vertex is adjacent to $`v`$ and to the $`k`$ required entries. It must have a nonneighbor in $`P\setminus(L\cup\{v\})\subseteq V\setminus L`$. It survives the fixed part with probability at most $`1/2`$, which is at most its contribution to $`A_l`$. The outside size varies by at most $`l`$. There are $`2^{y-l+w}`$ choices of fixed part, so

```math
q_v\le(1-2^{-k})2^y+2^{y-l+w}(2^{l-H}+A_l+O(m)).
```

Combining with (3) in (1) leaves coefficient $`(2^w-2^d)2^{-l}\le0`$ on $`A_l`$, proving (4).

One refinement is useful for $`k=0`$. Suppose the previous hit of $`P`$ occurs at position $`p=l-H`$ and the hit before it at $`p-s'`$. Then in place of $`D(L_p)`$ it suffices to allow $`D(L_{p-s'})`$ and the nonneighbors in $`B`$ of the vertex at $`p`$. All other masks are again charged to $`A_l`$ or $`F(P)`$. The vertex at position $`p`$ has at most

```math
2^{p-1}+O(2^{p-d}+m)
```

nonneighbors in $`B`$. Indeed the new ones satisfy this bound by (2) and the lower estimate on $`|D(L_{p-1})|`$. Those already in $`D(L_{p-1})`$ contribute at least half each to $`A_{p-1}`$. Consequently

```math
\lambda\le 2^{w-H}(1/2+2^{-s'}+O(2^{-d}))+O(m2^{d-l}).
\tag{5}
```

## 5. After the entry of $`v`$

We claim that every block of $`h=\lfloor d/2\rfloor-1`$ consecutive positions in the remaining portion after $`v`$ meets $`P`$. Suppose otherwise. At its end write the prefix as $`L\cup\{v\}`$ with $`L\subseteq U`$ and $`|L|=l`$. The chain gives $`|D(L)|\le2^{l+1}+O(m)`$. Of those vertices let $`e'`$ count the ones in $`F(P)`$ or in the nonneighbor union of the prefix before this block. Thus $`e'\le2^{l+1-h}+O(m)`$. To each of the remaining vertices assign one nonneighbor in $`P\setminus(L\cup\{v\})`$, possible because the block is disjoint from $`P`$. Let $`a_i`$ count assignments to each such index and $`a'=\sum_i a_i`$, so $`a'+e'\le 2^{l+1}+O(m)`$.

For a uniformly chosen outside part $`Z\subseteq U\setminus L`$, put $`\xi_i=\mathbf 1_{\{i\notin Z\}}`$. The $`\xi_i`$ are independent fair bits. The number of sizes counted for $`q_0`$ in this class is at most

```math
\min\left(2^l,e'+l+1+\sum_i a_i\xi_i\right).
```

Since $`q_0/N=1-O(2^{-d})`$, averaging the second bound and using $`e'=o(2^l)`$ gives $`a'\ge(2-o(1))2^l`$. Partition the indices into at most four groups of size at most $`\lceil r/4\rceil`$. In each group $`g`$ put $`X_g=\sum_{i\in g}a_i(\xi_i-1/2)`$, $`\sigma_g^2=\mathbb{E} X_g^2`$. By Cauchy--Schwarz,

```math
\sum_g \sigma_g \ \ge\ \frac{a'}{2\sqrt{\lceil r/4\rceil}}
 \ \ge\ (2\sqrt3-o(1))2^{l-d/2}.
```

The expansion of the fourth moment for independent signs gives $`\mathbb{E} X_g^4\le3\sigma_g^4`$. By symmetry and Paley--Zygmund applied to $`X_g^2`$,
$`\Pr(X_g\le-0.9\sigma_g)\ge(1-0.9^2)^2/6`$ for $`\sigma_g>0`$, and the assertion is automatic otherwise. By independence, all these events occur together with probability bounded below by a positive absolute constant. Since $`e'/2\le(2\sqrt2+o(1))2^{l-d/2}`$ and $`1.8\sqrt3>2\sqrt2`$, on this event the second bound is at most

```math
2^l+e'/2+\sum_g X_g+O(m)\le 2^l-0.2\cdot 2^{l-d/2}
```

for all sufficiently large $`m`$. Averaging with the cap $`2^l`$ elsewhere forces $`1-q_0/N=\Omega(2^{-d/2})`$, a contradiction.

## 6. Counting hits

Take $`c=1/7`$. Before $`v`$ we have three regimes. If $`v\notin P`$, the stronger conclusion that every position is a hit suffices throughout.

**Case 1.** For $`\lambda\le 1/2+1/d^2`$, each block of length $`d+2`$ has a hit by (4), since $`\lambda\ge3/7-o(1)`$. Successive hit distances are at most $`d+2`$. A distance $`d+2`$ preceded by a distance of at least three is impossible by (5) with $`H=d+1`$: it would imply $`\lambda\le(1/2+1/8)/2+o(1)`$. Thus apart from the first distance every distance $`d+2`$ can be paired with its preceding distance at most two. The pairs are disjoint. The total length before $`v`$ is at most $`(d+1)`$ times its number of hits plus $`O(d)`$ for boundary pieces.

**Case 2.** For $`1/2+1/d^2<\lambda<7/8`$, every block of length $`d+\lceil2\log d\rceil+2`$ has at least two hits by (4). Indeed one hit gives at most $`1/2+1/(4d^2)+o(d^{-2})`$.

**Case 3.** For $`\lambda\ge7/8`$, every block of length $`d+4`$ has at least three hits, since two hits give at most $`3/4+1/16+o(1)`$.

Partition into disjoint blocks in the last two regimes and after $`v`$. As there are at most $`r`$ hits overall, in the respective regimes

```math
m\le M r+O(\log m),\qquad
 M=d+1,\quad (d+\lceil2\log d\rceil+2)/2,\quad d/2-1.
```

In the third regime $`(d+4)/3\le d/2-1`$ eventually. Substituting $`r\le2^d/3+O(d)`$ gives

```math
z=\frac{6mj}{N}\le 2\lambda M+O(d^2 2^{-d})\le d+1+o(1).
```

Here $`\log m=O(d)`$, and the middle regime has a fixed multiplicative slack since $`\lambda<7/8`$.

## 7. Excluding contact with the upper bound

Suppose, along an infinite sequence, that $`z2^z\ge6m`$. This implies $`j\ge \rho N/7`$ eventually because $`(6/7)\log m`$ times $`m^{6/7}`$ is $`o(m)`$. Since $`z=6m\lambda 2^{-d}+O(m^2/N)`$,

```math
z\ge d-\log\lambda-O(m2^d/N).
```

The last two regimes are impossible. Thus $`\lambda\le1/2+1/d^2`$, and also $`\lambda\ge1/2-O(d2^{-d})`$ by comparing the two bounds on $`z`$ when $`\lambda\le1/2`$. In particular

```math
m\ge(d+1-o(1))2^d/3,\qquad
 r\sim 2^d/3,\qquad (d+1)r-m=o(r).
```

Indeed use $`m=z2^d/(6\lambda)+o(1)`$, the two bounds on $`\lambda`$, the bound on $`r`$ and the count of hits.

Call a hit $`p`$ good if it lies in the part before $`v`$ after our initial discard, and both neighbouring hits in this same part are at distance exactly $`d+1`$ from it. There are $`G=(1-o(1))r`$ good hits. To see this, measure the length deficit from allowing $`d+1`$ positions per hit. Every paired distance of length $`d+2`$ and its preceding distance of length at most two together lose at least $`d-2`$. All other distances except a possible initial exception are at most $`d+1`$. Every shorter one loses at least one. The portion after $`v`$ uses at most $`d/2-1`$ positions per hit up to boundary terms. Unused hits in the budget $`r`$ also cost at least one. Since the total deficit, including $`O(\log m)`$ boundary terms, is $`o(r)`$, only $`o(r)`$ hits or adjacent distances can be exceptional. In particular $`v\in P`$, since otherwise the entire part before $`v`$ has consecutive hits.

Choose one trace for each of the $`q_v`$ sizes. Identify these representatives with a family of subsets of $`V`$, and write $`Y`$ for its indicator on a uniformly random subset of $`V`$. Put

```math
1-\eta=\mathbb{E} Y=q_v/2^y,\qquad \tau=(N-q_0)/2^y,\qquad
 \lambda\le1-\eta-\tau.
```

For a good position $`p`$ let $`I_p`$ be the bit of its vertex, and take $`l=p+d`$, $`L=L_l`$, $`w=|L\setminus V|`$. The block after the previous hit at $`p-d-1`$ contains just one hit through $`l`$, namely $`p`$. In counting representatives with $`I_p=1`$, fix the outside part in $`V\setminus L`$. At most $`2^{p-d-1}+O(m)`$ variable vertices of $`B`$ lie in $`D(L_{p-d-1})\cup F(P)`$. Every other possibly variable vertex is adjacent to $`v`$ and the hit at $`p`$, is in $`D(L)`$, and has a nonneighbor in $`P\setminus(L\cup\{v\})`$. More precisely, with $`u_p`$ the vertex in position $`p`$, take the fixed set

```math
C_p=\{b'\in D(L)\setminus (D(L_{p-d-1})\cup F(P)): b'\sim v,\ b'\sim u_p\}.
```

For every member of $`C_p`$ assign one such nonneighbor before the outside part is chosen. Representatives have distinct sizes, so for any fixed outside part we can bound their count by the range of their sizes plus one. Normalize the counts of assignments by $`2^{l-w}`$ and denote them by $`b_i`$. Let $`\xi_i`$ be the independent fair bits indicating omission of the assigned indices in the outside part. Put $`e=(2^{p-d-1}+O(m))/2^{l-w}=O(2^{-d})`$, including the possible variation of trace size in the error. For each outside part,

```math
\mathbb{E}[Y I_p\mid\text{outside part}]
 \le \min\left(\tfrac12,e+\sum_i b_i\xi_i\right).
```

Each assigned vertex contributes at least $`1/2`$ to $`A_l`$, so by (3)

```math
\mu:=\tfrac12\sum_i b_i\le A_l/2^{l-w}
 \le 2^{w-d}\tau+O(m2^{w-l})\le\tau+O(2^{-d}).
```

Averaging over the good positions and using Cauchy--Schwarz with the independent bits $`I_p`$ gives

```math
(1-\eta)/2-\tfrac12\sqrt{\eta/G}\le
 G^{-1}\sum_{p\ {\rm good}}\mathbb{E}[Y I_p]\le\tau+O(2^{-d}).
```

Thus $`\eta\le1-2\lambda+\sqrt{\eta/G}+O(2^{-d})`$. Using $`\sqrt{\eta/G}\le\eta/2+1/(2G)`$ and the lower bound on $`\lambda`$ gives $`\eta=O(d2^{-d})`$.

Now fix just one good hit. Since $`\mathbb{E}[Y I_p]\ge 1/2-\eta`$, we have $`\mu\ge 1/2-\eta-e`$ and $`\mu\le 1/2+O(d2^{-d})`$. For $`X=\sum_i b_i(\xi_i-1/2)`$ the standard deviation is at least $`\mu/\sqrt r`$. As before, with probability bounded below, $`X`$ is at most $`-0.9`$ times its standard deviation. On that event the conditional bound for $`Y I_p`$ is at most $`1/2-\Omega(1/\sqrt r)`$, because $`d2^{-d}=o(1/\sqrt r)`$. This forces $`\eta=\Omega(1/\sqrt r)`$, a contradiction. Thus $`z2^z<6m`$ eventually. The positive solution of $`z+\log z=\log(6m)`$ is $`\log m-\log\log m+\log 6+o(1)`$ by substitution and monotonicity. This proves the first assertion.

## 8. Dependence on the binary scale

Write $`x_0=\lceil\log(3/\rho)\rceil`$ and consider any subsequence along which $`\rho2^{x_0}\to a\in(3,6)`$. If $`j/(\rho N)`$ has a positive limit along a further subsequence, the reduction applies there with some $`c>0`$. Then $`d\ge x\ge x_0`$ eventually since $`\rho2^{x_0-1}\to a/2<3`$. If $`d\ge x_0+1`$, then $`j/(\rho N)\le1/(2a)+o(1)`$. Otherwise $`d=x=x_0`$ and $`r\le(a/3+o(1))/\rho`$. Were $`\lambda\ge1/2+\epsilon`$ along a further subsequence for fixed $`\epsilon>0`$, the two-hit bound before $`v`$ and the one-hit bound after $`v`$ would give $`r\ge(2-o(1))/\rho`$, impossible. Thus $`\lambda\le1/2+o(1)`$ here, and $`j/(\rho N)\le1/(2a)+o(1)`$ again. This applies to maximizing witnesses as well. Every such interior $`a`$ occurs along a subsequence: $`\log(3m/\log m)`$ increases to infinity with successive differences tending to zero, so its fractional parts approach any prescribed point of $`(0,1)`$. Taking $`a`$ up to six *after* taking limits proves the second assertion.
## Reference

[1] [Exceptional orders for the number of distinct maximal-clique sizes](https://github.com/vkascheev/clique-exceptions/blob/56a1cd9aaa4c7e233d2fa0d9c875a04b2f992ecc/paper/Clique_exceptions.md), sections 1 and 2. The reduction uses the chain implication (3) in that version.
