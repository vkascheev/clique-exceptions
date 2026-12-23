# The exceptional orders for the number of distinct maximal-clique sizes

22 December 2026 · Research note for discussion · AI-assisted research and checking · No claim of historical priority or academic peer review

## 1. Result

For a finite simple graph, count once each cardinality represented among its inclusion-maximal cliques. Let $g(n)$ be the maximum of this count over graphs on $n$ vertices. All logarithms are binary. For example, a triangle and a disjoint edge give two distinct sizes even though the edge is smaller than a maximum clique.

**Theorem.** Put $m=\lfloor\log n\rfloor$ and $L_m=2^m(\log m)/m$. For $m\ge128$,
$$
 g(n)\in\{n-m-4,\ n-m-3\}.
$$
Let $E_m$ be the set of offsets $j\in\{0,\ldots,2^m-1\}$ for which $n=2^m+j$ gives the larger value $n-m-3$. For any fixed $0<\varepsilon<1/32$ and all sufficiently large $m$,
$$
 [0,(1/32-\varepsilon)L_m]\cap\mathbb Z
 \quad\subseteq\quad E_m\quad\subseteq\quad
 [0,(1/3+\varepsilon)L_m]\cap\mathbb Z .
$$

Thus both the number of exceptional orders and the position of the last exception in each block have order $\Theta(L_m)$. The first exception is at the power of two. We do not know whether there can be gaps in $E_m$ or what the optimal constants are.

In particular, $g(n)=n-\lfloor\log n\rfloor-4$ on a set of integers of natural density one. More precisely the number of exceptions up to $N$ is
$$
 \Theta\!\left(N\frac{\log\log N}{\log N}\right).
$$
To see this, write $p=\lfloor\log N\rfloor$. The complete block at $p-1$ gives the lower estimate. Blocks below $p/2$ contribute $O(2^{p/2})$ integers. The remaining blocks have $(\log m)/m=O((\log p)/p)$ and their lengths sum to less than $2^{p+1}$. This statement is about orders of graphs, with no probability model on graphs.

**Background.** Moon and Moser [1] used a maximum clique to encode maximal cliques by outside subsets. Erdős [2] improved the construction side. Spencer [3] is credited with the bounded additive error, including the lower bound $n-\log n-4$ for sufficiently large orders [4]. Our question is when that integer bound is exact. The proof below needs no earlier bounds. It studies the graph case of a classical problem, without asserting that the original Erdős question remained open.

**Idea of the proof.** In the main extremal case a maximal edge restricts the outside subsets that can occur together. A chain built from the largest sizes then forces a shortage of distinct sizes elsewhere. The length of a gap in the chain avoiding a small witness controls the upper estimate on exceptions. In the reverse direction a graph with two distinguished vertices reuses binary weights in two different orders. Moving one position per block of digits recovers a full interval that would otherwise lose a factor of order $\log m$. A smaller family of cliques fills the sizes below that interval.

## 2. Bounding the order of a graph from its deficit

All graphs are finite and simple, and all logarithms have base two. A maximal clique is maximal under inclusion. Write $q$ for the number of distinct sizes of maximal cliques, $n$ for the order of the graph, $d=n-q$, and $K=d-2$.

**Theorem.** Let $K\ge64$ and choose any positive integer $t$ satisfying
$$
 a+(t+1)(s+1)\le K-1-t,\qquad
 a=\lceil\log(6K)\rceil,\qquad s=\max(19,2^{t-1}+3).
 \tag{1}
$$
Then
$$
 q\le 2^{K-1}(1+2^{-t})+2K+4.
 \tag{2}
$$
### A chain of outside sets

Fix a maximum clique $B$ of size $b$. For each outside vertex $z$, let $D_z$ be its set of nonneighbors in $B$. Write $D(A)=\bigcup_{z\in A}D_z$ and $F(A)=B\setminus D(A)$, even for sets $A$ that are not cliques. A maximal clique with outside trace $A$ must be $A\cup F(A)$. For every outside clique $A$ we have $|D(A)|\ge |A|$, since $A\cup F(A)$ is a clique.

Suppose $R$ is a set of $K$ outside vertices. Only count maximal cliques of the original graph whose outside trace is contained in $R$. Denote their set of sizes by $Q$. Put $T=K-1-t$. We claim that
$$
 [b-2^{T-1},b]\subseteq Q,\qquad \min Q\le s
 \quad\Longrightarrow\quad
 |Q|\le 2^{K-1}(1+2^{-t}).
 \tag{3}
$$
The interval denotes integers. No condition is imposed on edges inside $R$.

Start with an empty list of vertices of $R$. At a stage with $i<T$ vertices already in the list, write $L_i$ for their set. Among the integers $0,\ldots,2^i$, some deficit $j$ has no witness of order $b-j$ with trace contained in $L_i$, since there are only $2^i$ traces and each determines at most one maximal clique. By hypothesis, there is such a witness with trace $A\subseteq R$. Append the $r=|A\setminus L_i|\ge1$ new vertices in any order. The increase in $|D(L_i)|$ over this whole step is at most
$$
 |D(A)|-|D(A\cap L_i)|\le |A|+j-|A\cap L_i|\le r+2^i.
$$
Continue until there are at least $T$ entries. At the end of each whole step we have $|D(L_i)|\le 2^i-1+i$ by induction, since $2^i+2^i\le2^{i+r}$. At an intermediate prefix of length $l$ within a step from $i$ to $i+r$, monotonicity gives
$$
 |D(L_l)|\le 2^{i+1}-1+i+r\le 2^l-1+K.
 \tag{4}
$$
Hence the latter bound holds for every prefix, including the empty one.

Choose a trace $X$ witnessing a size at most $s$. Then $|X|+|F(X)|\le s$. After the first $a$ list entries there is room for $s+1$ disjoint consecutive blocks of length $h=t+1$, by (1). At least one of these blocks misses $X$. If its last index is $l$, put $L=L_l$. Then
$$
 |D(X\cap L)|\le |D(L_{l-h})|\le 2^{l-h}-1+K.
$$

Fix a subset $Z\subseteq R\setminus L$. For all traces with this prescribed part, the inside size varies by at most $|D(L)\setminus D(Z)|$, and the outside size varies by at most $l$. Their total number of different sizes is at most
$$
 |D(L)\setminus D(Z)|+l+1.
$$
Take $Z$ uniformly over **all** subsets of $R\setminus L$. Each element of $D(L)$ outside $D(X\cap L)\cup F(X)$ belongs to $D_z$ for at least one $z\in X\setminus L$, so its chance of surviving outside $D(Z)$ is at most $1/2$. This estimate also allows nonclique subsets, which contribute no actual sizes. Summing the bound over $Z$ gives
$$
 \begin{aligned}
 |Q|&\le 2^{K-l-1}\bigl(|D(L)|+|D(X\cap L)|+s+2l+2\bigr)\\
 &\le 2^{K-1}\bigl(1+2^{-h}+(2K+s+2l)2^{-l}\bigr)\\
 &\le 2^{K-1}(1+2^{-t}).
 \end{aligned}
$$
Indeed $s,l\le K$ and $l\ge a+h$. This proves (3).

### Reduction to the chain

We may assume $q>2^{K-1}$, so $b\ge q>2^{K-1}$. If size 1 occurs, set aside one isolated vertex and discard that size. Let $e=1$ in this case and $e=0$ otherwise. Let $H$ be the remaining outside set, of size $k=n-b-e$. The $q-e$ sizes now counted miss exactly $b-q+e=d-k$ integers of $[1,b]$, including 1. Hence $k\le K+1$. If $k<K$, counting traces gives $q\le 2^{K-1}+1$.

If $k=K$ and size 2 is absent, every size $3,\ldots,b$ occurs, and (3) applies with $R=H$. If size 2 occurs, take a maximal edge $uv$ with $u\in H$. If $v\in B$, then $u$ has only one neighbor in $B$, so all sizes through $u$ are at most $K+1$. The others use at most $2^{K-1}$ traces besides the discarded singleton. If $v\in H$, let $x,y$ be the numbers of neighbors of the endpoints in $H\setminus\{u,v\}$. Their neighborhoods there are disjoint. The number of relevant traces, apart from the discarded singleton, is at most
$$
 2^{K-2}+2^x+2^y+1\le 2^{K-1}+2,
$$
using $x+y\le K-2$ and $2^x+2^y\le 2^{x+y}+1$.

It remains that $k=K+1$. Now every size $2,\ldots,b$ occurs. Again take a maximal edge $uv$ with $u\in H$ and put $R=H\setminus\{u\}$.

* If $v\in B$, sizes through $u$ are at most $K+2$. If $R$ has three disjoint missing edges then at most $(3/4)^3 2^K<2^{K-1}$ subsets of $R$ are cliques, sufficient for (2). Otherwise the endpoints of a maximal matching of missing edges form a set of at most four vertices whose removal leaves a clique. This holds also in the neighborhood of $u$ within $R$. A maximal clique through $u$ avoiding $B$ must use a maximal clique of that neighborhood. At most $2^4$ such cliques exist by trace injection relative to the remaining clique, also allowing an empty neighborhood. A clique through $u$ meeting $B$ must equal the chosen edge. Thus at most 17 sizes are lost on removing $u$, so $\min Q\le19$ and the top interval in (3) survives.
* If $v\in H$, choose the names so that the neighbor counts in $H\setminus\{u,v\}$ satisfy $x\le y$. Then $x+y\le K-1$. For $x\ge t$, the trace count gives
$$
 q\le 2^{K-1}+2^x+2^y+1+e
 \le 2^{K-1}+2^t+2^{K-1-t}+2.
$$
  The last inequality follows by maximizing $2^x+2^{K-1-x}$ on $[t,(K-1)/2]$. By (1), $2^t\le K$, since $(t+1)2^{t-1}\le K$.

  Assume $x<t$. Traces through $u$ number at most $2^x+1$, including the edge, hence $\min Q\le2^x+3\le s$. If a clique through $u$ has order at least $b-2^{T-1}$, it contains at least $b-2^{T-1}-(K+1)$ vertices of $B$. None is adjacent to $v$, by maximality of the edge. All cliques through $v$ therefore have sizes at most $2^{T-1}+2K+2$. In this case, counting traces avoiding both endpoints, then sizes through $u$ or $v$, gives
$$
 q\le 2^{K-1}+2^{T-1}+2K+2+2^x+1+e
 \le 2^{K-1}(1+2^{-t})+2K+4,
$$
  since $x<t$ and (1) implies $t\le T-1$. Otherwise the entire top interval in (3) survives.

In all remaining cases apply (3) and add the discarded sizes, at most $1+\max(17,2^{t-1}+1)\le 2K+4$. This proves (2).

### Improving the asymptotic coefficient

Keep (1) as stated for $1\le t\le7$. For $t\ge8$, (2) still holds if in (1) we replace $s$ by
$$
 s_*=\lceil 2^{t-1}/3\rceil+2t+4 .
$$
Indeed $s_*\ge19$ and $(t+1)s_*\ge2^t$, so admissibility still implies $2^t\le K$. Only one use of $s$ needs attention, the small witness after deleting $u$ when $k=K+1$, $v\in H$ and $x<t$. If $x\le t-3$, then $2^x+3\le s_*$. Take $t-2\le x\le t-1$ from now on.

If $H\setminus\{u,v\}$ is incomplete, at most $(3/4)2^{K-1}$ traces avoid both endpoints. Adding $2^x+2^y+1+e$ suffices for (2), since $x,y\le K-1-x$ and $x\ge6$. Otherwise the neighbors of $u$ apart from $v$ split into two cliques $W,P$, with $W\subseteq H$ of order $x$ and $P\subseteq B$.

If $\min Q\le x$, this already gives $\min Q\le s_*$ as required. Otherwise, for every $3\le j\le x$, choose a maximal clique of order $j$ through $u$. It avoids $v$ and consists of $u$, a trace $S_j\subseteq W$ and a set $P_j\subseteq P$ of size $p_j=j-1-|S_j|\ge1$. Indeed an empty $P_j$ would force inclusion of all $W$. Each part determines the other as the full set of compatible vertices on the opposite side.

Stop at the first $p_j>1$, or after $j=x$ if there is none. At any step reached, $S_i\nsubseteq S_j$ for $3\le i<j$. Otherwise $\varnothing\ne P_j\subseteq P_i$ and $p_i=1$ give $P_j=P_i$, contradicting the two different sizes. The fraction of subsets of $W$ containing $S_j$ but no earlier $S_i$ is at least
$$
 2^{-|S_j|-(j-3)}=2^{p_j-1}w_j,\qquad w_j=2^{-(2j-5)}.
$$
Include $S_j$ and exclude one chosen vertex from each $S_i\setminus S_j$. These families are disjoint. If we stop with $p_j>1$, its factor of at least two covers the full remaining geometric sum $\sum_{i=j}^\infty w_i=4w_j/3$. Thus the union has fractional size at least
$$
 \sum_{j=3}^x w_j=\tfrac23(1-4^{-(x-2)}).
$$

Any clique through $u$ avoiding $v$ with a trace in this union has its part in $P$ contained in some $P_j$, so its order is at most $1+x+(x-1)=2x$. The edge $uv$ also has small order. Each remaining trace gives at most one order. Hence the total number of sizes lost on deleting $u$ is at most $2x+2^x/3+(2/3)2^{4-x}$. As the original sizes include every integer from 2 through $b$, we have $\min Q\le 2x+2^x/3+4\le s_*$. The chain argument now applies with the modified parameter. The number of discarded sizes in the last step of the reduction is still bounded by the original trace count, regardless of $s_*$.

Choose the largest admissible $t$ with the modified parameter. Then $t\to\infty$ and $t\le\log K$. Failure at $t+1$ gives
$$
 K < a+(t+2)\bigl(2^t/3+O(t)\bigr)+t+2.
$$
Consequently $2^{-t}\le(1/3+o(1))(\log K)/K$.

## 3. A construction by rotating binary weights

**Theorem.** Let $m\ge128$ be an integer. Choose the least integer $x\ge10$ for which $x2^x\ge16m$. For every integer
$$
 2^m\le n\le 2^m+2^{m-x-3}
 \tag{5}
$$
there is an $n$-vertex graph with maximal cliques of every order from $2$ through $n-m-2$. Thus $g(n)\ge n-m-3$. Section 4 will give equality. In fact, the initial interval of equality has length at least
$$
 (1-o(1))\frac{2^m\log m}{128m}.
$$
Together the two estimates show that the scale of the correction to $2^m$ is $\Theta(2^m\log m/m)$. They do not determine its optimal coefficient or the exact transition.

The device is a cyclic permutation of binary weights. One choice of outside vertices produces nearly $2^m$ consecutive sizes. A second choice loses $x$ positions and retains a fraction about $2^{-x-1}$ of the weight at most remaining positions. In each block of length $x$, the first position retains half its original weight. Moving that position to the end of its block restores every binary digit in the second choice. A third choice needs only one position per block to reach small clique sizes.

### Parameters

Write
$$
 M=m-1,\qquad 4x\le r<5x,\qquad H=M-r\equiv0\pmod x,
 \qquad J=\{x,2x,\ldots,H-x\}.
$$
The integer $r$ is uniquely specified. We have $M\ge 7x$. This follows from $m\ge128$ when $x=10$, and from $m>(x-1)2^{x-1}/16$ when $x>10$. In particular $H\ge 2x$, so at least one full block follows the first $x$ positions. Write $I=\{x,\ldots,H-1\}\setminus J$.

We first give a small auxiliary multiset on a set $W$ of $x$ labels. Put $z=x-2$ and let $s$ be the least integer at least three with $\binom{s-1}{2}\ge z-2$. Then $s\le z-2$ for $z\ge8$, by direct substitution. Write $W=\{a,c,y_0,\ldots,y_{z-1}\}$. These labels $y_i$ are distinct from the later vertex $y$.

* For each $j=3,\ldots,x$ take $j-1-|S_j|$ copies of $W\setminus S_j$. Here $S_3=\{a\}$ and $S_4=\{c,y_0\}$. For $5\le j\le x$ choose distinct triples $\{c,y_i,y_t\}$ with $1\le i<t<s$. There are enough pairs by the definition of $s$.
* Take two copies of $\{a,c\}$ and $1+2^i$ copies of $\{a,c,y_i\}$ for each $0\le i<z$.

All sets in this multiset are nonempty. Its total multiplicity is
$$
 \mu=2^z+z+3+(z-2)(z-1)/2\le 2^{z+1}=2^{x-1}.
$$
The inequality follows at $z=8$ and then by induction, since the added polynomial term increases by $z$ at the next step.

For each $3\le j\le x+2^z-2^s$, there is a subset $R\subseteq W$ such that the copies contained in $R$ have union $R$ and number $j-1-x+|R|$. For $j\le x$ use $R=W\setminus S_j$. Incomparability of the $S_i$ and omission of $a$ or $c$ leave only the desired copies. For $j\ge x+1$ take $R$ to contain $a,c$ and the labels of the set bits of $j-x-1$. At least one label $y_i$ with $i\ge s$ is absent, since $j-x-1<2^z-2^s$. This excludes all the complements, and the other copies give the claimed count and union.

### The graph

There are two cliques $B,U$ and two more vertices $u,v$. The clique $U$ has $m$ vertices, namely $r$ low vertices, $H$ high vertices indexed $0,\ldots,H-1$, and the vertex $y$. The first $x$ high vertices are identified with $W$ in any fixed order.

Set
$$
 A=2^r-\mu-1,\quad S=A2^H,\quad
 \alpha_j=A2^j,\quad
 \delta_j=
 \begin{cases}0&j\le x,\\ (A+1)2^{j-x-1}&j>x,\end{cases}
 \quad \beta_j=\alpha_j-\delta_j.
$$
Also write
$$
 \Delta=\sum_{j=0}^{H-1}\delta_j=(A+1)(2^{H-x-1}-1),
 \qquad G=1+S-\Delta.
$$
For high vertices outside $W$ define
$$
 \gamma_j=\begin{cases}
 A2^{j-1}&j\in J,\\
 A2^{j-x-1}&j\in I .
 \end{cases}
$$
We have $A>0$, $G\ge1$, $\beta_j\ge0$, $\gamma_j\le\beta_j$ for $j\in J$, and $1+\gamma_j\le\delta_j$ for $j\in I$. For instance, $\delta_j/\alpha_j\le 2^{-x}$, and for $j\in I$ the difference $\delta_j-\gamma_j$ is at least one.

Specify $B$ by listing the nonneighbors of its vertices in $U$. All vertices of $B$ are pairwise adjacent. Choose $1\le C\le A2^{H-x}$.

| Part of $B$ | Number of vertices | Nonneighbors in $U$ |
|---|---:|---|
| Common | $C$ | none |
| Low block of $i$, $0\le i<r$ | $1+2^i$ | low vertex $i$ |
| Private high block of $j$ | $1+\beta_j$ | high vertex $j$ |
| Shared high block of $j$ | $\delta_j$ | high vertex $j$ and $y$ |
| Block of $y$, including one distinguished vertex $g$ | $G$ | $y$ |
| Auxiliary vertices | $\mu$ | one multiset member per copy |
| Distinguished vertex $f$ | $1$ | all high vertices indexed by $I$ |

Join $u$ to $v$, to $W$ and to the auxiliary vertices. Join $v$ to every vertex of $U\setminus W$. Its neighbors in $B$ are exactly

* the vertices $f,g$ and all low blocks,
* $1+\gamma_j$ vertices from the private high block for each $j\in J$,
* $1+\gamma_j$ vertices from the shared high block for each $j\in I$.

There are no other edges at $u$ or $v$. All positive block lengths and the availability of the selected subblocks follow from the parameter inequalities above.

### Five ranges of orders

**1. The edge.** The edge $uv$ is maximal because its endpoints have no common neighbor.

**2. Cliques through $u$ avoiding $v$.** For each subset $R$ from the auxiliary calculation take $u$, the labels $W\setminus R$, and all auxiliary vertices whose sets are contained in $R$. The union condition blocks every omitted label. Every omitted auxiliary vertex misses a chosen label, and $v$ misses all other neighbors of $u$. These cliques give all orders
$$
 3,\ldots,x+2^z-2^s .
$$

**3. Cliques through $v,y,f$.** Select every high vertex in $J$, no other high vertex, and either each low vertex or its whole low block. The vertex $f$ blocks $I$, $v$ blocks $W$, and $y$ blocks $g$ and all shared blocks. Each private high subblock visible to $v$ is blocked by its high vertex. Every unused low alternative is blocked by the chosen one, and $y$ blocks $u$. Thus all orders
$$
 3+|J|+r,\ldots,2+|J|+r+2^r
$$
occur. The first one touches or overlaps the preceding range, since
$$
 |J|+r+2\le m/x+5x+2\le 2^x/8\le x+2^z-2^s.
$$
Here $m/x\le2^x/16$ and $5x+2\le2^x/16$ for $x\ge10$.

**4. Cliques through $v$ avoiding $y,u$.** Always take $g$. For each low vertex choose it or its whole block. For each high vertex $j\ge x$ choose it or its entire subblock visible to $v$. Include $f$ precisely when no vertex in $I$ is selected. The choices block their alternatives, $g$ blocks $y,u$, and $v$ blocks the rest. The high weights are the multiset
$$
 \{\gamma_j:x\le j<H\}=\{A2^i:0\le i<H-x\}.
$$
Indeed in each consecutive block of length $x$ starting at $j\in J$, the first weight is the largest of that block and the rest are the other powers in increasing order. The low choices give $2^r$ consecutive sizes at each high sum. The presence of $f$ adds zero or one to each start, so successive starts in high-sum order differ by at most $A+1\le2^r$. Both extreme sums are attained, with $f$ absent at the minimum and present at the maximum. Hence all orders
$$
 M-x+2,\ldots, M-x+2+2^r+A(2^{H-x}-1)
 \tag{6}
$$
occur. The preceding range reaches the first of these because $M< m\le x2^x/16<2^r$.

**5. Cliques avoiding both $u,v$.** Include the $C$ common vertices to block $u,v$. Choose the low alternatives as before. For a fixed choice of including or omitting $y$, take any subset of high vertices and include every compatible vertex of $B$. Each omitted high vertex is blocked by its nonempty private block. If $y$ is omitted its block is present, blocking it. The low alternatives block each other and every incompatible vertex of $B$ is blocked. These cliques are maximal.

For a set $R$ of omitted high vertices let $e(R)$ be the number of auxiliary vertices with mask contained in $R$, plus the indicator that $I\subseteq R$. Thus $0\le e(R)\le\mu+1$, $e(\varnothing)=0$, and $e(\{0,\dots,H-1\})=\mu+1$. The intervals of length $2^r$ have starts
$$
 \begin{cases}
 C+M+1+\sum_{j\in R}\beta_j+e(R), & y\text{ included},\\
 C+M+G+\sum_{j\in R}\alpha_j+e(R),& y\text{ omitted}.
 \end{cases}
$$
Both weight lists have subset sums with consecutive gaps at most $A$. This follows for any list of nonnegative weights $w_j$ satisfying $w_j\le A+\sum_{i<j}w_i$, by adjoining a translate of the preceding list at each step. Here the inequality is equality for $\alpha$, and holds for $\beta$ because $\delta_j\ge\sum_{i<j}\delta_i$. Ordering by the unperturbed sums, successive starts therefore differ in absolute value by at most $A+\mu+1=2^r$. The intervals form one interval for each choice of $y$.

The first interval starts at $C+M+1$ and reaches
$$
 C+M+1+(S-A-\Delta)+(\mu+1)+2^r-1
 = C+M+S-\Delta+2\mu+2 .
$$
This covers the start $C+M+G$ of the second interval. The first start touches or overlaps (6) because $C\le A2^{H-x}$ and $\mu+3\ge x$. The last endpoint of the second interval is $|B|$, obtained by omitting all vertices of $U$.

### Orders of the graphs

Since $|U|=m$, counting the blocks yields
$$
 |B|=C+M+2S-\Delta+2\mu+2,\qquad
 n=|B|+m+2=C+2S-\Delta+2M+2\mu+5.
$$
Hence all graph orders between the endpoints for $C=1$ and $C=A2^{H-x}$ are available. In particular one may determine $C$ by subtracting the fixed terms on the right from the target $n$.

At $C=1$, $2S\le2^m$ and $\Delta\ge 2^{M-x-3}\ge 2M+2\mu+6$. For the first inequality on $\Delta$, use $A+1\ge2^{r-1}$ and $H-x\ge x\ge10$. For the second, $M\ge7x$ implies $M-x-3\ge M/2$, while $2^{M/2-1}\ge 2M+6$ and $2^{M/2-1}\ge 2^x$ for $M\ge127$. Thus $n_{\min}\le2^m$.

At the upper endpoint,
$$
 n_{\max}-2^m
 \ge A2^{H-x}-(A+1)2^{H-x-1}-2(\mu+1)2^H
 =2^{M-x-1}\left(1-\frac{\mu+2+4(\mu+1)2^x}{2^r}\right).
$$
The fraction is at most $5\cdot 2^{-2x}$ by $r\ge4x$ and $\mu+1\le 2^x$. This proves (5) and even the bound $(1-o(1))2^{m-x-2}$ on the excess. Finally, as $m\to\infty$, minimality gives $2^x<32m/(x-1)$ and $x\sim\log m$, proving the stated asymptotic coefficient.

### Improving the asymptotic coefficient

The preceding finite theorem uses a convenient sufficient condition on $x$. For sufficiently large $m$ the same graph construction gives an initial interval of length at least
$$
 (1-o(1))\frac{2^m\log m}{32m}.
$$
To see this, write $s(x)$ for the auxiliary parameter $s$ above and choose instead the least $x\ge10$ satisfying
$$
 m/x+5x+2\le x+2^{x-2}-2^{s(x)}.
 \tag{7}
$$
The former choice always satisfies (7), so $x=O(\log m)$ and $M\ge 7x$ for sufficiently large $m$. Also $x\to\infty$ and (7) implies $m\le x2^{x-2}<2^r$. These estimates replace both uses of $m\le x2^x/16$ in joining the ranges. Specifically, the left side of (7) bounds $|J|+r+2$ directly and $2^r$ still exceeds $M$. The remaining estimates on $n_{\min}$ and $n_{\max}$ are unchanged.

Since $s(x)=O(\sqrt x)$, failure of (7) at $x-1$ implies
$$
 \frac{m}{x-1} > 2^{x-3}-2^{s(x-1)}-4(x-1)-2
                  =(1-o(1))2^{x-3}.
$$
Together with $m\le x2^{x-2}$ this gives $x\sim\log m$ and $2^x\le(8+o(1))m/\log m$. Substitution into the lower bound $(1-o(1))2^{m-x-2}$ on $n_{\max}-2^m$ proves the refinement.

## 4. Varying the order and completing the proof

The construction can also supply all orders in the preceding dyadic block, with the same parameter $m$. Keep every choice except the size of the block of $y$. Allow
$$
  1\le G\le 1+S-\Delta
$$
and keep exactly one vertex $g$ of this block adjacent to $v$. The first four families are unchanged. The second start in family 5 decreases, remaining at least the first start. Its right endpoint is still $|B|$, larger than or equal to the first endpoint by $G-1+\Delta$. All integers from 2 through $|B|$ are still attained.

The order now equals $C+G+S+2M+2\mu+4$. The sum $C+G$ fills its whole integer interval, and the maximum order is unchanged. At $C=G=1$,
$$
 n=S+2M+2\mu+6\le 2^M=2^{m-1}.
$$
Indeed $2^M-S=(\mu+1)2^H$, and $H=M-r>2M/7$ gives $2^H\ge 2M+6$ for $M\ge127$. This argument uses the original finite choice of $x$ and needs no asymptotic improvement.

Now fix a block $2^m\le n<2^{m+1}$ with $m\ge128$. Applying the preceding construction with parameter $m+1$ gives every size from 2 through $n-m-3$, so $g(n)\ge n-m-4$. For orders in the initial range of Section 3 we can instead use parameter $m$, giving $g(n)\ge n-m-3$.

For the reverse bound take a graph attaining $q=g(n)$ and write $d=n-q$. Trace injection always gives $q\le2^{n-b}\le2^d$, since $b\ge q$. This excludes $d\le65$ in the present block. If $66\le d\le m+2$, apply Section 2 with $t=1$, obtaining $n\le (3/4)2^m+3m+6<2^m$, a contradiction. Thus $d$ can only be $m+3$ or $m+4$.

For $d=m+3$ use Section 2 with $K=m+1$ and the largest admissible $t$ with the improved parameter. Then
$$
 n\le2^m(1+2^{-t})+3m+9.
$$
The estimate on $t$ in Section 2 gives the asserted upper enclosure of $E_m$. The optimized initial interval from Section 3 gives the lower enclosure, completing the proof.

## 5. Checking and provenance

The arguments above are mathematical proofs proposed for scrutiny. The accompanying Python programs check finite instances and arithmetic only. All use the Python standard library with assertions enabled.

* `check_chain.py` checks both finite parameter rules and the trace estimates on small incidence patterns.
* `check_rotation.py` checks the weight lists, the auxiliary construction and both parameter choices.
* `check_rotated.py` constructs weighted adjacency classes of the full graph and checks selected sizes directly for adjacency, maximality and cardinality. It tests the original finite choice of $x$ and fixed $G$.

The improved upper coefficient and the variation of $G$ are established analytically above. OpenAI Codex agents developed the proofs and conducted separate adversarial checks. Computational checks and separate examination by agents using the same model can share errors. A [previous note](https://gist.github.com/vkascheev/83862dbaacce4336ea1aebedb94ce135) gives weaker intervals and more details on smaller orders.

## References

1. J. W. Moon and L. Moser, [On cliques in graphs](https://doi.org/10.1007/BF02760024), Israel Journal of Mathematics 3 (1965), 23–28.
2. P. Erdős, [On cliques in graphs](https://www.renyi.hu/~p_erdos/1966-08.pdf), Israel Journal of Mathematics 4 (1966), 233–234.
3. J. H. Spencer, [On cliques in graphs](https://doi.org/10.1007/BF02771457), Israel Journal of Mathematics 9 (1971), 419–421.
4. [Reconstruction of Spencer's bound](https://erdosproblems.ai/wiki/library/extremal_graph_theory/spencer_1971_cliques_graphs/main_bound_p419). This secondary record was used for the numerical statement on page 419. We did not inspect the subscription full text of [3].
