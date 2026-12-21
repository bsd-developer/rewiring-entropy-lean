---
title: Entropy Production in Locally Rewiring Networks
author: BSD Developer
date: 21 December 2026
lang: en-GB
abstract: |
  Can a network keep the short loops of a square grid while its edges rewire in detailed balance? For graphs governed by a local energy, counting arguments already suggest that it cannot at a fixed temperature. Here we assume neither an energy function nor stationarity. We consider connected simple graphs on $n$ labelled sites with a fixed degree cap $D\ge3$ and a fixed finite set of colours. Every legal exchange of attachments, edge slide and triangle toggle has rate in $[u,U]$, with $0<u\le U$ fixed. Exchange rates depend only on a bounded coloured neighbourhood. We prove that if a uniformly sampled site has probability at least $\rho>0$ of lying on a simple cycle of length at most a fixed $h\ge3$ or having a vacant edge slot, the instantaneous entropy production per site is at least $4c>0$ for all sufficiently large $n$, uniformly over the allowed rates and probability laws. The size our proof requires is astronomically large. Thus a stationary network with this property must carry irreversible probability currents. In simulations of up to $16{,}000$ sites, one admissible rule with nonlocal slides appears to hold such a state. The same conclusion follows if the mean number of sites within a fixed number of steps falls a fixed fraction below the regular tree value. The proof compares two journeys of a pendant triangle's centre from opposite ends of a path. Their interior rate ratios cancel even when individual exchanges are strongly biased.
---

# Thirteen sites instead of seventeen {#sec:question}

Start anywhere on an infinite square grid and walk at most two steps. Including the starting point, one can reach thirteen sites. On a tree with four neighbours at every site, one can reach seventeen. The four missing sites have a simple explanation. Walk north and then east on the grid and one arrives where east and then north would have led. The same coincidence occurs in each quadrant of Figure \ref{fig:balls}.

\begin{figure}[tbp]
\centering
\input{viz/balls.tex}
\caption{Closed balls at radius two. In the square grid, the four diagonal vertices (rings) can each be reached by two shortest paths. The four-regular tree has twelve distinct vertices in the second shell.}
\label{fig:balls}
\end{figure}

Now let the edges move. Photographs of the network arrive out of sequence, with the time stamps missing. We know the network has settled into a stationary distribution. On each photograph we can still pick a site uniformly at random and count how many sites lie within two steps. A representative sample of photographs would give us an estimate of the mean, subject to sampling uncertainty.

Suppose we are given the exact mean over the stationary distribution and the starting site. It is thirteen. Could every change of wiring occur just as often as its reverse?

In a small network it could. Table \ref{tab:balanced} shows perfectly balanced networks of 49 sites with a mean near $13.7$. For the edits and rate assumptions of Section \ref{sec:model}, the answer is no once the network is sufficiently large. The size at which our proof takes effect is far beyond any physical network, as Section \ref{sec:limits} explains, so the result is a statement about a limit. At degree cap four, any fixed shortfall from seventeen forces a positive lower bound on entropy production per site. The same bound holds as the network grows, provided the shortfall, colour set, rate bounds and exchange radius stay fixed. In this model an imbalance can be inferred without watching a single edge change. Static correlations are known to reveal the work done on some driven liquids in a similar way [@tociu2019]. The mean alone cannot tell us which changes are favoured.

For a distribution to be stationary, the total probability flowing into each configuration must equal the total flowing out. Detailed balance asks more. The flows must match separately for each pair of configurations. In Figure \ref{fig:flows}, four units of probability flow enter and leave each state per unit time in both examples. In the second, a net current of two runs clockwise on each pair even as the probabilities of all three states stay constant. Theorem F rules out detailed balance in the photographic example without specifying any particular circuit of states. Its bound also holds at a single instant during relaxation.

\begin{figure}[tbp]
\centering
\input{viz/flows.tex}
\caption{Two stationary examples with three abstract states $A,B,C$. Arrow widths and numbers show probability flow per unit time, the probability of the source state times the transition rate. On the left each flow of two is matched by its reverse. On the right three units flow clockwise for every one flowing back.}
\label{fig:flows}
\end{figure}

There is a difficulty in going from a count of graphs to a statement about currents. A sheet may be very rare under uniform sampling. The dynamics might favour each small step towards a sheet and disfavour the reverse. Over a long sequence of edits a fixed bias, if strong enough, can outweigh a large discrepancy in counts. If exchange rates may depend on the whole graph, an example in Section \ref{sec:nonlocal} keeps at least half the sites on squares in expectation, at arbitrarily large sizes and in exact detailed balance. A count by itself therefore cannot settle the question. We need a comparison for which the accumulated bias is under control.

The useful object turns out to be a triangle hanging from the rest of the graph by a single edge. Choose two such triangles with matching surroundings. Take a vertex from one and move it along a shortest path towards the other. Then start again from the original network and try the journey from the opposite end. Deep inside the path, what one exchange sees going forwards is precisely what the other sees going backwards. On at least one journey the product of forward rates is at least a fixed fraction of the product of their reverses, however far apart the two triangles were. The proof counts how many such journeys can begin and how few can end at any given network.

## Relation to other results {#sec:relation}

**What counting says at equilibrium.** For models with an energy function, counting already points to an answer to our opening question. Keeping a positive density of triangles lowers the logarithm of the number of regular graphs by an amount of order $n\log n$ [@collet2002, Theorem 1.1], while a sum of bounded local energies is only of order $n$. @kelly2019 [Section 1] describe this obstacle for models of space built from graphs, and @konopka2008 [eq. (43)] estimated that for energies rewarding short cycles the inverse temperature at the ordering transition grows like $\log n$. Theorem F makes no reference to an energy. It applies to laws that are not stationary and to rates with no reversible law, and it gives a bound on currents that is linear in $n$.

**The closest result we found.** A recent unrefereed preprint by @thimoteo2026 also drops both the energy function and detailed balance. It treats $d$-regular graphs under switchings of any two disjoint edges, with all rates at any moment within a constant factor of one another. The rates may depend on the whole graph. After a time in which each edge has turned over of order $\log n$ times, and in every stationary state, graphs of uniformly polynomial growth have probability at most $e^{-Cn\log n+O(n)}$ for some $C>0$ [@thimoteo2026, Theorem 16 and Corollary 18]. Square sheets are of this kind. The proof compares two numbers. A given edge is destroyed by a number of switchings of order $n$ and created by at most $d^2$, whatever the law [@thimoteo2026, Lemmas 4 and 5]. A bounded bias cannot make up the difference. When moves are local both numbers are bounded. The author notes that the argument then gives nothing, and lists an analogue for local moves as an open problem. Theorem F concerns local moves and reaches a different kind of conclusion. It allows short cycles to be common and puts a price on them in entropy production. Neither result implies the other. We have read the proofs in the preprint but have not checked them independently, and nothing proved here depends on them.

**Precedents for the method.** The nearest are the one-block and two-blocks estimates in the theory of hydrodynamic limits. They go back to @guo1988. We compare with the versions proved by @tanaka2012 [Theorems 4.3 and 4.4] and @sethuraman2026 [Section 5]. For a chain with a known reversible law $\mu$, the quantity $J$ defined below is the Dirichlet form of $\sqrt{\pi/\mu}$. The one-block estimate says that, under translation-invariant laws with a sufficiently small Dirichlet form, averages over a large block are close to the equilibrium value at the density found in that block. Our construction inside bounded patches plays a similar part. The two-blocks estimate compares the densities in distant blocks, at a cost controlled by moving a particle from one to the other along a path. In a lattice gas with constrained moves, @goncalves2009 [Lemma 5.3] carry a small mobile cluster along with the particle, much as we carry the centre of a triangle. All these arguments start from a reversible reference law. Without one, rate ratios could accumulate over a long route, and it is the comparison of opposite journeys that controls them. The graph that defines locality also changes at each jump.

**Reading dissipation from a photograph.** @salazar2022 [eq. (26)] bounds entropy production at any instant using the total absolute imbalance of the fluxes together with the total traffic. The traffic in our model is at most of order $n$, so a linear lower bound on that imbalance would also give linear entropy production. Supplying the bound from a count on the graph is the main step here. The closest precedent we found for inferring dissipation from static structure is the work of @tociu2019 [eq. (21)] on driven liquids in a steady state, where the rate of work follows from static two-body and three-body density correlations once the pair potential is known. We assume only bounds and a locality condition on the rates, and obtain a lower bound in place of a value.

**What we add.** There are two parts. The first is the theorem. For local edits, with no energy, reference law or stationarity assumed, a positive density of short cycles or vacancies costs entropy production linear in $n$. The second is the pairing of two opposite journeys from the same network, which keeps the guaranteed weight independent of the distance travelled. The counting obstacle at equilibrium and the inequality $\sigma\ge4J$ were known, and the step from short cycles to ball sizes is an elementary count. We found no earlier version of the two parts and make no claim of priority. Section \ref{sec:related} compares further work, including a chain that sustains many triangles, and describes how we searched.

**Scope of verification.** Theorem F and the mean ball corollary have audited Lean proofs. The finite route and patch results used below are also mapped to their Lean statements in Section \ref{sec:reproduction}. The examples, including the one in Section \ref{sec:nonlocal}, the comparison with the bipartite chain, the particular choices of constants and the limiting consequences are written arguments.

# Networks, rates and the bound {#sec:model}

Write $V$ for a set of $n$ labelled sites and $C$ for a finite set of colours. A state $X=(G,\chi)$ consists of a connected simple undirected graph $G$ on $V$, with degrees at most $D$, and a map $\chi:V\to C$. A single colour gives the uncoloured model. Write $xy$ for an unordered edge. Each edit leaves all colours fixed and must give another state. The sites in each description are distinct, every deleted edge must be present and every inserted edge absent.

* **Exchange.** Along the path $\ell,b,r,s$, replace $\ell b,rs$ by $\ell r,bs$, retaining $br$.
* **Slide.** Move $ua$ to $va$ along the retained edge $uv$.
* **Triangle toggle.** Given $ua,av$, insert or remove $uv$ while keeping both other edges.

\begin{figure}[tbp]
\centering
\input{viz/edits.tex}
\caption{The three edits. Read down for the displayed move and up for its reverse. Dashed orange edges leave, solid blue edges enter and thin dark edges remain. A crossing without a dot is not a vertex. In (c) both $au$ and $av$ remain in place.}
\label{fig:edits}
\end{figure}

Every legal edit in Figure \ref{fig:edits} occurs in both directions. A channel $e=(X,Y)$ is an ordered pair of states. If several descriptions give the same pair, the rate $q_e$ is their summed rate. Reversal is $\bar e=(Y,X)$, with all variables even under reversal. Fix $0<u\le U$ and require $u\le q_e\le U$ for every channel. Hereafter $u$ denotes the rate floor.

For an exchange mark the four sites in their displayed order. Take the induced subgraph on the union of their closed radius-$R$ balls in the **source** graph, with colours and marks. Two exchanges with isomorphic views preserving colours and corresponding marks have equal rates. This requirement applies to every description of an exchange. Slide and triangle rates may depend on the entire state, subject to the rate bounds.

Let $\pi$ be any probability law on the states. For each directed edit put $f_e=\pi(X)q_e$ and $g_e=f_{\bar e}$. Define the square-root flux discrepancy $J$ and the entropy production rate $\sigma$ by
\begin{equation}\label{eq:flux}
 J=\frac12\sum_e(\sqrt{f_e}-\sqrt{g_e})^2,\qquad
 \sigma=\frac12\sum_e (f_e-g_e)\log\frac{f_e}{g_e}.
\end{equation}
Both sums include both directions. Two zero fluxes contribute zero. Exactly one positive flux contributes $+\infty$ to $\sigma$. With natural logarithms the latter quantity is the master-equation entropy production in nats per unit time [@seifert2012, eq. (128)], written with each reverse pair counted once.
In Figure \ref{fig:flows}, the three pairs give $\sigma=0$ on the left and $\sigma=3(3-1)\log 3=6\log 3$ nats per unit time on the right.

**Written examples.** The rules allow exact detailed balance. Give every legal directed edit the same rate and every state the same probability. Then $f_e=g_e$ for every edit, so $\sigma=0$. The question is which local structures can remain common when the flows balance.

Two modelling choices carry the proof, and both restrict its reach. Exchange rates depend only on a bounded neighbourhood, which is what allows ratios to cancel in Lemma \ref{lem:cancel}. Section \ref{sec:nonlocal} shows that without this assumption the theorem fails once $U/u$ is large. Every legal edit of all three kinds also remains available. A model that uses only exchanges is not covered. For example, on a large periodic square grid at degree cap four, every site is full, yet an exchange along four consecutive sites in a row can still break a square. The rule may favour the reverse exchange, but it cannot forbid the disruption or make its rate tend to zero as the sheet grows. A model in which a conservation law protects the squares by excluding such moves would require a separate argument. Conserved quantities do occur in rewiring models. In a cellular froth that evolves by exchanges of neighbouring cells, the mean number of sides per cell stays at six by Euler's theorem [@aste1999], although individual cells can still change.

Let $N_h(X)$ count distinct sites of degree below $D$ **or** belonging to a simple cycle of length at most $h$. A site counts once however many of these conditions it meets. Expectations below are under $\pi$.

\begin{theorem}[Theorem F]\label{thm:F}
Fix $C$, integers $D\ge3$, $R\ge0$, $h\ge3$, a density $\rho>0$ and rate bounds $0<u\le U$. There are $c>0$ and $n_0\ge4$ such that for every $V$ of size $n\ge n_0$, every rate assignment satisfying the conditions above and every probability law $\pi$,
\begin{equation}\label{eq:F}
 \mathbb E N_h\ge\rho n
 \quad\Longrightarrow\quad J\ge cn,\qquad \sigma\ge4J\ge4cn.
\end{equation}
Moreover, $\sigma=+\infty$ exactly when some $e$ has $f_e>0$ and $g_e=0$.
\end{theorem}

The order of the quantifiers allows a different rate rule at each size. The lower bound applies even to strictly positive laws, for which every term in \eqref{eq:flux} is finite. The proof in Sections \ref{sec:paths}--\ref{sec:patches} gives one choice of the constants. The infinite-production criterion holds for every law, independently of the density assumption.

## A test at one radius

Write $B_r(z)$ for the closed ball about $z$ in graph distance. The number $T_D(r)$ of sites in the corresponding ball of the infinite $D$-regular tree satisfies
\begin{equation}\label{eq:tree}
 T_D(0)=1,\qquad T_D(i+1)=(D-1)T_D(i)+2 .
\end{equation}

\begin{corollary}\label{cor:balls}
Fix $C,D,R,u,U$ as in Theorem \ref{thm:F}, an integer $r\ge1$ and $\delta>0$. For some $c>0$ and all sufficiently large $n$, uniformly over the allowed rates and laws,
\begin{equation}\label{eq:balls}
 \frac1n\mathbb E\sum_{z\in V}|B_r(z)|\le(1-\delta)T_D(r)
 \quad\Longrightarrow\quad J\ge cn,\qquad \sigma\ge4cn .
\end{equation}
\end{corollary}

\begin{proof}
Put $h=(D+1)^r$. Each ball has at most $h$ sites, by allowing a walk to stay put at any step. If $B_r(z)$ contains no site counted by $N_h$, its induced graph is a tree, since any cycle in it would have length at most $h$. Put $a_i=|B_i(z)|$. For $i<r$ all sites of $B_i(z)$ have their full $D$ neighbours in $B_{i+1}(z)$ and each new site has an edge inwards. Hence
\[
 2(a_{i+1}-1)\ \ge\ D a_i + a_{i+1}-a_i .
\]
By \eqref{eq:tree}, $a_r\ge T_D(r)$. Each counted site can spoil this argument for at most $h$ roots. Thus $nT_D(r)\le\sum_z |B_r(z)|+hN_h T_D(r)$. Take expectations and apply Theorem \ref{thm:F} with $\rho=\delta/h$.
\end{proof}

**Square sheets (written example).** On a periodic square grid of side at least five, the two-step count is thirteen at every root. Every graph of degree at most four has at most $1+4+4\cdot3=17$ sites within two steps. At $D=4$, putting probability at least $a$ on such grids, with $0<a<1$ fixed, bounds the mean by $13a+17(1-a)=17-4a$. This gives \eqref{eq:balls} with $\delta=4a/17$. One may spread the remaining mass over every state. This avoids the infinite production one would get by concentrating all the mass on a single sheet with legal moves out of it.

# Comparing the ends of a route {#sec:paths}

The first step separates the analysis of fluxes from the construction of routes. Set
\begin{equation}\label{eq:constants}
 \Lambda=4UD^2(D+1),\qquad \eta=u/U .
\end{equation}
The exit rate from any state is at most $\Lambda n$. To list candidate destinations choose a centre $b$, two of its neighbours $\ell,r$ in order, and a neighbour of $r$ or a dummy fourth site. For each choice try the exchange, slide, triangle insertion and triangle deletion. This covers every destination, with room for repetitions and illegal proposals.

The inequality $\sigma\ge4J$ is the classical comparison of Hellinger discrimination and Jeffreys divergence [@taneja2005, Theorem 3.1], applied to the two flux arrays after normalisation by their common mass. A direct proof also covers zero fluxes. For $f\ge g>0$, take $x=(\sqrt f-\sqrt g)/(\sqrt f+\sqrt g)$. Since $\log((1+x)/(1-x))\ge2x$ for $0\le x<1$, we have $(f-g)\log(f/g)\ge4(\sqrt f-\sqrt g)^2$. Symmetry and the zero conventions give the bound and the asserted criterion for infinite production. Cauchy--Schwarz and the exit bound give
\begin{equation}\label{eq:tv}
 \sum_e|f_e-g_e|
 \le \sqrt{2J}\left(\sum_e(\sqrt{f_e}+\sqrt{g_e})^2\right)^{1/2}
 \le \sqrt{8\Lambda nJ}.
\end{equation}

\begin{lemma}[Route comparison]\label{lem:route}
Consider a finite indexed family of edit sequences from $X_i$ to $Y_i$, each of length at most $s$. Let $W_i$ be the product of $q_e/q_{\bar e}$ along sequence $i$, with empty product one. If every directed edit occurs at most $A$ times across the whole family, counting repeats, then
\begin{equation}\label{eq:route}
 \sum_i W_i\pi(X_i)
 \le \sum_i\pi(Y_i)+\frac{A\eta^{-s}}{u}\sqrt{8\Lambda nJ}.
\end{equation}
\end{lemma}

\begin{proof}
For a single step $e=(X,Y)$, the difference $(q_e/q_{\bar e})\pi(X)-\pi(Y)$ equals $(f_e-g_e)/q_{\bar e}$. Multiply each such difference by the product of the ratios of all later steps in its sequence. The sum telescopes to $W_i\pi(X_i)-\pi(Y_i)$. Each multiplier is at most $\eta^{-s}$ and every denominator is at least $u$. Sum the absolute errors over the family and use \eqref{eq:tv}.
\end{proof}

Geometric comparison inequalities are an established tool for reversible chains [@diaconis1993], and @cooper2018 use canonical paths to bound the mixing time of the local flip. Those arguments begin with a known stationary law. Lemma \ref{lem:route} needs none. The product $W_i$ compares the weights that detailed balance would assign to the endpoints along this particular route. The probability of actually following the route plays no part. We will use \eqref{eq:route} twice, first for journeys between matching triangles and then for constructions confined to a patch of the network.

# Two journeys from the same network {#sec:journeys}

Call $b$ a **marker** if its neighbours are exactly $a,w_0,w_1$ and the neighbours of $a$ and $w_0$ are exactly the other two vertices of the triangle $b,a,w_0$. Thus $a,w_0$ have degree two. Write $M(X)$ for the number of marker centres and fix one choice of roles at each centre. The aim of this section is to prove that $\mathbb E M\ge pn$, for any fixed $p>0$, forces $J$ to grow at least linearly.

## Moving the centre

Colour and mark the ball of radius $4R+20$ about each centre, recording the centre, the three roles and all distances from the centre. Say that two centres match if these marked balls are isomorphic. Take two matching centres at distance $L\ge2$ and choose a shortest path
\[
 b=x_0,x_1,\ldots,x_L=b'.
\]
The path must leave through $x_1=w_1$. Neither of the other two neighbours leads out of the triangle without revisiting $b$. Put $w_i=x_i$ for $1\le i\le L$, keeping $w_0$ as the pendant site. With $E$ the original edge set define
\begin{equation}\label{eq:journey}
 \begin{aligned}
 B&=(E\setminus\{bw_0,bw_1\})\cup\{w_0w_1\},\\
 E_j&=(B\setminus\{w_jw_{j+1}\})\cup\{bw_j,bw_{j+1}\},
 \qquad 0\le j<L .
 \end{aligned}
\end{equation}
At $j=0$ this is the original graph. In $E_j$ the centre $b$ subdivides one edge of the sequence $w_0,\ldots,w_L$ and remains attached to $a$. An exchange on $w_j,b,w_{j+1},w_{j+2}$ takes $E_j$ to $E_{j+1}$ for $j<L-1$. Both new edges are absent in $E_j$ by the formula. Degrees are preserved and both deleted edges have two-step detours through the retained middle edge. This gives a legal journey of $L-1$ steps.

For the second journey return to $E$, exchange the roles of the two centres and traverse the same shortest path in reverse order. The two journeys generally end at different graphs. Simply reversing the edits of the first would have started the second at the wrong graph.

\begin{figure}[tbp]
\centering
\input{viz/journeys.tex}
\caption{Two journeys from the same input. (a) The centres $b$ and $b'$ have matching marked neighbourhoods. (b) At an interior crossing the first centre moves right, the second left, in separate trials. The marked views match down each column, so each forward rate equals the reverse rate in the other trial.}
\label{fig:journeys}
\end{figure}

## Why all the interior ratios cancel

Let $H=5R+20$. Index the exchanges of the first journey by $i=1,\ldots,L-1$, so that exchange $i$ starts from $E_{i-1}$. Pair it with exchange $L-i$ of the second journey. Write $e,e'$ for the two directed edits.

\begin{lemma}\label{lem:cancel}
If $i>H$ and $L-i>H$, then $q_e=q_{\bar e'}$ and $q_{\bar e}=q_{e'}$. Consequently at least one of the two complete journeys has product $W\ge w$, where $w=\eta^{2H}$.
\end{lemma}

\begin{proof}
In the first journey just before the crossing, and in the second just after it, the moving centre subdivides the same edge $x_{i-1}x_i$. The complementary pair of states has $x_ix_{i+1}$ subdivided (Figure \ref{fig:journeys}). In both comparisons the common marks are $x_{i-1},x_i,x_{i+1}$. Each has original graph distance at least $2R+3$ from both centres, since the path is shortest.
\par
We verify that the entire current views match. In the first state of a comparison, temporarily cut $ba$. Within $R$ steps of the four marks in this cut graph, every vertex except $b$ has original distance at least $R+3$ from both centres. Indeed, a walk starting at $b$ must first go to an endpoint of the subdivided edge. A passage through $b$ between these endpoints can be shortened to the original edge, and a return to the same endpoint can be erased. The only other new bond, $w_0w_1$, cannot be reached in this walk since both ends were originally neighbours of $b$.
\par
A walk from $a$ of length at most $R$ in the cut graph stays within original distance $R+1$ of $b$ and cannot reach the subdivided edge. Both $a$ and the ends of the new bond $w_0w_1$ had original distance one from $b$. Every ordinary step increases original distance by at most one. These two regions cover the view in the uncut graph, by splitting a shortest walk at $ba$ if it uses that edge.
\par
Apply the marked ball isomorphism on the original radius-$(R+1)$ neighbourhood of $b$, including $b$ itself, and the identity on vertices at original distance at least $R+3$ from both centres. No original edge crosses the gap. Formula \eqref{eq:journey} sends every changed adjacency to its counterpart, including the two new edges from the moving centre into the common part. Colours agree. Thus every walk witnessing visibility maps to one of the same length. The inverse ball map gives the converse, so this is an isomorphism of the induced views. The marks correspond in order by describing the reverse exchange from the opposite end of its four-site path. Exchange locality now gives the two rate equalities.
\par
Each interior pair contributes one to the product of the two $W$'s. At most $2H$ pairs remain, each contributing at least $\eta^2$, even when there is no interior. The product is therefore at least $\eta^{4H}$, proving the claim.
\end{proof}

## Many choices at the start

The independence of $w$ from $L$ is crucial. Increasing the search radius will give us more matching pairs without making the guaranteed weight of the chosen journey any smaller.

**Written choice of constants.** Let $t$ be one plus the number of possible marked ball types, taken over all network sizes. This is finite, since each ball has at most $(D+1)^{4R+20}$ vertices and the colour set is fixed. The same argument works with a larger budget for labelled descriptions of the balls, as in the formal proof. Fix an integer $2\le k\le n$. Write $P(X)$ for the number of unordered matching pairs at distances from $2$ through $2k$. For each centre choose $k$ distinct sites within distance $k$. Either the whole graph lies within this distance or an initial segment of a shortest path supplies enough sites. If $c(z,j)$ centres of type $j$ select $z$, then
\begin{equation}\label{eq:pairs}
 (kM)^2\le nt\sum_{z,j} c(z,j)^2
 \le ntk\bigl(n(D+1)+2P\bigr).
\end{equation}
Indeed a pair selecting a common site has distance at most $2k$ and can contribute at most $k$ times. There are at most $n(D+1)$ ordered pairs at distance zero or one. Thus $\mathbb E M\ge pn$ gives
\[
 \mathbb E P\ge\frac n2\left(\frac{kp^2}{t}-(D+1)\right)
\]
by $\mathbb E M^2\ge(\mathbb E M)^2$. Choose $k=k(p)\ge2$ once and for all so that $kp^2/t>D+1+14/w$. For $n\ge k$ we then have $w\mathbb E P\ge7n$.

## Few choices at the finish

For each input and each unordered pair counted by $P$, choose a single shortest path and one journey given by Lemma \ref{lem:cancel}. Set $K=2k$. We need two different counts across all inputs.

**At an output.** After any positive number $j$ of steps, specify the moving centre $b$ and two of its neighbours in order, $a,w_{j+1}$. The third neighbour is $w_j$. Follow $a$ away from $b$ to recover $w_0$ and then $w_0$ away from $a$ to recover $w_1$. Undo the subdivision in \eqref{eq:journey}, then remove $w_0w_1$ and restore $bw_0,bw_1$. This recovers the input, with colours unchanged. At the finish $w_{j+1}=b'$, so it also recovers the unordered pair. There are at most $6n$ codes for any output, since there are only six ordered choices among three neighbours.

**At a directed edit.** Use the state just after the edit. The moving centre is one of four sites incident to changed edges. Specify the same two neighbours, the step number, and the destination. The untraversed suffix still connects the centre to the destination in at most $K$ steps. There are at most $4\cdot6\cdot K(D+1)^K$ codes. The input and unordered pair determine the selected journey, and the step number distinguishes repeated occurrences.

\begin{proposition}[Marker bound, with a written choice of constant]\label{prop:markers}
For $n\ge k(p)$ and $\mathbb E M\ge pn$,
\begin{equation}\label{eq:markers}
 J\ge c_M(p)n,\qquad
 c_M(p)=\frac1{8\Lambda B_M^2},\qquad
 B_M=\frac{24K(D+1)^K\eta^{-K}}{u}.
\end{equation}
\end{proposition}

\begin{proof}
In \eqref{eq:route} the sum at the start is at least $w\mathbb E P\ge7n$. The sum at the finish is at most $\sum_Y6n\pi(Y)=6n$. By the directed edit count, the difference satisfies $n\le B_M\sqrt{8\Lambda nJ}$. Squaring gives \eqref{eq:markers}.
\end{proof}

# From short cycles and vacancies to markers {#sec:patches}

A square sheet has no pendant triangles at all. To apply Proposition \ref{prop:markers} we need to know what happens to a law that puts very little mass on networks with markers. We will build a marker inside a bounded patch by legal edits. If the endpoints carrying markers have too little mass, the routes that build them must themselves carry appreciable imbalance.

## Finding enough patches

For a connected induced patch $S$ of $\ell$ sites, let $k_S$ be the number of edges from $S$ to its exterior. Let $v$ count unused slots using degrees in the full graph and $\beta$ be the cycle rank inside $S$. Counting internal edges twice gives
\begin{equation}\label{eq:patch}
 \begin{aligned}
 v&=\sum_{x\in S}(D-\deg_G x),\qquad
 \beta=|E(G[S])|+1-\ell,\\
 v+2\beta&=\ell(D-2)+2-k_S.
 \end{aligned}
\end{equation}
Call a site eligible if it lies in some such patch with $4\le\ell\le m$ and $v+2\beta\ge3D-5$. Write $Q_m$ for the number of eligible sites.

First observe that at most $h\beta$ sites of a connected graph of cycle rank $\beta$ can lie on simple cycles of length at most $h$. To see this, take the family of distinct vertex sets of these cycles, with one witnessing cycle per set. Induct on the size of any such family. The empty case follows from $\beta\ge0$. If one set is covered by the others, discard it. Otherwise choose a vertex of that set in none of the others and delete an incident edge of its witnessing cycle. The graph remains connected, the other witnesses survive and the rank drops by one. Restoring the discarded set adds at most $h$ sites to the union. This argument allows the cycles to share edges.

The following written choice of integers makes the patch size explicit.
\begin{equation}\label{eq:radius}
 N=\left\lceil h(3D-5)/2\right\rceil,\qquad
 d\ge\max(4,2N/\rho),\qquad m=(D+1)^{2d+h}.
\end{equation}
For $n\ge d$, any site with at least $N$ counted sites within $2d$ is eligible. Indeed its ball of radius $2d+h$ contains at least $d$ and at most $m$ sites and includes every witnessing short cycle for the nearby sites. In this patch $N\le v+h\beta\le(h/2)(v+2\beta)$, as required.

Each counted site that fails to be eligible sends one incidence to every site within distance $d$, at least $d$ incidences by connectedness. Any receiver has at most $N$ senders, since all are within $2d$ of any one of them. The number of counted but ineligible sites is at most $Nn/d$. It follows that
\begin{equation}\label{eq:enough}
 \mathbb E N_h\ge\rho n\quad\Longrightarrow\quad
 \mathbb E Q_m\ge\rho n/2.
\end{equation}

## Making a triangle with only one way out

\begin{lemma}\label{lem:build}
If a connected induced patch $S$ has $\ell\ge4$ and $v+2\beta\ge3D-5$, some sequence of legal edits produces a marker centred in $S$. Throughout the sequence the patch stays connected, all edges between exterior sites and the set of exterior neighbours of $S$ stay fixed, and each exterior degree is nonincreasing.
\end{lemma}

\begin{proof}
Among the states reachable subject to the stated restrictions choose one with fewest edges in the entire network. The empty sequence is allowed. In every such minimum, adjacent internal sites $b,r$ have no common neighbour $x$, even outside $S$. Otherwise remove $bx$ using the triangle through $r$. The detour $b,r,x$ preserves connectivity, including inside the patch when $x$ is internal. An exterior $x$ would still touch $r$. This would give a smaller reachable state.
\par
Suppose a site $x\ne r$ is attached to $b$ and we want to transfer that attachment to $r$. Protect up to two neighbours of $r$, including $b$. If $r$ has room, slide $xb$ to $xr$. If $r$ is full, take an unprotected neighbour $t$ of $r$, possible since $D\ge3$, and exchange $xb,rt$ for $xr,bt$. The common-neighbour exclusion guarantees fresh insertions and, for the exchange, $t\ne x$. The removed edges have detours via $br$. Since both pivots are internal, these detours also preserve every required internal connection. Each exterior site keeps its degree and its status as a neighbour of the patch. We have reached another minimum.
\par
Take a longest simple internal path across all reachable minima. An internal site off the path that touches it can be moved to the last position as an attachment, one step at a time, protecting the path neighbours of each receiver. This would extend the path. Connectedness therefore makes the path spanning. A chord $p_ip_j$ with $j>i+1$ could likewise be advanced, with $x=p_j$, until $p_{j-2}$ touches $p_j$. The resulting triangle contradicts minimality. Thus the induced graph is exactly a path $p_0,\ldots,p_{\ell-1}$.
\par
Among reachable minima with this same induced path maximise $\sum_i i\deg(p_i)$. If $p_i$ has an exterior contact and its successor has room, sliding the contact forward raises the sum by one. Thus the successor must be full. Every full site has an exterior contact since its internal degree is at most two. Fullness therefore propagates to the end of the path.
\par
By \eqref{eq:patch}, initially $k_S\le(\ell-3)(D-2)+1$. This count cannot rise, since edges between exterior sites stay fixed and exterior degrees cannot rise. Any exterior contact at the first three positions would force every site from position $3$ onwards to be full. Those sites alone would need at least $(\ell-3)(D-2)+1$ exterior contacts because the last has only one path neighbour. There is no room for the putative earlier contact. Insert $p_0p_2$ by a triangle toggle. The sites $p_0,p_1$ now have degree two and $p_2$ has precisely those neighbours and $p_3$.
\end{proof}

\begin{figure}[tbp]
\centering
\input{viz/patch.tex}
\caption{One construction in a six-site patch at $D=3$, with $v=2$ and $\beta=1$. Delete $p_0p_2$. Slide the contact with $z$ along the path to $p_5$, then that with $y$ to $p_4$ and that with $x$ to $p_3$. The eight slides leave $t$ fixed. Restoring $p_0p_2$ makes $p_2$ a marker. All four exterior neighbours (open circles) still touch the patch.}
\label{fig:patch}
\end{figure}

The worked example in Figure \ref{fig:patch} uses ten moves. We need a uniform bound for every allowed patch, including those whose vertices start at the degree cap.

## Counting all routes that can use one edit

For each input and each eligible site choose one qualifying patch containing it, one shortest sequence satisfying Lemma \ref{lem:build} and one resulting marker centre in the patch. A sequence may be empty. All changes are confined to the fixed set $T$ consisting of $S$ and its exterior neighbours, at most $(D+1)m$ sites. The adjacency table on $T$ distinguishes all states of a given sequence, since every edge with an endpoint outside $T$ stays fixed and colours never change. No source state can repeat on a shortest sequence. Removing the intervening steps would shorten it. Thus every sequence has length at most
\begin{equation}\label{eq:len}
 s=2^{((D+1)m)^2}.
\end{equation}

Put $B=(D+1)^{m+2}$ and $A=B\,2^{B^2}$. For a given output and a specified final marker centre, every competing set $T$ lies inside the same radius-$(m+2)$ ball about the centre in the output. The internal distance between any two patch sites is at most $m-1$ and every exterior neighbour still touches the patch. The ball has at most $B$ sites. Given the initial adjacency table on this ball and the chosen eligible site, we know the entire input and the index of the sequence. Thus at most $A$ indices end at any given output with that centre, including empty sequences.

For a fixed directed edit, take the source state and choose one endpoint of a changed edge. That endpoint lies in every competing $T$. Even if the bond is new, an exterior endpoint was already a neighbour of the patch. A radius-$(m+2)$ ball around this one endpoint therefore contains each competing $T$ in the source state. The same decoding bounds the number of indices by $A$. Each can use the directed edit at most once.

## Completing the proof

\begin{proof}[Proof of Theorem \ref{thm:F}]
Choose $d,m$ as in \eqref{eq:radius} and set
\[
 p=\rho/2,\qquad w_S=\eta^s,\qquad
 B_S=A\eta^{-s}/u,\qquad p_M=\frac{w_Sp}{2A}.
\]
For $n\ge d$, \eqref{eq:enough} gives $\mathbb E Q_m\ge pn$. The selected sequences have $W_i\ge w_S$. Their multiplicity at an output $Y$ is at most $A M(Y)$. Lemma \ref{lem:route} therefore gives
\begin{equation}\label{eq:split}
 w_Spn\le A\mathbb E M+B_S\sqrt{8\Lambda nJ}.
\end{equation}
If $\mathbb E M\ge p_Mn$, use Proposition \ref{prop:markers} with $p_M$. Otherwise the last term of \eqref{eq:split} is at least $w_Spn/2$. In both cases $J\ge cn$. This written argument gives the explicit choices
\begin{equation}\label{eq:final}
 n_0=\max\{d,k(p_M)\},\qquad
 c=\min\left\{c_M(p_M),\frac{(w_Sp)^2}{32\Lambda B_S^2}\right\}>0 .
\end{equation}
All quantities were chosen using only $C,D,R,h,\rho,u,U$. Section \ref{sec:paths} supplies the entropy inequality and the characterisation of infinite production.
\end{proof}

# What a steady network would have to do {#sec:limits}

For a fixed density threshold, Figure \ref{fig:bound} shows what Theorem \ref{thm:F} excludes. Once $n\ge n_0$, doubling the number of sites doubles the guaranteed lower bound on total entropy production. The theorem leaves the actual change in production undetermined.

\begin{figure}[tbp]
\centering
\input{viz/bound.tex}
\caption{The lower bound $\sigma\ge4cn$ excludes the shaded region for $n\ge n_0$ under the hypotheses of Theorem \ref{thm:F}. The line illustrates scaling. No measurements are plotted and the theorem gives no such bound below $n_0$.}
\label{fig:bound}
\end{figure}

**Written consequences.** Consider a sequence of laws with $n\to\infty$ and $\sigma/n\to0$, keeping the model parameters fixed. For any fixed $h\ge3$, the probability that a uniformly sampled site has a vacancy or lies on a cycle of length at most $h$ must tend to zero. Otherwise Theorem \ref{thm:F} would apply along a subsequence with a common $\rho>0$. In particular, at any fixed radius $r\ge1$ the sampled ball agrees with the $D$-regular tree ball with probability tending to one, after forgetting colours. Indeed the probability that it contains a counted site is at most $(D+1)^r\mathbb E N_h/n$ with $h=(D+1)^r$. In the absence of such a site every interior vertex branches fully and the ball contains no cycle. This is convergence to the regular tree in the sense of the local limits of @benjamini2001, with the graph itself drawn from $\pi$. Detailed balance gives $\sigma=0$ and hence is a special case.

Return to the square sheet. A proposed model of space might allow its edges to change while keeping the expected fraction of sites on elementary squares above a fixed positive threshold as the network grows. Under the hypotheses of Theorem \ref{thm:F}, taking $h=4$ already rules out detailed balance for such a family of laws at sufficiently large sizes. If the expected fraction stays above the same positive threshold throughout a time interval, the same lower bound on entropy production per site holds at every instant of that interval.

The test detects much less than a sheet. A long chain also reaches fewer than seventeen sites in two steps. At degree cap four every site on the chain has spare capacity. The theorem leaves open whether any admissible rule can form a sheet from disorder or sustain one once prepared. It gives no way to select three spatial dimensions.

The clock matters. Every legal edit and its reverse must remain available at rates bounded away from zero as the network grows. Slowing all clocks by a common factor scales both $J$ and $\sigma$ by that factor. A reversible model whose triangle weight grows like $\log n$, as at the transition reported by @foster2010, falls outside these bounds, because the ratio of some rates to their reverses then grows as a power of $n$. 

**How large is sufficiently large?** The constants in \eqref{eq:final} are of no practical use. Take $D=4$, $h=4$ and $\rho=1/2$. The smallest choice in \eqref{eq:radius} is $d=56$, which allows patches of $m=5^{116}\approx10^{81}$ sites. The route count is then $A\ge2^{B^2}$ with $B=5^{m+2}$, and $n_0>A^2$. Written out, $n_0$ exceeds $10^{10^{10^{81}}}$. The coefficient $c$ is correspondingly small. We have made no attempt to improve these values, and the Lean theorem asserts only that some constants exist.

Balanced networks at ordinary sizes show what the limit looks like in the simplest case. Give every legal edit the same rate and every state the same probability, so that $\sigma=0$. Table \ref{tab:balanced} lists sampled averages at $D=4$. The deficit is large at $49$ sites and has nearly gone at $4096$. Biased rates can favour flaws, so for them the deficit may last to much larger sizes.

\begin{table}[tbp]
\centering
\begin{tabular}{rccc}
\hline
Sites $n$ & Vacant & On a triangle or square & Mean two-step ball\\
\hline
49 & 0.28 & 0.59 & 13.7\\
100 & 0.20 & 0.37 & 14.9\\
400 & 0.10 & 0.12 & 16.1\\
1024 & 0.06 & 0.05 & 16.5\\
4096 & 0.03 & 0.01 & 16.8\\
\hline
Regular tree & 0 & 0 & 17\\
\hline
\end{tabular}
\caption{Networks in exact detailed balance, with all rates equal and $D=4$. The first two columns of results are fractions of sites. Averages come from one simulation at each size, started from a square grid. A second, started from a ring, agrees within $0.02$ in every entry. The sampler reproduces exact enumeration at five and six sites. These are numerical observations and play no part in the proof.}
\label{tab:balanced}
\end{table}


A sheet that is breaking up can satisfy the same bound as one that is being maintained. An ensemble relaxing from a prepared state can produce entropy without an external drive. Equation \eqref{eq:flux} measures the asymmetry of probability flows on the specified classical graph edits. To infer a heat flow or a power requirement one would need a physical model of the reservoirs and their coupling to those edits [@seifert2012, Section 6.2].

## Does such a steady network exist? {#sec:steady}

**Numerical observations, with no proof.** Theorem \ref{thm:F} puts a price on a stationary state with many vacancies or short cycles. It does not show that any admissible rule has one at large $n$. We looked for a rule by simulation, at $D=4$ with $U=1$.

The rule that worked uses the freedom left to slides. Let $c(x)$ be the length of the shortest cycle through $x$, with $c(x)=\infty$ if there is none, and let $h(x)$ be the least of $2c(x)$ and $1+2c(y)$ over the neighbours $y$ of $x$. A slide from $ua$ to $va$ moves a vacancy from $v$ to $u$. Give it rate $U$ if $h(u)$ after the move is below $h(v)$ before it, and rate $u$ otherwise. Every exchange has rate $u$, deleting an edge of a triangle has rate $U$ and inserting one has rate $u$. These are rates per description. At most three descriptions give the same pair of states, so every $q_e$ lies in $[u,3U]$. The exchange rates are local, as the theorem requires. The slide rates use the whole graph.

The idea is that one vacancy can shorten a cycle by one site in two slides. Once the cycle is a triangle, deleting an edge leaves two more vacancies. Started from a nearly full network with only $2\%$ of its sites vacant or on a triangle or square, the simulated network at $n=16{,}000$ rose to $94\%$ for both $U/u=100$ and $U/u=30$. The same level appeared at $250$, $1000$ and $4000$ sites, from this start and from a chain. Most of these sites are vacant, and the network is close to a tree. Between $1\%$ and $2\%$ of sites lie on a triangle or square for $U/u=100$, and between $3\%$ and $5\%$ for $U/u=30$, with no visible decline as $n$ grows. At $U/u=100$ and $n\le4000$ the measured entropy production is about $0.05$ nats per site and unit time.

Rules with only local rates did worse. We tried three that use site colours to mark the levels of a tree, so that a long cycle leaves a flaw that can be seen nearby. The fraction of vacant or short-cycle sites fell with $n$ in each, roughly as $n^{-1/2}$ or faster where the runs had settled. Three failures do not show that every local rule must fail. Whether a rule with all rates local can hold a positive density of short cycles or vacancies is open, and so is the case of a square sheet.

## Nonlocal exchange rates {#sec:nonlocal}

**Written argument, with no Lean proof.** Keep every assumption of Theorem \ref{thm:F} except one, and let the rate of an exchange depend on the whole graph. The conclusion can then fail. A rule that always favours a step towards the nearest square sheet can hold most sites on squares in exact detailed balance.

Take $D=4$, a single colour and $n=n_1n_2$ with $n_1,n_2\ge5$. Let $G_0$ be the $n_1$ by $n_2$ periodic square grid on $V$, and call every relabelling of $G_0$ a copy. Write $\kappa(X)$ for the least number of edits leading from $X$ to a copy, with $\kappa(X)=\infty$ if no copy can be reached. Put $\lambda=U/u$ and
\begin{equation}\label{eq:nonlocal}
 q_{(X,Y)}=
 \begin{cases}
 \sqrt{uU}\,\lambda^{(\kappa(X)-\kappa(Y))/2}, & \kappa(X)<\infty,\\
 \sqrt{uU}, & \kappa(X)=\infty,
 \end{cases}
 \qquad
 \pi(X)=\frac{\lambda^{-\kappa(X)}}{Z},
\end{equation}
where $Z$ normalises $\pi$ and states with $\kappa=\infty$ have no mass.

\begin{proposition}[Nonlocal exchange rates, a written argument]\label{prop:nonlocal}
All the rates in \eqref{eq:nonlocal} lie in $[u,U]$, the rates and the law are unchanged by relabelling, and $J=\sigma=0$. If $0<\varepsilon\le1/2$ and $U/u\ge819/\varepsilon$, then $\mathbb E N_4\ge(1-\varepsilon)n$ for every such $n$.
\end{proposition}

\begin{proof}
Every edit can be reversed. Thus $\kappa$ is finite at both ends of a channel or at neither, and when finite it changes by at most one. The rates therefore take only the values $u,\sqrt{uU},U$. When $\kappa$ is finite,
\[
 \pi(X)q_{(X,Y)}=\frac{\sqrt{uU}}{Z}\,\lambda^{-(\kappa(X)+\kappa(Y))/2},
\]
which is symmetric in $X$ and $Y$. Otherwise both fluxes vanish. Relabelling takes edits to edits and copies to copies. This proves the first assertion. For the second we must count the states near a copy.
\par
\emph{Edits that do not touch.} A description is an exchange, slide or toggle together with its three or four sites. A path and its reversal describe the same exchange. Whether a description is legal depends only on the graph induced on its sites and on their degrees. Connectedness needs no separate check, since these sites stay joined to one another. An edit changes edges only between its own sites. Hence two descriptions with no common site that can be applied in one order can be applied in the other, with the same result. At most $126$ legal descriptions contain a given site. Indeed at most $72$ three-edge paths pass through it, $36$ with the site at an end and $36$ with it inside, and each gives at most one exchange. At most $18$ two-edge paths pass through it, and each gives at most two slides and an insertion, or else one deletion.
\par
\emph{Layers.} Take a sequence of legal descriptions leading from $G_0$ to $X$. Give a description level one if it shares no site with an earlier one. Otherwise its level is one more than the highest level of an earlier description that shares a site with it. Two descriptions on the same level have no common site. Sort the sequence by level, keeping the order within each level. This only swaps neighbours in the sequence that have no common site, so the sorted sequence is legal and still ends at $X$. It consists of layers. The descriptions in a layer are disjoint and all legal at the state where the layer starts. Each description after the first layer shares a site with one in the layer before.
\par
\emph{A weighted count.} Put $\gamma=1+\varepsilon/2$ and $x=\varepsilon/(252\gamma^4)$, so that $126x\gamma^4=\gamma-1$. Give a sequence of $s$ descriptions the weight $x^s$. For a state $Y$ and a set $A$ of sites, let $F_k(Y,A)$ be the total weight of the layered sequences from $Y$, each layer taken as a set, with at most $k$ layers in which every description of the first layer meets $A$. The empty sequence has weight one. We claim that $F_k(Y,A)\le\gamma^{|A|}$. This holds for $k=0$. A first layer $L$ occupies at most $4|L|$ sites, so by induction the layers after it contribute a factor of at most $\gamma^{4|L|}$. Send each description in $L$ to its first site in $A$, in some fixed order of $V$. No two go to the same site. Therefore
\[
 F_{k+1}(Y,A)\le\sum_L(x\gamma^4)^{|L|}\le(1+126x\gamma^4)^{|A|}=\gamma^{|A|}.
\]
In $G_0$ every site is full and there are no triangles, so only exchanges are legal. There are at most $18n$ of them, nine for each of the $2n$ middle edges. Let $Z_0(x)$ be the sum of $x^{s(X)}$ over the states that can be reached from $G_0$, where $s(X)$ is the least number of edits from $G_0$ to $X$. Each such state ends a layered sequence of $s(X)$ descriptions, and the layers determine where a sequence ends. Summing over the first layer and using the claim for the rest gives
\[
 Z_0(x)\le(1+x\gamma^4)^{18n}\le e^{\varepsilon n/14}.
\]
\par
\emph{All copies together.} Let $m$ be the number of copies and let $Z(x)$ be the sum of $x^{\kappa(X)}$ over the states with $\kappa$ finite. Assigning each state to a nearest copy gives $Z(x)\le mZ_0(x)$. Each copy contributes one to $Z=Z(1/\lambda)$, so $Z\ge m$. With $y=\lambda x$ we obtain
\[
 \mathbb E\,y^{\kappa}=\frac{Z(x)}{Z(1/\lambda)}\le e^{\varepsilon n/14}.
\]
Since $\gamma\le5/4$ and $252(5/4)^4e^{2/7}<819\le\varepsilon\lambda$, we have $\log y\ge2/7$. Jensen's inequality gives $\mathbb E\kappa\le(\varepsilon n/14)/\log y\le\varepsilon n/4$.
\par
\emph{Squares that survive.} In a copy each edge lies in two grid squares and each site in four. The state $X$ is reached from a nearest copy by $\kappa(X)$ edits, which delete at most $2\kappa(X)$ of its edges and so destroy at most $4\kappa(X)$ of its squares. A site on none of the surviving squares has lost all four of its own, and a square has four sites. At most $4\kappa(X)$ sites are lost in this way. Thus $N_4(X)\ge n-4\kappa(X)$, and taking expectations completes the proof.
\end{proof}

With $\varepsilon=1/2$, any $U/u\ge1638$ keeps at least half the sites on squares in expectation, at arbitrarily large sizes and with no entropy production. The other assumptions of Theorem \ref{thm:F} hold. The theorem therefore shows that, for any fixed $R$, these exchange rates cannot be determined by neighbourhoods of radius $R$ once $n$ is large. Corollary \ref{cor:balls} fails for the same rates. A site on a square has at most sixteen sites within two steps, so the mean count is at most $16+\varepsilon$, below the tree value of seventeen.

The example needs a large ratio $U/u$, and the constant $819$ is not sharp. It leaves open whether locality is needed when $U/u$ is close to one. The moves themselves are still local here. If any two disjoint edges of a regular graph may be switched, at rates within a fixed factor of one another, graphs of uniformly polynomial growth have vanishing probability in every stationary state, even when the rates depend on the whole graph [@thimoteo2026, Corollary 18].

# Further comparisons {#sec:related}

**The cost of sustaining order.** Some kinds of order are out of reach of detailed balance. @tasaki2020 proved that rotational symmetry stays unbroken at equilibrium, at any nonzero temperature, in a class of two-dimensional flocking models. Other work puts a price on a chosen state. When the undriven rates are known and obey detailed balance, @horowitz2017 [eqs. (11)--(13)] found the least entropy production needed to hold a prescribed distribution by adding driven transitions to the original ones. For an assembly in steady growth, @nguyen2016 [eq. (6)] bounded the driving force from below by a measure of how far the grown structures depart from their equilibrium distribution. Both results refer to a known equilibrium. Theorem F specifies neither an equilibrium nor the whole distribution. It starts from the expected density of one kind of site and holds for every admissible choice of rates.

**Bounds from currents.** Thermodynamic uncertainty relations bound the entropy production of a steady state from below using the mean and the variance of a current. @barato2015 derived the relation in special cases and checked others numerically, and @gingrich2016 proved it for currents observed over long times in Markov jump processes. Away from a steady state, @shiraishi2016 [eq. (10)] used the Schwarz inequality to bound the square of a heat current by the entropy production rate times a factor that depends on the model and the state. The estimate \eqref{eq:tv} is a step of the same kind. In each case the current is given. Here it has to be found from the structure of the graph.

**Local dynamics and detailed balance.** For dynamics on a fixed lattice, @maes2002 [Section 2.3] give conditions under which vanishing mean entropy production for a stationary measure and its time reversal implies generalised detailed balance. For spin-flip dynamics that need not be reversible, @kunsch1984 [Corollary 4.2] showed that if one translation-invariant stationary measure is Gibbs, then under his conditions all of them are, with the same potential. A variational principle of @jahnel2023 [Theorem 2.6] covers irreversible dynamics with a stationary Gibbs measure. Under regularity and irreducibility conditions on the rates, it shows that translation-invariant laws with no loss of relative entropy per site are Gibbs measures for the same specification. Künsch's result and this principle both start from a stationary Gibbs measure. When the stationary law is unknown, a product measure can serve as a reference if the drive is weak, as in the active exclusion process of @erignoux2021 [Section 3.2]. The drive in our model need not be weak.

@gopalakrishnan2026 [Section 4] argues that a jump process with local rates in detailed balance must have a local Hamiltonian, provided every state has positive weight and the dynamics inside a block with frozen surroundings is irreducible. Long-range conditional correlations in the steady state of such a process then require broken detailed balance.

**Markov chains that rewire graphs.** The exchange in our model is the local flip that @mahlmann2005 introduced for peer-to-peer networks. @feder2006 proved that the flip chain on regular graphs mixes rapidly, and @cooper2018 [Theorem 1.1] gave an explicit polynomial bound for a symmetric version on connected regular graphs of even degree at least four. Started from any connected $d$-regular graph, unbiased flips produce an expander, with high probability, within $O(n^2d^2\sqrt{\log n})$ steps if $d$ is at least of order $\log n$ [@allenzhu2016], and within $O(nd\log^2n)$ steps if $d$ is at least of order $\log^2n$ [@giakkoupis2022]. All of these results concern flips with no bias, and the two on expanders need degrees that grow with the size. The flip keeps the middle edge of a four-site path. On a bipartite input it joins two pairs of sites on the same side of the old partition. Slides and triangle toggles can also change the degrees. **Theorem F does not apply to the flip chain itself.** It requires slides and toggles to be available at rates bounded below, and the proof uses them, because a marker has two sites of degree two and a regular graph with $D\ge3$ has none. Whether a similar bound holds for exchanges alone is open.

Reversible rules are easy to come by. Edge switches can be given acceptance probabilities that put any chosen strictly positive law in detailed balance [@coolen2009], and local rewriting rules can be constructed for any assignment of energies to a finite set of connected patterns [@danos2015, Theorem 3.2]. Our question is which structures such laws can make common when the rates are bounded as in Section \ref{sec:model}.

Among the chains we found, switches that create triangles come closest to an apparent counterexample. @cooper2019 [Theorem 2] study one such chain on cubic graphs, their Chain II, and show that it holds between $0.09n$ and $0.63n$ triangles in the long run. In a companion chain that also keeps linearly many triangles when its two move probabilities are fixed, the probability of a particular triangle-breaking move is smaller than that of the move it undoes by a factor of order $n$ [@cooper2019, eq. (1) and Corollary 1]. A breaking move there recruits an edge from anywhere in the graph. No choice of clock gives every move and its reverse rates within fixed positive bounds. When each triangle instead carries a constant weight $\lambda>1$, @cooper2025 [Theorem 4.1] find a Poisson limit for the number of triangles. At fixed degree its mean stays bounded.

A bound like ours can also be obtained when the equilibrium distribution is known. Consider the switch chain of @tikhomirov2022 [Theorem 1.3] on simple $d$-regular bipartite graphs with $m$ sites on each side, for fixed $d\ge3$. It can switch two distant edges and is reversible for the uniform law. Its log-Sobolev inequality, together with a count of disjoint cycles, gives a lower bound proportional to $m$ on the flux discrepancy $J$ when a positive fraction of sites lie on short cycles in expectation. The clock matters here. This comparison uses their generator accelerated by a factor of $m$, and even then each individual switch has a rate that tends to zero. Section \ref{sec:switch} gives the written argument. In our model every legal edit has a fixed rate floor, and local exchanges may be biased.

**Counting short loops.** Short loops are rare in a typical sparse graph. In a uniformly chosen regular graph of fixed degree, the numbers of cycles of each fixed length have a Poisson limit [@mckay2004]. @collet2002 [Theorem 1.1] showed that a positive density of triangles lowers the logarithm of the number of regular graphs by a positive fraction, and @hoorn2022 [Theorem 1.1] found that fraction for graphs with at least a given proportion of the maximum number of triangles. For a sparse Erdős--Rényi graph, the probability that at least $k$ sites lie on triangles has logarithm $-\frac13k\log(k/3)+O(k)$ when $k$ is much larger than $\log n$ [@chakraborty2026, Theorem 1.8].

The work of @bordenave2015 [Theorem 1.2] gives the rarity of cycles a general form. For labelled graphs with $m/n\to d/2>0$, they subtract $m\log n$ from the logarithm of the number of graphs with $m$ edges approximating a prescribed distribution of rooted neighbourhoods, and normalise by $n$. The resulting limiting entropy is $-\infty$ if the distribution gives positive mass to rooted graphs containing a cycle.

Such counts limit what an energy can do. For regular graphs, if each switching changes the energy by a bounded amount, then at any fixed temperature graphs of uniformly polynomial growth have vanishing weight as $n$ grows [@thimoteo2026, Corollary 19 and Remark 20]. Studies of fixed-degree graphs with a weight on triangles, sampled by reversible edge swaps, found that the weight at the transition grows like $\log n$ in simulations [@foster2010; @lopez2021]. In a sparse exponential random graph with a reward $\beta\log n$ for each site on a triangle, the fraction of such sites tends to zero for $\beta<1/3$ and to one for $\beta>1/3$ [@chakraborty2026, Corollary 1.10].

**Changing networks and models of space.** Networks whose links change by local rules are widely studied as adaptive networks [@gross2008]. @davidsen2002 simulated a rule that introduces two acquaintances of a common site and occasionally replaces a site. Its stationary networks are strongly clustered. For networks whose sites add and cut links to approach a preferred degree, @bassler2015 [Section 2] report that detailed balance fails by comparing rates around closed loops of configurations. A test of that kind settles one specified rule. Theorem F covers a class of rules and gives a bound per site.

In quantum graphity, a model of emergent space, exchanges and other local moves act on a graph whose low-energy states are intended to resemble a lattice [@graphity2008]. In a related model of fluctuating geometry, @chen2013 [Fig. 10] found numerical evidence of a logarithmically growing entropy difference per site between two phases. They also found that introducing a long-range interaction could change that scaling. The evidence on fixed couplings is mixed. From simulations with up to $500$ sites, @trugenberger2017 argues that energy prevails at any finite coupling for a class of regular bipartite graphs with a finite density of squares. @kelly2021 [Fig. 13] fit a nonzero limiting critical temperature for cubic graphs. Both models restrict how short cycles may share edges. That excludes edits which we require to remain available, so Theorem F does not decide these cases.

**Scope of the search.** We searched the web, arXiv and journal pages up to 20 December 2026. We also screened the papers that Semantic Scholar and OpenAlex list as citing one of twenty closely related works, $778$ in all. These were judged by title and abstract, or by title alone for those without an abstract, and the nearest were opened. A separate search covered hydrodynamic limits of irreversible systems. We found no earlier statement of Theorem F. The search did not cover MathSciNet or zbMATH and did not go on to the papers citing those $778$. Citation indexes are incomplete for recent work. For @guo1988, @mahlmann2005, @feder2006, @diaconis1993, @mckay2004 and @giakkoupis2022 we read only the abstract. The role of @guo1988 is as described by @tanaka2012 and @sethuraman2026. Theorem and equation numbers in citations refer to the arXiv version where there is one.

# Comparison with the bipartite switch chain {#sec:switch}

**Written argument for a different process.** Fix $d\ge3$ and let $\mu$ be uniform on simple $d$-regular bipartite graphs on two labelled parts of size $m$. Disconnected graphs are included. Write $K$ for the generator of @tikhomirov2022. Each legal switch has rate $1/\binom{md}{2}$. For a law $\pi$ on these graphs write $J(\pi,K)$ for \eqref{eq:flux} with the switch rates. Detailed balance for $\mu$ gives, with $v=\sqrt{\pi/\mu}$,
\[
 \tfrac12\sum_{X\ne Y}\mu(X)K(X,Y)(v(X)-v(Y))^2=J(\pi,K).
\]
Their Theorem 1.3 applied to $v$ therefore yields
\[
 D_{\rm KL}(\pi\Vert\mu)
 =\sum_X\pi(X)\log\frac{\pi(X)}{\mu(X)}
 \le C_d m\log m\,J(\pi,K).
\]
For a law with zero weights take the limit from $(1-\varepsilon)\pi+\varepsilon\mu$, using continuity on the finite state space.

Suppose the expected fraction of vertices on cycles of length at most a fixed $h$ is at least $\rho>0$. With probability at least $\rho/2$ the fraction is at least $\rho/2$. Call this event $A$. We adapt the disjoint-cycle count of @bordenave2015 [Lemma 5.2]. In a graph in $A$, take a maximal family of vertex-disjoint short cycles. Every short cycle meets the family. Its vertices lie within $h$ steps of one of the chosen cycles, each of which covers at most $h(d+1)^h$ sites at that distance. Thus some length $\ell\le h$ occurs at least $k=\lceil\delta m\rceil$ times in the family, with $\delta>0$ depending only on $d,h,\rho$.

For each possible $\ell$ the number of graphs with these $k$ disjoint cycles is at most
\[
 \frac{(2m)^{\ell k}}{k!}\binom{4m^2}{dm-\ell k}.
\]
List the cycle vertices, divide out the order of the cycles, then choose the remaining edges. By Stirling's formula the logarithm of this bound is at most $(d-\delta)m\log m+O(m)$. Summing over the finitely many lengths leaves the same estimate.

For the denominator, divide each side into $d$ equal blocks and choose a perfect matching independently for each pair of opposite blocks. If $d$ divides $m$, this gives $((m/d)!)^{d^2}$ distinct graphs. Otherwise reserve $d+(m\bmod d)$ vertices on each side for a fixed regular component of degree $d$ and apply the construction to the rest. The logarithm of the total count is at least $dm\log m-O_d(m)$.

Consequently $\log(1/\mu(A))\ge\delta m\log m-O(m)$. Grouping the terms in relative entropy according to $A$ and its complement gives
\[
 D_{\rm KL}(\pi\Vert\mu)\ge \pi(A)\log(1/\mu(A))-\log 2 .
\]
The log-Sobolev inequality now gives $J(\pi,mK)=mJ(\pi,K)\ge b m$ for some fixed $b>0$ and all sufficiently large $m$. The factor $m$ comes from the clock. A modified inequality with a constant of order $m$ is also known for this chain [@tikhomirov2024, Theorem 1.3]. There the entropy production takes the place of $J$. We use the earlier inequality because the comparison here concerns $J$. The calculation uses a known reversible law at the very first equality. The proof of Theorem F instead compares the two journeys out of each input.

The flux inequality of @thimoteo2026 [Lemma 5] needs no reversible law. It may lead to a more direct bound for nonlocal switches, including irreversible ones. We have not worked this out.

# Reproduction and scope of the proof {#sec:reproduction}

The Lean 4 proofs use the namespace `PhysicsLab.Repair`. The following list identifies the declarations that support each part of the argument.

\begingroup
\raggedright

* **Finite statements.** Theorem \ref{thm:F} is `theorem_f` in `TheoremF.lean`. The unconditional infinite-production criterion is in `entropy_production`. Corollary \ref{cor:balls} is `ball_flux` in `BallFlux.lean`.
* **Routes.** The exit bound is `graph_exit_bound`. Lemma \ref{lem:route} and \eqref{eq:tv} use `path_flux`. The two journeys use `rail_transport`, `tether_separation` and `transport_views`. Lemma \ref{lem:cancel} uses `central_rates` and `route_odds`.
* **Markers.** The pair count and the two multiplicity bounds use `marker_pair_count`, `rail_multiplicities` and `marker_routes`. The existence of a positive uniform constant in Proposition \ref{prop:markers} is `marker_flux`.
* **Patches.** The cycle count and the density implication use `cycle_cover` and `eligible_density`. Lemma \ref{lem:build} uses `patch_minimum`, `advance_attachment`, `patch_line` and `patch_marker`. The route length and counts are `short_marker` and `patch_multiplicities`. The last reduction is `eligible_flux`.

\endgroup

**Written arguments outside those statements.** The proof here makes particular choices of constants in \eqref{eq:markers}, \eqref{eq:radius} and \eqref{eq:final}. Lean verifies that suitable constants exist. The numerical illustrations, the interpretation of the tree recurrence, the limiting and clock arguments in Section \ref{sec:limits}, the example of nonlocal rates in Section \ref{sec:nonlocal} with Proposition \ref{prop:nonlocal}, and the comparison in Section \ref{sec:switch} are also written arguments.

The proofs are available at <https://github.com/bsd-developer/rewiring-entropy-lean>. Commit `a494f1a5` contains all the listed declarations, in the folder `PhysicsLab/Repair`. To check them, run `lake exe cache get`, `lake build` and `lake env lean Audit.lean` from the root of that repository. The Lean version and all dependencies are pinned. The last command fails if a listed theorem is missing or uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The identification of the mathematical channels with any physical system lies outside these checks.

# References {.unnumbered}

\raggedright
