# Strategic Trajectory & Frontier Roadmap (December 2026)

## Why This Moment Matters

Between October 26 and December 12, 2026, a single structural theme produced a phase transition across three historically separate disciplines:

1. **Asymptotic Spectral Geometry of Tensors → Complexity & Combinatorics**
   (OpenAI Nov 24 *Euclidean geometry in the asymptotic spectrum of tensors*; Zhou `arXiv:2610.34273v3`, `arXiv:2611.38525v3`; Anand `arXiv:2611.36285v1`; Wang–Cao–Li–Gao `arXiv:2611.37796v1`; Hexagon `2612.00226v4`; Bronder `arXiv:2612.10117v1`):
   Placing tensor legs in a metric space turns algebraic rank and circuit complexity into metric optimization under Zhou's copositive mass constraint $J - 2P \in \mathcal{COP}_n$ and $\mathrm{CAT}(0)$ nonpositive curvature. That yielded $\omega = 9/4$, $VP \neq VNP$, exponential sunflowers, and exact asymptotic ranks for complete graphs, odd cycles, Petersen, and—via our Family 002—all Möbius ladders, all prism graphs, all bridge-glued $K_{2k}^-$ spindles, and sparse super-MaxCut circulants ($C_9(1,2) \to 27/2$).

2. **Arithmetic Tensor Geometry & "The Right Definition" → Number Theory**
   (Alpöge + Claude Nov 20 & Dec 7; OpenAI Dec 11–12 *Arithmetic tensor geometry*, *Adelic comparison*, *ERH*, *Schanuel*, *abc*, *Vojta*, *Zilber–Pink*):
   Extending spectral tensor functionals to simultaneous archimedean + non-archimedean ($p$-adic) error metrics—or discovering the right intrinsic definition ("absolute shtuki")—collapses entire families of conjectures simultaneously. Equally important is the meta-lesson from Nov 20 (17.4M-line Lean proof) → Dec 7 (8-conjecture collapse): *finding the right intrinsic object beats scaling brute-force search inside legacy definitions.*

3. **Background-Independent Causal Geometry → Physics & Neural Representations**
   (Chandrasekaran `arXiv:2611.34924v4`, Dec 9; plus our Family 001):
   In quantum gravity, abandoning a flat ambient background grid for intrinsic intersecting null cones lets focusing curvature act as a UV cutoff, collapsing flat-background Type III algebras into finite-dimensional Type I Hilbert spaces. In neural representation theory, flat ambient Euclidean embeddings $\mathbb{R}^d$ and $O(L^2)$ attention play the exact role of a smuggled flat background—yet OpenAI's quadrilateral rigidity (§4, Nov 24) proves that symmetric Strassen spectral spaces cannot simultaneously be positively curved and smooth non-Riemannian Finsler. Directed predictive operators instead require intrinsic causal/directed metric geometry (Family 001's exact minimax repair certificate $\epsilon_*$, cycle circulation, and multiscale metric-cover operators).

---

## Live Frontier Map (What Remains Wide Open as of December 12, 2026)

Drawing directly from Zhou (`arXiv:2611.38525v3`, Section 8, Dec 7, 2026) and Hexagon (`2612.00226v4`, Dec 11, 2026), the highest-leverage open targets are **structural**, not merely small-graph case studies:

### Tier 1 — Immediate High-Profile Pure-Math Targets (Wave 2)
1. **Icosahedron ($n=12$, 30 edges, $\mathrm{MaxCut}=20$, $L_3 = 81/4$, Zhou metric $U_{\mathrm{CP}}^\Delta = 21$ — Wave 2A Breakthrough!):**
   - **Proved in Lean 4.35.0 (Family 004, `IcosahedronCAT0.lean`):** $U_{\mathrm{CAT}}(\text{Icosa}) \le 2097/100 = 20.97 < 21$ unconditionally without symmetry assumptions, strictly separating $\mathrm{CAT}(0)$ from Zhou's triangle-copositive bound!
   - **Local rigidity proved (`experiments/icosahedron/tangent.py`):** No $\mathrm{CAT}(0)$-copositive metric within $\ell_\infty$-distance $1/1220$ of any optimal 3-block $(9,9,9)$ table beats $81/4$, and 100+ numerical searches found no strict witness. Closing the global gap $[20.25, 20.97]$ down to $81/4$ remains the next global-certificate push.
2. **Zhou Problem 8.2 (Does $L_3(W) = \Gamma_{\mathbb{F}}(W)$ always hold, or can a $k \ge 4$ compatible spectral point beat all 3-block flattenings?):**
   Wang et al. (§9.2) already separated Ptolemy+copositivity from $L_3$ on 6 points ($672921/3692 > 729/4$). The central open question of graph-tensor complexity is whether a *genuine* spectral point realizes such a separation—or whether a structural collapse theorem forces $\Gamma_{\mathbb{F}}(W) = L_3(W)$ universally.
3. **Zhou Problem 8.3 & Hexagon's Open Strassen 3-Tensor Disk ($4/5 < a^2 + b^2 \le 1$ — Wave 2B Exact Barrier):**
   - **Wave 2B established an exact geometric barrier:** For any Euclidean triangle with perimeter $S = a+b+c$, the Fermat–Weber value satisfies $\mathrm{FW} \le S/\sqrt{3}$ (equality iff equilateral), capping all flat spectral configurations at $2/\sqrt{3} \approx 1.15470$. By Reshetnyak majorization, every $\mathrm{CAT}(0)$ spectral point has capacity $\le S/\sqrt{3}$, which already beats $10161/8503 \approx 1.19499$ whenever $S < 2.0698$.
   - **Structural implication:** The entire open window $[1.15470, 1.19499]$ is decided strictly on $2.0698 < S \le 9/4$ and strictly *off* the Euclidean face — by curvature that the 3-point distance matrix alone cannot see. Moving either bound requires genuinely non-flat spectral lower-bound constructions or multi-point curvature constraints beyond the 3-point distance matrix.
4. **Zhou Problem 8.1 (Spectral SPN Conjecture for $k \ge 8$) & Problem 8.4 (Circuit Exponents $\gamma_k(\mathbb{F})$ & Clique-Coefficient Tensors):**
   The direct bridge from asymptotic spectral tensor geometry to superlinear Boolean circuit lower bounds.

### Tier 2 — Bridging Spectral Geometry to Post-Transformer AI & Automated Definition Discovery
1. **Directed / Causal Spectral Complexity:** Extend spectral price functionals beyond symmetric shared-index categories to directed causal tensor networks (autoregressive inference), unifying Family 001's minimax repair $\epsilon_*$, cycle-circulation obstructions, and certified multiscale metric-cover operators ($O(L(R/r)^m)$ with output error $\le V(e^{2r/\tau}-1)$).
2. **Intrinsic Dimension & Predictive-Information Scaling:** Empirical log-vs-power-law ($\frac{K}{2}\log L$ vs. Hilberg $L^\beta$) tests across math, code, and narrative to separate domains that admit finite-dimensional causal-state manifolds (and sub-quadratic metric inference) from power-law domains that require structural/episodic factorization.
3. **Formal Definition Discovery (Bilevel MDL Compression):** Benchmark and formalize when interface mining + e-graph anti-unification + held-out proof compression + $\delta$-inlining stability uniquely recovers a hidden canonical definition—mechanizing the Nov 20 → Dec 7 phase transition.
