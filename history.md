# History

For any withdrawn, demoted, or superseded materials, entries below explain what changed and why.

## December 13, 2026

**Editorial Cleanup & Full Preprint Upgrade**

Following an independent audit of repository quality and novelty:
- **Upgraded Family 001 preprint** ([PDF](preprints/Exact-asymptotic-rank-of-Mobius-ladders-odd-prisms-and-bridge-spindles-December-13-2026/paper.pdf)): Replaced the 1-page summary with a complete, self-contained AMSart manuscript containing full proofs, explicit framing around Wang, Cao, Li, and Gao Theorem 26 and Conjecture 39 (arXiv:2611.37796v1) and Zhou (arXiv:2610.34273v3), a complete bibliography, and explicit AI-collaboration disclosure.
- **Removed inflated textbook material and hollow challenge stubs from public `main`:** Removed `DirectedMetricRepair.lean`, `MetricRoutingDuality.lean`, `CausalCollapse.lean`, and `Challenges/IntrinsicInferenceGeometry.lean` (and their 1-page preprint stub). Those files formalized standard shortest-path potentials, weak multicommodity-flow LP duality, combinatorial Hodge/curl identities, and near-tautological challenge statements; presenting them under grand names alongside our genuinely new graph-tensor family diluted the repository.
- **Demoted partial progress to `notes/`:** Moved the icosahedron $\mathrm{CAT}(0)$ partial bounds ($20.97$ in Lean; $< 20.46$ exact Python certificate; local rigidity at $81/4$) and alternative odd-cycle Ptolemy certificates ($C_7..C_{15}$, already solved by Wang et al. Nov 27) out of `preprints/` into [`notes/README.md`](notes/README.md) and `lean/MathFrontier/Notes/`.

## December 12, 2026

**Initial Release**
- Proved and formalized in zero-dependency Lean 4.35.0 the exact Zhou-copositive bounds for even Möbius ladders $M_{4k}$, odd prisms $C_{2k+1}\square K_2$, bridge-glued $K_{2k}^-$ spindles (Moser spindle at $k=2$), $C_9(1,2)$, and $C_8(1,2)$.
