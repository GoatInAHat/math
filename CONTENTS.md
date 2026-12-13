# Mathematics manuscript collection

**1 manuscript covering 1 result family (100% of top-line unconditional metric theorems formalized in Lean 4.35.0).**

## Manuscript map

<a id="family-001"></a>
<table>
<thead><tr><th>Result</th></tr></thead>
<tbody><tr>
<td>

**001. Exact Zhou-copositive metric bounds for Möbius ladders, odd prisms, bridge-glued spindles, and sparse circulants.** Proves unconditional metric upper bounds under Zhou's quadratic copositive mass constraint $cJ - 2d \in \mathcal{COP}_n$ (using triangle inequalities and elementary copositivity tests alone, with no $\mathrm{CAT}(0)$ assumption) for every even Möbius ladder $M_{4k}$ ($6k-2$), every odd prism $C_{2k+1}\square K_2$ ($6k+1$), every bridge-glued $K_{2k}^-$ spindle ($2k^2$, specializing to the Moser spindle at $k=2$), circulant $C_9(1,2)$ ($27/2 > \mathrm{MaxCut}=12$, matching $L_3$), and circulant $C_8(1,2)$ ($12$). Eliminates the $\frac{1}{W-4}$ slack of Wang–Cao–Li–Gao Theorem 26 (arXiv:2611.37796v1) on $M_{4k}$ and $C_{2k+1}\square K_2$, resolving their Conjecture 39 at unit weights for both infinite cubic families (conditional on Zhou, arXiv:2610.34273v3). ([Lean](lean/docs/001.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Exact Zhou-Copositive Metric Bounds for Möbius Ladders, Odd Prisms, Bridge-Glued Spindles, and Sparse Circulants](preprints/Exact-asymptotic-rank-of-Mobius-ladders-odd-prisms-and-bridge-spindles-December-13-2026/paper.pdf) · [README](preprints/Exact-asymptotic-rank-of-Mobius-ladders-odd-prisms-and-bridge-spindles-December-13-2026/README.md) · [LaTeX](preprints/Exact-asymptotic-rank-of-Mobius-ladders-odd-prisms-and-bridge-spindles-December-13-2026/build/main.tex)

Full self-contained proofs of all six unconditional metric bounds over arbitrary linearly ordered fields, including the inductive pairing lemma, matching cut/three-block lower bounds, complete bibliography, and Lean 4.35.0 verification notes.

</td>
</tr></tbody>
</table>

See [`notes/README.md`](notes/README.md) for verified working notes and partial progress (icosahedron $\mathrm{CAT}(0)$ gap $< 20.46$ and alternative odd-cycle Ptolemy certificates).
