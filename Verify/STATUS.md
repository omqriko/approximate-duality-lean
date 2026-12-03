> **Note (standalone repository).** This log was kept in the original working copy. Rows for
> `NearDuality.lean`, `SumInequality.lean`, `Sanity.lean` and other earlier drafts refer to files
> that are not in this repository. Build notes that mention `pfr-win` describe that working copy.
> Here the whole project is built with `lake build Verify` (see `README.md`).

# Verification status

| File | Lemma | Status | Notes |
|---|---|---|---|
| NearDuality.lean | `step5` | proved | Compiles (2026-12-03). Axioms: `propext, Classical.choice, Quot.sound`. Pure inequality bookkeeping; information-theoretic inputs are hypotheses. |
| NearDuality.lean | `transition_v` | proved | Same. Axioms: `propext, Classical.choice, Quot.sound`. |
| NearDuality.lean | others | compiled | Not individually axiom-checked yet. 7 unused-variable warnings (`hk`, `hD`, `hx0`, `hx1`, `hm`): those hypotheses are unnecessary. |
| SumInequality.lean | `SumInequality.s_le_e` | proved | `s(X,Y) ≤ e(X+Y)` for independent X, Y on finite G, K' an independent copy of X+Y. Axioms: `propext, Classical.choice, Quot.sound`. |

## Notes on `s_le_e`
- **Source not checked:** `papers/sharp-entropy.pdf` is not in the repo (only
  `approximate-duality.pdf`, which does not contain the paragraph). The statement was taken
  from the task prompt.
- The draft's "adding independent noise only shrinks the entropy gain" inequality is PFR's
  `kaimanovich_vershik` (`PFR/ForMathlib/Entropy/RuzsaDist.lean`). It was not re-proved.
- The proof needs two applications: to `(A, B, C+D)` and to `(D, C, B)`, with A, C ~ X and
  B, D ~ Y all independent (built with `independent_copies4_nondep`). Result:
  `H(K+K') ≤ 3H(K) − H(X) − H(Y)`.
- Hypotheses: only `K' ⊥ X+Y` and `K' ~ X+Y` are needed (not `K' ⊥ (X,Y)`).
  The `F₂`-module structure and the measurability of K' are unused (linter warnings); the
  result holds in any finite abelian group.

# approximate-duality.pdf (target: Theorem 1)

See `Verify/Duality/Blueprint.md` for the full dependency list.

| File | Item | Status | Notes |
|---|---|---|---|
| Duality/Cited.lean | `Duality.Cited.liao_entropic_pfr` | proved | Was an axiom; now proved from PFR `entropic_PFR_conjecture_improv` (η = 1/8). Same statement. Axioms: `propext, Classical.choice, Quot.sound`. |
| Duality/Main.lean | `Duality.MainTheorem : Prop` | statement only | Theorem 1, p. 1. Approved by user (uses log(1/β), matching the paper). |
| Duality/Ineq1.lean | `Duality.ineq1` | proved | Inequality (1), p. 1, in nats. Derived directly from Liao via `ent_of_proj_le` and `diff_ent_le_rdist`; the boxed specialization 1.1 is not needed. Axioms: standard three. |
| Duality/Ineq1.lean | `Duality.g_eq_entropy_add` | proved | `g(Z) = d[Z # Z] = H(Z+Z') − H(Z)` for an independent copy. Axioms: standard three. |
| Duality/Lemma2.lean | `Duality.lemma2` | proved | Lemma 2, p. 2. Per pair via PFR `ent_bsg` (it equals the paper's bound `2I + H(Z) − H(U|Z)`), then reindexing. Holds for any probability measure, which covers the paper's conditioned-history remark. `t ≥ 1` is unused. Axioms: standard three. |
| Duality/KL.lean | `entropy_add_KLDiv_ge_minEntropy` (K1), `KLDiv_map_le` (K2), `sum_KLDiv_marginals_le` (K3), `sum_cond_KLDiv` (K4) | proved | KL facts in the proof of Theorem 5, p. 5. Each needs the support hypothesis `supp M ⊆ supp Q` (PFR's KL is real-valued). Axioms: standard three. Lint: `[Fintype]` could be `[Finite]` (style only). |
| Duality/Fresh.lean | `roundRecord`, `measure_roundRecord`, `identDistrib_cond_roundRecord` | proved | prop4-rigorous.md §1. Conditioning on a record value (c, y) with fresh ξ ⊥ V gives V the same law as conditioning on Θ(c,V) = y. Axioms: standard three. |
| Duality/Transfer.lean | `Duality.transfer_ineq` | proved | Lemma 3 proof, p. 3: H(π_W(U+V)) ≤ H(U+V) − H(V) + I(U;V) + H(π_W V). Also a global `DiscreteMeasurableSpace (G ⧸ H)` instance. Axioms: standard three. |
| Duality/Lemma3.lean | `hseq_succ`, `sum_Jseq_le`, `exists_good_index`, `obsEnt_eq_sum`, `Gbar_le`, `DimAvg_le`, `RAvg_le` | proved | Recursion h_{m+1} = h_m − J_m; Σ J ≤ h; i < 1200 with J_i + J_{i+1} ≤ 2h/1200; 𝔼 H(obs) = Σ_{j≤i} h_j; Lemma 2 given a history (≤ 3J_i); dim bound; fresh-sum transfer. |
| Duality/Lemma3.lean | `Duality.lemma3_law` | proved (law level) | Lemma 3, p. 3, for the tuple's law on Gᵗ, with record quantities written as averages over fixed coefficients (p. 2 convention). The conclusions are 𝔼 H(obs) ≤ 1200h, 𝔼 dim W·log 2 ≤ (21/20)h and 𝔼_a H(π_W S_a | F) ≤ h/20, all in nats. Axioms: standard three. Still to do: the Ω-level record bridge using Fresh.lean. |
| Duality/Bridge.lean | `Duality.lemmaA` | proved | prop4-rigorous.md §2, Lemma A, as a standalone data-processing identity. If ξ ⊥ X under ν and the observation sees X only through φ(X), then I(X ; (ξ, Θ(ξ, φX))) = I(φX ; (ξ, Θ(ξ, φX))). It holds for any probability ν, including μ[|F^{<j}=f]. Axioms: standard three. |
| Duality/Bridge.lean | `Duality.lemma3_record` | proved | Lemma 3 for a real random record on any probability space. There is i < 1200 such that, for every fresh uniform ξ = (c₁..c_{i+1}, b) independent of V, the record F = (ξ, S_{c}(V)) and W = wRec(F) satisfy I(V;F) ≤ 1200h, 𝔼 dim W·log 2 ≤ (21/20)h and 𝔼_a H(π_W S_a | F) ≤ h/20. The proof turns lemma3_law into these statements via Fresh.lean. Axioms: standard three. |
| Duality/Prop4.lean | `Duality.RecData.step` | proved | One round of prop4-rigorous.md §3. Each past value f gets a fresh uniform Key(i_f), on the space Ω × Π_f Key(i_f) with law μ ⊗ uniform. Lemma 3 is applied to the law of π_{w(f)}X given f. The new W is the inverse image (dim adds, `finrank_comap_Lπ`). The chain rule and Lemma A give I' ≤ I + 1200r, then dim' ≤ dim + (21/20)r and r' ≤ r/20. Axioms: standard three. |
| Duality/Prop4.lean | `Duality.prop4` | proved | Proposition 4, p. 4, for every k ≥ 0 (the paper says k ≥ 1). There is a probability space with X ∼ P, a finite record F and w(F) satisfying I(X;F) ≤ (24000/19)h, 𝔼 dim W·log 2 ≤ (21/19)h and H(π_W Xᵢ | F) ≤ 2·20^{-k}h. Here h = `hseq P 0` = 𝔼_a H(S_a), in nats, and H(π_W·|F) is taken value by value (md §1). The statement asserts only the joint law of (X, F), which is all Theorem 5 uses; the construction is round-based with fresh randomness. Axioms: standard three. |
| Duality/HleD.lean | `Duality.h_le_D` (and `h_le_D_of_ne_zero`) | proved | "Initial entropy of a tuple with a prescribed sum", p. 4. For R = P^{⊗t} conditioned on Σxᵢ = z with z most likely, h(R) = 𝔼_a H(S_a) ≤ D = −log P^{∗t}(z) (nats). It holds for every z with P^{∗t}(z) > 0. U and V are masked tuples, with Gibbs via KLDiv; D = KL(R‖P^{⊗t}) is the likelihood ratio; H(S_a) ≤ I(U;V) because S_a is a function of U and a.s. of V. Axioms: standard three. |
| Duality/Thm5.lean | `Duality.theorem5 : Theorem5` | proved | Theorem 5, p. 5 (statement approved). Per record value: K1 + K2 per coordinate, then K3, give tλ(n − dim W_f)log 2 ≤ Σᵢ H(π_W R_{i,f}) + KL(R_f‖P^{⊗t}). Averaging with K4 (𝔼_f KL = D + I) and applying Prop 4 and h ≤ D gives tλ(n log 2 − (21/19)D) ≤ 2t·20^{-k}D + (1 + 24000/19)D for every k. Then k → ∞ (`le_of_forall_pow`), and tλ ≥ 10000 gives D ≥ (3/4)n log 2. Axioms: standard three. |
| Duality/Sec67.lean | `RestrictionLemma`, `DimensionBound` (+ `DimensionBound'`), `BasisStopping`, `StoppingSmallLoss` | statements approved | §6–7 statements with quotes. |
| Duality/Restriction.lean | `restrictionLemma : RestrictionLemma` | proved | (a) Greedy loop replaced by strong induction on the remaining rows R, with the invariant Pr[R] > γ/8 and 𝔼[(s − γ^{6/5})1_R] ≥ (γ/8)(1 − γ^{6/5}). `greedy_step` covers the maximizer and the two comparisons. `rho_le`: (7γ/8)/(1 − γ/8) ≥ γ^{6/5}, via 8a − a⁶ ≤ 7. Axioms: standard three. |
| Duality/DimBound.lean | `dimensionBound : DimensionBound` | proved | (b) Two even-power Jensen steps (`jensen_two_rounds`), Walsh orthogonality/Parseval + Cauchy–Schwarz (`walsh_bound`), atoms ≤ 2^{−3d/4} from `theorem5`, then log₂. Axioms: standard three. |
| Duality/Basis.lean | `basisStopping : BasisStopping` | proved | (c) Rows lie in the span of N + 2 vectors (`signBit_mem_span`). Markov on rows, a basis of the retained rows (`exists_linearIndependent'`), union bound on columns. Axioms: standard three. |
| Duality/Sec67b.lean | `ZeroDimStopping`, `PartitionCell`, `PartitionCost`, `StageInv`/`OneStage`, `CostSum`, `StageCost`, `BasisStopCost` | statements approved | §6–7 statements with quotes. |
| Duality/Stopping.lean | `zeroDimStopping`, `partitionCell`, `partitionCost`, `stageCost`, `costSum`, `basisStopCost` | proved | `zeroDimStopping` is `partitionCell` with N = 0 (2^{−3} = 1/8). `basisStopCost` uses 1 − γ ≤ L ln 2, −ln(1 − x) ≤ x/(1 − x) and `basisStopping`. Axioms: standard three. |
| Duality/Stage.lean | `oneStage : OneStage` | proved | Row restriction, coordinates of u − x₀ in a basis of V, column restriction on ṽ = (v·b_j)_j, coordinates in a basis of W, row map = matrix of the c_j applied to ũ. Anticoncentration transfers to Theorem 5's hypothesis (`thm5Hyp_of_anti`, using dim of a comap ≤ dim U + dim ker). `dimensionBound` with t = 2⌈5000/λ⌉ gives 2d ≤ N. Axioms: standard three. |
| Duality/MainProof.lean | `main : MainTheorem` | proved | C = 500000. Sign bit b₀ for sign(b); stage-0 invariant with id maps; strong induction on N with cost ≤ 40031 Σ_{j<i} √(⌊n/2^j⌋ L_j); stopping cases in order N = 0, NL < 1/100, λ > 1/2; `costSum` with 1/(1 − √(18/25)) ≤ 7. β = 1 is the basis case at stage 0 (L = 0, zero loss). Axioms: standard three. |
| Duality/Main.lean | (import line only) | changed | `import Mathlib` replaced by the six Mathlib modules it uses, because full Mathlib clashes with PFR (`Measure.support`). Statement text unchanged. |
| Duality/Sanity.lean | `bias_eq_integral`, `uniform_corollary` | proved | bias P Q = 𝔼_{P⊗Q}(−1)^{x·y}; uniform-set form of Theorem 1 (A′ ⊆ A, B′ ⊆ B, a·b constant, relative sizes ≥ 2^{−C√(n log₂(1/ε))}), from `main` with uniform PMFs. Axioms: standard three. |

Build note: `lakefile.toml` now has `[[lean_lib]] name = "Verify"` with `globs = ["Verify.+"]` (not a default target), so `lake build Verify` builds every file, and
`Verify/` files can import each other. Build them with `lake build Verify.Duality.<File>`.
