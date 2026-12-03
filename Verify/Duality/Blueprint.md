# Blueprint: `papers/approximate-duality.pdf`

"Approximate duality via random partial sums", research draft, 3 December 2026, 8 pages.
Main theorem: **Theorem 1** (p. 1). Statement in `Main.lean`. Cited input in `Cited.lean`.

Effort: **S** small (a day or less), **M** medium (several days), **L** large (a week or more).
Label "new" means proved in this paper.


## Progress (2026-12-03)
| # | Lean | Status |
|---|---|---|
| C1 | `Duality.Cited.liao_entropic_pfr` (Cited.lean) | **proved** from PFR `entropic_PFR_conjecture_improv`; no cited axioms remain |
| 1.1 | — | **not needed**: (1) is derived directly from C1 (see Ineq1.lean) |
| 1.2 | `Duality.ineq1`, `Duality.g_eq_entropy_add` (Ineq1.lean) | **proved** (nats: `dim W · log 2`) |
| L2 | `Duality.lemma2` (Lemma2.lean) | **proved**, via PFR `ent_bsg` |
| L2′ | covered by `lemma2` | stated for any probability measure μ, so it applies to μ conditioned on a history |
| T5a (K1) | `Duality.entropy_add_KLDiv_ge_minEntropy` (KL.lean) | **proved** |
| T5a (K2) | `Duality.KLDiv_map_le` | **proved** (any map, not only projections) |
| T5a (K3) | `Duality.sum_KLDiv_marginals_le` | **proved** (identity and inequality) |
| T5a (K4) | `Duality.sum_cond_KLDiv` | **proved** |
| L3, P4, L4, T5, §6–7 | — | not started (P4 on hold per user) |

## 0. Conventions (p. 1–2) — definitions, no proof
- `E*`, quotient map `π_W`, Shannon entropy `H` **in bits**, min-entropy
  `H∞(P) = −log max P`, `g(Z) = H(Z+Z′) − H(Z)`, `d(P,Q)`, `D_KL`, `P^{*t}`, `P^{⊗t}`.
- Partial sums `S_a = Σ aᵢXᵢ` (a ∈ F₂ᵗ), `h = 𝔼_a H(S_a)`, `J = 𝔼_{a,b} I(S_a;S_b)`. Here `a, b`
  are fixed inside H and I, then averaged (p. 2).
- PFR: `entropy`, `condEntropy`, `mutualInfo`, `rdist`, `KLDiv` (`PFR/Kullback.lean`).
  **Units:** PFR uses nats. Every bound that mixes entropy with `dim W` or with `n` needs a
  `log 2` factor. Min-entropy, quotient entropy and the "random quotient" convention are not
  in PFR and must be defined.

## Dependency order

| # | Result | Page | Uses | New / cited | Effort |
|---|---|---|---|---|---|
| C1 | Liao: `d(P,U_W)+d(Q,U_W) ≤ 10 d(P,Q)` for some W | 1 | — | **cited** [L, Conj. 3 & Thm 4, p. 2] | axiom (PFR proves it) |
| 1.1 | Specialization: `2H(π_W Z)+dim W−H(Z) ≤ 10 g(Z)` (boxed, labelled "Cited result") | 1 | C1, `H(Z+U_W)=H(π_W Z)+dim W` | new (derived from C1) | M |
| 1.2 | Ineq. (1): `H(π_W Z) ≤ 10g(Z)`, `dim W ≤ H(Z)+10g(Z)` | 1 | 1.1, `H(Z) ≤ H(π_W Z)+dim W` | new | S |
| L2 | Lemma 2 (conditional doubling): `𝔼_{a,b}𝔼_{z∼S_a} g(L(S_b∣S_a=z)) ≤ 3J` | 2 | entropy basics, conditionally independent copies, coefficient symmetry | new | M–L |
| L2′ | Remark: Lemma 2 holds for a tuple conditioned on a history | 2 | L2 | new | S if L2 is stated for an arbitrary joint law |
| L3 | Lemma 3: record F, F-measurable W with `I(X;F) ≤ 1200h`, `𝔼 dim W ≤ (21/20)h`, `𝔼_a H(π_W S_a∣F) ≤ h/20` | 3 | L2′, (1) | new | L |
| L3a | — `h_{i+1} = h_i − J_i`, `Σ J_i ≤ h`, choice of `i < 1200`, `I(X;G) = Σ_{j≤i} h_j` | 3 | chain rules | new | M |
| L3b | — "Transferring the bound to a fresh sum" | 3 | data processing, translation | new | M |
| P4 | Proposition 4: for every k ≥ 1, (2) `I(X;F) ≤ (24000/19)h`, `𝔼 dim W ≤ (21/19)h`; (3) `H(π_W Xᵢ∣F) ≤ 2·20⁻ᵏh` | 4 | L3 iterated in quotients, chain rule for I | new | **L** (hardest modelling step) |
| L4 | "Initial entropy of a tuple with a prescribed sum": `D_KL(R‖P^{⊗t}) = D`, `h ≤ D` | 4 | KL chain rule, data processing | new | M |
| T5 | Theorem 5: if `H∞(π_V P) ≥ λ(n − dim V)` ∀V ≤ E (0<λ≤1), then `H∞(P^{*t}) ≥ 3n/4` for t ≥ 10000/λ | 5 | P4, L4, KL facts below | new | L |
| T5a | — `H(M)+D_KL(M‖Q) ≥ H∞(Q)`; KL contracts under projection; `Σᵢ D(R_{i,f}‖P) ≤ D(R_f‖P^{⊗t})`; `𝔼_f D(R_f‖P^{⊗t}) = D + I(X;F)` | 5 | KL | new (standard facts) | M |
| T5b | — final arithmetic, `k → ∞`, denominator ≤ 4/3 | 5 | — | new | S |
| S6a | §6 "One restriction" (rows): greedy affine classes, class mass `≥ (γ/8)2^{−λN}`, in-class bound `Pr[u(X)−x ∈ z+W ∣ class] ≤ 2^{−λ(dim V−dim W)}`, `(γ−γ/8)/(1−γ/8) ≥ γ^{6/5}` | 6 | — | new | M–L |
| S6b | §6 "Restricting the columns": same as S6a with rows and columns swapped; quotient to `W*` keeps min-entropy bounds; new bias `≥ γ^{36/25}` | 6 | S6a | new | M |
| S6c | §6 "Bounding the remaining dimension": Jensen twice, Walsh bound `Σ P^{*t}(a)Q^{*t}(c)(−1)^{c(a)} ≤ 2^{−d/4}`, `d ≤ N/2` | 7 | T5, S6b | new | M |
| S7a | §7 case N = 0: a positive cell of mass ≥ 1/8 | 7 | — | new | S |
| S7b | §7 case N ≥ 1, NL < 1/100: binary rank ≤ N+2, Markov, basis rows, loss `O(√(NL))` | 7 | — | new | M |
| S7c | §7 case NL ≥ 1/100, λ > 1/2: cell of mass ≥ `2^{−2N−3}`, cost `O(√(NL))` | 7 | — | new | S |
| S7d | §7 total loss: `N_i ≤ n2⁻ⁱ`, `L_i = (36/25)ⁱ log(1/β)`, geometric series | 7 | S6*, S7a–c | new | M |
| T1 | **Theorem 1** (main) | 1, proof 6–7 | S6a–c, S7a–d | new | L (overall) |
| Cor | [BZ] Conjecture 1.1 for uniform laws on A, B, "up to log bases" | 1 | T1 | new | S |
| S8 | §8 sharpness for constant bias (fixed-weight example) | 8 | — | new (proves a [BZ] example) | M; not needed for T1 |

Critical path: C1 → 1.1 → 1.2 → L2 → L3 → P4 → (L4) → T5 → S6c → S7d → T1.

## Flags: vague or under-specified
1. **Unnamed constants.** T1's "absolute C" is never computed. §7 states costs as
   `O(√(NL))`, `O(N)` with hidden constants. A formal proof must produce an explicit C. Each
   constant can be recovered from the inequalities in the text: `λN = 40000√(NL)`; `3 ≤ 30√(NL)`
   when NL ≥ 1/100; `N < 80000√(NL)` when λ > 1/2; geometric factor `Σ (√(18/25))ⁱ`. The total
   has not been assembled yet.
2. **"Randomized record F", "F-measurable subspace" (L3, P4)** are not defined. Also: "for a
   random quotient, conditional entropy is computed separately at each value of the record, in
   the corresponding quotient space". This needs a formal model: a finite record type, a map
   from records to `Submodule`s, and conditional entropy of `π_{W(f)} S` on `{F = f}`.
3. **Prop 4 proof is a sketch.** It says "apply Lemma 3 to the conditional law of the projected
   tuple in the current quotient. Append the new record and take the inverse image." This
   needs L3 for an arbitrary finite F₂-space and for laws that depend on the history. It also
   needs the claim "Conditional on the past, its mutual information with the original tuple
   equals its mutual information with the projected tuple". That claim is a Markov-chain
   statement and has no proof in the paper.
4. **L2′ ("The lemma also holds for a tuple conditioned on any fixed history")** is an
   argument of the "same as before" kind. It is harmless if L2 is proved for every joint law.
5. **S6b ("Use the preceding restriction with rows and columns interchanged")** is another
   "same argument" step. The roles are not symmetric: columns live in `V*`, and threshold and
   λ change. It needs its own statement.
6. **S6b "This is a quotient of V, so its further quotients retain the min-entropy bounds"**
   is one sentence. It needs a lemma: the bound for all U ≤ V passes to `V/W^⊥ ≅ W*`, with
   dimensions shifted.
7. **§6 "At each stage the two inputs retain their original identities and have independent
   conditional laws"**: the induction invariant (the form `σ(X)τ(Y)(−1)^{v(Y)(u(X))}`, the
   conditioning events, γ, N) is never stated. We have to formulate it.
8. **T5 hypothesis vs. use:** T5 is stated for "E of dimension n", but §6 applies it to `W*`
   and `W` with conditional laws. It must be stated for an arbitrary finite F₂-space.
9. **T1 notation:** "independent on E and E*" means X on E and Y on E*. "Rectangle in the two
   supports" means A′ ⊆ supp X, B′ ⊆ supp Y. The order "There is an absolute C" is read as
   `∃ C ∀ n X Y β`.
10. **1.1 is labelled "Cited result" but is derived** from C1, using "Uniform noise on W makes
    each occupied coset uniform". Cited.lean axiomatizes only Liao's own d-form, which is the
    statement PFR proves.
11. **§8 "For sufficiently large n"**: no threshold is given. It is not on the critical path.
12. **Units:** bits in the paper, nats in PFR (see §0).

No step looked false on a first read. I checked the arithmetic of Lemma 2, Lemma 3 (1200,
21/20, h/20), (2), Theorem 5's final bound, `γ^{6/5}`, `d ≤ 0.361 N ≤ N/2` and the §7
Markov/union bounds by hand. These are not machine-checked.

## PFR coverage
- **C1:** `entropic_PFR_conjecture_improv` (`PFR/ImprovedPFR.lean:813`) proves
  `d[X₀₁ # U] + d[X₀₂ # U] ≤ 10 * d[X₀₁ # X₀₂]` with `IsUniform H U`, for a `refPackage` with
  `η = 1/8` (`hη' : 8η ≤ 1` holds). This is exactly Liao's inequality, so the axiom can be
  replaced by a theorem (effort S–M: wrap two laws into a `refPackage`, and turn
  `IsUniform H U` into `uniformOn H`).
- **1.1/1.2:** `ent_of_proj_le` (`RuzsaDist.lean:295`): `H[π_H X] ≤ 2 d[X; U_H]`, which gives the
  first half of (1) directly. Also `IsUniform.entropy_eq` (`H(U_W) = log |W|`), `rdist_def`,
  `PFR_projection'` / `torsion_dist_shrinking` (`WeakPFR.lean`) for patterns with `mkQ ∘ X`.
- **L2, L3, P4:** `chain_rule`, `cond_chain_rule`, `condIndep_copies` (conditionally
  independent copies), `entropy_submodular`, `condMutualInfo`, `IdentDistrib.*`. No partial sums
  over `F₂ᵗ` or averaging over coefficients.
- **L4, T5a:** `KLDiv`, `KLDiv_nonneg`, `KLDiv_eq_sum`, `KLDiv_of_comp_inj`, `condKLDiv_eq`.
  Missing: KL chain rule for joint laws, data processing for non-injective maps, min-entropy.
- **S6c:** Mathlib has characters and Fourier analysis on finite groups; the Walsh bound is
  Cauchy–Schwarz plus Parseval.
- **S6–S7:** no existing support (greedy decomposition, binary rank, Markov counting).
