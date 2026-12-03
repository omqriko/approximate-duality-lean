import Verify.Duality.Prop4
import Verify.Duality.HleD

/-!
# Theorem 5 of `approximate-duality.pdf` (p. 5): statement only, for review

Page 5, quoted:

> **Theorem 5.** Let E have dimension n, and let P be a probability law on E. Suppose that for some
> 0 < λ ≤ 1,
>   H∞(π_V P) ≥ λ(n − dim V)   for every V ≤ E.
> Then for every integer t ≥ 10000/λ,
>   H∞(P^{∗t}) ≥ 3n/4.

Encoding:
* `E` is a finite `F₂`-vector space `G` with `n = finrank G`. `V ≤ E` is a `Submodule (ZMod 2) G`,
  and `π_V P` is the pushforward of `P` along the quotient map `piW V : G → G ⧸ V`.
* `H∞(Q) = −log max_x Q({x})` is `Duality.minEntropy` (`Verify/Duality/KL.lean`), with natural
  logs. The paper's logs are base 2, so both bit counts `λ(n − dim V)` and `3n/4` get a factor
  `log 2`.
* `P^{∗t}` is `Duality.convPow P t`: the image of `P^{⊗t}` under `x ↦ Σᵢ xᵢ` (`HleD.lean`).
* `λ` is written `lam`, since `λ` is a keyword in Lean.
-/

open MeasureTheory ProbabilityTheory Real

set_option linter.unusedSectionVars false

namespace Duality

/-- **Theorem 5** (p. 5), with natural-log min-entropy and the `log 2` conversions. -/
def Theorem5 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (P : Measure G) [IsProbabilityMeasure P] (lam : ℝ),
    0 < lam → lam ≤ 1 →
    (∀ V : Submodule (ZMod 2) G,
      lam * ((Module.finrank (ZMod 2) G : ℝ) - Module.finrank (ZMod 2) V) * log 2
        ≤ minEntropy (P.map (piW V))) →
    ∀ t : ℕ, 10000 / lam ≤ (t : ℝ) →
      3 / 4 * (Module.finrank (ZMod 2) G : ℝ) * log 2 ≤ minEntropy (convPow P t)

/-! ## Proof -/

section Proof

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G]

lemma real_zero_of_ac {S : Type*} [MeasurableSpace S] {ν Q : Measure S} [IsFiniteMeasure Q]
    (h : ν ≪ Q) (x : S) : Q.real {x} = 0 → ν.real {x} = 0 := by
  intro hx
  rw [measureReal_eq_zero_iff (measure_ne_top _ _)] at hx
  rw [measureReal_def, h hx, ENNReal.toReal_zero]

lemma prodLaw_map_coord (P : Measure G) [IsProbabilityMeasure P] {t : ℕ} (i : Fin t) :
    (prodLaw P t).map (coord i) = P :=
  (measurePreserving_eval (μ := fun _ : Fin t ↦ P) i).map_eq

/-- "Applying the original hypothesis after conditioning" (p. 5), for one record value and all
coordinates: `t·λ(n − dim W) ≤ Σᵢ [H(π_W R_{i,f}) + D(R_{i,f}‖P)] ≤ Σᵢ H(π_W R_{i,f}) + D(R_f‖P^{⊗t})`.
Uses (K1), (K2), (K3). -/
lemma per_record (P : Measure G) [IsProbabilityMeasure P] (lam : ℝ)
    (hyp : ∀ V : Submodule (ZMod 2) G,
      lam * ((Module.finrank (ZMod 2) G : ℝ) - Module.finrank (ZMod 2) V) * log 2
        ≤ minEntropy (P.map (piW V)))
    {t : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {X : Ω → Fin t → G} (hX : Measurable X) (hac : ν.map X ≪ prodLaw P t)
    (W : Submodule (ZMod 2) G) :
    t * (lam * ((Module.finrank (ZMod 2) G : ℝ) - Module.finrank (ZMod 2) W) * log 2)
      ≤ ∑ i, H[piW W ∘ (coord i ∘ X) ; ν] + KL[X ; ν # id ; prodLaw P t] := by
  have hXi : ∀ i, Measurable (coord (G := G) i ∘ X) :=
    fun i ↦ (Measurable.of_discrete (f := coord (G := G) i)).comp hX
  have hacI : ∀ i, ν.map (coord i ∘ X) ≪ P := fun i ↦ by
    rw [← Measure.map_map .of_discrete hX, ← prodLaw_map_coord P i]
    exact hac.map .of_discrete
  have term : ∀ i, lam * ((Module.finrank (ZMod 2) G : ℝ) - Module.finrank (ZMod 2) W) * log 2
      ≤ H[piW W ∘ (coord i ∘ X) ; ν] + KL[coord i ∘ X ; ν # id ; P] := by
    intro i
    have hπ : Measurable (piW W ∘ (coord i ∘ X)) :=
      (Measurable.of_discrete (f := piW W)).comp (hXi i)
    have hacπ : ν.map (piW W ∘ (coord i ∘ X)) ≪ P.map (piW W) := by
      rw [← Measure.map_map .of_discrete (hXi i)]
      exact (hacI i).map .of_discrete
    have hQ : IsProbabilityMeasure (P.map (piW W)) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    have k1 := (entropy_add_KLDiv_ge_minEntropy (μ := ν) hπ (Q := P.map (piW W))
      (fun x ↦ real_zero_of_ac hacπ x)).2
    have k2 := KLDiv_map_le (μ := ν) (hXi i) (Q := P) (piW W)
      (fun x ↦ real_zero_of_ac (hacI i) x)
    linarith [hyp W]
  have k3 := (sum_KLDiv_marginals_le (μ := ν) (X := fun i ↦ coord i ∘ X) hXi P
    (fun x hx i ↦ by
      have hx' : (prodLaw P t).real {x} ≠ 0 := fun h0 ↦ hx (real_zero_of_ac hac x h0)
      rw [prodLaw, pi_real_singleton] at hx'
      exact Finset.prod_ne_zero_iff.mp hx' i (Finset.mem_univ i))).2
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ term i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib] at hsum
  have hj : joint (fun i ↦ coord i ∘ X) = X := rfl
  rw [hj] at k3
  exact hsum.trans (by unfold prodLaw; linarith)

/-- If `A ≤ c·qᵏ + B` for every `k`, with `c ≥ 0` and `q < 1`, then `A ≤ B`
("we may let k tend to infinity", p. 5). -/
lemma le_of_forall_pow (A B c q : ℝ) (hc : 0 ≤ c) (hq : q < 1)
    (h : ∀ k : ℕ, A ≤ c * q ^ k + B) : A ≤ B := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hlt) (by linarith : 0 < c + 1)) hq
  have h1 := h k
  have h2 : c * q ^ k ≤ c * ((A - B) / (c + 1)) := mul_le_mul_of_nonneg_left hk.le hc
  have h3 : c * ((A - B) / (c + 1)) < A - B := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Theorem 5** (p. 5). -/
theorem theorem5 : Theorem5 := by
  intro G _ _ _ _ _ P _ lam hlam hlam1 hyp t ht
  set nL : ℝ := (Module.finrank (ZMod 2) G : ℝ) * log 2 with hnL
  have hnL0 : 0 ≤ nL := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  -- A most likely value `z`; `D = −log P^{∗t}(z) = H∞(P^{∗t})`.
  obtain ⟨z, hz⟩ := Finite.exists_max (fun y ↦ (convPow P t).real {y})
  set Dn := -log ((convPow P t).real {z}) with hDn
  have hmin : minEntropy (convPow P t) = Dn := by
    unfold minEntropy
    congr 2
    exact le_antisymm (ciSup_le hz) (le_ciSup (f := fun x ↦ (convPow P t).real {x}) (Set.finite_range _).bddAbove z)
  have hprob : IsProbabilityMeasure (convPow P t) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hpz : 0 < (convPow P t).real {z} := by
    rcases (measureReal_nonneg : 0 ≤ (convPow P t).real {z}).lt_or_eq with h | h
    · exact h
    have hsum : ∑ y, (convPow P t).real {y} = 1 := by
      rw [sum_real_singleton, Finset.coe_univ, probReal_univ]
    have : ∑ y, (convPow P t).real {y} ≤ 0 :=
      Finset.sum_nonpos fun y _ ↦ (hz y).trans h.symm.le
    linarith
  have hconv : (convPow P t).real {z} = (prodLaw P t).real (tot ⁻¹' {z}) := by
    rw [convPow, map_measureReal_apply .of_discrete (.singleton z)]
  have hpz' : (prodLaw P t) (tot ⁻¹' {z}) ≠ 0 := by
    intro h0; rw [hconv, measureReal_def, h0, ENNReal.toReal_zero] at hpz; exact lt_irrefl _ hpz
  have hD0 : 0 ≤ Dn := neg_nonneg.mpr (log_nonpos hpz.le (by
    rw [← probReal_univ (μ := convPow P t)]; exact measureReal_mono (Set.subset_univ _)))
  have := isProb_condLaw P z hpz'
  set R := condLaw t P z
  have hh : hseq R 0 ≤ Dn := h_le_D P z hz
  have hh0 : 0 ≤ hseq R 0 := hseq_nonneg R 0
  have hs : 10000 ≤ t * lam := by rwa [div_le_iff₀ hlam] at ht
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  -- For every `k`: `tλ(n − (21/19)D) ≤ 2t·20^{-k}·D + (1 + 24000/19)·D`.
  have key : ∀ k : ℕ, t * lam * (nL - 21 / 19 * Dn)
      ≤ 2 * t * Dn * (20 : ℝ)⁻¹ ^ k + (1 + 24000 / 19) * Dn := by
    intro k
    obtain ⟨D, hlaw, hI, hdim, hproj⟩ := prop4 R k
    set w : D.R → ℝ := fun f ↦ D.μ.real (D.F ⁻¹' {f})
    have hacR : R ≪ prodLaw P t := cond_absolutelyContinuous
    -- per record value, weighted
    have hper : ∀ f, w f * (t * (lam * ((Module.finrank (ZMod 2) G : ℝ)
          - Module.finrank (ZMod 2) (D.w f)) * log 2))
        ≤ w f * (∑ i, H[piW (D.w f) ∘ (coord i ∘ D.X) ; D.μ[|D.F ⁻¹' {f}]]
          + KL[D.X ; D.μ[|D.F ⁻¹' {f}] # id ; prodLaw P t]) := by
      intro f
      by_cases hf : D.μ (D.F ⁻¹' {f}) = 0
      · simp [w, measureReal_def, hf]
      have : IsProbabilityMeasure (D.μ[|D.F ⁻¹' {f}]) := cond_isProbabilityMeasure hf
      have hac : (D.μ[|D.F ⁻¹' {f}]).map D.X ≪ prodLaw P t := by
        refine (cond_absolutelyContinuous.map D.hX).trans ?_
        rw [hlaw]; exact hacR
      exact mul_le_mul_of_nonneg_left (per_record P lam hyp _ D.hX hac (D.w f))
        measureReal_nonneg
    have hsum := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) ↦ hper f
    -- left side: `tλ(n log 2 − 𝔼 dim W log 2)`
    have hw1 : ∑ f, w f = 1 := sum_real_preimage D.μ D.hF
    have lhs : ∑ f, w f * (t * (lam * ((Module.finrank (ZMod 2) G : ℝ)
          - Module.finrank (ZMod 2) (D.w f)) * log 2))
        = t * lam * (nL * ∑ f, w f) - t * lam * dimRec D.μ D.F D.w := by
      unfold dimRec
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [w, hnL]; ring
    -- right side: projected entropies and (K4)
    have hK4 := sum_cond_KLDiv (μ := D.μ) D.hX D.hF (prodLaw P t)
      (fun x ↦ real_zero_of_ac (by rw [hlaw]; exact hacR) x)
    have hKL : KL[D.X ; D.μ # id ; prodLaw P t] = Dn := by
      have e : KL[D.X ; D.μ # id ; prodLaw P t] = KL[id ; R # id ; prodLaw P t] := by
        simp only [KLDiv, hlaw, Measure.map_id]
      rw [e, KLDiv_condLaw P z hpz', ← hconv]
    have rhs : ∑ f, w f * (∑ i, H[piW (D.w f) ∘ (coord i ∘ D.X) ; D.μ[|D.F ⁻¹' {f}]]
          + KL[D.X ; D.μ[|D.F ⁻¹' {f}] # id ; prodLaw P t])
        = ∑ i, projEnt D.μ (coord i ∘ D.X) D.F D.w + (Dn + I[D.X : D.F ; D.μ]) := by
      rw [← hKL, ← hK4]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      rfl
    rw [lhs, rhs, hw1, mul_one] at hsum
    have hproj' : ∑ i, projEnt D.μ (coord i ∘ D.X) D.F D.w
        ≤ t * (2 * (20 : ℝ)⁻¹ ^ k * hseq R 0) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hproj i
      rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have hq : (0 : ℝ) ≤ (20 : ℝ)⁻¹ ^ k := by positivity
    have e1 : t * (2 * (20 : ℝ)⁻¹ ^ k * hseq R 0) ≤ 2 * t * Dn * (20 : ℝ)⁻¹ ^ k := by
      have := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ t * 2 * (20 : ℝ)⁻¹ ^ k)
      linarith
    have e2 : t * lam * (nL - 21 / 19 * Dn) ≤ t * lam * (nL - dimRec D.μ D.F D.w) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 : I[D.X : D.F ; D.μ] ≤ 24000 / 19 * Dn := by linarith
    linarith
  have hlim := le_of_forall_pow (t * lam * (nL - 21 / 19 * Dn)) ((1 + 24000 / 19) * Dn)
    (2 * t * Dn) (20 : ℝ)⁻¹ (by positivity) (by norm_num) key
  -- `D ≥ n / (21/19 + (1 + 24000/19)/(tλ)) ≥ 3n/4`
  rw [hmin]
  by_contra hcon
  rw [not_le] at hcon
  have h1 : 0 ≤ (3 / 4 * nL - Dn) * (21 * (t * lam) + 24019) := by
    apply mul_nonneg <;> nlinarith
  have h2 : 0 ≤ (t * lam - 10000) * nL := mul_nonneg (by linarith) hnL0
  nlinarith

end Proof

end Duality

#print axioms Duality.theorem5
