import Verify.Duality.KL
import Verify.Duality.Bridge

/-!
# The initial entropy of a tuple with a prescribed sum (`approximate-duality.pdf`, p. 4)

> Let P^{∗t} be the law of the sum of t independent samples from P on E. Choose a most likely value
> z and put D = −log P^{∗t}(z). Let R be the joint law P^{⊗t} conditioned on the event that the
> sum is z. [...] The likelihood ratio is 2^D on the event, so D_KL(R‖P^{⊗t}) = D.
> For a fixed a, split the conditioned tuple into the two lists U = (Xᵢ : aᵢ = 1) and
> V = (Xᵢ : aᵢ = 0). The sum S_a is determined by either list, since the total is fixed. Thus
> H(S_a) = I(S_a; V) ≤ I(U; V). Expanding the likelihood ratio gives
>   D = I(U; V) + D_KL(R_U‖P^{⊗|U|}) + D_KL(R_V‖P^{⊗|V|}) ≥ I(U; V),
> [...] Hence h ≤ D under the conditioned law.

Encoding: the lists `U`, `V` are the masked tuples `mask a 1`, `mask a 0` (zero off the list). Their
reference laws are the images of `P^{⊗t}`, which are products of `P` and of point masses at `0`.
All logs are natural. The bound holds for every `z` with `P^{∗t}(z) > 0`; a most likely `z` is one
such value (`h_le_D_mostLikely`).
-/

open MeasureTheory ProbabilityTheory Real Function

set_option linter.unusedSectionVars false

namespace Duality

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G] {t : ℕ}

/-- The total `Σᵢ xᵢ`. -/
def tot : (Fin t → G) → G := fun x ↦ ∑ i, x i

/-- `P^{⊗t}`. -/
noncomputable def prodLaw (P : Measure G) (t : ℕ) : Measure (Fin t → G) := Measure.pi fun _ ↦ P

/-- `P^{∗t}`, the law of the sum of `t` independent samples. -/
noncomputable def convPow (P : Measure G) (t : ℕ) : Measure G := (prodLaw P t).map tot

/-- `R`: `P^{⊗t}` conditioned on the sum being `z`. -/
noncomputable def condLaw (t : ℕ) (P : Measure G) (z : G) : Measure (Fin t → G) :=
  (prodLaw P t)[|tot ⁻¹' {z}]

/-- The list `(xᵢ : aᵢ = c)`, padded with zeros. -/
def mask (a : Coef t) (c : ZMod 2) : (Fin t → G) → Fin t → G :=
  fun x i ↦ if a i = c then x i else 0

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma mask_add (a : Coef t) (x : Fin t → G) : mask a 1 x + mask a 0 x = x := by
  funext i
  rcases zmod2_cases (a i) with h | h <;> simp [mask, h]

lemma mask_pair_injective (a : Coef t) :
    Injective (fun x : Fin t → G ↦ (mask a 1 x, mask a 0 x)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  rw [← mask_add a x, ← mask_add a y, h.1, h.2]

/-- `S_a` is determined by `U`. -/
lemma S_eq_mask (a : Coef t) :
    S (coord (G := G)) a = (fun y : Fin t → G ↦ ∑ i, y i) ∘ mask a 1 := by
  funext x
  simp only [S, coord, comp_apply, mask]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_cases (a i) with h | h <;> simp [h]

/-- On the event `Σ xᵢ = z`, `S_a` is determined by `V` (characteristic 2). -/
lemma S_eq_on (a : Coef t) (z : G) (x : Fin t → G) (hx : tot x = z) :
    S coord a x = z + ∑ i, mask a 0 x i := by
  have h : (∑ i, mask a 1 x i) + ∑ i, mask a 0 x i = z := by
    rw [← hx, tot, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ congrFun (mask_add a x) i
  rw [S_eq_mask, comp_apply, eq_sub_of_add_eq h, ZModModule.sub_eq_add]

/-! ### Gibbs' inequality and the support condition -/

section Gibbs

variable {Ω S : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- `H(M) ≤ crossEnt(M, Q)` when `supp M ⊆ supp Q`. -/
lemma entropy_le_crossEnt [IsProbabilityMeasure μ] {X : Ω → S} {Q : Measure S}
    [IsProbabilityMeasure Q] (habs : ∀ x, Q {x} = 0 → μ.map X {x} = 0) :
    H[X ; μ] ≤ crossEnt X μ Q := by
  have h1 := KLDiv_eq_crossEnt_sub (μ := μ) (X := X) (Q := Q) fun x hx ↦ by
    rw [measureReal_eq_zero_iff (measure_ne_top _ _)] at hx
    rw [measureReal_def, habs x hx, ENNReal.toReal_zero]
  have h2 := KLDiv_nonneg (μ := μ) (μ' := Q) (X := X) (Y := id)
    (by simpa [Measure.map_id] using habs)
  linarith

end Gibbs

section Cond

variable (P : Measure G) [IsProbabilityMeasure P] (z : G)

lemma measurableSet_tot : MeasurableSet (tot (t := t) ⁻¹' {z}) := .of_discrete

instance : IsProbabilityMeasure (prodLaw P t) := by unfold prodLaw; infer_instance

/-- Support of a pushforward of `R` lies inside the support of the pushforward of `P^{⊗t}`. -/
lemma condLaw_ac {T : Type*} [MeasurableSpace T] [DiscreteMeasurableSpace T]
    (f : (Fin t → G) → T) (y : T) :
    (prodLaw P t).map f {y} = 0 → (condLaw t P z).map f {y} = 0 := fun h ↦
  (cond_absolutelyContinuous.map (Measurable.of_discrete (f := f))) h

/-- The masked list's reference law, a product of `P` and point masses. -/
lemma prodLaw_map_mask (a : Coef t) (c : ZMod 2) :
    (prodLaw P t).map (mask a c)
      = Measure.pi fun i ↦ P.map (fun g : G ↦ if a i = c then g else 0) := by
  unfold prodLaw
  rw [show mask (G := G) a c = fun x i ↦ (fun g : G ↦ if a i = c then g else 0) (x i) from rfl]
  exact Measure.pi_map_pi (X := fun _ ↦ G) (Y := fun _ ↦ G) (μ := fun _ ↦ P)
    (f := fun i (g : G) ↦ if a i = c then g else 0) (fun _ ↦ Measurable.of_discrete.aemeasurable)

/-- Cross entropy of a coordinate that is identically `0` against `δ₀`. -/
lemma crossEnt_const_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    crossEnt (fun _ : Ω ↦ (0 : G)) μ (P.map fun _ ↦ (0 : G)) = 0 := by
  unfold crossEnt
  rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ, one_smul]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hs : s = 0
  · subst hs; simp
  · simp [measureReal_def, Measure.dirac_apply' _ (MeasurableSet.singleton s), Ne.symm hs]

variable (hz : (prodLaw P t) (tot ⁻¹' {z}) ≠ 0)
include hz

lemma isProb_condLaw : IsProbabilityMeasure (condLaw t P z) := cond_isProbabilityMeasure hz

/-- `crossEnt(U) = Σ_{aᵢ = c} crossEnt(Xᵢ)`. -/
lemma crossEnt_mask (a : Coef t) (c : ZMod 2) :
    crossEnt (mask a c) (condLaw t P z) ((prodLaw P t).map (mask a c))
      = ∑ i, if a i = c then crossEnt (coord i) (condLaw t P z) P else 0 := by
  have := isProb_condLaw P z hz
  have hQ : ∀ i, IsProbabilityMeasure (P.map (fun g : G ↦ if a i = c then g else 0)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  rw [prodLaw_map_mask]
  have hpi := crossEnt_pi (μ := condLaw t P z) (X := fun i x ↦ mask a c x i)
    (fun _ ↦ Measurable.of_discrete) (fun i ↦ P.map (fun g : G ↦ if a i = c then g else 0))
    (fun x hx i ↦ by
      have hx' : (condLaw t P z).map (mask a c) {x} ≠ 0 := fun h0 ↦ hx (by
        rw [measureReal_def, show joint (fun i x ↦ mask a c x i) = mask (G := G) a c from rfl, h0,
          ENNReal.toReal_zero])
      have hQx : (prodLaw P t).map (mask a c) {x} ≠ 0 := fun h0 ↦ hx' (condLaw_ac P z _ x h0)
      rw [prodLaw_map_mask] at hQx
      have hr : (Measure.pi fun i ↦ P.map (fun g : G ↦ if a i = c then g else 0)).real {x} ≠ 0 := by
        rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hQx, measure_ne_top _ _⟩
      rw [pi_real_singleton] at hr
      exact Finset.prod_ne_zero_iff.mp hr i (Finset.mem_univ i))
  rw [show joint (fun i x ↦ mask a c x i) = mask (G := G) a c from rfl] at hpi
  rw [hpi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : a i = c
  · have e1 : (fun g : G ↦ if a i = c then g else 0) = id := funext fun g ↦ by simp [h]
    have e2 : (fun x : Fin t → G ↦ mask a c x i) = coord i := funext fun x ↦ by simp [mask, coord, h]
    simp only [h, ↓reduceIte]
    rw [Measure.map_id', e2]
  · have e1 : (fun g : G ↦ if a i = c then g else 0) = fun _ ↦ 0 := funext fun g ↦ by simp [h]
    have e2 : (fun x : Fin t → G ↦ mask a c x i) = fun _ ↦ 0 := funext fun x ↦ by simp [mask, h]
    simp only [h, ↓reduceIte]
    rw [e2, crossEnt_const_zero]

/-- `crossEnt(R, P^{⊗t}) = Σᵢ crossEnt(Rᵢ, P)`. -/
lemma crossEnt_id :
    crossEnt id (condLaw t P z) (prodLaw P t) = ∑ i, crossEnt (coord i) (condLaw t P z) P := by
  have := isProb_condLaw P z hz
  have hpi := crossEnt_pi (μ := condLaw t P z) (X := fun i (x : Fin t → G) ↦ x i)
    (fun _ ↦ Measurable.of_discrete) (fun _ ↦ P) (fun x hx i ↦ by
      have hx' : (condLaw t P z).map id {x} ≠ 0 := fun h0 ↦ hx (by
        rw [measureReal_def, show joint (fun i (x : Fin t → G) ↦ x i) = id from rfl, h0,
          ENNReal.toReal_zero])
      have hQx : (prodLaw P t).map id {x} ≠ 0 := fun h0 ↦ hx' (condLaw_ac P z _ x h0)
      rw [Measure.map_id] at hQx
      have hr : (prodLaw P t).real {x} ≠ 0 := by
        rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hQx, measure_ne_top _ _⟩
      rw [prodLaw, pi_real_singleton] at hr
      exact Finset.prod_ne_zero_iff.mp hr i (Finset.mem_univ i))
  rw [show joint (fun i (x : Fin t → G) ↦ x i) = id from rfl] at hpi
  rw [prodLaw, hpi]
  rfl

/-- The likelihood ratio is `1/p` on the event: `D_KL(R‖P^{⊗t}) = −log p`. -/
lemma KLDiv_condLaw :
    KL[id ; condLaw t P z # id ; prodLaw P t] = -log ((prodLaw P t).real (tot ⁻¹' {z})) := by
  have := isProb_condLaw P z hz
  set p := (prodLaw P t).real (tot ⁻¹' {z})
  have hE := measurableSet_tot (t := t) z
  have hp : p ≠ 0 := by
    show (prodLaw P t).real _ ≠ 0
    rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hz, measure_ne_top _ _⟩
  rw [KLDiv_eq_sum, Measure.map_id, Measure.map_id]
  have term : ∀ x : Fin t → G, (condLaw t P z).real {x}
      * log ((condLaw t P z).real {x} / (prodLaw P t).real {x})
        = (condLaw t P z).real {x} * (-log p) := by
    intro x
    by_cases h0 : (condLaw t P z).real {x} = 0
    · simp [h0]
    have hcond : (condLaw t P z).real {x} = p⁻¹ * (prodLaw P t).real (tot ⁻¹' {z} ∩ {x}) := by
      rw [condLaw, measureReal_def, cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rfl
    have hx : x ∈ tot ⁻¹' {z} := by
      by_contra hx
      apply h0
      rw [hcond, Set.inter_singleton_eq_empty.mpr hx, measureReal_empty, mul_zero]
    rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)] at hcond
    have hq : (prodLaw P t).real {x} ≠ 0 := by
      intro hq; apply h0; rw [hcond, hq, mul_zero]
    rw [hcond, mul_div_assoc, div_self hq, mul_one, log_inv]
  rw [Finset.sum_congr rfl fun x _ ↦ term x, ← Finset.sum_mul, sum_real_singleton,
    Finset.coe_univ, probReal_univ, one_mul]

lemma entropy_mask_le (a : Coef t) (c : ZMod 2) :
    H[mask (G := G) a c ; condLaw t P z]
      ≤ ∑ i, if a i = c then crossEnt (coord i) (condLaw t P z) P else 0 := by
  have := isProb_condLaw P z hz
  have hQ : IsProbabilityMeasure ((prodLaw P t).map (mask (G := G) a c)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have h := entropy_le_crossEnt (μ := condLaw t P z) (X := mask (G := G) a c)
    (Q := (prodLaw P t).map (mask a c)) (fun y ↦ condLaw_ac P z (mask a c) y)
  exact h.trans_eq (crossEnt_mask P z hz a c)

lemma entropy_condLaw_eq :
    H[id ; condLaw t P z]
      = crossEnt id (condLaw t P z) (prodLaw P t) + log ((prodLaw P t).real (tot ⁻¹' {z})) := by
  have := isProb_condLaw P z hz
  have hKL := KLDiv_eq_crossEnt_sub (μ := condLaw t P z) (X := id) (Q := prodLaw P t)
    fun x hx ↦ by
      rw [measureReal_eq_zero_iff (measure_ne_top _ _)] at hx
      have h0 : (prodLaw P t).map id {x} = 0 := by rw [Measure.map_id]; exact hx
      rw [measureReal_def, condLaw_ac P z id x h0, ENNReal.toReal_zero]
  rw [KLDiv_condLaw P z hz] at hKL
  linarith

lemma entropy_pair_mask (a : Coef t) :
    H[⟨mask (G := G) a 1, mask a 0⟩ ; condLaw t P z] = H[id ; condLaw t P z] := by
  have h := entropy_comp_of_injective (condLaw t P z) measurable_id
    (fun x : Fin t → G ↦ (mask a 1 x, mask a 0 x)) (mask_pair_injective a)
  exact h

/-- `I(U; V) ≤ D`. -/
lemma mutualInfo_mask_le (a : Coef t) :
    I[mask (G := G) a 1 : mask a 0 ; condLaw t P z]
      ≤ -log ((prodLaw P t).real (tot ⁻¹' {z})) := by
  have hU := entropy_mask_le P z hz a 1
  have hV := entropy_mask_le P z hz a 0
  have hsum : (∑ i, if a i = 1 then crossEnt (coord i) (condLaw t P z) P else 0)
      + (∑ i, if a i = 0 then crossEnt (coord i) (condLaw t P z) P else 0)
        = crossEnt id (condLaw t P z) (prodLaw P t) := by
    rw [crossEnt_id P z hz, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases zmod2_cases (a i) with h | h <;> simp [h]
  have hX := entropy_condLaw_eq P z hz
  have hpair := entropy_pair_mask P z hz a
  rw [mutualInfo_def, hpair]
  linarith

/-- `H(S_a) ≤ I(U; V)` under `R`: `S_a` is a function of `U`, and a.s. a function of `V`. -/
lemma entropy_S_le (a : Coef t) :
    H[S coord a ; condLaw t P z] ≤ I[mask (G := G) a 1 : mask a 0 ; condLaw t P z] := by
  have := isProb_condLaw P z hz
  set R := condLaw t P z
  set σ : (Fin t → G) → G := fun y ↦ ∑ i, y i
  have hU : Measurable (mask (G := G) a 1) := .of_discrete
  have hV : Measurable (mask (G := G) a 0) := .of_discrete
  have hSU : S coord a = σ ∘ mask a 1 := S_eq_mask a
  have hae : ((fun y ↦ z + σ y) ∘ mask (G := G) a 0) =ᵐ[R] S coord a := by
    filter_upwards [ae_cond_mem (measurableSet_tot (t := t) z)] with x hx
    exact (S_eq_on a z x hx).symm
  have h1 := mutualInfo_eq_entropy_sub_condEntropy hU hV R
  have h2 := condEntropy_comp_ge R hV hU (fun y ↦ z + σ y)
  have hid : IdentDistrib (⟨mask a 1, (fun y ↦ z + σ y) ∘ mask (G := G) a 0⟩)
      (⟨mask a 1, S coord a⟩) R R :=
    IdentDistrib.of_ae_eq (hU.prodMk (Measurable.of_discrete.comp hV)).aemeasurable
      (by filter_upwards [hae] with x hx; exact Prod.ext rfl hx)
  have h3 := IdentDistrib.condEntropy_eq hU (Measurable.of_discrete.comp hV) hU
    (Measurable.of_discrete) hid
  have h4 := condEntropy_comp_self (μ := R) hU (f := σ) .of_discrete
  rw [← hSU] at h4
  linarith

/-- **h ≤ D** (p. 4): for `R = P^{⊗t}` conditioned on `Σ xᵢ = z` with `P^{∗t}(z) > 0`,
`h(R) = 𝔼_a H(S_a) ≤ D = −log P^{∗t}(z)`. -/
theorem h_le_D_of_ne_zero :
    hseq (condLaw t P z) 0 ≤ -log ((convPow P t).real {z}) := by
  have := isProb_condLaw P z hz
  have h0 := hseq_zero_map (ν := condLaw t P z) measurable_id
  rw [Measure.map_id] at h0
  rw [h0, convPow, map_measureReal_apply .of_discrete (.singleton z), hTup]
  have hn : (0 : ℝ) < nC t := by positivity
  rw [div_le_iff₀ hn]
  calc ∑ a : Coef t, H[S coord a ∘ id ; condLaw t P z]
      ≤ ∑ _a : Coef t, -log ((prodLaw P t).real (tot ⁻¹' {z})) :=
        Finset.sum_le_sum fun a _ ↦
          (entropy_S_le P z hz a).trans (mutualInfo_mask_le P z hz a)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        congr 1
        simp [nC]

end Cond

/-- **h ≤ D for a most likely value** (p. 4). If `z` maximizes `P^{∗t}`, then `P^{∗t}(z) > 0`, and
`h ≤ D` for `R = P^{⊗t}` conditioned on the sum being `z`. -/
theorem h_le_D (P : Measure G) [IsProbabilityMeasure P] (z : G)
    (hz : ∀ y, (convPow P t).real {y} ≤ (convPow P t).real {z}) :
    hseq (condLaw t P z) 0 ≤ -log ((convPow P t).real {z}) := by
  have hprob : IsProbabilityMeasure (convPow P t) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hpos : (convPow P t).real {z} ≠ 0 := by
    intro h0
    have hsum : ∑ y, (convPow P t).real {y} = 1 := by
      rw [sum_real_singleton, Finset.coe_univ, probReal_univ]
    have : ∑ y, (convPow P t).real {y} ≤ 0 :=
      Finset.sum_nonpos fun y _ ↦ (hz y).trans h0.le
    linarith
  apply h_le_D_of_ne_zero P z
  intro h0
  apply hpos
  rw [convPow, map_measureReal_apply .of_discrete (.singleton z), measureReal_def, h0,
    ENNReal.toReal_zero]

end Duality

#print axioms Duality.h_le_D
