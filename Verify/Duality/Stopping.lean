import Verify.Duality.Sec67b
import Verify.Duality.Basis
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stopping cases and cost bounds (p. 7)

Proofs of `PartitionCell`, `ZeroDimStopping` (the case `N = 0` of the partition argument:
`2^{−3} = 1/8`), `PartitionCost`, `StageCost`, `CostSum` and `BasisStopCost`.
-/

open MeasureTheory ProbabilityTheory Real

set_option linter.unusedSectionVars false

namespace Duality

section Cells

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

lemma real_preimage_eq_sum {ι : Type} [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ] (k : Ω → ι) (i : ι) :
    μ.real (k ⁻¹' {i}) = ∑ x ∈ Finset.univ.filter (fun x ↦ k x = i), μ.real {x} := by
  rw [sum_measureReal_singleton]
  congr 1
  ext x; simp

/-- `Σ_x μ(x) G(k x) = Σ_i μ(k⁻¹ i) G(i)`. -/
lemma sum_by_key {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (k : Ω → ι) (G : ι → ℝ) : ∑ x, μ.real {x} * G (k x) = ∑ i, μ.real (k ⁻¹' {i}) * G i := by
  rw [← Finset.sum_fiberwise Finset.univ k (fun x ↦ μ.real {x} * G (k x))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_preimage_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [(Finset.mem_filter.mp hx).2]

end Cells

lemma sum_measure_one {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : ∑ x, μ.real {x} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

lemma signM_cases {Ω₁ Ω₂ : Type} {N : ℕ} (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2)
    (u : Ω₁ → Fin N → ZMod 2) (v : Ω₂ → Fin N → ZMod 2) (x : Ω₁) (y : Ω₂) :
    signM sR sC u v x y = 1 ∨ signM sR sC u v x y = -1 := by
  rw [signM_eq]; split_ifs <;> simp

/-- **Partition case, the cell** (p. 7). -/
theorem partitionCell : PartitionCell := by
  intro Ω₁ Ω₂ _ _ _ _ _ _ μ _ ν _ N u v sR sC hE
  classical
  set k₁ : Ω₁ → (Fin N → ZMod 2) × ZMod 2 := fun x ↦ (u x, sR x)
  set k₂ : Ω₂ → (Fin N → ZMod 2) × ZMod 2 := fun y ↦ (v y, sC y)
  set sg : (Fin N → ZMod 2) × ZMod 2 → (Fin N → ZMod 2) × ZMod 2 → ℝ :=
    fun i j ↦ (-1 : ℝ) ^ (i.2 + j.2 + j.1 ⬝ᵥ i.1).val
  have hsg : ∀ x y, signM sR sC u v x y = sg (k₁ x) (k₂ y) := fun _ _ ↦ rfl
  set pos : ℝ → ℝ := fun m ↦ if m = 1 then 1 else 0
  set f : ((Fin N → ZMod 2) × ZMod 2) × ((Fin N → ZMod 2) × ZMod 2) → ℝ :=
    fun ij ↦ μ.real (k₁ ⁻¹' {ij.1}) * ν.real (k₂ ⁻¹' {ij.2}) * pos (sg ij.1 ij.2)
  -- total positive mass
  have hpos : ∀ m : ℝ, (m = 1 ∨ m = -1) → pos m = (1 + m) / 2 := by
    rintro m (rfl | rfl) <;> norm_num [pos]
  have htot : ∑ ij, f ij = (1 + signedExp μ ν (signM sR sC u v)) / 2 := by
    rw [Fintype.sum_prod_type]
    have e1 : ∀ i, ∑ j, f (i, j) = ∑ y, ν.real {y} * (μ.real (k₁ ⁻¹' {i}) * pos (sg i (k₂ y))) :=
      fun i ↦ by
        rw [sum_by_key ν k₂ (fun j ↦ μ.real (k₁ ⁻¹' {i}) * pos (sg i j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    simp_rw [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ y, ∑ i, ν.real {y} * (μ.real (k₁ ⁻¹' {i}) * pos (sg i (k₂ y)))
        = ∑ x, μ.real {x} * (ν.real {y} * pos (sg (k₁ x) (k₂ y))) := fun y ↦ by
      rw [sum_by_key μ k₁ (fun i ↦ ν.real {y} * pos (sg i (k₂ y)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [e2]
    rw [Finset.sum_comm]
    unfold signedExp
    have e3 : ∀ x y, μ.real {x} * (ν.real {y} * pos (sg (k₁ x) (k₂ y)))
        = (μ.real {x} * ν.real {y} + μ.real {x} * ν.real {y} * signM sR sC u v x y) / 2 :=
      fun x y ↦ by
        rw [hpos _ (by rw [← hsg]; exact signM_cases sR sC u v x y), hsg]; ring
    simp_rw [e3, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_measure_one ν, mul_one, sum_measure_one μ]
  -- pigeonhole over the `2^{2N+2}` cells
  have hcard : (Fintype.card (((Fin N → ZMod 2) × ZMod 2) × ((Fin N → ZMod 2) × ZMod 2)) : ℝ)
      = 2 ^ (2 * N + 2) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast; ring
  set m : ℝ := (2 : ℝ) ^ (-(2 * (N : ℝ) + 3))
  have hm : m * 2 ^ (2 * N + 2) = 1 / 2 := by
    simp only [m]
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
    push_cast
    rw [show -(2 * (N : ℝ) + 3) + (2 * N + 2) = -1 by ring, Real.rpow_neg_one]; norm_num
  have hle : ∑ _ij : ((Fin N → ZMod 2) × ZMod 2) × ((Fin N → ZMod 2) × ZMod 2), m
      ≤ ∑ ij, f ij := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_comm, hm, htot]
    linarith
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  have hm0 : 0 < m := Real.rpow_pos_of_pos two_pos _
  have hpos1 : pos (sg i j) = 1 := by
    by_contra h
    have : pos (sg i j) = 0 := by simp only [pos] at h ⊢; split_ifs at h ⊢ <;> simp_all
    simp only [f, this, mul_zero] at hij
    linarith
  have hsg1 : sg i j = 1 := by
    by_contra h; simp [pos, h] at hpos1
  refine ⟨k₁ ⁻¹' {i}, k₂ ⁻¹' {j}, ?_, ?_⟩
  · intro x hx y hy
    rw [hsg, show k₁ x = i from hx, show k₂ y = j from hy, hsg1]
  · simp only [f, hpos1, mul_one] at hij
    exact hij

/-- **`N = 0` stopping case** (p. 7): the partition argument with `N = 0`. -/
theorem zeroDimStopping : ZeroDimStopping := by
  intro Ω₁ Ω₂ _ _ _ _ _ _ μ _ ν _ u v sR sC hE
  obtain ⟨A', B', hAB, hm⟩ := partitionCell Ω₁ Ω₂ μ ν 0 u v sR sC hE.le
  refine ⟨A', B', hAB, le_of_eq_of_le ?_ hm⟩
  rw [show (-(2 * ((0 : ℕ) : ℝ) + 3)) = ((-3 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
  norm_num

/-! ## Arithmetic of the costs -/

lemma sqrt_div_mul {N L : ℝ} (hN : 0 < N) (hL : 0 ≤ L) : √(L / N) * N = √(N * L) := by
  have e : N * L = L / N * N ^ 2 := by field_simp
  rw [e, Real.sqrt_mul (div_nonneg hL hN.le), Real.sqrt_sq hN.le]

lemma sqrt_div_mul_sqrt {N L : ℝ} (hN : 0 < N) (hL : 0 ≤ L) : √(L / N) * √(N * L) = L := by
  rw [← Real.sqrt_mul (div_nonneg hL hN.le), show L / N * (N * L) = L ^ 2 by field_simp,
    Real.sqrt_sq hL]

lemma pos_of_NL {N : ℕ} {L : ℝ} (h : 1 / 100 ≤ N * L) : 0 < (N : ℝ) ∧ 0 < L := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rcases hN0.lt_or_eq with hN | hN
  · exact ⟨hN, by by_contra hL; rw [not_lt] at hL; nlinarith⟩
  · rw [← hN, zero_mul] at h; norm_num at h

lemma tenth_le_sqrt {N : ℕ} {L : ℝ} (h : 1 / 100 ≤ N * L) : 1 / 10 ≤ √(N * L) := by
  rw [show (1 / 10 : ℝ) = √(1 / 100) by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt h

/-- **Partition case, the cost** (p. 7). -/
theorem partitionCost : PartitionCost := by
  intro N L hL hNL hlam
  obtain ⟨hN, -⟩ := pos_of_NL hNL
  have h1 := sqrt_div_mul hN hL
  have h2 := tenth_le_sqrt hNL
  have : (N : ℝ) / 2 < 40000 * √(N * L) := by
    rw [← h1]; nlinarith
  linarith

/-- **Stage cost** (p. 7). -/
theorem stageCost : StageCost := by
  intro N L hNL hlam
  obtain ⟨hN, hL⟩ := pos_of_NL hNL
  have h1 := sqrt_div_mul hN hL.le
  have h2 := tenth_le_sqrt hNL
  have h3 := sqrt_div_mul_sqrt hN hL.le
  have hs : 0 ≤ √(N * L) := Real.sqrt_nonneg _
  have hL' : L ≤ √(N * L) / 80000 := by
    calc L = √(L / N) * √(N * L) := h3.symm
      _ ≤ (1 / 80000) * √(N * L) := mul_le_mul_of_nonneg_right (by linarith) hs
      _ = √(N * L) / 80000 := by ring
  rw [mul_assoc, h1]
  linarith

/-- **Final cost sum** (p. 7). -/
theorem costSum : CostSum := by
  intro n β N k hβ hβ1 hN
  set Lβ := Real.logb 2 (1 / β)
  have hLβ : 0 ≤ Lβ := Real.logb_nonneg one_lt_two (by rw [one_div]; exact one_le_inv₀ hβ |>.mpr hβ1)
  set r := √(18 / 25 : ℝ)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have term : ∀ i, √(N i * ((36 / 25 : ℝ) ^ i * Lβ)) ≤ √(n * Lβ) * r ^ i := fun i ↦ by
    have e : (n : ℝ) / 2 ^ i * ((36 / 25 : ℝ) ^ i * Lβ) = n * Lβ * (18 / 25 : ℝ) ^ i := by
      rw [show (36 / 25 : ℝ) ^ i = 2 ^ i * (18 / 25) ^ i by rw [← mul_pow]; norm_num]
      field_simp
    calc √(N i * ((36 / 25 : ℝ) ^ i * Lβ)) ≤ √((n : ℝ) / 2 ^ i * ((36 / 25 : ℝ) ^ i * Lβ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hN i) (by positivity))
      _ = √(n * Lβ) * r ^ i := by
          have hp : √((18 / 25 : ℝ) ^ i) = r ^ i := by
            rw [show (18 / 25 : ℝ) ^ i = (r ^ 2) ^ i by rw [Real.sq_sqrt (by norm_num)],
              ← pow_mul, mul_comm 2 i, pow_mul, Real.sqrt_sq (pow_nonneg hr0 i)]
          rw [e, Real.sqrt_mul (by positivity), hp]
  have hgeom : (∑ i ∈ Finset.range k, r ^ i) * (1 - r) ≤ 1 := by
    rw [geom_sum_mul_neg]; linarith [pow_nonneg hr0 k]
  calc ∑ i ∈ Finset.range k, √(N i * ((36 / 25 : ℝ) ^ i * Lβ))
      ≤ ∑ i ∈ Finset.range k, √(n * Lβ) * r ^ i := Finset.sum_le_sum fun i _ ↦ term i
    _ = √(n * Lβ) * ∑ i ∈ Finset.range k, r ^ i := by rw [Finset.mul_sum]
    _ ≤ √(n * Lβ) * (1 / (1 - r)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [le_div_iff₀ (by linarith)]; exact hgeom
    _ = 1 / (1 - √(18 / 25)) * √(n * Lβ) := by ring

/-! ## The basis stopping case -/

lemma signedExp_eq_one_sub {Ω₁ Ω₂ : Type} [Fintype Ω₁] [MeasurableSpace Ω₁]
    [DiscreteMeasurableSpace Ω₁] [Fintype Ω₂] [MeasurableSpace Ω₂] [DiscreteMeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν] {N : ℕ}
    (u : Ω₁ → Fin N → ZMod 2) (v : Ω₂ → Fin N → ZMod 2) (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2) :
    signedExp μ ν (signM sR sC u v) = 1 - 2 * negProb μ ν (signM sR sC u v) := by
  unfold signedExp negProb
  have e : ∀ x y, μ.real {x} * ν.real {y} * signM sR sC u v x y
      = μ.real {x} * ν.real {y} - 2 * (μ.real {x} * ν.real {y} *
          (if signM sR sC u v x y = -1 then 1 else 0)) := fun x y ↦ by
    rcases signM_cases sR sC u v x y with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num; ring
  simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_measure_one ν,
    mul_one, sum_measure_one μ]

lemma negProb_nonneg {Ω₁ Ω₂ : Type} [Fintype Ω₁] [MeasurableSpace Ω₁] [Fintype Ω₂]
    [MeasurableSpace Ω₂] (μ : Measure Ω₁) (ν : Measure Ω₂) (M : Ω₁ → Ω₂ → ℝ) :
    0 ≤ negProb μ ν M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (by split_ifs <;> norm_num)

/-- **Basis stopping cost** (p. 7). -/
theorem basisStopCost : BasisStopCost := by
  intro Ω₁ Ω₂ _ _ _ _ _ _ μ _ ν _ N u v sR sC γ hγ hE hN hNL
  set δ := negProb μ ν (signM sR sC u v)
  set L := Real.logb 2 (1 / γ)
  set s := √(N * L)
  set x := √((N + 2) * δ)
  set ℓ := Real.log 2
  have hℓ1 : 0.6931471803 < ℓ := Real.log_two_gt_d9
  have hℓ2 : ℓ < 0.6931471808 := Real.log_two_lt_d9
  have hδ0 : 0 ≤ δ := negProb_nonneg _ _ _
  have hδ : δ ≤ (1 - γ) / 2 := by
    have := signedExp_eq_one_sub μ ν u v sR sC; linarith
  -- `1 − γ ≤ ln(1/γ) = ℓ L`
  have hL : 1 - γ ≤ ℓ * L := by
    have h1 : ℓ * L = -Real.log γ := by
      simp only [ℓ, L, Real.logb, one_div, Real.log_inv]; field_simp
    rw [h1]; linarith [Real.log_le_sub_one_of_pos hγ]
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 ≤ L := by nlinarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = N * L := Real.sq_sqrt (by positivity)
  have hs1 : s < 1 / 10 := by
    by_contra h; rw [not_lt] at h; nlinarith
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = (N + 2) * δ := Real.sq_sqrt (by positivity)
  have hxs : x ≤ 1.02 * s := by
    have : x ^ 2 ≤ (1.02 * s) ^ 2 := by
      rw [hx2, mul_pow, hs2]
      have : (N + 2) * δ ≤ 3 * N * ((1 - γ) / 2) := by nlinarith
      nlinarith
    nlinarith
  have hx1 : x < 0.11 := by linarith
  have hlog : -Real.log (1 - x) ≤ x / (1 - x) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
    have hx' : 1 - x ≠ 0 := by linarith
    have e : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
    linarith
  have hbound : -Real.logb 2 (1 - x) ≤ 2.45 * s := by
    have hℓ0 : (0 : ℝ) < ℓ := by linarith
    have e : -Real.logb 2 (1 - x) = (-Real.log (1 - x)) / ℓ := by
      simp only [Real.logb, ℓ]; ring
    rw [e, div_le_iff₀ hℓ0]
    have : x / (1 - x) ≤ 2.45 * s * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : 1.5 ≤ 2.45 * ℓ * (1 - x) := by nlinarith
      have h2 : 1.5 * s ≤ 2.45 * ℓ * (1 - x) * s := mul_le_mul_of_nonneg_right h1 hs0
      nlinarith
    linarith
  refine ⟨hbound, ?_⟩
  obtain ⟨A', B', hAB, hA, hB⟩ := basisStopping Ω₁ Ω₂ μ ν N u v sR sC
  have hmass : (2 : ℝ) ^ (-(2.45 * s)) ≤ 1 - x := by
    have hpos : 0 < 1 - x := by linarith
    calc (2 : ℝ) ^ (-(2.45 * s)) ≤ 2 ^ (Real.logb 2 (1 - x)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 - x := Real.rpow_logb two_pos (by norm_num) hpos
  exact ⟨A', B', hAB, hmass.trans hA, hmass.trans hB⟩

end Duality

#print axioms Duality.partitionCell
#print axioms Duality.zeroDimStopping
#print axioms Duality.partitionCost
#print axioms Duality.stageCost
#print axioms Duality.costSum
#print axioms Duality.basisStopCost
