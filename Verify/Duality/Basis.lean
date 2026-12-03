import Verify.Duality.Sec67

/-!
# (c) The basis argument in the near-unbiased stopping case (p. 7)

> The indicator of a negative sign has binary rank at most N + 2, by expanding the pairing and the
> two individual sign bits. Discard rows of negative fraction exceeding √(δ/(N+2)). Markov's
> inequality discards at most √((N+2)δ) mass. From the remaining rows choose a binary basis, and
> discard every column negative on any basis row. The union bound discards at most √((N+2)δ)
> column mass. The basis property makes all retained entries positive.

`basis_core` is the argument for a bit matrix `b` whose rows lie in the span of `K` vectors, with
weights `p`, `q`. `basisStopping` applies it with `K = N + 2`.
-/

open MeasureTheory ProbabilityTheory Real

set_option linter.unusedSectionVars false

namespace Duality

section Core

variable {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂]

/-- Negative fraction of row `x`. -/
noncomputable def rowNeg (q : Ω₂ → ℝ) (b : Ω₁ → Ω₂ → ZMod 2) (x : Ω₁) : ℝ :=
  ∑ y, q y * if b x y = 1 then 1 else 0

lemma rowNeg_nonneg {q : Ω₂ → ℝ} (hq : ∀ y, 0 ≤ q y) (b : Ω₁ → Ω₂ → ZMod 2) (x : Ω₁) :
    0 ≤ rowNeg q b x :=
  Finset.sum_nonneg fun y _ ↦ mul_nonneg (hq y) (by split_ifs <;> norm_num)

/-- **Markov step.** Rows of negative fraction `> θ` carry mass at most `√(Kδ)`. -/
lemma markov_rows (p : Ω₁ → ℝ) (hp : ∀ x, 0 ≤ p x) (r : Ω₁ → ℝ) (hr : ∀ x, 0 ≤ r x)
    {K : ℝ} (hK : 0 < K) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ r x ≤ √((∑ x, p x * r x) / K)), p x
      ≤ √(K * ∑ x, p x * r x) := by
  classical
  set δ := ∑ x, p x * r x
  set θ := √(δ / K)
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x) (hr x)
  set A := Finset.univ.filter (fun x ↦ ¬ r x ≤ θ)
  have hmark : ∑ x ∈ A, p x * θ ≤ δ := by
    calc ∑ x ∈ A, p x * θ ≤ ∑ x ∈ A, p x * r x :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
            (le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2)) (hp x)
      _ ≤ δ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun x _ _ ↦ mul_nonneg (hp x) (hr x)
  rcases hδ.lt_or_eq with hδ | hδ
  · have hθ : 0 < θ := Real.sqrt_pos.mpr (div_pos hδ hK)
    rw [← Finset.sum_mul] at hmark
    have key : √(K * δ) * θ = δ := by
      rw [← Real.sqrt_mul (by positivity), show K * δ * (δ / K) = δ ^ 2 by field_simp,
        Real.sqrt_sq hδ.le]
    have : (∑ x ∈ A, p x) * θ ≤ √(K * δ) * θ := by rw [key]; exact hmark
    exact le_of_mul_le_mul_right this hθ
  · -- `δ = 0`: every retained-away row has `p x = 0`.
    have h0 : ∀ x ∈ A, p x * r x = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun x _ ↦ mul_nonneg (hp x) (hr x))).mp hδ.symm
      exact fun x _ ↦ this x (Finset.mem_univ x)
    have : ∑ x ∈ A, p x = 0 := Finset.sum_eq_zero fun x hx ↦ by
      have hθ0 : θ = 0 := by simp [θ, ← hδ]
      have hpos : 0 < r x := by
        have := not_le.mp (Finset.mem_filter.mp hx).2; rw [hθ0] at this; exact this
      rcases mul_eq_zero.mp (h0 x hx) with h | h
      · exact h
      · exact absurd h hpos.ne'
    rw [this]; exact Real.sqrt_nonneg _

lemma sqrt_mul_eq (K δ : ℝ) (hK : 0 < K) : K * √(δ / K) = √(K * δ) := by
  rw [show K * δ = K ^ 2 * (δ / K) by field_simp, Real.sqrt_mul (sq_nonneg K),
    Real.sqrt_sq hK.le]

/-- **Basis argument** for weights: rows of `b` lie in the span of `g : ι → (Ω₂ → 𝔽₂)`. -/
theorem basis_core (p : Ω₁ → ℝ) (q : Ω₂ → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ y, q y = 1)
    (b : Ω₁ → Ω₂ → ZMod 2) {ι : Type} [Fintype ι] (hι : 0 < Fintype.card ι)
    (g : ι → Ω₂ → ZMod 2) (hb : ∀ x, b x ∈ Submodule.span (ZMod 2) (Set.range g)) :
    ∃ (A : Finset Ω₁) (B : Finset Ω₂), (∀ x ∈ A, ∀ y ∈ B, b x y = 0) ∧
      1 - √(Fintype.card ι * ∑ x, p x * rowNeg q b x) ≤ ∑ x ∈ A, p x ∧
      1 - √(Fintype.card ι * ∑ x, p x * rowNeg q b x) ≤ ∑ y ∈ B, q y := by
  classical
  set K : ℝ := (Fintype.card ι : ℝ)
  have hK : 0 < K := by simp only [K]; exact_mod_cast hι
  set δ := ∑ x, p x * rowNeg q b x
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x) (rowNeg_nonneg hq b x)
  set θ := √(δ / K)
  -- retained rows
  set A := Finset.univ.filter (fun x ↦ rowNeg q b x ≤ θ)
  have hA : 1 - √(K * δ) ≤ ∑ x ∈ A, p x := by
    have hm := markov_rows p hp (rowNeg q b) (rowNeg_nonneg hq b) hK
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x ↦ rowNeg q b x ≤ θ) p
    rw [hp1] at hsplit
    linarith
  -- a basis among the retained rows
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) (fun x : A ↦ b x)
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : (Fintype.card κ : ℝ) ≤ K := by
    have e := finrank_span_eq_card hli
    have hle : Submodule.span (ZMod 2) (Set.range ((fun x : A ↦ b x) ∘ a))
        ≤ Submodule.span (ZMod 2) (Set.range g) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hb _
    have h1 := Submodule.finrank_mono hle
    have h2 := finrank_range_le_card (R := ZMod 2) g
    simp only [K]
    exact_mod_cast e ▸ h1.trans h2
  -- retained columns: zero on every basis row
  set B := Finset.univ.filter (fun y ↦ ∀ k, b (a k) y = 0)
  refine ⟨A, B, ?_, hA, ?_⟩
  · intro x hx y hy
    have hxs : b x ∈ Submodule.span (ZMod 2) (Set.range ((fun x : A ↦ b x) ∘ a)) := by
      rw [hspan]; exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    have hker : Submodule.span (ZMod 2) (Set.range ((fun x : A ↦ b x) ∘ a))
        ≤ LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Ω₂ ↦ ZMod 2) y) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (Finset.mem_filter.mp hy).2 k
    exact hker hxs
  · -- union bound over the basis rows
    have hbad : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ ∀ k, b (a k) y = 0), q y
        ≤ ∑ k, rowNeg q b (a k) := by
      calc ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ ∀ k, b (a k) y = 0), q y
          ≤ ∑ y, q y * ∑ k, (if b (a k) y = 1 then (1 : ℝ) else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun y _ ↦ ?_
            split_ifs with h
            · exact mul_nonneg (hq y) (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num)
            · obtain ⟨k, hk⟩ := not_forall.mp h
              have hk1 : b (a k) y = 1 := (zmod2_cases _).resolve_left hk
              have : (1 : ℝ) ≤ ∑ k, (if b (a k) y = 1 then (1 : ℝ) else 0) :=
                (le_of_eq (by simp [hk1])).trans (Finset.single_le_sum
                  (f := fun k ↦ if b (a k) y = 1 then (1 : ℝ) else 0)
                  (fun k _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ k))
              nlinarith [hq y]
        _ = ∑ k, rowNeg q b (a k) := by
            simp only [rowNeg, Finset.mul_sum]
            exact Finset.sum_comm
    have hrow : ∀ k, rowNeg q b (a k) ≤ θ := fun k ↦ (Finset.mem_filter.mp (a k).2).2
    have hsumk : ∑ k, rowNeg q b (a k) ≤ K * θ := by
      calc ∑ k, rowNeg q b (a k) ≤ ∑ _k : κ, θ := Finset.sum_le_sum fun k _ ↦ hrow k
        _ = Fintype.card κ * θ := by simp
        _ ≤ K * θ := mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _)
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y ↦ ∀ k, b (a k) y = 0) q
    rw [hq1] at hsplit
    have := sqrt_mul_eq K δ hK
    linarith

end Core

/-! ## The sign matrix -/

section Sign

variable {Ω₁ Ω₂ : Type} {N : ℕ}

/-- The sign bit `sR x + sC y + v(y)·u(x)`. -/
def signBit (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2) (u : Ω₁ → Fin N → ZMod 2)
    (v : Ω₂ → Fin N → ZMod 2) (x : Ω₁) (y : Ω₂) : ZMod 2 :=
  sR x + sC y + v y ⬝ᵥ u x

lemma signM_eq (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2) (u : Ω₁ → Fin N → ZMod 2)
    (v : Ω₂ → Fin N → ZMod 2) (x : Ω₁) (y : Ω₂) :
    signM sR sC u v x y = if signBit sR sC u v x y = 1 then -1 else 1 := by
  unfold signM
  rcases zmod2_cases (signBit sR sC u v x y) with h | h <;>
    simp only [signBit] at h <;> simp [signBit, h, ZMod.val_one]

lemma signM_neg_iff (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2) (u : Ω₁ → Fin N → ZMod 2)
    (v : Ω₂ → Fin N → ZMod 2) (x : Ω₁) (y : Ω₂) :
    signM sR sC u v x y = -1 ↔ signBit sR sC u v x y = 1 := by
  rw [signM_eq]; split_ifs with h <;> simp [h]; norm_num

/-- The `N + 2` generators: the constant row, the column sign bits, and the coordinates of `v`. -/
def signGen (sC : Ω₂ → ZMod 2) (v : Ω₂ → Fin N → ZMod 2) : Option (Option (Fin N)) → Ω₂ → ZMod 2
  | none => fun _ ↦ 1
  | some none => sC
  | some (some j) => fun y ↦ v y j

/-- "The indicator of a negative sign has binary rank at most N + 2." -/
lemma signBit_mem_span [Fintype Ω₂] (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2)
    (u : Ω₁ → Fin N → ZMod 2) (v : Ω₂ → Fin N → ZMod 2) (x : Ω₁) :
    signBit sR sC u v x ∈ Submodule.span (ZMod 2) (Set.range (signGen sC v)) := by
  have e : signBit sR sC u v x = sR x • signGen sC v none + signGen sC v (some none)
      + ∑ j, u x j • signGen sC v (some (some j)) := by
    funext y
    simp [signBit, signGen, dotProduct, Finset.sum_apply, mul_comm]
  rw [e]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.subset_span ⟨_, rfl⟩)) ?_
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Sign

/-- **(c) Basis argument** (p. 7). -/
theorem basisStopping : BasisStopping := by
  intro Ω₁ Ω₂ _ _ _ _ _ _ μ _ ν _ N u v sR sC
  classical
  have hp1 : ∑ x, μ.real {x} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hq1 : ∑ y, ν.real {y} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hcard : Fintype.card (Option (Option (Fin N))) = N + 2 := by simp
  obtain ⟨A, B, hAB, hA, hB⟩ := basis_core (fun x ↦ μ.real {x}) (fun y ↦ ν.real {y})
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg) hp1 hq1
    (signBit sR sC u v) (by rw [hcard]; omega) (signGen sC v) (signBit_mem_span sR sC u v)
  have hδ : negProb μ ν (signM sR sC u v)
      = ∑ x, μ.real {x} * rowNeg (fun y ↦ ν.real {y}) (signBit sR sC u v) x := by
    unfold negProb rowNeg
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [signM_neg_iff]
    ring
  rw [hcard, Nat.cast_add, Nat.cast_two, ← hδ] at hA hB
  refine ⟨A, B, fun x hx y hy ↦ ?_, ?_, ?_⟩
  · rw [signM_eq, hAB x hx y hy]; simp
  · rw [← sum_measureReal_singleton]; exact hA
  · rw [← sum_measureReal_singleton]; exact hB

end Duality

#print axioms Duality.basisStopping
