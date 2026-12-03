import Verify.Duality.Sec67

/-!
# (a) The restriction lemma (prop4-rigorous.md §4; p. 6)

> Start with all the current rows. While their remaining mass exceeds γ/8, choose an affine space
> x + V maximizing Pr[X remains, u(X) ∈ x + V] 2^{−λ dim V} and remove those remaining rows mapping
> into it as one class. [...] Comparison with the entire space makes each class mass at least
> (γ/8)2^{−λN}. For W ≤ V and z ∈ V, comparison with x + z + W shows that within this class
> Pr[u(X) − x ∈ z + W | class] ≤ 2^{−λ(dim V − dim W)}. The discarded remainder has mass at most γ/8
> and contributes at most that mass to the expectation. Some class has signed expectation at least
> (γ − γ/8)/(1 − γ/8) ≥ γ^{6/5}.

Proof structure. `greedy_step` is one greedy choice: the maximizing class `C` of the remaining
rows `R` has mass at least `Pr[R]·2^{−λN}` and the anticoncentration property. The loop is
replaced by strong induction on `|R|`, with the invariant `Pr[R] > γ/8` and
`𝔼[(s − ρ)·1_R] ≥ (γ/8)(1 − ρ)`, where `ρ = γ^{6/5}`. If the class `C` has `𝔼[s | C] ≥ ρ` it is
returned. Otherwise the invariant passes to `R ∖ C`. The invariant holds for `R = Ω` by the
inequality `(γ − γ/8)/(1 − γ/8) ≥ γ^{6/5}` (`rho_le`).
-/

open MeasureTheory ProbabilityTheory Real

set_option linter.unusedSectionVars false

namespace Duality

section Restriction

open Classical

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  {A : Type} [AddCommGroup A] [Module (ZMod 2) A] [Fintype A]

lemma cond_real_finset (μ : Measure Ω) (C : Finset Ω) (S : Set Ω) :
    (μ[|(C : Set Ω)]).real S = (μ.real C)⁻¹ * μ.real ((C : Set Ω) ∩ S) := by
  rw [measureReal_def, cond_apply .of_discrete μ S, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

lemma inter_singleton_real (μ : Measure Ω) (C : Finset Ω) (ω : Ω) :
    μ.real ((C : Set Ω) ∩ {ω}) = if ω ∈ C then μ.real {ω} else 0 := by
  split_ifs with h
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h)]
  · rw [Set.inter_singleton_eq_empty.mpr h, measureReal_empty]

lemma integral_cond_finset (μ : Measure Ω) [IsFiniteMeasure μ] (C : Finset Ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(μ[|(C : Set Ω)]) = (μ.real C)⁻¹ * ∑ ω ∈ C, μ.real {ω} * f ω := by
  classical
  rw [integral_fintype .of_finite]
  simp_rw [smul_eq_mul, cond_real_finset, inter_singleton_real]
  have e : ∀ ω, (μ.real C)⁻¹ * (if ω ∈ C then μ.real {ω} else 0) * f ω
      = if ω ∈ C then (μ.real C)⁻¹ * (μ.real {ω} * f ω) else 0 := by
    intro ω; split_ifs <;> ring
  simp_rw [e]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

variable (μ : Measure Ω) (u : Ω → A)

/-- Mass of a finite set of rows. -/
noncomputable def mass (C : Finset Ω) : ℝ := ∑ ω ∈ C, μ.real {ω}

lemma mass_nonneg (C : Finset Ω) : 0 ≤ mass μ C := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- The remaining rows `R` that map into `x + V`. -/
noncomputable def cls (R : Finset Ω) (x : A) (V : Submodule (ZMod 2) A) : Finset Ω :=
  R.filter (fun ω ↦ u ω - x ∈ V)

/-- The greedy objective `Pr[X remains, u(X) ∈ x + V]·2^{−λ dim V}`. -/
noncomputable def score (lam : ℝ) (R : Finset Ω) (xV : A × Submodule (ZMod 2) A) : ℝ :=
  mass μ (cls u R xV.1 xV.2) * (2 : ℝ) ^ (-(lam * Module.finrank (ZMod 2) xV.2))

/-- **One greedy choice.** The maximizing class has mass `≥ Pr[R]·2^{−λN}` ("comparison with the
entire space") and is anticoncentrated ("comparison with x + z + W"). -/
lemma greedy_step (R : Finset Ω) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (x : A) (V : Submodule (ZMod 2) A),
      mass μ R * (2 : ℝ) ^ (-(lam * Module.finrank (ZMod 2) A)) ≤ mass μ (cls u R x V) ∧
      ∀ W : Submodule (ZMod 2) A, W ≤ V → ∀ z ∈ V,
        mass μ ((cls u R x V).filter (fun ω ↦ u ω - x - z ∈ W))
          ≤ mass μ (cls u R x V) * (2 : ℝ) ^ (-(lam * ((Module.finrank (ZMod 2) V : ℝ)
              - Module.finrank (ZMod 2) W))) := by
  classical
  have : Finite (Submodule (ZMod 2) A) :=
    Finite.of_injective (fun V : Submodule (ZMod 2) A ↦ (V : Set A)) SetLike.coe_injective
  obtain ⟨⟨x, V⟩, hmax⟩ := Finite.exists_max (score μ u lam R)
  refine ⟨x, V, ?_, ?_⟩
  · have h1 := hmax (0, ⊤)
    simp only [score] at h1
    have e : cls u R 0 ⊤ = R := Finset.filter_true_of_mem (fun _ _ ↦ Submodule.mem_top)
    rw [e, finrank_top] at h1
    have hle : (2 : ℝ) ^ (-(lam * Module.finrank (ZMod 2) V)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (mul_nonneg hlam (Nat.cast_nonneg _)))
    have hm := mass_nonneg μ (cls u R x V)
    nlinarith
  · intro W hW z hz
    have h1 := hmax (x + z, W)
    simp only [score] at h1
    have e : (cls u R x V).filter (fun ω ↦ u ω - x - z ∈ W) = cls u R (x + z) W := by
      ext ω
      simp only [cls, Finset.mem_filter, sub_add_eq_sub_sub]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        simpa using V.add_mem (hW h3) hz
    rw [e]
    set dV : ℝ := (Module.finrank (ZMod 2) V : ℝ)
    set dW : ℝ := (Module.finrank (ZMod 2) W : ℝ)
    have hsplit : (2 : ℝ) ^ (-(lam * dV)) = (2 : ℝ) ^ (-(lam * (dV - dW))) * 2 ^ (-(lam * dW)) := by
      rw [← Real.rpow_add two_pos]; ring_nf
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos two_pos _)

/-- `(γ − γ/8)/(1 − γ/8) ≥ γ^{6/5}`, in the form `γ^{6/5}(1 − γ/8) ≤ 7γ/8`. With `a = γ^{1/5}` this
is `8a − a⁶ ≤ 7` on `[0, 1]`. -/
lemma rho_le (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    γ ^ ((6 : ℝ) / 5) * (1 - γ / 8) ≤ 7 * γ / 8 := by
  set a := γ ^ ((1 : ℝ) / 5)
  have ha0 : 0 ≤ a := Real.rpow_nonneg h0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one h0 h1 (by norm_num)
  have e5 : γ = a ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  have e6 : γ ^ ((6 : ℝ) / 5) = a ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  rw [e6, e5]
  have hfac : 0 ≤ (1 - a) * (7 - a - a ^ 2 - a ^ 3 - a ^ 4 - a ^ 5) := by
    have h2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
    have h3 : a ^ 3 ≤ 1 := pow_le_one₀ ha0 ha1
    have h4 : a ^ 4 ≤ 1 := pow_le_one₀ ha0 ha1
    have h5 : a ^ 5 ≤ 1 := pow_le_one₀ ha0 ha1
    exact mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (pow_nonneg ha0 5) hfac]

/-- **(a) Restriction lemma** (prop4-rigorous.md §4; p. 6). -/
theorem restrictionLemma : RestrictionLemma := by
  intro Ω _ _ _ μ _ A _ _ _ u s γ lam hγ hs hint hlam _
  classical
  set ρ := γ ^ ((6 : ℝ) / 5) with hρ
  set p : Ω → ℝ := fun ω ↦ μ.real {ω}
  have hp0 : ∀ ω, 0 ≤ p ω := fun _ ↦ measureReal_nonneg
  have hmassR : ∀ C : Finset Ω, μ.real (C : Set Ω) = mass μ C := fun C ↦
    (sum_measureReal_singleton C).symm
  have hp1 : mass μ Finset.univ = 1 := by
    rw [← hmassR, Finset.coe_univ, probReal_univ]
  have hint' : ∫ ω, s ω ∂μ = ∑ ω, p ω * s ω := by
    rw [integral_fintype .of_finite]; rfl
  have hs1 : ∀ ω, s ω ≤ 1 := fun ω ↦ (le_abs_self _).trans (hs ω)
  have hγ1 : γ ≤ 1 := by
    refine hint.trans ?_
    rw [hint']
    calc ∑ ω, p ω * s ω ≤ ∑ ω, p ω * 1 :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hs1 ω) (hp0 ω)
      _ = 1 := by simp only [mul_one]; exact hp1
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by norm_num)
  have hc : (0 : ℝ) < 2 ^ (-(lam * Module.finrank (ZMod 2) A)) := Real.rpow_pos_of_pos two_pos _
  -- strong induction on the remaining rows
  have claim : ∀ n : ℕ, ∀ R : Finset Ω, R.card = n → γ / 8 < mass μ R →
      γ / 8 * (1 - ρ) ≤ ∑ ω ∈ R, p ω * (s ω - ρ) →
      ∃ (T : Set Ω) (x : A) (V : Submodule (ZMod 2) A),
        γ / 8 * (2 : ℝ) ^ (-(lam * Module.finrank (ZMod 2) A)) ≤ μ.real T ∧
        (∀ ω ∈ T, u ω - x ∈ V) ∧
        (∀ W : Submodule (ZMod 2) A, W ≤ V → ∀ z ∈ V,
          (μ[|T]).real {ω | u ω - x - z ∈ W}
            ≤ (2 : ℝ) ^ (-(lam * ((Module.finrank (ZMod 2) V : ℝ)
                - Module.finrank (ZMod 2) W)))) ∧
        γ ^ ((6 : ℝ) / 5) ≤ ∫ ω, s ω ∂(μ[|T]) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro R hn hm hΦ
    obtain ⟨x, V, hmass, hanti⟩ := greedy_step μ u R lam hlam.le
    set C := cls u R x V with hC
    have hCR : C ⊆ R := Finset.filter_subset _ _
    have hCm : γ / 8 * (2 : ℝ) ^ (-(lam * Module.finrank (ZMod 2) A)) < mass μ C :=
      (mul_lt_mul_of_pos_right hm hc).trans_le hmass
    have hCpos : 0 < mass μ C := (mul_pos (by linarith) hc).trans hCm
    by_cases hgood : 0 ≤ ∑ ω ∈ C, p ω * (s ω - ρ)
    · refine ⟨C, x, V, ?_, fun ω hω ↦ (Finset.mem_filter.mp hω).2, ?_, ?_⟩
      · rw [hmassR]; exact hCm.le
      · intro W hW z hz
        rw [cond_real_finset, hmassR]
        have e : (C : Set Ω) ∩ {ω | u ω - x - z ∈ W}
            = ↑(C.filter (fun ω ↦ u ω - x - z ∈ W)) := by
          ext ω; simp
        rw [e, hmassR, inv_mul_le_iff₀ hCpos]
        exact hanti W hW z hz
      · rw [integral_cond_finset, hmassR, le_inv_mul_iff₀ hCpos]
        have : ∑ ω ∈ C, p ω * (s ω - ρ) = ∑ ω ∈ C, μ.real {ω} * s ω - mass μ C * ρ := by
          simp only [p, mass, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [mul_comm]; linarith
    · rw [not_le] at hgood
      have hCne : C.Nonempty := by
        rcases C.eq_empty_or_nonempty with h | h
        · rw [h, mass, Finset.sum_empty] at hCpos; exact absurd hCpos (lt_irrefl _)
        · exact h
      have hlt : (R \ C).card < n := hn ▸ Finset.card_lt_card (Finset.sdiff_ssubset hCR hCne)
      have hsd := Finset.sum_sdiff hCR (f := fun ω ↦ p ω * (s ω - ρ))
      have hsdm := Finset.sum_sdiff hCR (f := fun ω ↦ p ω)
      have hΦ' : γ / 8 * (1 - ρ) < ∑ ω ∈ R \ C, p ω * (s ω - ρ) := by linarith
      have hup : ∑ ω ∈ R \ C, p ω * (s ω - ρ) ≤ mass μ (R \ C) * (1 - ρ) := by
        rw [mass, Finset.sum_mul]
        exact Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (by linarith [hs1 ω]) (hp0 ω)
      have hm' : γ / 8 < mass μ (R \ C) := by
        by_contra hcon
        rw [not_lt] at hcon
        have : mass μ (R \ C) * (1 - ρ) ≤ γ / 8 * (1 - ρ) :=
          mul_le_mul_of_nonneg_right hcon (by linarith)
        linarith
      exact ih _ hlt (R \ C) rfl hm' hΦ'.le
  refine claim _ Finset.univ rfl (by rw [hp1]; linarith) ?_
  have hsum : ∑ ω, p ω * (s ω - ρ) = ∫ ω, s ω ∂μ - ρ := by
    rw [hint']
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have : ∑ ω, p ω = 1 := hp1
    rw [this, one_mul]
  rw [hsum]
  have := rho_le γ hγ.le hγ1
  nlinarith

end Restriction

end Duality

#print axioms Duality.restrictionLemma
