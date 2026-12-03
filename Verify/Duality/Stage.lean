import Verify.Duality.Restriction
import Verify.Duality.DimBound
import Verify.Duality.Stopping

/-!
# One nonterminal stage of §6 (p. 6; prop4-rigorous.md §5)

> One restriction. [...] Keep this class, translate u by x and restrict v to V. Absorb (−1)^{v(Y)(x)}
> into the column sign.
> Restricting the columns. Use the preceding restriction with rows and columns interchanged, on V*
> with threshold γ^{6/5} and the same λ. It keeps a column class in y + W, W ≤ V*, of mass at least
> (γ^{6/5}/8)2^{−λN}. Translate the restricted column map by y and absorb its linear phase into the
> row sign. The row map now takes values in W* by evaluating the functionals in W. This is a
> quotient of V, so its further quotients retain the min-entropy bounds. Both new map laws on the
> paired spaces of dimension d = dim W satisfy Theorem 5, and the signed expectation is at least
> γ^{36/25}.

Coordinates. `V` has a basis `b_1, …, b_k`. The restricted row map is `ũ(x)`, the coordinates of
`u(x) − x₀`. The restricted column map is `ṽ(y) = (v(y)·b_j)_j ∈ 𝔽₂^k`, which represents
`v(y)|_V ∈ V*`. `W ≤ 𝔽₂^k` has a basis `c_1, …, c_d`. The new column map `v'(y)` is the
coordinates of `ṽ(y) − y₀`. The new row map is `u'(x) = (c_j·ũ(x))_j`, the functionals of `W`
evaluated at `ũ(x)`; this is the matrix with rows `c_j` applied to `ũ(x)`.
-/

open MeasureTheory ProbabilityTheory Real

set_option linter.unusedSectionVars false

namespace Duality

section Support

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

lemma cond_real_le_of_inter (μ : Measure Ω) [IsFiniteMeasure μ] {T S S' : Set Ω}
    (h : T ∩ S ⊆ S') : (μ[|T]).real S ≤ (μ[|T]).real S' := by
  have e : (μ[|T]).real S = (μ[|T]).real (T ∩ S) := by
    rw [measureReal_def, measureReal_def, cond_inter_self .of_discrete]
  rw [e]; exact measureReal_mono h

lemma cond_real_singleton_out (μ : Measure Ω) [IsFiniteMeasure μ] {T : Set Ω} {x : Ω}
    (hx : x ∉ T) : (μ[|T]).real {x} = 0 := by
  refine le_antisymm ((cond_real_le_of_inter μ (S' := ∅) ?_).trans_eq measureReal_empty)
    measureReal_nonneg
  rintro y ⟨h1, h2⟩
  rw [Set.mem_singleton_iff.mp h2] at h1
  exact hx h1

lemma real_inter_eq_mul (μ : Measure Ω) [IsFiniteMeasure μ] (A T : Set Ω) :
    μ.real (A ∩ T) = μ.real A * (μ[|A]).real T := by
  rw [measureReal_def, measureReal_def, measureReal_def, cond_apply .of_discrete,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  rcases eq_or_ne (μ A) 0 with h | h
  · have : μ (A ∩ T) = 0 := measure_mono_null Set.inter_subset_left h
    simp [h, this]
  · rw [← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h, measure_ne_top _ _⟩),
      one_mul]

lemma integral_eq_sum (ρ : Measure Ω) [IsFiniteMeasure ρ] (g : Ω → ℝ) :
    ∫ x, g x ∂ρ = ∑ x, ρ.real {x} * g x := by
  rw [integral_fintype .of_finite]; rfl

lemma abs_avg_le_one (ρ : Measure Ω) [IsProbabilityMeasure ρ] (g : Ω → ℝ)
    (hg : ∀ z, |g z| ≤ 1) : |∑ z, ρ.real {z} * g z| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ z, |ρ.real {z} * g z| ≤ ∑ z, ρ.real {z} := Finset.sum_le_sum fun z _ ↦ by
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        exact mul_le_of_le_one_right measureReal_nonneg (hg z)
    _ = 1 := sum_measure_one ρ

end Support

/-! ## From anticoncentration to the hypothesis of Theorem 5 -/

lemma minEntropy_ge_of_atom_le {S : Type} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q] {M : ℝ} (_hM : 0 < M)
    (h : ∀ q, Q.real {q} ≤ M) : -Real.log M ≤ minEntropy Q := by
  unfold minEntropy
  obtain ⟨q, hq⟩ : ∃ q, 0 < Q.real {q} := by
    by_contra hc
    simp only [not_exists, not_lt] at hc
    have : ∑ q, Q.real {q} ≤ 0 := Finset.sum_nonpos fun q _ ↦ hc q
    rw [sum_measure_one] at this; linarith
  have : Nonempty S := ⟨q⟩
  have hsup : (⨆ q, Q.real {q}) ≤ M := ciSup_le h
  have hpos : 0 < ⨆ q, Q.real {q} :=
    hq.trans_le (le_ciSup (f := fun q ↦ Q.real {q}) (Set.finite_range _).bddAbove q)
  linarith [Real.log_le_log hpos hsup]

/-- Anticoncentration of a map under `μ'[|T]` gives the hypothesis of Theorem 5 for its law. -/
lemma thm5Hyp_of_anti {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ' : Measure Ω) [IsFiniteMeasure μ'] (T : Set Ω) [IsProbabilityMeasure (μ'[|T])] {d : ℕ}
    (f : Ω → Fin d → ZMod 2) (lam : ℝ)
    (hanti : ∀ U : Submodule (ZMod 2) (Fin d → ZMod 2), ∀ x₁ ∈ T,
      (μ'[|T]).real {x | f x - f x₁ ∈ U}
        ≤ (2 : ℝ) ^ (-(lam * ((d : ℝ) - Module.finrank (ZMod 2) U)))) :
    ∀ U : Submodule (ZMod 2) (Fin d → ZMod 2),
      lam * ((d : ℝ) - Module.finrank (ZMod 2) U) * log 2
        ≤ minEntropy (((μ'[|T]).map f).map (piW U)) := by
  intro U
  set M := (2 : ℝ) ^ (-(lam * ((d : ℝ) - Module.finrank (ZMod 2) U))) with hMdef
  have hM : 0 < M := Real.rpow_pos_of_pos two_pos _
  have : IsProbabilityMeasure ((μ'[|T]).map f) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (((μ'[|T]).map f).map (piW U)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hlog : -Real.log M = lam * ((d : ℝ) - Module.finrank (ZMod 2) U) * log 2 := by
    rw [hMdef, Real.log_rpow two_pos]; ring
  rw [← hlog]
  refine minEntropy_ge_of_atom_le _ hM fun q ↦ ?_
  rw [Measure.map_map .of_discrete .of_discrete, map_measureReal_apply .of_discrete (.singleton q)]
  by_cases hq : ∃ x₁ ∈ T, piW U (f x₁) = q
  · obtain ⟨x₁, hx₁, rfl⟩ := hq
    refine (cond_real_le_of_inter μ' (S' := {x | f x - f x₁ ∈ U}) ?_).trans (hanti U x₁ hx₁)
    rintro x ⟨-, hx⟩
    have hx' : piW U (f x) = piW U (f x₁) := hx
    have hmem : -f x + f x₁ ∈ U := by
      have := QuotientAddGroup.eq.mp hx'
      exact this
    show f x - f x₁ ∈ U
    have h2 : f x - f x₁ = -(-f x + f x₁) := by abel
    rw [h2]; exact U.neg_mem hmem
  · simp only [not_exists, not_and] at hq
    refine (cond_real_le_of_inter μ' (S' := ∅) ?_).trans (by rw [measureReal_empty]; exact hM.le)
    rintro x ⟨hxT, hx⟩
    exact hq x hxT hx

/-! ## Linear algebra -/

lemma dite_pos' {p : Prop} [Decidable p] (h : p) {α : Type*} (a : p → α) (b : ¬p → α) :
    (if h' : p then a h' else b h') = a h := by simp [h]

lemma finrank_comap_le {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (f : X →ₗ[K] Y) (U : Submodule K Y) :
    Module.finrank K (U.comap f) ≤ Module.finrank K U + Module.finrank K (LinearMap.ker f) := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict (U.comap f))
  have h1 : Module.finrank K (LinearMap.range (f.domRestrict (U.comap f)))
      ≤ Module.finrank K U := by
    apply Submodule.finrank_mono
    rintro _ ⟨⟨x, hx⟩, rfl⟩; exact hx
  have h2 : Module.finrank K (LinearMap.ker (f.domRestrict (U.comap f)))
      ≤ Module.finrank K (LinearMap.ker f) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
  omega

/-- `a·w = Σ_j (a·b_j)·[w]_j` for `w` in a subspace with basis `b`. -/
lemma dot_basis_coords {m k : ℕ} {V : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (b : Module.Basis (Fin k) (ZMod 2) V) (w : V) (a : Fin m → ZMod 2) :
    a ⬝ᵥ (w : Fin m → ZMod 2) = (fun j ↦ a ⬝ᵥ (b j : Fin m → ZMod 2)) ⬝ᵥ b.equivFun w := by
  conv_lhs => rw [← b.sum_equivFun w]
  rw [Submodule.coe_sum, dotProduct_sum]
  simp only [Submodule.coe_smul, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ## The stage -/

lemma two_rpow_div_eight (a b e : ℝ) :
    (2 : ℝ) ^ a * ((2 : ℝ) ^ b / 8 * 2 ^ e) = 2 ^ (a + b + e - 3) := by
  have h8 : (8 : ℝ) = 2 ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [h8, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos,
    ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  congr 1; ring

lemma two_rpow_neg_logb {γ : ℝ} (hγ : 0 < γ) : (2 : ℝ) ^ (-Real.logb 2 (1 / γ)) = γ := by
  rw [Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) (by positivity)]
  field_simp

/-- **One nonterminal stage of §6.** -/
theorem oneStage : OneStage := by
  intro n μ ν _ _ b₀ γ c N A B u v sR sC hinv hγ hN hNL hlam
  classical
  obtain ⟨hsign, hexp, hmA, hmB⟩ := hinv
  set L := Real.logb 2 (1 / γ) with hLdef
  set lam := 40000 * √(L / N) with hlamdef
  obtain ⟨hNpos, hLpos⟩ := pos_of_NL hNL
  have hlam0 : 0 < lam := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hLpos hNpos))
  have hlam1 : lam ≤ 1 := by linarith
  have hγL : (2 : ℝ) ^ (-L) = γ := two_rpow_neg_logb hγ
  have hc : (0 : ℝ) < 2 ^ (-c) := Real.rpow_pos_of_pos two_pos _
  have hA0 : μ A ≠ 0 := fun h ↦ by
    have : μ.real A = 0 := by simp [measureReal_def, h]
    linarith
  have hB0 : ν B ≠ 0 := fun h ↦ by
    have : ν.real B = 0 := by simp [measureReal_def, h]
    linarith
  have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hA0
  have : IsProbabilityMeasure (ν[|B]) := cond_isProbabilityMeasure hB0
  have hM1 : ∀ x y, |signM sR sC u v x y| ≤ 1 := fun x y ↦ by
    rcases signM_cases sR sC u v x y with h | h <;> simp [h]
  /- Rows. -/
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : (Fin n → ZMod 2) → ℝ,
      ∀ x, s₁ x = ∑ y, (ν[|B]).real {y} * signM sR sC u v x y := ⟨_, fun _ ↦ rfl⟩
  have hs₁abs : ∀ x, |s₁ x| ≤ 1 := fun x ↦ by
    rw [hs₁]; exact abs_avg_le_one _ _ (hM1 x)
  have hs₁int : γ ≤ ∫ x, s₁ x ∂(μ[|A]) := by
    rw [integral_eq_sum]
    refine hexp.trans (le_of_eq ?_)
    unfold signedExp
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hs₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  obtain ⟨T, x₀, V, hTm, hTsub, hTanti, hTexp⟩ := restrictionLemma (Fin n → ZMod 2) (μ[|A])
    (Fin N → ZMod 2) u s₁ γ lam hγ hs₁abs hs₁int hlam0 hlam
  rw [Module.finrank_fin_fun] at hTm
  have hT0 : (μ[|A]) T ≠ 0 := fun h ↦ by
    have : (μ[|A]).real T = 0 := by simp [measureReal_def, h]
    have : 0 < γ / 8 * (2 : ℝ) ^ (-(lam * N)) := by positivity
    linarith
  have : IsProbabilityMeasure ((μ[|A])[|T]) := cond_isProbabilityMeasure hT0
  -- coordinates on `V`
  set k := Module.finrank (ZMod 2) V with hk
  set bV := Module.finBasis (ZMod 2) V
  have hkN : k ≤ N := by
    have := Submodule.finrank_le V; rwa [Module.finrank_fin_fun] at this
  obtain ⟨ut, hut⟩ : ∃ ut : (Fin n → ZMod 2) → Fin k → ZMod 2, ∀ x, ut x =
      if h : u x - x₀ ∈ V then bV.equivFun ⟨u x - x₀, h⟩ else 0 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨vt, hvt⟩ : ∃ vt : (Fin n → ZMod 2) → Fin k → ZMod 2, ∀ y, vt y =
      fun j ↦ v y ⬝ᵥ (bV j : Fin N → ZMod 2) := ⟨_, fun _ ↦ rfl⟩
  have hrow : ∀ x, u x - x₀ ∈ V → ∀ y, v y ⬝ᵥ (u x - x₀) = vt y ⬝ᵥ ut x := by
    intro x hx y
    rw [hut, dite_pos' hx, hvt]
    exact dot_basis_coords bV ⟨u x - x₀, hx⟩ (v y)
  /- Columns. -/
  obtain ⟨s₂, hs₂⟩ : ∃ s₂ : (Fin n → ZMod 2) → ℝ,
      ∀ y, s₂ y = ∑ x, ((μ[|A])[|T]).real {x} * signM sR sC u v x y := ⟨_, fun _ ↦ rfl⟩
  have hs₂abs : ∀ y, |s₂ y| ≤ 1 := fun y ↦ by
    rw [hs₂]; exact abs_avg_le_one _ _ (fun x ↦ hM1 x y)
  have hγ65 : 0 < γ ^ ((6 : ℝ) / 5) := Real.rpow_pos_of_pos hγ _
  have hs₂int : γ ^ ((6 : ℝ) / 5) ≤ ∫ y, s₂ y ∂(ν[|B]) := by
    rw [integral_eq_sum]
    refine hTexp.trans (le_of_eq ?_)
    rw [integral_eq_sum]
    simp_rw [hs₂, hs₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  obtain ⟨T', y₀, W, hT'm, hT'sub, hT'anti, hT'exp⟩ := restrictionLemma (Fin n → ZMod 2) (ν[|B])
    (Fin k → ZMod 2) vt s₂ (γ ^ ((6 : ℝ) / 5)) lam hγ65 hs₂abs hs₂int hlam0 hlam
  rw [Module.finrank_fin_fun] at hT'm
  have hT'0 : (ν[|B]) T' ≠ 0 := fun h ↦ by
    have : (ν[|B]).real T' = 0 := by simp [measureReal_def, h]
    have : 0 < γ ^ ((6 : ℝ) / 5) / 8 * (2 : ℝ) ^ (-(lam * k)) := by positivity
    linarith
  have : IsProbabilityMeasure ((ν[|B])[|T']) := cond_isProbabilityMeasure hT'0
  -- coordinates on `W`
  set d := Module.finrank (ZMod 2) W with hd
  set bW := Module.finBasis (ZMod 2) W
  set Mat : Matrix (Fin d) (Fin k) (ZMod 2) := Matrix.of fun j ↦ (bW j : Fin k → ZMod 2)
  obtain ⟨v', hv'⟩ : ∃ v' : (Fin n → ZMod 2) → Fin d → ZMod 2, ∀ y, v' y =
      if h : vt y - y₀ ∈ W then bW.equivFun ⟨vt y - y₀, h⟩ else 0 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : (Fin n → ZMod 2) → Fin d → ZMod 2, ∀ x, u' x = Mat.mulVec (ut x) :=
    ⟨_, fun _ ↦ rfl⟩
  have hcol : ∀ y, vt y - y₀ ∈ W → ∀ x, (vt y - y₀) ⬝ᵥ ut x = v' y ⬝ᵥ u' x := by
    intro y hy x
    rw [hv', dite_pos' hy, hu', dotProduct_comm, dotProduct_comm _ (Mat.mulVec (ut x))]
    rw [dot_basis_coords bW ⟨vt y - y₀, hy⟩ (ut x)]
    congr 1
    funext j
    simp only [Mat, Matrix.mulVec, Matrix.of_apply]
    exact dotProduct_comm _ _
  obtain ⟨sR', hsR'⟩ : ∃ sR' : (Fin n → ZMod 2) → ZMod 2, ∀ x, sR' x = sR x + y₀ ⬝ᵥ ut x :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨sC', hsC'⟩ : ∃ sC' : (Fin n → ZMod 2) → ZMod 2, ∀ y, sC' y = sC y + v y ⬝ᵥ x₀ :=
    ⟨_, fun _ ↦ rfl⟩
  have hbits : ∀ x ∈ T, ∀ y ∈ T', sR x + sC y + v y ⬝ᵥ u x = sR' x + sC' y + v' y ⬝ᵥ u' x := by
    intro x hx y hy
    have hxV := hTsub x hx
    have hyW := hT'sub y hy
    have e1 : v y ⬝ᵥ u x = v y ⬝ᵥ x₀ + v y ⬝ᵥ (u x - x₀) := by rw [dotProduct_sub]; ring
    have e3 : vt y ⬝ᵥ ut x = y₀ ⬝ᵥ ut x + (vt y - y₀) ⬝ᵥ ut x := by rw [sub_dotProduct]; ring
    rw [e1, hrow x hxV y, e3, hcol y hyW x, hsR', hsC']
    ring
  have hsignM : ∀ x ∈ T, ∀ y ∈ T', signM sR' sC' u' v' x y = signM sR sC u v x y := by
    intro x hx y hy
    unfold signM
    rw [hbits x hx y hy]
  /- The new signed expectation. -/
  have hnewexp : γ ^ ((36 : ℝ) / 25)
      ≤ signedExp ((μ[|A])[|T]) ((ν[|B])[|T']) (signM sR' sC' u' v') := by
    have e : signedExp ((μ[|A])[|T]) ((ν[|B])[|T']) (signM sR' sC' u' v')
        = ∫ y, s₂ y ∂((ν[|B])[|T']) := by
      rw [integral_eq_sum]
      unfold signedExp
      simp_rw [hs₂, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ T
      · by_cases hy : y ∈ T'
        · rw [hsignM x hx y hy]; ring
        · rw [cond_real_singleton_out _ hy]; ring
      · rw [cond_real_singleton_out _ hx]; ring
    rw [e]
    refine le_of_eq_of_le ?_ hT'exp
    rw [← Real.rpow_mul hγ.le]; norm_num
  /- The dimension bound. -/
  have hP : ∀ U : Submodule (ZMod 2) (Fin d → ZMod 2),
      lam * ((d : ℝ) - Module.finrank (ZMod 2) U) * log 2
        ≤ minEntropy ((((μ[|A])[|T]).map u').map (piW U)) := by
    refine thm5Hyp_of_anti (μ[|A]) T u' lam fun U x₁ hx₁ ↦ ?_
    -- the kernel of `Mat` has dimension `k − d`
    have hrank : Module.finrank (ZMod 2) (LinearMap.range Mat.mulVecLin) = d := by
      have e := (Matrix.finrank_span_range_row Mat).symm
      rw [← Matrix.finrank_range_mulVecLin] at e
      rw [e]
      have hli : LinearIndependent (ZMod 2) (fun j ↦ (bW j : Fin k → ZMod 2)) :=
        bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
      rw [show Set.range Mat.row = Set.range (fun j ↦ (bW j : Fin k → ZMod 2)) from rfl,
        finrank_span_eq_card hli, Fintype.card_fin]
    have hker : Module.finrank (ZMod 2) (LinearMap.ker Mat.mulVecLin) + d = k := by
      have := LinearMap.finrank_range_add_finrank_ker Mat.mulVecLin
      rw [hrank, Module.finrank_fin_fun] at this; omega
    set U' := U.comap Mat.mulVecLin
    set U₁ : Submodule (ZMod 2) V := U'.comap bV.equivFun.toLinearMap
    set W₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := U₁.map V.subtype
    have hW₁V : W₁ ≤ V := by
      rintro _ ⟨w, -, rfl⟩; exact w.2
    have hz : u x₁ - x₀ ∈ V := hTsub x₁ hx₁
    have hdimW₁ : Module.finrank (ZMod 2) W₁ = Module.finrank (ZMod 2) U' := by
      rw [Submodule.finrank_map_subtype_eq]
      rw [show U₁ = U'.map bV.equivFun.symm.toLinearMap from
        (Submodule.map_equiv_eq_comap_symm bV.equivFun.symm U').symm]
      exact LinearEquiv.finrank_map_eq _ _
    have hU' : Module.finrank (ZMod 2) U'
        ≤ Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) (LinearMap.ker Mat.mulVecLin) :=
      finrank_comap_le Mat.mulVecLin U
    refine (cond_real_le_of_inter (μ[|A]) (S' := {x | u x - x₀ - (u x₁ - x₀) ∈ W₁}) ?_).trans
      ((hTanti W₁ hW₁V (u x₁ - x₀) hz).trans ?_)
    · rintro x ⟨hxT, hx⟩
      have hxV := hTsub x hxT
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hu', hu', ← Matrix.mulVec_sub] at hx
      have h1 : ut x - ut x₁ ∈ U' := hx
      rw [hut, hut, dite_pos' hxV, dite_pos' hz, ← map_sub] at h1
      have h2 : (⟨u x - x₀, hxV⟩ - ⟨u x₁ - x₀, hz⟩ : V) ∈ U₁ := h1
      have := Submodule.mem_map_of_mem (f := V.subtype) h2
      convert this using 1
      simp
    · apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have : (Module.finrank (ZMod 2) W₁ : ℝ) + d ≤ Module.finrank (ZMod 2) U + k := by
        rw [hdimW₁]; exact_mod_cast (by omega : Module.finrank (ZMod 2) U' + d
          ≤ Module.finrank (ZMod 2) U + k)
      nlinarith
  have hQ : ∀ U : Submodule (ZMod 2) (Fin d → ZMod 2),
      lam * ((d : ℝ) - Module.finrank (ZMod 2) U) * log 2
        ≤ minEntropy ((((ν[|B])[|T']).map v').map (piW U)) := by
    refine thm5Hyp_of_anti (ν[|B]) T' v' lam fun U y₁ hy₁ ↦ ?_
    set U₁ : Submodule (ZMod 2) W := U.comap bW.equivFun.toLinearMap
    set W₁ : Submodule (ZMod 2) (Fin k → ZMod 2) := U₁.map W.subtype
    have hW₁W : W₁ ≤ W := by
      rintro _ ⟨w, -, rfl⟩; exact w.2
    have hz : vt y₁ - y₀ ∈ W := hT'sub y₁ hy₁
    have hdimW₁ : Module.finrank (ZMod 2) W₁ = Module.finrank (ZMod 2) U := by
      rw [Submodule.finrank_map_subtype_eq]
      rw [show U₁ = U.map bW.equivFun.symm.toLinearMap from
        (Submodule.map_equiv_eq_comap_symm bW.equivFun.symm U).symm]
      exact LinearEquiv.finrank_map_eq _ _
    refine (cond_real_le_of_inter (ν[|B]) (S' := {y | vt y - y₀ - (vt y₁ - y₀) ∈ W₁}) ?_).trans
      ((hT'anti W₁ hW₁W (vt y₁ - y₀) hz).trans (le_of_eq ?_))
    · rintro y ⟨hyT, hy⟩
      have hyW := hT'sub y hyT
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [hv', hv', dite_pos' hyW, dite_pos' hz, ← map_sub] at hy
      have h2 : (⟨vt y - y₀, hyW⟩ - ⟨vt y₁ - y₀, hz⟩ : W) ∈ U₁ := hy
      have := Submodule.mem_map_of_mem (f := W.subtype) h2
      convert this using 1
      simp
    · rw [hdimW₁]
  -- `t`: the smallest even integer `≥ 10000/λ`
  set t := 2 * ⌈5000 / lam⌉₊ with ht
  have hteven : Even t := ⟨⌈5000 / lam⌉₊, by omega⟩
  have hceil := Nat.le_ceil (5000 / lam)
  have hceil' := Nat.ceil_lt_add_one (show 0 ≤ 5000 / lam by positivity)
  have htge : 10000 / lam ≤ (t : ℝ) := by
    rw [ht]; push_cast
    have : 10000 / lam = 2 * (5000 / lam) := by ring
    linarith
  have hdim := dimensionBound (Fin n → ZMod 2) (Fin n → ZMod 2) ((μ[|A])[|T]) ((ν[|B])[|T'])
    d u' v' sR' sC' lam γ t hlam0 hlam1 hP hQ hteven htge hγ hnewexp
  have htlam : (t : ℝ) * lam ≤ 10002 := by
    have : (t : ℝ) < 10000 / lam + 2 := by
      rw [ht]; push_cast
      have : 10000 / lam = 2 * (5000 / lam) := by ring
      linarith
    have := mul_lt_mul_of_pos_right this hlam0
    rw [add_mul, div_mul_cancel₀ _ hlam0.ne'] at this
    linarith
  have hlam2 : lam ^ 2 * N = 40000 ^ 2 * L := by
    rw [hlamdef, mul_pow, Real.sq_sqrt (div_nonneg hLpos.le hNpos.le)]
    field_simp
  have h2d : 2 * d ≤ N := by
    have e : (t : ℝ) ^ 2 * L * 40000 ^ 2 = ((t : ℝ) * lam) ^ 2 * N := by
      linear_combination (-(t : ℝ) ^ 2) * hlam2
    have h1 : ((t : ℝ) * lam) ^ 2 ≤ 10002 ^ 2 :=
      pow_le_pow_left₀ (by positivity) htlam 2
    have h2 : ((t : ℝ) * lam) ^ 2 * N ≤ 10002 ^ 2 * N :=
      mul_le_mul_of_nonneg_right h1 hNpos.le
    have h3 : (d : ℝ) * 40000 ^ 2 ≤ 144 / 25 * ((t : ℝ) ^ 2 * L * 40000 ^ 2) := by
      nlinarith
    have : (2 * d : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  /- Assemble. -/
  refine ⟨d, A ∩ T, B ∩ T', u', v', sR', sC', Set.inter_subset_left, Set.inter_subset_left,
    h2d, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [hsign x hx.1 y hy.1, hbits x hx.2 y hy.2]
  · rw [← cond_cond_eq_cond_inter .of_discrete .of_discrete,
      ← cond_cond_eq_cond_inter .of_discrete .of_discrete]
    exact hnewexp
  · rw [real_inter_eq_mul]
    calc (2 : ℝ) ^ (-(c + lam * N + 3 + 6 / 5 * L))
        ≤ 2 ^ (-c) * (2 ^ (-L) / 8 * 2 ^ (-(lam * N))) := by
          rw [two_rpow_div_eight]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ ≤ μ.real A * (μ[|A]).real T := by
          rw [hγL]
          exact mul_le_mul hmA hTm (by positivity) measureReal_nonneg
  · rw [real_inter_eq_mul]
    have hγ65' : γ ^ ((6 : ℝ) / 5) = 2 ^ (-(6 / 5 * L)) := by
      rw [← hγL, ← Real.rpow_mul two_pos.le]; congr 1; ring
    have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
    calc (2 : ℝ) ^ (-(c + lam * N + 3 + 6 / 5 * L))
        ≤ 2 ^ (-c) * (2 ^ (-(6 / 5 * L)) / 8 * 2 ^ (-(lam * k))) := by
          rw [two_rpow_div_eight]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      _ ≤ ν.real B * (ν[|B]).real T' := by
          rw [← hγ65']
          exact mul_le_mul hmB hT'm (by positivity) measureReal_nonneg

end Duality

#print axioms Duality.oneStage
