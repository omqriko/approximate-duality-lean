import Verify.Duality.Sec67

/-!
# (b) The dimension bound (pp. 6–7)

> Let P, Q be the two map laws. Choose the smallest even integer t ≥ 10000/λ. For the current sign
> s(X,Y), first apply Jensen's inequality to 𝔼_X(𝔼_Y s(X,Y))^t. Expanding with independent columns
> Y_1, …, Y_t removes the row sign and bounds (𝔼s)^t from above by
>   𝔼_{Y_1,…,Y_t}[ ∏_j τ(Y_j) 𝔼_X(−1)^{(Σ_j v(Y_j))(u(X))} ].
> Raise to the even power t and apply Jensen over the column tuple. The column signs disappear.
> Expansion over t independent rows gives
>   γ^{(36/25)t²} ≤ Σ_{a,c} P^{∗t}(a)Q^{∗t}(c)(−1)^{c(a)} ≤ 2^{d/2}‖P^{∗t}‖₂‖Q^{∗t}‖₂ ≤ 2^{−d/4}.
> The Walsh matrix has orthogonal rows of squared norm 2^d, since each nonzero character sums to
> zero. Each squared probability norm is bounded by the maximum atom, at most 2^{−3d/4} by
> Theorem 5. Hence d ≤ (144/25)t²L [...].

Steps:
* `jensen_two_rounds`: `E^{t²} ≤ Σ_c Q^{∗t}(c) Σ_a P^{∗t}(a)(−1)^{c·a}`;
* `walsh_bound`: that sum is at most `2^{d/2}‖P^{∗t}‖₂‖Q^{∗t}‖₂`, in squared form;
* `atom_le_of_minEntropy`: atoms of `P^{∗t}`, `Q^{∗t}` are `≤ 2^{−3d/4}` (Theorem 5);
* `dimensionBound`: taking `log₂`.
-/

open MeasureTheory ProbabilityTheory Real

set_option linter.unusedSectionVars false

namespace Duality

/-! ## Characters of `𝔽₂` -/

/-- `(−1)^z` for `z ∈ 𝔽₂`. -/
noncomputable def chr (z : ZMod 2) : ℝ := (-1 : ℝ) ^ z.val

@[simp] lemma chr_zero : chr 0 = 1 := by simp [chr]

lemma chr_one : chr 1 = -1 := by simp [chr, ZMod.val_one]

lemma chr_add (a b : ZMod 2) : chr (a + b) = chr a * chr b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl, chr_zero, chr_one]; norm_num

lemma chr_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chr (∑ i ∈ s, f i) = ∏ i ∈ s, chr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chr_add, ih]

lemma chr_pow_even (z : ZMod 2) {t : ℕ} (ht : Even t) : chr z ^ t = 1 := by
  rcases zmod2_cases z with rfl | rfl
  · simp
  · rw [chr_one, ht.neg_one_pow]

lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ z, f z = f 0 + f 1 := Fin.sum_univ_two f

/-- `(Σ_y q(y) h(y))^t = Σ_{ȳ} (∏_j q(ȳ_j)) ∏_j h(ȳ_j)`: expansion over `t` independent copies. -/
lemma pow_sum_expand {Ω : Type*} [Fintype Ω] (q h : Ω → ℝ) (t : ℕ) :
    (∑ y, q y * h y) ^ t = ∑ ys : Fin t → Ω, (∏ j, q (ys j)) * ∏ j, h (ys j) := by
  classical
  rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [Finset.prod_mul_distrib]

lemma sum_prod_weights {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) (hq : ∑ y, q y = 1) (t : ℕ) :
    ∑ ys : Fin t → Ω, ∏ j, q (ys j) = 1 := by
  classical
  have := pow_sum_expand q (fun _ ↦ 1) t
  simp only [mul_one, Finset.prod_const_one, hq, one_pow] at this
  exact this.symm

/-! ## Walsh orthogonality -/

section Walsh

variable {d : ℕ}

/-- "Each nonzero character sums to zero." -/
lemma sum_chr_dot (e : Fin d → ZMod 2) :
    ∑ c : Fin d → ZMod 2, chr (c ⬝ᵥ e) = if e = 0 then (2 : ℝ) ^ d else 0 := by
  classical
  have h1 : ∀ c : Fin d → ZMod 2, chr (c ⬝ᵥ e) = ∏ k, chr (c k * e k) := fun c ↦ by
    rw [dotProduct, chr_sum]
  simp_rw [h1]
  have h3 := Finset.prod_univ_sum (fun _ : Fin d ↦ (Finset.univ : Finset (ZMod 2)))
    (fun k z ↦ chr (z * e k))
  rw [Fintype.piFinset_univ] at h3
  rw [← h3]
  have h2 : ∀ k, ∑ z : ZMod 2, chr (z * e k) = if e k = 0 then 2 else 0 := fun k ↦ by
    rw [sum_zmod2]
    rcases zmod2_cases (e k) with h | h <;> simp [h, chr_one]; norm_num
  simp_rw [h2]
  split_ifs with he
  · simp [he]
  · obtain ⟨k, hk⟩ : ∃ k, e k ≠ 0 := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma add_eq_zero_iff_eq' (a b : Fin d → ZMod 2) : a + b = 0 ↔ b = a := by
  rw [add_eq_zero_iff_eq_neg, eq_comm]
  have : -b = b := funext fun i ↦ ZMod.neg_eq_self_mod_two (b i)
  rw [this]

/-- "The Walsh matrix has orthogonal rows of squared norm 2^d": `Σ_c \hat P(c)² = 2^d Σ_a P(a)²`. -/
lemma parseval (P : (Fin d → ZMod 2) → ℝ) :
    ∑ c : Fin d → ZMod 2, (∑ a, P a * chr (c ⬝ᵥ a)) ^ 2 = 2 ^ d * ∑ a, P a ^ 2 := by
  classical
  have e1 : ∀ c : Fin d → ZMod 2, (∑ a, P a * chr (c ⬝ᵥ a)) ^ 2
      = ∑ a, ∑ b, P a * P b * chr (c ⬝ᵥ (a + b)) := fun c ↦ by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [dotProduct_add, chr_add]; ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_chr_dot, add_eq_zero_iff_eq']
  simp [sq]; ring

/-- Walsh/Cauchy–Schwarz bound: `(Σ_{a,c} Q(c)P(a)(−1)^{c·a})² ≤ 2^d ‖Q‖₂² ‖P‖₂²`. -/
lemma walsh_bound (P Q : (Fin d → ZMod 2) → ℝ) :
    (∑ c, Q c * ∑ a, P a * chr (c ⬝ᵥ a)) ^ 2
      ≤ 2 ^ d * ((∑ c, Q c ^ 2) * ∑ a, P a ^ 2) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Q (fun c ↦ ∑ a, P a * chr (c ⬝ᵥ a))
  rw [parseval] at this
  linarith

/-- "Each squared probability norm is bounded by the maximum atom." -/
lemma sum_sq_le_max {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ a, 0 ≤ P a)
    (h1 : ∑ a, P a = 1) (M : ℝ) (hM : ∀ a, P a ≤ M) : ∑ a, P a ^ 2 ≤ M := by
  calc ∑ a, P a ^ 2 ≤ ∑ a, P a * M :=
        Finset.sum_le_sum fun a _ ↦ by rw [sq]; exact mul_le_mul_of_nonneg_left (hM a) (hP a)
    _ = M := by rw [← Finset.sum_mul, h1, one_mul]

end Walsh

/-! ## Laws of sums -/

section Conv

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G] {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

/-- `Σ_c (ν ∘ v⁻¹)^{∗t}(c) f(c) = 𝔼_{Y_1,…,Y_t ∼ ν} f(Σ_j v(Y_j))`. -/
lemma sum_convPow_map (ν : Measure Ω) [IsProbabilityMeasure ν] (v : Ω → G) (t : ℕ) (f : G → ℝ) :
    ∑ c, (convPow (ν.map v) t).real {c} * f c
      = ∑ ys : Fin t → Ω, (∏ j, ν.real {ys j}) * f (∑ j, v (ys j)) := by
  have hv : Measurable v := .of_discrete
  have : IsProbabilityMeasure (ν.map v) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have hpi : prodLaw (ν.map v) t
      = (Measure.pi fun _ : Fin t ↦ ν).map (fun ys j ↦ v (ys j)) := by
    unfold prodLaw
    exact (Measure.pi_map_pi (X := fun _ ↦ Ω) (Y := fun _ ↦ G) (μ := fun _ ↦ ν)
      (f := fun _ ↦ v) (fun _ ↦ hv.aemeasurable)).symm
  have hlaw : convPow (ν.map v) t
      = (Measure.pi fun _ : Fin t ↦ ν).map (fun ys ↦ ∑ j, v (ys j)) := by
    rw [convPow, hpi, Measure.map_map .of_discrete .of_discrete]
    rfl
  have : IsProbabilityMeasure (convPow (ν.map v) t) := by
    rw [hlaw]
    exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      inferInstance
  have lhs : ∑ c, (convPow (ν.map v) t).real {c} * f c = ∫ c, f c ∂(convPow (ν.map v) t) := by
    rw [integral_fintype .of_finite]; rfl
  rw [lhs, hlaw, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, integral_fintype .of_finite]
  simp_rw [smul_eq_mul, pi_real_singleton]

end Conv

/-! ## Two rounds of Jensen -/

section Jensen

variable {Ω₁ Ω₂ : Type} [Fintype Ω₁] [MeasurableSpace Ω₁] [DiscreteMeasurableSpace Ω₁]
  [Fintype Ω₂] [MeasurableSpace Ω₂] [DiscreteMeasurableSpace Ω₂] {d : ℕ}

lemma signM_eq_chr (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2) (u : Ω₁ → Fin d → ZMod 2)
    (v : Ω₂ → Fin d → ZMod 2) (x : Ω₁) (y : Ω₂) :
    signM sR sC u v x y = chr (sR x) * chr (sC y + v y ⬝ᵥ u x) := by
  rw [← chr_add, ← add_assoc]; rfl

/-- `E^{t²} ≤ Σ_c Q^{∗t}(c) Σ_a P^{∗t}(a)(−1)^{c·a}` for even `t`. -/
lemma jensen_two_rounds (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂)
    [IsProbabilityMeasure ν] (u : Ω₁ → Fin d → ZMod 2) (v : Ω₂ → Fin d → ZMod 2)
    (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2) {t : ℕ} (ht : Even t) :
    signedExp μ ν (signM sR sC u v) ^ (t * t)
      ≤ ∑ c, (convPow (ν.map v) t).real {c} *
          ∑ a, (convPow (μ.map u) t).real {a} * chr (c ⬝ᵥ a) := by
  set p : Ω₁ → ℝ := fun x ↦ μ.real {x}
  set q : Ω₂ → ℝ := fun y ↦ ν.real {y}
  have hp0 : ∀ x, 0 ≤ p x := fun _ ↦ measureReal_nonneg
  have hq0 : ∀ y, 0 ≤ q y := fun _ ↦ measureReal_nonneg
  have hp1 : ∑ x, p x = 1 := by rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hq1 : ∑ y, q y = 1 := by rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  -- `F(x) = 𝔼_Y τ(Y)(−1)^{v(Y)·u(x)}` and `Ψ(c) = 𝔼_X (−1)^{c·u(X)}`
  set F : Ω₁ → ℝ := fun x ↦ ∑ y, q y * chr (sC y + v y ⬝ᵥ u x)
  set Ψ : (Fin d → ZMod 2) → ℝ := fun c ↦ ∑ x, p x * chr (c ⬝ᵥ u x)
  set cY : (Fin t → Ω₂) → Fin d → ZMod 2 := fun ys ↦ ∑ j, v (ys j)
  set sY : (Fin t → Ω₂) → ZMod 2 := fun ys ↦ ∑ j, sC (ys j)
  set wq : (Fin t → Ω₂) → ℝ := fun ys ↦ ∏ j, q (ys j)
  have hE : signedExp μ ν (signM sR sC u v) = ∑ x, p x * (chr (sR x) * F x) := by
    unfold signedExp
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [F, Finset.mul_sum, signM_eq_chr]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  -- first Jensen, over the rows
  have j1 : signedExp μ ν (signM sR sC u v) ^ t ≤ ∑ x, p x * F x ^ t := by
    rw [hE]
    refine (Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ p _
      (fun x _ ↦ hp0 x) hp1 ht).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, chr_pow_even _ ht, one_mul]
  -- expansion over independent columns
  have hFt : ∀ x, F x ^ t = ∑ ys, wq ys * (chr (sY ys) * chr (cY ys ⬝ᵥ u x)) := fun x ↦ by
    simp only [F, pow_sum_expand, wq, sY, cY]
    refine Finset.sum_congr rfl fun ys _ ↦ ?_
    rw [← chr_sum, ← chr_add, sum_dotProduct, ← Finset.sum_add_distrib]
  have hcols : ∑ x, p x * F x ^ t = ∑ ys, wq ys * (chr (sY ys) * Ψ (cY ys)) := by
    simp_rw [hFt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ys _ ↦ ?_
    simp only [Ψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  -- second Jensen, over the column tuple
  have hwq0 : ∀ ys, 0 ≤ wq ys := fun ys ↦ Finset.prod_nonneg fun j _ ↦ hq0 _
  have hwq1 : ∑ ys, wq ys = 1 := sum_prod_weights q hq1 t
  have j2 : (∑ ys, wq ys * (chr (sY ys) * Ψ (cY ys))) ^ t ≤ ∑ ys, wq ys * Ψ (cY ys) ^ t := by
    refine (Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ wq _
      (fun ys _ ↦ hwq0 ys) hwq1 ht).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun ys _ ↦ ?_
    rw [mul_pow, chr_pow_even _ ht, one_mul]
  -- expansion over independent rows
  have hΨt : ∀ c, Ψ c ^ t = ∑ a, (convPow (μ.map u) t).real {a} * chr (c ⬝ᵥ a) := fun c ↦ by
    rw [sum_convPow_map μ u t (fun a ↦ chr (c ⬝ᵥ a))]
    simp only [Ψ, pow_sum_expand]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    rw [dotProduct_sum, chr_sum]
  have hfin : ∑ ys, wq ys * Ψ (cY ys) ^ t
      = ∑ c, (convPow (ν.map v) t).real {c} *
          ∑ a, (convPow (μ.map u) t).real {a} * chr (c ⬝ᵥ a) := by
    rw [sum_convPow_map ν v t (fun c ↦ ∑ a, (convPow (μ.map u) t).real {a} * chr (c ⬝ᵥ a))]
    simp_rw [hΨt]
    rfl
  have hEt : 0 ≤ signedExp μ ν (signM sR sC u v) ^ t := ht.pow_nonneg _
  rw [pow_mul, ← hfin]
  exact (pow_le_pow_left₀ hEt (j1.trans (le_of_eq hcols)) t).trans j2

end Jensen

/-! ## The maximum atom -/

lemma atom_le_exp_minEntropy {S : Type*} [Fintype S] [MeasurableSpace S] (Q : Measure S)
    (a : S) : Q.real {a} ≤ exp (-minEntropy Q) := by
  unfold minEntropy
  rw [neg_neg]
  have hle : Q.real {a} ≤ ⨆ x, Q.real {x} :=
    le_ciSup (f := fun x ↦ Q.real {x}) (Set.finite_range _).bddAbove a
  rcases le_or_gt (⨆ x, Q.real {x}) 0 with h | h
  · exact (hle.trans h).trans (exp_pos _).le
  · rw [exp_log h]; exact hle

/-! ## The dimension bound -/

/-- **(b) Dimension bound** (pp. 6–7). -/
theorem dimensionBound : DimensionBound := by
  intro Ω₁ Ω₂ _ _ _ _ _ _ μ _ ν _ d u v sR sC lam γ t hlam hlam1 hP hQ ht htl hγ hE
  set E := signedExp μ ν (signM sR sC u v)
  set γ' := γ ^ ((36 : ℝ) / 25) with hγ'
  have hγ'0 : 0 < γ' := Real.rpow_pos_of_pos hγ _
  have hfin : Module.finrank (ZMod 2) (Fin d → ZMod 2) = d := Module.finrank_fin_fun (ZMod 2)
  -- Theorem 5 for both map laws
  have hu : Measurable u := .of_discrete
  have hv : Measurable v := .of_discrete
  have : IsProbabilityMeasure (μ.map u) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map v) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have t5P := theorem5 (Fin d → ZMod 2) (μ.map u) lam hlam hlam1 (by rw [hfin]; exact hP) t htl
  have t5Q := theorem5 (Fin d → ZMod 2) (ν.map v) lam hlam hlam1 (by rw [hfin]; exact hQ) t htl
  rw [hfin] at t5P t5Q
  -- atoms are at most `M = 2^{−3d/4}`
  set M : ℝ := (2 : ℝ) ^ (-(3 / 4 * (d : ℝ))) with hMdef
  have hMexp : exp (-(3 / 4 * (d : ℝ) * log 2)) = M := by
    rw [hMdef, Real.rpow_def_of_pos two_pos]; congr 1; ring
  have atom : ∀ (Q : Measure (Fin d → ZMod 2)),
      3 / 4 * (d : ℝ) * log 2 ≤ minEntropy Q → ∀ a, Q.real {a} ≤ M := fun Q hQ a ↦ by
    rw [← hMexp]
    exact (atom_le_exp_minEntropy Q a).trans (exp_le_exp.mpr (by linarith))
  have sum1 : ∀ (Q : Measure (Fin d → ZMod 2)) [IsProbabilityMeasure Q], ∑ a, Q.real {a} = 1 :=
    fun Q _ ↦ by rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have : IsProbabilityMeasure (convPow (μ.map u) t) := by
    unfold convPow
    exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure (convPow (ν.map v) t) := by
    unfold convPow
    exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      inferInstance
  have nP := sum_sq_le_max _ (fun _ ↦ measureReal_nonneg) (sum1 _) M (atom _ t5P)
  have nQ := sum_sq_le_max _ (fun _ ↦ measureReal_nonneg) (sum1 _) M (atom _ t5Q)
  -- Walsh: `S² ≤ 2^d M² = (2^{−d/4})²`
  set S := ∑ c, (convPow (ν.map v) t).real {c} *
    ∑ a, (convPow (μ.map u) t).real {a} * chr (c ⬝ᵥ a)
  have hW := walsh_bound (fun a ↦ (convPow (μ.map u) t).real {a})
    (fun c ↦ (convPow (ν.map v) t).real {c})
  set B : ℝ := (2 : ℝ) ^ (-(d : ℝ) / 4) with hBdef
  have hB : 0 < B := Real.rpow_pos_of_pos two_pos _
  have hM0 : 0 ≤ M := (Real.rpow_pos_of_pos two_pos _).le
  have hsqP : 0 ≤ ∑ a, (convPow (μ.map u) t).real {a} ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpow : (2 : ℝ) ^ d * (M * M) = B ^ 2 := by
    rw [hMdef, hBdef, ← Real.rpow_natCast (2 : ℝ) d, sq,
      ← Real.rpow_add two_pos (-(3 / 4 * (d : ℝ))) (-(3 / 4 * (d : ℝ))),
      ← Real.rpow_add two_pos (d : ℝ), ← Real.rpow_add two_pos (-(d : ℝ) / 4) (-(d : ℝ) / 4)]
    congr 1; ring
  have hS2 : S ^ 2 ≤ B ^ 2 := by
    rw [← hpow]
    refine hW.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul nQ nP hsqP hM0
  have hSB : S ≤ B := by nlinarith
  -- `γ'^{t²} ≤ E^{t²} ≤ S`
  have hJ := jensen_two_rounds μ ν u v sR sC ht
  have hγE : γ' ^ (t * t) ≤ E ^ (t * t) := pow_le_pow_left₀ hγ'0.le hE _
  have hmain : γ' ^ (t * t) ≤ B := hγE.trans (hJ.trans hSB)
  -- take `log₂`
  have hlog := Real.logb_le_logb_of_le (b := 2) one_lt_two (pow_pos hγ'0 _) hmain
  rw [Real.logb_pow, Real.logb_rpow two_pos (by norm_num), hγ',
    Real.logb_rpow_eq_mul_logb_of_pos hγ] at hlog
  rw [one_div, Real.logb_inv]
  push_cast at hlog
  nlinarith [hlog]

end Duality

#print axioms Duality.dimensionBound
