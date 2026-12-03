import PFR.Kullback

/-!
# KL facts used in Theorem 5 of `approximate-duality.pdf` (p. 5)

Quoted from the proof of Theorem 5:

> (K1) For any laws M, Q with supp M ⊆ supp Q, H(M) + D_KL(M‖Q) = 𝔼_{x∼M}[−log Q(x)] ≥ H∞(Q).
> (K2) Relative entropy contracts under projection [...]
> (K3) For each f, the sum of the marginal divergences is at most D_KL(R_f ‖ P^{⊗t}). Their
>      difference from the joint divergence is Σᵢ H(R_{i,f}) − H(R_f) ≥ 0.
> (K4) Averaging the joint divergence, and splitting the ratio through R, gives
>      𝔼_f D_KL(R_f ‖ P^{⊗t}) = D_KL(R ‖ P^{⊗t}) + I(X; F).

**Encoding.** A law `M` is the law of a random variable `X` under `μ`. The reference law `Q` is a
measure on the finite space, used as `KL[X ; μ # id ; Q]` (PFR's `KLDiv`, natural logs).
"supp M ⊆ supp Q" is `habs : ∀ x, Q.real {x} = 0 → (μ.map X).real {x} = 0`. PFR's `KLDiv` is a
real number, so this hypothesis is needed for the identities to hold.
`H∞(Q) = −log max_x Q(x)` (`minEntropy`). The cross-entropy `𝔼_{x∼M}[−log Q(x)]` is `crossEnt`.
-/

open MeasureTheory ProbabilityTheory Real

namespace Duality

variable {Ω S T : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Cross-entropy `𝔼_{x∼law X}[−log Q(x)]`. -/
noncomputable def crossEnt (X : Ω → S) (μ : Measure Ω) (Q : Measure S) : ℝ :=
  ∑ x, (μ.map X).real {x} * (-log (Q.real {x}))

/-- Min-entropy `H∞(Q) = −log max_x Q(x)`. -/
noncomputable def minEntropy (Q : Measure S) : ℝ := -log (⨆ x, Q.real {x})

omit [Fintype S] [DiscreteMeasurableSpace S] in
/-- Real-valued version of `sum_measure_singleton`. -/
lemma sum_real_singleton [MeasurableSingletonClass S] (ν : Measure S) [IsFiniteMeasure ν]
    (s : Finset S) : ∑ x ∈ s, ν.real {x} = ν.real s := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]

/-- Pushforward along `f`, at a point: the sum over the fibre. -/
lemma map_comp_real_singleton [IsFiniteMeasure μ] [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T]
    [DecidableEq T] {X : Ω → S} (hX : Measurable X) (f : S → T) (y : T) :
    (μ.map (f ∘ X)).real {y} = ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), (μ.map X).real {x} := by
  have hf : Measurable f := .of_discrete
  rw [← Measure.map_map hf hX, map_measureReal_apply hf (.singleton y), sum_real_singleton]
  congr 1
  ext x; simp

omit [DiscreteMeasurableSpace S] in
/-- **Cross-entropy identity.** Under `supp M ⊆ supp Q`, `D(M‖Q) = 𝔼_M[−log Q] − H(M)`. -/
lemma KLDiv_eq_crossEnt_sub [IsZeroOrProbabilityMeasure μ] {X : Ω → S} {Q : Measure S}
    (habs : ∀ x, Q.real {x} = 0 → (μ.map X).real {x} = 0) :
    KL[X ; μ # id ; Q] = crossEnt X μ Q - H[X ; μ] := by
  rw [KLDiv_eq_sum, entropy_eq_sum, tsum_fintype, crossEnt, ← Finset.sum_sub_distrib,
    Measure.map_id]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set p := (μ.map X).real {x}
  set q := Q.real {x}
  by_cases hp : p = 0
  · simp [hp]
  have hq : q ≠ 0 := fun hq ↦ hp (habs x hq)
  rw [log_div hp hq, negMulLog]
  ring

/-- `𝔼_M[−log Q] ≥ H∞(Q)` under `supp M ⊆ supp Q`. -/
lemma minEntropy_le_crossEnt [IsProbabilityMeasure μ] {X : Ω → S} (hX : Measurable X)
    {Q : Measure S} [IsFiniteMeasure Q] (habs : ∀ x, Q.real {x} = 0 → (μ.map X).real {x} = 0) :
    minEntropy Q ≤ crossEnt X μ Q := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  set m := ⨆ x, Q.real {x}
  have hle : ∀ x, Q.real {x} ≤ m := fun x ↦
    le_ciSup (f := fun x ↦ Q.real {x}) (Set.finite_range _).bddAbove x
  have hsum : ∑ x, (μ.map X).real {x} = 1 := by
    rw [sum_real_singleton, Finset.coe_univ, probReal_univ]
  unfold minEntropy crossEnt
  calc -log m = ∑ x, (μ.map X).real {x} * (-log m) := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ x, (μ.map X).real {x} * (-log (Q.real {x})) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hp : (μ.map X).real {x} = 0
      · simp [hp]
      have hq : 0 < Q.real {x} :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm fun h ↦ hp (habs x h))
      exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hq (hle x))) measureReal_nonneg

/-- **(K1)**, p. 5: for `supp M ⊆ supp Q`, `H(M) + D(M‖Q) = 𝔼_{x∼M}[−log Q(x)] ≥ H∞(Q)`. -/
theorem entropy_add_KLDiv_ge_minEntropy [IsProbabilityMeasure μ] {X : Ω → S}
    (hX : Measurable X) {Q : Measure S} [IsFiniteMeasure Q]
    (habs : ∀ x, Q.real {x} = 0 → (μ.map X).real {x} = 0) :
    H[X ; μ] + KL[X ; μ # id ; Q] = crossEnt X μ Q ∧
      minEntropy Q ≤ H[X ; μ] + KL[X ; μ # id ; Q] := by
  have h := KLDiv_eq_crossEnt_sub habs
  refine ⟨by linarith, ?_⟩
  linarith [minEntropy_le_crossEnt hX habs]

/-- **(K2)**, p. 5: relative entropy contracts under any map `f` (in particular, under the
projection `π_W`): `D(f_*M ‖ f_*Q) ≤ D(M‖Q)` for `supp M ⊆ supp Q`. -/
theorem KLDiv_map_le [IsProbabilityMeasure μ] [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] {X : Ω → S} (hX : Measurable X) {Q : Measure S}
    [IsFiniteMeasure Q] (f : S → T) (habs : ∀ x, Q.real {x} = 0 → (μ.map X).real {x} = 0) :
    KL[f ∘ X ; μ # id ; Q.map f] ≤ KL[X ; μ # id ; Q] := by
  classical
  rw [KLDiv_eq_sum, KLDiv_eq_sum, Measure.map_id, Measure.map_id,
    ← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have e1 := map_comp_real_singleton (μ := μ) hX f y
  have e2 : (Q.map f).real {y} = ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), Q.real {x} := by
    rw [map_measureReal_apply .of_discrete (.singleton y), sum_real_singleton]
    congr 1; ext x; simp
  rw [e1, e2]
  exact sum_mul_log_div_leq (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_nonneg)
    (fun x _ hq ↦ habs x hq)

omit [DiscreteMeasurableSpace S] in
/-- `𝔼_{x∼M}[−log M(x)] = H(M)`. -/
lemma crossEnt_self [IsZeroOrProbabilityMeasure μ] (X : Ω → S) :
    crossEnt X μ (μ.map X) = H[X ; μ] := by
  rw [entropy_eq_sum, tsum_fintype, crossEnt]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [negMulLog]; ring

section Tuple

variable {t : ℕ}

/-- The joint variable `(X₁, …, X_t)`. -/
def joint (X : Fin t → Ω → S) : Ω → (Fin t → S) := fun ω i ↦ X i ω

omit [Fintype S] [DiscreteMeasurableSpace S] in
lemma measurable_joint {X : Fin t → Ω → S} (hX : ∀ i, Measurable (X i)) :
    Measurable (joint X) := measurable_pi_iff.mpr hX

/-- The `i`-th marginal of the joint law is the sum over the fibre `{x | x i = s}`. -/
lemma marginal_eq_sum [IsFiniteMeasure μ] {X : Fin t → Ω → S} (hX : ∀ i, Measurable (X i))
    [DecidableEq S] (i : Fin t) (s : S) :
    (μ.map (X i)).real {s}
      = ∑ x ∈ Finset.univ.filter (fun x : Fin t → S ↦ x i = s), (μ.map (joint X)).real {x} :=
  map_comp_real_singleton (measurable_joint hX) (fun x ↦ x i) s

omit [Fintype S] [DiscreteMeasurableSpace S] in
lemma pi_real_singleton (Q : Fin t → Measure S) [∀ i, IsProbabilityMeasure (Q i)]
    (x : Fin t → S) : (Measure.pi Q).real {x} = ∏ i, (Q i).real {x i} := by
  rw [← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Cross-entropy against a product law splits over coordinates. -/
lemma crossEnt_pi [IsProbabilityMeasure μ] {X : Fin t → Ω → S} (hX : ∀ i, Measurable (X i))
    (Q : Fin t → Measure S) [∀ i, IsProbabilityMeasure (Q i)]
    (habs : ∀ x, (μ.map (joint X)).real {x} ≠ 0 → ∀ i, (Q i).real {x i} ≠ 0) :
    crossEnt (joint X) μ (Measure.pi Q) = ∑ i, crossEnt (X i) μ (Q i) := by
  classical
  unfold crossEnt
  calc ∑ x, (μ.map (joint X)).real {x} * -log ((Measure.pi Q).real {x})
      = ∑ x, ∑ i, (μ.map (joint X)).real {x} * -log ((Q i).real {x i}) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hp : (μ.map (joint X)).real {x} = 0
        · simp [hp]
        rw [pi_real_singleton, Real.log_prod (fun i _ ↦ habs x hp i), ← Finset.mul_sum,
          Finset.sum_neg_distrib]
    _ = ∑ i, ∑ x, (μ.map (joint X)).real {x} * -log ((Q i).real {x i}) := Finset.sum_comm
    _ = ∑ i, ∑ s, (μ.map (X i)).real {s} * -log ((Q i).real {s}) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_fiberwise Finset.univ (fun x : Fin t → S ↦ x i)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [marginal_eq_sum hX i s, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]

/-- **(K3)**, p. 5: for a joint law `R` of `(X₁, …, X_t)` with `supp R ⊆ supp P^{⊗t}`,
`D(R‖P^{⊗t}) − Σᵢ D(Rᵢ‖P) = Σᵢ H(Rᵢ) − H(R) ≥ 0`. -/
theorem sum_KLDiv_marginals_le [IsProbabilityMeasure μ] {X : Fin t → Ω → S}
    (hX : ∀ i, Measurable (X i)) (P : Measure S) [IsProbabilityMeasure P]
    (habs : ∀ x, (μ.map (joint X)).real {x} ≠ 0 → ∀ i, P.real {x i} ≠ 0) :
    KL[joint X ; μ # id ; Measure.pi (fun _ ↦ P)] - ∑ i, KL[X i ; μ # id ; P]
        = ∑ i, H[X i ; μ] - H[joint X ; μ] ∧
      ∑ i, KL[X i ; μ # id ; P] ≤ KL[joint X ; μ # id ; Measure.pi (fun _ ↦ P)] := by
  classical
  have hJ := measurable_joint hX
  -- Absolute continuity for the joint law and for each marginal.
  have habsJ : ∀ x, (Measure.pi (fun _ ↦ P)).real {x} = 0 → (μ.map (joint X)).real {x} = 0 := by
    intro x hx
    by_contra hp
    rw [pi_real_singleton, Finset.prod_eq_zero_iff] at hx
    obtain ⟨i, -, hi⟩ := hx
    exact habs x hp i hi
  have habsi : ∀ i s, P.real {s} = 0 → (μ.map (X i)).real {s} = 0 := by
    intro i s hs
    rw [marginal_eq_sum hX i s]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_contra hp
    exact habs x hp i ((Finset.mem_filter.mp hx).2 ▸ hs)
  have e1 := KLDiv_eq_crossEnt_sub (μ := μ) habsJ
  have e2 : ∀ i, KL[X i ; μ # id ; P] = crossEnt (X i) μ P - H[X i ; μ] :=
    fun i ↦ KLDiv_eq_crossEnt_sub (habsi i)
  have e3 := crossEnt_pi (μ := μ) hX (fun _ ↦ P) habs
  have hid : KL[joint X ; μ # id ; Measure.pi (fun _ ↦ P)] - ∑ i, KL[X i ; μ # id ; P]
      = ∑ i, H[X i ; μ] - H[joint X ; μ] := by
    rw [e1, e3, Finset.sum_congr rfl fun i _ ↦ e2 i, Finset.sum_sub_distrib]
    ring
  refine ⟨hid, ?_⟩
  -- `Σ H(Rᵢ) − H(R) = D(R ‖ ⊗ Rᵢ) ≥ 0`.
  have hmarg : ∀ x, (μ.map (joint X)).real {x} ≠ 0 → ∀ i, (μ.map (X i)).real {x i} ≠ 0 := by
    intro x hp i h0
    rw [marginal_eq_sum hX i (x i)] at h0
    have hmem : x ∈ Finset.univ.filter (fun y : Fin t → S ↦ y i = x i) := by simp
    have := Finset.single_le_sum (f := fun y ↦ (μ.map (joint X)).real {y})
      (fun _ _ ↦ measureReal_nonneg) hmem
    exact hp (le_antisymm (h0 ▸ this) measureReal_nonneg)
  have : ∀ i, IsProbabilityMeasure (μ.map (X i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  have e4 : ∑ i, H[X i ; μ] = crossEnt (joint X) μ (Measure.pi fun i ↦ μ.map (X i)) := by
    rw [crossEnt_pi hX _ hmarg]
    exact Finset.sum_congr rfl fun i _ ↦ (crossEnt_self (X i)).symm
  have habsM : ∀ x, (Measure.pi fun i ↦ μ.map (X i)).real {x} = 0 →
      (μ.map (joint X)).real {x} = 0 := by
    intro x hx
    by_contra hp
    rw [pi_real_singleton, Finset.prod_eq_zero_iff] at hx
    obtain ⟨i, -, hi⟩ := hx
    exact hmarg x hp i hi
  have e5 := KLDiv_eq_crossEnt_sub (μ := μ) habsM
  have hnn : 0 ≤ KL[joint X ; μ # id ; Measure.pi fun i ↦ μ.map (X i)] := by
    apply KLDiv_nonneg
    intro x hx
    rw [Measure.map_id] at hx
    have := habsM x (by simp [measureReal_def, hx])
    exact (measureReal_eq_zero_iff).mp this
  linarith

end Tuple

/-- **(K4)**, p. 5: averaging over a record `F`,
`𝔼_f D(L(X | F = f) ‖ Q) = D(L(X) ‖ Q) + I(X; F)`, for `supp L(X) ⊆ supp Q`. -/
theorem sum_cond_KLDiv [IsProbabilityMeasure μ] [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] {X : Ω → S} {F : Ω → T} (hX : Measurable X) (hF : Measurable F)
    (Q : Measure S) [IsFiniteMeasure Q]
    (habs : ∀ x, Q.real {x} = 0 → (μ.map X).real {x} = 0) :
    ∑ f, μ.real (F ⁻¹' {f}) * KL[X ; μ[|F ⁻¹' {f}] # id ; Q]
      = KL[X ; μ # id ; Q] + I[X : F ; μ] := by
  -- Absolute continuity for each conditional law.
  have habsf : ∀ f x, Q.real {x} = 0 → ((μ[|F ⁻¹' {f}]).map X).real {x} = 0 := by
    intro f x hx
    have h0 : μ (X ⁻¹' {x}) = 0 := by
      have := habs x hx
      rw [map_measureReal_apply hX (.singleton x)] at this
      exact (measureReal_eq_zero_iff).mp this
    rw [map_measureReal_apply hX (.singleton x), measureReal_def,
      cond_absolutelyContinuous h0, ENNReal.toReal_zero]
  have eKL : ∀ f, KL[X ; μ[|F ⁻¹' {f}] # id ; Q]
      = crossEnt X (μ[|F ⁻¹' {f}]) Q - H[X ; μ[|F ⁻¹' {f}]] :=
    fun f ↦ KLDiv_eq_crossEnt_sub (habsf f)
  -- Law of total probability, pointwise.
  have htot : ∀ x, ∑ f, μ.real (F ⁻¹' {f}) * ((μ[|F ⁻¹' {f}]).map X).real {x}
      = (μ.map X).real {x} := by
    intro x
    set A := X ⁻¹' {x}
    have hA : MeasurableSet A := hX (.singleton x)
    have term : ∀ f, μ.real (F ⁻¹' {f}) * ((μ[|F ⁻¹' {f}]).map X).real {x}
        = ((μ.restrict A).map F).real {f} := by
      intro f
      have hs : MeasurableSet (F ⁻¹' {f}) := hF (.singleton f)
      rw [map_measureReal_apply hX (.singleton x), map_measureReal_apply hF (.singleton f),
        measureReal_restrict_apply hs, measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_mul, mul_comm, cond_mul_eq_inter' hs (measure_ne_top _ _)]
    rw [Finset.sum_congr rfl fun f _ ↦ term f, sum_real_singleton, Finset.coe_univ,
      map_measureReal_apply hF MeasurableSet.univ, Set.preimage_univ,
      measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      map_measureReal_apply hX (.singleton x)]
  have hCE : ∑ f, μ.real (F ⁻¹' {f}) * crossEnt X (μ[|F ⁻¹' {f}]) Q = crossEnt X μ Q := by
    unfold crossEnt
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← htot x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  have hH : ∑ f, μ.real (F ⁻¹' {f}) * H[X ; μ[|F ⁻¹' {f}]] = H[X | F ; μ] :=
    (condEntropy_eq_sum_fintype X F μ hF).symm
  have hI := mutualInfo_eq_entropy_sub_condEntropy hX hF μ
  rw [KLDiv_eq_crossEnt_sub habs, Finset.sum_congr rfl fun f _ ↦ by rw [eKL f],
    show (∑ f, μ.real (F ⁻¹' {f}) * (crossEnt X (μ[|F ⁻¹' {f}]) Q - H[X ; μ[|F ⁻¹' {f}]]))
      = ∑ f, μ.real (F ⁻¹' {f}) * crossEnt X (μ[|F ⁻¹' {f}]) Q
        - ∑ f, μ.real (F ⁻¹' {f}) * H[X ; μ[|F ⁻¹' {f}]] by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun f _ ↦ by ring,
    hCE, hH, hI]
  ring

end Duality

#print axioms Duality.entropy_add_KLDiv_ge_minEntropy
#print axioms Duality.KLDiv_map_le
#print axioms Duality.sum_KLDiv_marginals_le
#print axioms Duality.sum_cond_KLDiv

