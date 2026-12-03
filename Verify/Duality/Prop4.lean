import Verify.Duality.Bridge

/-!
# Proposition 4 of `approximate-duality.pdf` (p. 4)

> **Proposition 4.** For every integer k ≥ 1, one can construct a record F and a subspace W ≤ E
> determined by F such that
>   I(X; F) ≤ (24000/19)h,   𝔼 dim W ≤ (21/19)h,                       (2)
>   H(π_W Xᵢ | F) ≤ 2·20^{−k}h   (1 ≤ i ≤ t).                           (3)

This follows the rigorous version in `papers/prop4-rigorous.md` §3. Records are built in rounds.
In round `j+1`, each past record value `f` gets fresh uniform coefficients, which are independent
of everything so far. The round observes the projected tuple `π_{w(f)} X` through Lemma 3
(`Duality.lemma3_record`'s ingredients), and the new subspace is the inverse image of Lemma 3's
subspace.

The probability space is built explicitly. One round replaces `Ω` by `Ω × Π_f Key(i_f)`, with the
product of `μ` and uniform laws. All entropies are in nats, so `dim` carries a factor `log 2`.
-/

open MeasureTheory ProbabilityTheory Real Function

set_option linter.unusedSectionVars false

namespace Duality

/-! ## Quotients -/

section Quot

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

lemma two_nsmul_eq_zero' (x : G) : (2 : ℕ) • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
  have : ((2 : ℕ) : ZMod 2) = 0 := rfl
  rw [this, zero_smul]

/-- `G ⧸ W` is again an `F₂`-vector space. -/
instance instModuleQuotW (W : Submodule (ZMod 2) G) : Module (ZMod 2) (G ⧸ W.toAddSubgroup) :=
  QuotientAddGroup.zmodModule (n := 2) fun x ↦ by rw [two_nsmul_eq_zero']; exact zero_mem _

noncomputable instance instFintypeQuotW [Finite G] (W : Submodule (ZMod 2) G) :
    Fintype (G ⧸ W.toAddSubgroup) := Fintype.ofFinite _

/-- The quotient map as an `F₂`-linear map. -/
def Lπ (W : Submodule (ZMod 2) G) : G →ₗ[ZMod 2] G ⧸ W.toAddSubgroup :=
  (QuotientAddGroup.mk' W.toAddSubgroup).toZModLinearMap 2

lemma Lπ_apply (W : Submodule (ZMod 2) G) (x : G) : Lπ W x = piW W x := rfl

lemma ker_Lπ (W : Submodule (ZMod 2) G) : LinearMap.ker (Lπ W) = W := by
  ext x
  simp [LinearMap.mem_ker, Lπ_apply, QuotientAddGroup.eq_zero_iff]

lemma Lπ_surjective (W : Submodule (ZMod 2) G) : Surjective (Lπ W) :=
  QuotientAddGroup.mk'_surjective _

/-- `dim (π_W⁻¹ W') = dim W + dim W'` (Prop. 4 proof: "The increase in dimension is exactly the
dimension of that chosen subspace"). -/
lemma finrank_comap_Lπ [Finite G] (W : Submodule (ZMod 2) G)
    (W' : Submodule (ZMod 2) (G ⧸ W.toAddSubgroup)) :
    Module.finrank (ZMod 2) (W'.comap (Lπ W))
      = Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) W' := by
  set p := W'.comap (Lπ W)
  have h := LinearMap.finrank_range_add_finrank_ker ((Lπ W).domRestrict p)
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective (Lπ_surjective W),
    LinearMap.ker_domRestrict, ker_Lπ] at h
  have hle : W ≤ p := fun x hx ↦ by
    have : Lπ W x = 0 := by rw [← LinearMap.mem_ker, ker_Lπ]; exact hx
    simp [p, Submodule.mem_comap, this]
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  omega

/-- Quotienting by `π_W⁻¹ W'` is the same as quotienting by `W` and then by `W'`. -/
noncomputable def quotQuot (W : Submodule (ZMod 2) G) (W' : Submodule (ZMod 2) (G ⧸ W.toAddSubgroup)) :
    G ⧸ (W'.comap (Lπ W)).toAddSubgroup →+ (G ⧸ W.toAddSubgroup) ⧸ W'.toAddSubgroup :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' W'.toAddSubgroup).comp
    (QuotientAddGroup.mk' W.toAddSubgroup)) (fun x hx ↦ by
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff]
      exact hx)

lemma quotQuot_injective (W : Submodule (ZMod 2) G)
    (W' : Submodule (ZMod 2) (G ⧸ W.toAddSubgroup)) : Injective (quotQuot W W') := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    rw [QuotientAddGroup.eq_zero_iff]
    simp only [quotQuot, QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at ha
    exact ha

lemma piW_comap_eq (W : Submodule (ZMod 2) G) (W' : Submodule (ZMod 2) (G ⧸ W.toAddSubgroup)) :
    piW W' ∘ piW W = quotQuot W W' ∘ piW (W'.comap (Lπ W)) := by
  funext x; rfl

variable [Finite G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- `H(π_{π_W⁻¹W'} Z) = H(π_{W'} π_W Z)`. -/
lemma entropy_piW_comap {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {Z : Ω → G}
    (hZ : Measurable Z) (W : Submodule (ZMod 2) G)
    (W' : Submodule (ZMod 2) (G ⧸ W.toAddSubgroup)) :
    H[piW (W'.comap (Lπ W)) ∘ Z ; ρ] = H[piW W' ∘ (piW W ∘ Z) ; ρ] := by
  rw [← comp_assoc, piW_comap_eq, comp_assoc,
    entropy_comp_of_injective ρ (Measurable.of_discrete.comp hZ) _ (quotQuot_injective W W')]

lemma piW_bot_injective : Injective (piW (⊥ : Submodule (ZMod 2) G)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at ha
  simpa using ha

/-- Coordinatewise projection of a tuple. -/
def πt {t : ℕ} (W : Submodule (ZMod 2) G) : (Fin t → G) → Fin t → G ⧸ W.toAddSubgroup :=
  fun x j ↦ piW W (x j)

lemma S_πt {t : ℕ} (W : Submodule (ZMod 2) G) (a : Coef t) :
    S coord a ∘ πt W = piW W ∘ S (coord (G := G)) a := by
  funext x
  simp only [comp_apply, S, coord, πt, ← Lπ_apply, map_sum, map_smul]

end Quot

/-! ## Measures -/

section Meas

variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K]

lemma prod_cond_prod (μ : Measure Ω) (ν : Measure K) [IsProbabilityMeasure ν] [IsFiniteMeasure μ]
    {A : Set Ω} :
    (μ.prod ν)[|A ×ˢ Set.univ] = μ[|A].prod ν := by
  unfold ProbabilityTheory.cond
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_prod, measure_univ, mul_one,
    Measure.prod_smul_left]

lemma indepFun_fst_snd' (μ : Measure Ω) (ν : Measure K) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IndepFun Prod.fst Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  simp

lemma real_inter_eq (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    (u : Set Ω) : μ.real (s ∩ u) = μ.real s * (μ[|s]).real u := by
  rw [measureReal_def, ← cond_mul_eq_inter' hs (measure_ne_top _ _) u, ENNReal.toReal_mul,
    mul_comm]
  rfl

lemma sum_real_preimage {R : Type*} [Fintype R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (ν : Measure Ω) [IsProbabilityMeasure ν] {F : Ω → R}
    (hF : Measurable F) : ∑ r, ν.real (F ⁻¹' {r}) = 1 := by
  have : IsProbabilityMeasure (ν.map F) := (Measure.isProbabilityMeasure_map_iff
    hF.aemeasurable).mpr inferInstance
  simp_rw [← map_measureReal_apply hF (.singleton _)]
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

end Meas

/-! ## Records after some rounds, and one round of the construction -/

/-- The data after some rounds: a probability space carrying the tuple `X` and a finite record
`F`, with an `F`-measurable subspace `w(F)`. -/
structure RecData (G : Type) [AddCommGroup G] [Module (ZMod 2) G] [MeasurableSpace G] (t : ℕ)
    where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  X : Ω → Fin t → G
  hX : Measurable X
  R : Type
  [fR : Fintype R]
  [mR : MeasurableSpace R]
  [dR : DiscreteMeasurableSpace R]
  F : Ω → R
  hF : Measurable F
  w : R → Submodule (ZMod 2) G

attribute [instance] RecData.mΩ RecData.prob RecData.fR RecData.mR RecData.dR

namespace RecData

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G] {t : ℕ} (D : RecData G t)

/-- `I(X ; F)`. -/
noncomputable def info : ℝ := I[D.X : D.F ; D.μ]
/-- `𝔼 dim W · log 2`. -/
noncomputable def dim : ℝ := dimRec D.μ D.F D.w
/-- `r = 𝔼_a H(π_W S_a | F)`. -/
noncomputable def r : ℝ := rRec D.μ D.X D.F D.w

/-- Law of the projected tuple `π_{w(f)} X` given `F = f`. -/
noncomputable def Q (f : D.R) : Measure (Fin t → G ⧸ (D.w f).toAddSubgroup) :=
  (D.μ[|D.F ⁻¹' {f}]).map (πt (D.w f) ∘ D.X)

/-- The index `i` of Lemma 3 for the law `Q f` ("Choose a deterministic 0 ≤ i < 1200"). -/
noncomputable def idx (f : D.R) : ℕ := Classical.epsilon fun i ↦ i < 1200 ∧
  obsEnt (D.Q f) (i + 1) ≤ 1200 * hseq (D.Q f) 0 ∧ DimAvg (D.Q f) i ≤ 21 / 20 * hseq (D.Q f) 0 ∧
  RAvg (D.Q f) i ≤ hseq (D.Q f) 0 / 20

lemma measurable_πX (f : D.R) : Measurable (πt (t := t) (D.w f) ∘ D.X) :=
  Measurable.of_discrete.comp D.hX

lemma prob_Q (f : D.R) (hf : D.μ (D.F ⁻¹' {f}) ≠ 0) : IsProbabilityMeasure (D.Q f) := by
  have : IsProbabilityMeasure (D.μ[|D.F ⁻¹' {f}]) := cond_isProbabilityMeasure hf
  exact (Measure.isProbabilityMeasure_map_iff (D.measurable_πX f).aemeasurable).mpr inferInstance

lemma idx_spec (f : D.R) (hf : D.μ (D.F ⁻¹' {f}) ≠ 0) : D.idx f < 1200 ∧
    obsEnt (D.Q f) (D.idx f + 1) ≤ 1200 * hseq (D.Q f) 0 ∧
    DimAvg (D.Q f) (D.idx f) ≤ 21 / 20 * hseq (D.Q f) 0 ∧
    RAvg (D.Q f) (D.idx f) ≤ hseq (D.Q f) 0 / 20 := by
  have := D.prob_Q f hf
  exact Classical.epsilon_spec (lemma3_law (D.Q f))

/-- Fresh randomness for every past record value. -/
abbrev KeyP := ∀ f : D.R, Key t (D.idx f)

/-- Independent uniform coefficients for each past record value. -/
noncomputable abbrev unif : Measure D.KeyP := Measure.pi fun _ ↦ uniformOn Set.univ

/-- The enlarged probability space. -/
abbrev Ω' := D.Ω × D.KeyP

noncomputable abbrev μ' : Measure D.Ω' := D.μ.prod D.unif

def X' : D.Ω' → Fin t → G := D.X ∘ Prod.fst

def ξf (f : D.R) : D.Ω' → Key t (D.idx f) := fun p ↦ p.2 f

def Vf (f : D.R) : D.Ω' → Fin t → G ⧸ (D.w f).toAddSubgroup := fun p ↦ πt (D.w f) (D.X p.1)

/-- The round record for past value `f`: fresh coefficients and the projected partial sums. -/
noncomputable def recf (f : D.R) := roundRecord (D.ξf f) (D.Vf f) (theta3 (D.idx f))

abbrev Rec (f : D.R) := Key t (D.idx f) × (Fin (D.idx f + 1) → G ⧸ (D.w f).toAddSubgroup)

/-- New record values: a past value with this round's record for it. -/
def R' := Σ f : D.R, D.Rec f

noncomputable instance : Fintype D.R' := inferInstanceAs (Fintype (Σ f : D.R, D.Rec f))
instance : MeasurableSpace D.R' := ⊤
instance : DiscreteMeasurableSpace D.R' := ⟨fun _ ↦ trivial⟩

/-- `F^{(j+1)} = (F^{(j)}, G)`. -/
noncomputable def F' : D.Ω' → D.R' := fun p ↦ ⟨D.F p.1, D.recf (D.F p.1) p⟩

/-- `W_{j+1}`: the inverse image in `G` of Lemma 3's subspace of `G ⧸ W_j`. -/
noncomputable def w' : D.R' → Submodule (ZMod 2) G :=
  fun r ↦ (wRec (D.Q r.1) (D.idx r.1) r.2).comap (Lπ (D.w r.1))

lemma hX' : Measurable D.X' := D.hX.comp measurable_fst

lemma hξf (f : D.R) : Measurable (D.ξf f) := (measurable_pi_apply f).comp measurable_snd

lemma hVf (f : D.R) : Measurable (D.Vf f) := (Measurable.of_discrete (f := πt (D.w f))).comp D.hX'

lemma hrecf (f : D.R) : Measurable (D.recf f) :=
  (D.hξf f).prodMk ((measurable_of_countable (uncurry (theta3 (G := G ⧸ (D.w f).toAddSubgroup)
    (D.idx f)))).comp ((D.hξf f).prodMk (D.hVf f)))

lemma hF' : Measurable D.F' := by
  let Φ : D.R × (Fin t → G) × D.KeyP → D.R' := fun q ↦
    ⟨q.1, (q.2.2 q.1, theta3 (D.idx q.1) (q.2.2 q.1) (πt (D.w q.1) q.2.1))⟩
  exact (measurable_of_countable Φ).comp
    ((D.hF.comp measurable_fst).prodMk ((D.hX.comp measurable_fst).prodMk measurable_snd))

lemma hFfst : Measurable (D.F ∘ Prod.fst : D.Ω' → D.R) := D.hF.comp measurable_fst

lemma sigma_mk_eq_iff {β : D.R → Type} (Gv : ∀ f, β f) (a f : D.R) (g : β f) :
    (⟨a, Gv a⟩ : Sigma β) = ⟨f, g⟩ ↔ a = f ∧ Gv f = g := by
  constructor
  · intro h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    exact ⟨rfl, eq_of_heq h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma preimage_F' (f : D.R) (g : D.Rec f) :
    D.F' ⁻¹' {(⟨f, g⟩ : D.R')} = (D.F ∘ Prod.fst) ⁻¹' {f} ∩ D.recf f ⁻¹' {g} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, comp_apply]
  exact D.sigma_mk_eq_iff (fun a ↦ D.recf a p) (D.F p.1) f g

lemma A_eq (f : D.R) :
    (D.F ∘ Prod.fst : D.Ω' → D.R) ⁻¹' {f} = (D.F ⁻¹' {f}) ×ˢ Set.univ := by
  ext; simp

/-- The law of the enlarged space given the past record value `f`. -/
noncomputable abbrev ν (f : D.R) : Measure D.Ω' := D.μ'[|(D.F ∘ Prod.fst) ⁻¹' {f}]

lemma ν_eq (f : D.R) : D.ν f = (D.μ[|D.F ⁻¹' {f}]).prod D.unif := by
  rw [ν, A_eq, μ', prod_cond_prod]

lemma real_A (f : D.R) :
    D.μ'.real ((D.F ∘ Prod.fst) ⁻¹' {f}) = D.μ.real (D.F ⁻¹' {f}) := by
  rw [A_eq, measureReal_def, μ', Measure.prod_prod, measure_univ, mul_one]
  rfl

/-- Splitting a sum over new record values into past values and this round's values. -/
lemma sum_split (φ : D.R' → Measure D.Ω' → ℝ) :
    ∑ r : D.R', D.μ'.real (D.F' ⁻¹' {r}) * φ r (D.μ'[|D.F' ⁻¹' {r}])
      = ∑ f, D.μ.real (D.F ⁻¹' {f}) * ∑ g : D.Rec f,
          (D.ν f).real (D.recf f ⁻¹' {g}) * φ ⟨f, g⟩ ((D.ν f)[|D.recf f ⁻¹' {g}]) := by
  refine (Fintype.sum_sigma _).trans ?_
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hA : MeasurableSet ((D.F ∘ Prod.fst : D.Ω' → D.R) ⁻¹' {f}) := D.hFfst (.singleton f)
  have hB : MeasurableSet (D.recf f ⁻¹' {g}) := D.hrecf f (.singleton g)
  erw [preimage_F']
  rw [real_inter_eq _ hA, ← cond_cond_eq_cond_inter hA hB, real_A]
  ring

/-- Given a past value `f` of positive probability: the fresh coefficients are uniform and
independent of the tuple, and the projected tuple has law `Q f`. -/
lemma ν_facts (f : D.R) (hf : D.μ (D.F ⁻¹' {f}) ≠ 0) :
    IsProbabilityMeasure (D.ν f) ∧ IndepFun (D.ξf f) D.X' (D.ν f) ∧
      (∀ c, (D.ν f).real (D.ξf f ⁻¹' {c}) = (Fintype.card (Key t (D.idx f)) : ℝ)⁻¹) ∧
      (D.ν f).map (D.Vf f) = D.Q f := by
  have : IsProbabilityMeasure (D.μ[|D.F ⁻¹' {f}]) := cond_isProbabilityMeasure hf
  rw [ν_eq]
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · exact (indepFun_fst_snd' _ _).symm.comp (measurable_pi_apply f) D.hX
  · intro c
    have e : D.ξf f ⁻¹' {c} = Set.univ ×ˢ ((Function.eval f : D.KeyP → Key t (D.idx f)) ⁻¹' {c}) := by
      ext; simp [ξf]
    rw [measureReal_def, e, Measure.prod_prod, measure_univ, one_mul,
      ← Measure.map_apply (measurable_pi_apply f) (.singleton c),
      (measurePreserving_eval (μ := fun f ↦ (uniformOn Set.univ : Measure (Key t (D.idx f)))) f).map_eq,
      uniformOn_univ, Measure.count_singleton]
    simp
  · rw [show D.Vf f = (πt (D.w f) ∘ D.X) ∘ Prod.fst from rfl,
      ← Measure.map_map (D.measurable_πX f) measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
    rfl

lemma weight_zero {f : D.R} (hf : D.μ (D.F ⁻¹' {f}) = 0) : D.μ.real (D.F ⁻¹' {f}) = 0 := by
  simp [measureReal_def, hf]

lemma comp_πt (W : Submodule (ZMod 2) G) {Ω : Type*} (Z : Ω → Fin t → G) (a : Coef t) :
    S coord a ∘ (πt W ∘ Z) = piW W ∘ (S coord a ∘ Z) := by
  rw [← comp_assoc, S_πt]; rfl

/-- `r_j = 𝔼_f h_f` (`prop4-rigorous.md` §3: "E_f h_f = r_j"). -/
lemma r_eq : D.r = ∑ f, D.μ.real (D.F ⁻¹' {f}) * hseq (D.Q f) 0 := by
  have key : ∀ f, D.μ.real (D.F ⁻¹' {f}) * hseq (D.Q f) 0
      = (∑ a : Coef t, D.μ.real (D.F ⁻¹' {f})
          * H[piW (D.w f) ∘ (S coord a ∘ D.X) ; D.μ[|D.F ⁻¹' {f}]]) / nC t := by
    intro f
    by_cases hf : D.μ (D.F ⁻¹' {f}) = 0
    · simp [D.weight_zero hf]
    have : IsProbabilityMeasure (D.μ[|D.F ⁻¹' {f}]) := cond_isProbabilityMeasure hf
    rw [Q, hseq_zero_map (D.measurable_πX f), hTup, ← Finset.mul_sum, mul_div_assoc]
    simp_rw [comp_πt]
  unfold r rRec projEnt
  simp_rw [key, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Chain rule for the new record: `I(X ; F^{(j+1)}) = I(X ; F^{(j)}) + 𝔼_f I(X ; G | F^{(j)} = f)`. -/
lemma info_step_eq : I[D.X' : D.F' ; D.μ']
    = D.info + ∑ f, D.μ.real (D.F ⁻¹' {f}) * I[D.X' : D.recf f ; D.ν f] := by
  have h1 := mutualInfo_eq_entropy_sub_condEntropy D.hX' D.hF' D.μ'
  have h2 := mutualInfo_eq_entropy_sub_condEntropy D.hX' D.hFfst D.μ'
  have hsplit : H[D.X' | D.F' ; D.μ']
      = ∑ f, D.μ.real (D.F ⁻¹' {f}) * H[D.X' | D.recf f ; D.ν f] := by
    rw [condEntropy_eq_sum_fintype _ _ _ D.hF']
    have hs := D.sum_split (fun _ m ↦ H[D.X' ; m])
    rw [hs]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [condEntropy_eq_sum_fintype _ _ _ (D.hrecf f)]
  have hH0 : H[D.X' | D.F ∘ Prod.fst ; D.μ'] = ∑ f, D.μ.real (D.F ⁻¹' {f}) * H[D.X' ; D.ν f] := by
    rw [condEntropy_eq_sum_fintype _ _ _ D.hFfst]
    simp_rw [real_A]
  have hI0 : I[D.X' : D.F ∘ Prod.fst ; D.μ'] = D.info := by
    refine IdentDistrib.mutualInfo_eq ⟨(D.hX'.prodMk D.hFfst).aemeasurable,
      (D.hX.prodMk D.hF).aemeasurable, ?_⟩
    rw [show (⟨D.X', D.F ∘ Prod.fst⟩ : D.Ω' → _) = (⟨D.X, D.F⟩ : D.Ω → _) ∘ Prod.fst from rfl,
      ← Measure.map_map (D.hX.prodMk D.hF) measurable_fst, μ', Measure.map_fst_prod,
      measure_univ, one_smul]
  have hper : ∀ f, H[D.X' | D.recf f ; D.ν f]
      = H[D.X' ; D.ν f] - I[D.X' : D.recf f ; D.ν f] := fun f ↦ by
    rw [mutualInfo_eq_entropy_sub_condEntropy D.hX' (D.hrecf f)]; ring
  simp_rw [hper, mul_sub, Finset.sum_sub_distrib] at hsplit
  rw [← hI0]
  linarith

lemma indep_Vf (f : D.R) (hind : IndepFun (D.ξf f) D.X' (D.ν f)) :
    IndepFun (D.ξf f) (D.Vf f) (D.ν f) :=
  hind.comp measurable_id (Measurable.of_discrete (f := πt (D.w f)))

/-- Information added in one round, for one past value: Lemma A, then Lemma 3. -/
lemma info_term_le (f : D.R) :
    D.μ.real (D.F ⁻¹' {f}) * I[D.X' : D.recf f ; D.ν f]
      ≤ D.μ.real (D.F ⁻¹' {f}) * (1200 * hseq (D.Q f) 0) := by
  by_cases hf : D.μ (D.F ⁻¹' {f}) = 0
  · simp [D.weight_zero hf]
  obtain ⟨hp, hind, hu, hmap⟩ := D.ν_facts f hf
  have hA := lemmaA (ν := D.ν f) D.hX' (D.hξf f) hind (πt (D.w f)) (theta3 (D.idx f))
  have hR := mutualInfo_record (ν := D.ν f) (D.hξf f) (D.hVf f) (D.indep_Vf f hind) hu
  rw [hmap] at hR
  have h : I[D.X' : D.recf f ; D.ν f] = obsEnt (D.Q f) (D.idx f + 1) := hA.trans hR
  rw [h]
  exact mul_le_mul_of_nonneg_left (D.idx_spec f hf).2.1 measureReal_nonneg

lemma info_step : I[D.X' : D.F' ; D.μ'] ≤ D.info + 1200 * D.r := by
  rw [info_step_eq, r_eq, Finset.mul_sum]
  have := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) ↦ D.info_term_le f
  have e : ∀ f, D.μ.real (D.F ⁻¹' {f}) * (1200 * hseq (D.Q f) 0)
      = 1200 * (D.μ.real (D.F ⁻¹' {f}) * hseq (D.Q f) 0) := fun f ↦ by ring
  simp_rw [e] at this
  linarith

/-- Dimension: `𝔼 dim W_{j+1} ≤ 𝔼 dim W_j + (21/20) r_j`. -/
lemma dim_step : dimRec D.μ' D.F' D.w' ≤ D.dim + 21 / 20 * D.r := by
  unfold dimRec
  have hs := D.sum_split (fun r _ ↦ (Module.finrank (ZMod 2) (D.w' r) : ℝ) * log 2)
  rw [hs, r_eq, dim, dimRec, Finset.mul_sum _ _ (21 / 20 : ℝ), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  by_cases hf : D.μ (D.F ⁻¹' {f}) = 0
  · simp [D.weight_zero hf]
  obtain ⟨hp, hind, hu, hmap⟩ := D.ν_facts f hf
  have hd := dimRec_record (ν := D.ν f) (D.hVf f) (D.indep_Vf f hind) hu
  rw [hmap] at hd
  have hd2 : ∑ g : D.Rec f, (D.ν f).real (D.recf f ⁻¹' {g})
      * (Module.finrank (ZMod 2) (wRec (D.Q f) (D.idx f) g) * log 2)
        = DimAvg (D.Q f) (D.idx f) := hd
  have hsum1 := sum_real_preimage (D.ν f) (D.hrecf f)
  have e : ∀ g : D.Rec f, (D.ν f).real (D.recf f ⁻¹' {g})
        * ((Module.finrank (ZMod 2) (D.w' ⟨f, g⟩) : ℝ) * log 2)
      = (D.ν f).real (D.recf f ⁻¹' {g}) * (Module.finrank (ZMod 2) (D.w f) * log 2)
        + (D.ν f).real (D.recf f ⁻¹' {g})
          * (Module.finrank (ZMod 2) (wRec (D.Q f) (D.idx f) g) * log 2) := by
    intro g
    rw [show D.w' ⟨f, g⟩ = (wRec (D.Q f) (D.idx f) g).comap (Lπ (D.w f)) from rfl,
      finrank_comap_Lπ]
    push_cast; ring
  rw [Finset.sum_congr rfl fun g _ ↦ e g, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1,
    one_mul, hd2]
  have hS := (D.idx_spec f hf).2.2.1
  have hw : 0 ≤ D.μ.real (D.F ⁻¹' {f}) := measureReal_nonneg
  have := mul_le_mul_of_nonneg_left hS hw
  linarith

/-- Projected entropy: `r_{j+1} ≤ r_j / 20`. -/
lemma r_step : rRec D.μ' D.X' D.F' D.w' ≤ D.r / 20 := by
  have hproj : ∀ a : Coef t, projEnt D.μ' (S coord a ∘ D.X') D.F' D.w'
      = ∑ f, D.μ.real (D.F ⁻¹' {f})
          * projEnt (D.ν f) (S coord a ∘ D.Vf f) (D.recf f) (wRec (D.Q f) (D.idx f)) := by
    intro a
    unfold projEnt
    have hs := D.sum_split (fun r m ↦ H[piW (D.w' r) ∘ (S coord a ∘ D.X') ; m])
    rw [hs]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    congr 1
    have hcomp : piW (D.w f) ∘ (S coord a ∘ D.X') = S coord a ∘ D.Vf f :=
      (comp_πt (D.w f) D.X' a).symm
    rw [show D.w' ⟨f, g⟩ = (wRec (D.Q f) (D.idx f) g).comap (Lπ (D.w f)) from rfl,
      entropy_piW_comap _ (Measurable.of_discrete.comp D.hX'), hcomp]
  unfold rRec
  simp_rw [hproj]
  rw [Finset.sum_comm, Finset.sum_div, r_eq, Finset.sum_div]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  by_cases hf : D.μ (D.F ⁻¹' {f}) = 0
  · simp [D.weight_zero hf]
  obtain ⟨hp, hind, hu, hmap⟩ := D.ν_facts f hf
  have hr := rRec_record (ν := D.ν f) (D.hξf f) (D.hVf f) (D.indep_Vf f hind) hu
  rw [hmap] at hr
  have hr2 : (∑ a : Coef t, projEnt (D.ν f) (S coord a ∘ D.Vf f) (D.recf f)
      (wRec (D.Q f) (D.idx f))) / nC t = RAvg (D.Q f) (D.idx f) := hr
  rw [hr2]
  have hS := (D.idx_spec f hf).2.2.2
  have hw : 0 ≤ D.μ.real (D.F ⁻¹' {f}) := measureReal_nonneg
  have := mul_le_mul_of_nonneg_left hS hw
  linarith

/-- **One round** (`prop4-rigorous.md` §3, step j → j+1). -/
theorem step : ∃ D' : RecData G t, D'.μ.map D'.X = D.μ.map D.X ∧
    D'.info ≤ D.info + 1200 * D.r ∧ D'.dim ≤ D.dim + 21 / 20 * D.r ∧ D'.r ≤ D.r / 20 := by
  refine ⟨⟨D.Ω', D.μ', D.X', D.hX', D.R', D.F', D.hF', D.w'⟩, ?_, D.info_step, D.dim_step,
    D.r_step⟩
  show D.μ'.map D.X' = _
  rw [X', ← Measure.map_map D.hX measurable_fst, μ', Measure.map_fst_prod, measure_univ,
    one_smul]

end RecData

/-! ## The induction and Proposition 4 -/

section Induction

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G] {t : ℕ}

/-- `Σ_{l<j} 20^{-l}`. -/
noncomputable def geo (j : ℕ) : ℝ := ∑ l ∈ Finset.range j, (20 : ℝ)⁻¹ ^ l

lemma geo_eq (j : ℕ) : geo j = 20 / 19 * (1 - (20 : ℝ)⁻¹ ^ j) := by
  induction j with
  | zero => simp [geo]
  | succ j ih => rw [geo, Finset.sum_range_succ, ← geo, ih, pow_succ]; ring

lemma geo_le (j : ℕ) : geo j ≤ 20 / 19 := by
  rw [geo_eq]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 20⁻¹) j]

/-- The invariant after `j` rounds (`prop4-rigorous.md` §3, (I_j), (D_j), (R_j)), with
`Σ_{l<j} r_l` bounded by `Σ_{l<j} 20^{-l} h`. -/
def Stage (P : Measure (Fin t → G)) (j : ℕ) : Prop :=
  ∃ D : RecData G t, D.μ.map D.X = P ∧ D.info ≤ 1200 * geo j * hseq P 0 ∧
    D.dim ≤ 21 / 20 * geo j * hseq P 0 ∧ D.r ≤ (20 : ℝ)⁻¹ ^ j * hseq P 0

/-- The empty record with `W₀ = 0`. -/
noncomputable def initial (P : Measure (Fin t → G)) [IsProbabilityMeasure P] : RecData G t :=
  ⟨Fin t → G, P, id, measurable_id, Unit, fun _ ↦ (), measurable_const, fun _ ↦ ⊥⟩

lemma initial_info (P : Measure (Fin t → G)) [IsProbabilityMeasure P] :
    (initial P).info = 0 := by
  show I[(id : (Fin t → G) → Fin t → G) : (fun _ ↦ () : (Fin t → G) → Unit) ; P] = 0
  have hpair : (⟨id, fun _ ↦ ()⟩ : (Fin t → G) → (Fin t → G) × Unit)
      = (fun x ↦ (x, ())) ∘ id := rfl
  rw [mutualInfo_def, hpair, entropy_comp_of_injective P measurable_id _
    (fun x y h ↦ (Prod.mk.inj h).1), entropy_const]
  ring

lemma initial_dim (P : Measure (Fin t → G)) [IsProbabilityMeasure P] :
    (initial P).dim = 0 := by
  show dimRec P (fun _ : Fin t → G ↦ ()) (fun _ ↦ (⊥ : Submodule (ZMod 2) G)) = 0
  simp [dimRec]

lemma initial_r (P : Measure (Fin t → G)) [IsProbabilityMeasure P] :
    (initial P).r = hseq P 0 := by
  show rRec P id (fun _ : Fin t → G ↦ ()) (fun _ ↦ (⊥ : Submodule (ZMod 2) G)) = _
  have hpre : (fun _ : Fin t → G ↦ ()) ⁻¹' {()} = Set.univ := by ext; simp
  have h0 := hseq_zero_map (ν := P) measurable_id
  rw [Measure.map_id] at h0
  rw [h0]
  unfold rRec projEnt hTup
  refine congrArg (· / nC t) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [Fintype.sum_unique, hpre, probReal_univ, one_mul, cond_univ]
  exact entropy_comp_of_injective P (Measurable.of_discrete.comp measurable_id) _
    piW_bot_injective

/-- Start: the empty record and `W₀ = 0`, so `r₀ = h`. -/
lemma stage_zero (P : Measure (Fin t → G)) [IsProbabilityMeasure P] : Stage P 0 := by
  refine ⟨initial P, Measure.map_id, ?_, ?_, ?_⟩
  · rw [initial_info]; simp [geo]
  · rw [initial_dim]; simp [geo]
  · rw [initial_r]; simp

lemma stage_succ (P : Measure (Fin t → G)) (j : ℕ) : Stage P j → Stage P (j + 1) := by
  rintro ⟨D, hlaw, hI, hD, hR⟩
  obtain ⟨D', hlaw', hI', hD', hR'⟩ := D.step
  refine ⟨D', hlaw'.trans hlaw, ?_, ?_, ?_⟩
  · rw [geo, Finset.sum_range_succ, ← geo]; nlinarith
  · rw [geo, Finset.sum_range_succ, ← geo]; nlinarith
  · rw [pow_succ]; nlinarith

lemma stage (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (k : ℕ) : Stage P k := by
  induction k with
  | zero => exact stage_zero P
  | succ k ih => exact stage_succ P k ih

/-- (3) from the last `r`: `H(π_W Xᵢ | F) ≤ 2 r` (`Xᵢ = S_a + S_{a+eᵢ}`, average over `a`). -/
lemma projEnt_coord_le (D : RecData G t) (j : Fin t) :
    projEnt D.μ (coord j ∘ D.X) D.F D.w ≤ 2 * D.r := by
  rw [RecData.r_eq]
  have e : ∀ a : Coef t, S (coord (G := G)) a + S coord (a + Pi.single j 1) = coord j := by
    intro a
    rw [add_comm a, S_add_S]
    funext x
    simp [S, coord, Pi.single_apply]
  unfold projEnt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  by_cases hf : D.μ (D.F ⁻¹' {f}) = 0
  · simp [D.weight_zero hf]
  have : IsProbabilityMeasure (D.μ[|D.F ⁻¹' {f}]) := cond_isProbabilityMeasure hf
  set ρ := D.μ[|D.F ⁻¹' {f}]
  set pr := piW (D.w f)
  have hS : ∀ a : Coef t, Measurable (pr ∘ (S coord a ∘ D.X)) :=
    fun a ↦ show Measurable ((pr ∘ S coord a) ∘ D.X) from Measurable.of_discrete.comp D.hX
  -- per `a`: subadditivity in the fixed quotient
  have hsub : ∀ a : Coef t, H[pr ∘ (coord j ∘ D.X) ; ρ]
      ≤ H[pr ∘ (S coord a ∘ D.X) ; ρ] + H[pr ∘ (S coord (a + Pi.single j 1) ∘ D.X) ; ρ] := by
    intro a
    have hfun : pr ∘ (coord j ∘ D.X) = (fun p ↦ p.1 + p.2) ∘
        (⟨pr ∘ (S coord a ∘ D.X), pr ∘ (S coord (a + Pi.single j 1) ∘ D.X)⟩) := by
      funext ω
      simp only [comp_apply, ← e a, Pi.add_apply, map_add, pr, piW]
    rw [hfun]
    exact (entropy_comp_le ρ ((hS a).prodMk (hS _)) _).trans (entropy_pair_le_add (hS a) (hS _) ρ)
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hsub a
  rw [Finset.sum_add_distrib,
    sum_shift (fun a ↦ H[pr ∘ (S coord a ∘ D.X) ; ρ]) (Pi.single j 1)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : ((Fintype.card (Coef t) : ℕ) : ℝ) = nC t := by simp [nC]
  rw [hcard] at hsum
  have h0 := hseq_zero_map (ν := ρ) (D.measurable_πX f)
  rw [← RecData.Q] at h0
  rw [h0, hTup]
  simp_rw [RecData.comp_πt]
  have hn : (0 : ℝ) < nC t := by positivity
  have hw : 0 ≤ D.μ.real (D.F ⁻¹' {f}) := measureReal_nonneg
  have key : H[pr ∘ (coord j ∘ D.X) ; ρ] ≤ 2 * ((∑ a : Coef t, H[pr ∘ (S coord a ∘ D.X) ; ρ]) / nC t) := by
    rw [mul_div_assoc', le_div_iff₀ hn]; linarith
  nlinarith

/-- **Proposition 4** (p. 4). For every `k`, there is a record `F` (on a probability space
carrying a copy `X` of the tuple, `X ∼ P`) and an `F`-measurable subspace `W = w(F)` with
  (2) `I(X; F) ≤ (24000/19) h` and `𝔼 dim W · log 2 ≤ (21/19) h`,
  (3) `H(π_W Xᵢ | F) ≤ 2 · 20^{-k} h` for every `i`,
where `h = 𝔼_a H(S_a)` (nats) and `H(π_W · | F)` is computed value by value in each quotient.
The record is built in `k` rounds of `RecData.step`. -/
theorem prop4 (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (k : ℕ) :
    ∃ D : RecData G t, D.μ.map D.X = P ∧
      I[D.X : D.F ; D.μ] ≤ 24000 / 19 * hseq P 0 ∧
      dimRec D.μ D.F D.w ≤ 21 / 19 * hseq P 0 ∧
      ∀ j : Fin t, projEnt D.μ (coord j ∘ D.X) D.F D.w ≤ 2 * (20 : ℝ)⁻¹ ^ k * hseq P 0 := by
  obtain ⟨D, hlaw, hI, hD, hR⟩ := stage P k
  have hh := hseq_nonneg P 0
  have hg := geo_le k
  have hg0 : 0 ≤ geo k := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨D, hlaw, ?_, ?_, fun j ↦ ?_⟩
  · have : D.info ≤ 1200 * (20 / 19) * hseq P 0 := hI.trans (by gcongr)
    exact this.trans (by norm_num)
  · have : D.dim ≤ 21 / 20 * (20 / 19) * hseq P 0 := hD.trans (by gcongr)
    exact this.trans (by norm_num)
  · have := projEnt_coord_le D j
    linarith

end Induction

end Duality

#print axioms Duality.RecData.step
#print axioms Duality.prop4
