import Verify.Duality.Lemma3
import Verify.Duality.Fresh

/-!
# Lemma A, and Lemma 3 for a random record

* `lemmaA`: `papers/prop4-rigorous.md` §2, Lemma A (Markov property), stated as a standalone
  data-processing identity on any probability space. Given fresh `ξ ⊥ X` and a round
  observation that sees `X` only through `φ(X)`, the round record carries the same information
  about `X` as about `φ(X)`. The md applies it under `μ[|F^{<j} = f]`. Here `ν` is any
  probability measure, so that case is included.
* `lemma3_record`: Lemma 3 (p. 3) for a genuine random record `F = (ξ, S_{ξ.1}(V))` with fresh
  uniform coefficients `ξ = (c₁,…,c_{i+1}, b)` independent of the tuple `V`, on any probability
  space. The proof transports `Duality.lemma3_law` along `Verify/Duality/Fresh.lean`.
-/

open MeasureTheory ProbabilityTheory Real Function

set_option linter.unusedSectionVars false

namespace Duality

section General

variable {Ω C K Y T : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [MeasurableSpace C] [DiscreteMeasurableSpace C] [Finite C]
  [MeasurableSpace K] [DiscreteMeasurableSpace K] [Finite K]
  [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y]
  [MeasurableSpace T] [DiscreteMeasurableSpace T] [Finite T]

/-- `H[Z ∘ V ; ν] = H[Z ; ν.map V]`. -/
lemma entropy_comp_eq_map (ν : Measure Ω) {V : Ω → C} (hV : Measurable V) (Z : C → T) :
    H[Z ∘ V ; ν] = H[Z ; ν.map V] := by
  rw [entropy_def, entropy_def, Measure.map_map .of_discrete hV]

/-- Pushing a conditional measure forward: `(ν[|V⁻¹ s]).map V = (ν.map V)[|s]`. -/
lemma map_cond_eq (ν : Measure Ω) {V : Ω → C} (hV : Measurable V) (s : Set C) :
    (ν[|V ⁻¹' s]).map V = (ν.map V)[|s] := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul, Measure.restrict_map hV .of_discrete, Measure.map_apply hV .of_discrete]
  exact hV.aemeasurable

/-- Fresh randomness: given `ξ = c`, the variable `V` keeps its law. -/
lemma identDistrib_cond_fresh [IsProbabilityMeasure ν] {ξ : Ω → K} {V : Ω → C}
    (hξ : Measurable ξ) (hV : Measurable V) (hind : IndepFun ξ V ν) (c : K)
    (hc : ν (ξ ⁻¹' {c}) ≠ 0) : IdentDistrib V V (ν[|ξ ⁻¹' {c}]) ν := by
  have h := identDistrib_cond_roundRecord ξ V hξ hV hind (fun _ _ ↦ ()) c () hc
  have e : roundRecord ξ V (fun _ _ ↦ ()) ⁻¹' {(c, ())} = ξ ⁻¹' {c} := by
    rw [roundRecord_preimage]; ext; simp
  have e2 : V ⁻¹' ((fun _ : C ↦ ()) ⁻¹' {()}) = Set.univ := by ext; simp
  rwa [e, e2, cond_univ] at h

/-- `I[Z : g(Z, ξ)] = H[g(Z, ξ)] − H[ξ]` when `ξ ⊥ Z` and each `g z` is injective. -/
lemma mutualInfo_record_eq [IsProbabilityMeasure ν] {ξ : Ω → K} {Z : Ω → C}
    (hξ : Measurable ξ) (hZ : Measurable Z) (hind : IndepFun ξ Z ν) (g : C → K → K × Y)
    (hg : ∀ z, Injective (g z)) :
    I[Z : fun ω ↦ g (Z ω) (ξ ω) ; ν] = H[fun ω ↦ g (Z ω) (ξ ω) ; ν] - H[ξ ; ν] := by
  have hF : Measurable (fun ω ↦ g (Z ω) (ξ ω)) :=
    (measurable_of_countable (uncurry g)).comp (hZ.prodMk hξ)
  rw [mutualInfo_eq_entropy_sub_condEntropy' hZ hF, condEntropy_of_injective ν hξ hZ g hg,
    hind.condEntropy_eq_entropy hξ hZ]

/-- **Lemma A** (`prop4-rigorous.md` §2). If `ξ` is independent of `X` and the round observation
depends on `X` only through `φ(X)`, then `I(X ; F^j) = I(φ(X) ; F^j)` for the round record
`F^j = (ξ, Θ(ξ, φ(X)))`. Applied with `ν = μ[|F^{<j} = f]` and `φ = π_{w(f)}`. -/
theorem lemmaA [IsProbabilityMeasure ν] {X : Ω → C} {ξ : Ω → K} (hX : Measurable X)
    (hξ : Measurable ξ) (hind : IndepFun ξ X ν) (φ : C → T) (Θ : K → T → Y) :
    I[X : roundRecord ξ (φ ∘ X) Θ ; ν] = I[φ ∘ X : roundRecord ξ (φ ∘ X) Θ ; ν] := by
  have hφ : Measurable φ := .of_discrete
  have h1 := mutualInfo_record_eq hξ hX hind (fun x k ↦ (k, Θ k (φ x)))
    (fun _ _ _ h ↦ (Prod.mk.inj h).1)
  have hind' : IndepFun ξ (φ ∘ X) ν := hind.comp measurable_id hφ
  have h2 := mutualInfo_record_eq hξ (hφ.comp hX) hind' (fun x k ↦ (k, Θ k x))
    (fun _ _ _ h ↦ (Prod.mk.inj h).1)
  exact h1.trans h2.symm

end General

section Record

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Finite G] [Fintype G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G] {t : ℕ}

/-- Fresh randomness of Lemma 3: coefficient vectors `c₁,…,c_{i+1}` and `b`. -/
abbrev Key (t i : ℕ) := (Fin (i + 1) → Coef t) × Coef t

/-- Lemma 3's observation: the partial sums `S_{c₁},…,S_{c_{i+1}}` (`b` is recorded without
revealing `S_b`). -/
def theta3 (i : ℕ) : Key t i → (Fin t → G) → (Fin (i + 1) → G) := fun c v ↦ obs c.1 v

/-- Lemma 3's subspace map `W = W(G, b)`, as a function of the record value. -/
noncomputable def wRec (P : Measure (Fin t → G)) (i : ℕ) :
    Key t i × (Fin (i + 1) → G) → Submodule (ZMod 2) G :=
  fun r ↦ wSel P r.1.1 r.1.2 r.2

/-- `𝔼 dim W · log 2` for a record `F` and an `F`-measurable subspace `w(F)`. -/
noncomputable def dimRec {R : Type*} [Fintype R] (ν : Measure Ω) (F : Ω → R)
    (w : R → Submodule (ZMod 2) G) : ℝ :=
  ∑ r, ν.real (F ⁻¹' {r}) * (Module.finrank (ZMod 2) (w r) * log 2)

/-- `H(π_W Z | F) := Σ_f P(F = f) H(π_{w(f)} Z | F = f)` (`prop4-rigorous.md` §1). -/
noncomputable def projEnt {R : Type*} [Fintype R] (ν : Measure Ω) (Z : Ω → G) (F : Ω → R)
    (w : R → Submodule (ZMod 2) G) : ℝ :=
  ∑ r, ν.real (F ⁻¹' {r}) * H[piW (w r) ∘ Z ; ν[|F ⁻¹' {r}]]

/-- `𝔼_a H(π_W S_a | F)` for the tuple `X`. -/
noncomputable def rRec {R : Type*} [Fintype R] (ν : Measure Ω) (X : Ω → Fin t → G) (F : Ω → R)
    (w : R → Submodule (ZMod 2) G) : ℝ :=
  (∑ a : Coef t, projEnt ν (S coord a ∘ X) F w) / nC t

/-- `h = 𝔼_a H(S_a)` for the tuple `X`. -/
noncomputable def hTup (ν : Measure Ω) (X : Ω → Fin t → G) : ℝ :=
  (∑ a : Coef t, H[S coord a ∘ X ; ν]) / nC t

lemma card_key (i : ℕ) : (Fintype.card (Key t i) : ℝ) = nC t ^ (i + 1) * nC t := by
  simp [nC, Fintype.card_prod, ZMod.card, ← pow_mul]

lemma hseq_zero_map [IsProbabilityMeasure ν] {V : Ω → Fin t → G} (hV : Measurable V) :
    hseq (ν.map V) 0 = hTup ν V := by
  have : IsProbabilityMeasure (ν.map V) := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  unfold hseq hTup
  rw [Fintype.sum_unique, pow_zero, div_one]
  simp_rw [condEntropy_obs_zero, entropy_comp_eq_map ν hV]

variable [IsProbabilityMeasure ν] {V : Ω → Fin t → G} {i : ℕ} {ξ : Ω → Key t i}

lemma real_record (hV : Measurable V) (hind : IndepFun ξ V ν)
    (hu : ∀ c, ν.real (ξ ⁻¹' {c}) = (Fintype.card (Key t i) : ℝ)⁻¹)
    (c : Key t i) (y : Fin (i + 1) → G) :
    ν.real (roundRecord ξ V (theta3 i) ⁻¹' {(c, y)})
      = (nC t ^ (i + 1) * nC t)⁻¹ * wt (ν.map V) c.1 y := by
  rw [measureReal_def, measure_roundRecord ξ V hind, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, hu, card_key, wt, map_measureReal_apply hV .of_discrete]
  rfl

lemma ne_zero_of_uniform (hu : ∀ c, ν.real (ξ ⁻¹' {c}) = (Fintype.card (Key t i) : ℝ)⁻¹)
    (c : Key t i) : ν (ξ ⁻¹' {c}) ≠ 0 := by
  intro h
  have := hu c
  rw [measureReal_def, h, ENNReal.toReal_zero] at this
  have hp : (0 : ℝ) < (Fintype.card (Key t i) : ℝ)⁻¹ := by
    have : 0 < Fintype.card (Key t i) := Fintype.card_pos
    positivity
  linarith

lemma entropy_cond_record (hξ : Measurable ξ) (hV : Measurable V) (hind : IndepFun ξ V ν)
    (hu : ∀ c, ν.real (ξ ⁻¹' {c}) = (Fintype.card (Key t i) : ℝ)⁻¹)
    {T : Type*} [MeasurableSpace T] [DiscreteMeasurableSpace T] [Finite T]
    (Z : (Fin t → G) → T) (c : Key t i) (y : Fin (i + 1) → G) :
    H[Z ∘ V ; ν[|roundRecord ξ V (theta3 i) ⁻¹' {(c, y)}]] = H[Z ; condM (ν.map V) c.1 y] := by
  have hid := identDistrib_cond_roundRecord ξ V hξ hV hind (theta3 i) c y
    (ne_zero_of_uniform hu c)
  rw [(hid.comp (measurable_of_countable Z)).entropy_congr, entropy_comp_eq_map _ hV,
    map_cond_eq _ hV]
  rfl

/-- Swapping the outer sum to the inside of three sums. -/
lemma sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (T : α → β → γ → δ → ℝ) :
    ∑ a, ∑ x, ∑ y, ∑ z, T a x y z = ∑ x, ∑ y, ∑ z, ∑ a, T a x y z := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm

/-- (a) `I(V ; F) = 𝔼_cs H(obs cs)`. -/
lemma mutualInfo_record (hξ : Measurable ξ) (hV : Measurable V) (hind : IndepFun ξ V ν)
    (hu : ∀ c, ν.real (ξ ⁻¹' {c}) = (Fintype.card (Key t i) : ℝ)⁻¹) :
    I[V : roundRecord ξ V (theta3 i) ; ν] = obsEnt (ν.map V) (i + 1) := by
  have hΘ : Measurable (fun ω ↦ theta3 (G := G) i (ξ ω) (V ω)) :=
    (measurable_of_countable (uncurry (theta3 (G := G) i))).comp (hξ.prodMk hV)
  have h1 := mutualInfo_record_eq hξ hV hind (fun v k ↦ (k, theta3 (G := G) i k v))
    (fun _ _ _ h ↦ (Prod.mk.inj h).1)
  have h2 := chain_rule' ν hξ hΘ
  have h3 : ∀ c : Key t i, H[fun ω ↦ theta3 (G := G) i (ξ ω) (V ω) ; ν[|ξ ⁻¹' {c}]]
      = H[obs c.1 ; ν.map V] := by
    intro c
    have hae : (fun ω ↦ theta3 (G := G) i (ξ ω) (V ω)) =ᵐ[ν[|ξ ⁻¹' {c}]] (theta3 i c ∘ V) := by
      filter_upwards [ae_cond_mem (hξ (.singleton c))] with ω hω
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp [hω]
    rw [entropy_congr hae, ((identDistrib_cond_fresh hξ hV hind c
      (ne_zero_of_uniform hu c)).comp (measurable_of_countable (theta3 i c))).entropy_congr,
      entropy_comp_eq_map _ hV]
    rfl
  have h4 : H[fun ω ↦ theta3 (G := G) i (ξ ω) (V ω) | ξ ; ν]
      = (nC t ^ (i + 1) * nC t)⁻¹ * ∑ c : Key t i, H[obs c.1 ; ν.map V] := by
    rw [condEntropy_eq_sum_fintype _ _ _ hξ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hu, card_key, h3]
  have hsum : ∑ c : Key t i, H[obs c.1 ; ν.map V]
      = nC t * ∑ cs : Fin (i + 1) → Coef t, H[obs cs ; ν.map V] := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun cs _ ↦ ?_
    congr 1
    simp [nC, ZMod.card]
  have hn : (0 : ℝ) < nC t := by positivity
  change I[V : fun ω ↦ (ξ ω, theta3 (G := G) i (ξ ω) (V ω)) ; ν] = _
  rw [h1, h2, h4, hsum]
  unfold obsEnt
  field_simp
  ring

/-- (b) `𝔼 dim W · log 2 = DimAvg`. -/
lemma dimRec_record (hV : Measurable V) (hind : IndepFun ξ V ν)
    (hu : ∀ c, ν.real (ξ ⁻¹' {c}) = (Fintype.card (Key t i) : ℝ)⁻¹) :
    dimRec ν (roundRecord ξ V (theta3 i)) (wRec (ν.map V) i) = DimAvg (ν.map V) i := by
  unfold dimRec DimAvg
  simp_rw [Fintype.sum_prod_type, real_record hV hind hu, wRec, mul_assoc, ← Finset.mul_sum]
  rw [div_div, div_eq_inv_mul]
  rfl

/-- (c) `𝔼_a H(π_W S_a | F) = RAvg`. -/
lemma rRec_record (hξ : Measurable ξ) (hV : Measurable V) (hind : IndepFun ξ V ν)
    (hu : ∀ c, ν.real (ξ ⁻¹' {c}) = (Fintype.card (Key t i) : ℝ)⁻¹) :
    rRec ν V (roundRecord ξ V (theta3 i)) (wRec (ν.map V) i) = RAvg (ν.map V) i := by
  set P := ν.map V
  have inner : ∀ a : Coef t, projEnt ν (S coord a ∘ V) (roundRecord ξ V (theta3 i)) (wRec P i)
      = (nC t ^ (i + 1) * nC t)⁻¹ * ∑ cs : Fin (i + 1) → Coef t, ∑ b : Coef t,
          ∑ y : Fin (i + 1) → G, wt P cs y * H[piW (wSel P cs b y) ∘ S coord a ; condM P cs y] := by
    intro a
    unfold projEnt
    have e : ∀ (c : Key t i) (y : Fin (i + 1) → G),
        H[piW (wRec P i (c, y)) ∘ (S coord a ∘ V) ; ν[|roundRecord ξ V (theta3 i) ⁻¹' {(c, y)}]]
          = H[piW (wSel P c.1 c.2 y) ∘ S coord a ; condM P c.1 y] :=
      fun c y ↦ entropy_cond_record hξ hV hind hu (piW (wSel P c.1 c.2 y) ∘ S coord a) c y
    simp_rw [Fintype.sum_prod_type, real_record hV hind hu, e, mul_assoc, ← Finset.mul_sum]
    rfl
  unfold rRec RAvg
  simp_rw [inner, ← Finset.mul_sum]
  rw [sum_comm4]
  have e2 : ∀ (cs : Fin (i + 1) → Coef t) (b : Coef t) (y : Fin (i + 1) → G),
      wt P cs y * ((∑ a : Coef t, H[piW (wSel P cs b y) ∘ S coord a ; condM P cs y]) / nC t)
        = (∑ a : Coef t, wt P cs y * H[piW (wSel P cs b y) ∘ S coord a ; condM P cs y]) / nC t := by
    intro cs b y
    rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [e2, ← Finset.sum_div]
  have hn : (0 : ℝ) < nC t := by positivity
  field_simp

/-- **Lemma 3** (p. 3) for a random record. Let `V` be a random tuple on any probability space.
There is a deterministic `i < 1200` (chosen from the law of `V`) such that for every fresh
`ξ = (c₁,…,c_{i+1}, b)`, uniform and independent of `V`, the record `F = (ξ, S_{c₁}(V),…)` and
the `F`-measurable subspace `W = wRec(F)` satisfy
  `I(V ; F) ≤ 1200h`, `𝔼 dim W · log 2 ≤ (21/20)h`, `𝔼_a H(π_W S_a | F) ≤ h/20`,
with `h = 𝔼_a H(S_a)` in nats. -/
theorem lemma3_record (hV : Measurable V) :
    ∃ i < 1200, ∀ ξ : Ω → Key t i, Measurable ξ → IndepFun ξ V ν →
      (∀ c, ν.real (ξ ⁻¹' {c}) = (Fintype.card (Key t i) : ℝ)⁻¹) →
      I[V : roundRecord ξ V (theta3 i) ; ν] ≤ 1200 * hTup ν V ∧
      dimRec ν (roundRecord ξ V (theta3 i)) (wRec (ν.map V) i) ≤ 21 / 20 * hTup ν V ∧
      rRec ν V (roundRecord ξ V (theta3 i)) (wRec (ν.map V) i) ≤ hTup ν V / 20 := by
  have : IsProbabilityMeasure (ν.map V) := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  obtain ⟨i, hi, h1, h2, h3⟩ := lemma3_law (ν.map V)
  rw [hseq_zero_map hV] at h1 h2 h3
  refine ⟨i, hi, fun ξ hξ hind hu ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [mutualInfo_record hξ hV hind hu]; exact h1
  · rw [dimRec_record hV hind hu]; exact h2
  · rw [rRec_record hξ hV hind hu]; exact h3

end Record

end Duality

#print axioms Duality.lemmaA
#print axioms Duality.lemma3_record
