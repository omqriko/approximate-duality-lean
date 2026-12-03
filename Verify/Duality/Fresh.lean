import PFR.ForMathlib.Entropy.Basic

/-!
# Fresh randomness and records

`papers/prop4-rigorous.md`, §1: a record round consists of fresh randomness `ξ`, independent of
the data `V`, and an observation `Θ(ξ, V)`. The round's record value is `(ξ, Θ(ξ, V))`.

The key fact: conditioning on the record value `(c, y)` gives `V` the same law as conditioning
on the event `Θ(c, V) = y`, because `ξ` is independent of `V`. This is why the paper's
quantities "with coefficient vectors fixed inside the entropy, then averaged" (p. 2) equal the
corresponding quantities conditioned on a record that contains the random coefficients.
-/

open MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace Duality

variable {Ω K A B : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

/-- The record of one round: `(ξ, Θ(ξ, V))`. -/
def roundRecord (ξ : Ω → K) (V : Ω → A) (Θ : K → A → B) : Ω → K × B :=
  fun ω ↦ (ξ ω, Θ (ξ ω) (V ω))

omit [MeasurableSpace Ω] [MeasurableSpace K] [MeasurableSingletonClass K] [MeasurableSpace A]
  [DiscreteMeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B] in
lemma roundRecord_preimage (ξ : Ω → K) (V : Ω → A) (Θ : K → A → B) (c : K) (y : B) :
    roundRecord ξ V Θ ⁻¹' {(c, y)} = ξ ⁻¹' {c} ∩ V ⁻¹' (Θ c ⁻¹' {y}) := by
  ext ω
  simp only [roundRecord, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩

/-- Probability of a record value: `P(ξ = c, Θ(c,V) = y) = P(ξ = c) · P(Θ(c,V) = y)`. -/
lemma measure_roundRecord (ξ : Ω → K) (V : Ω → A) (hind : IndepFun ξ V ν) (Θ : K → A → B)
    (c : K) (y : B) :
    ν (roundRecord ξ V Θ ⁻¹' {(c, y)}) = ν (ξ ⁻¹' {c}) * ν (V ⁻¹' (Θ c ⁻¹' {y})) := by
  rw [roundRecord_preimage]
  exact hind.measure_inter_preimage_eq_mul _ _ (.singleton c) .of_discrete

/-- **Fresh-conditioning lemma.** If `ξ ⊥ V` and `P(ξ = c) > 0`, then `V` has the same law
given the record value `(c, y)` as given the event `Θ(c, V) = y`. -/
lemma identDistrib_cond_roundRecord [IsFiniteMeasure ν] (ξ : Ω → K) (V : Ω → A)
    (hξ : Measurable ξ) (hV : Measurable V) (hind : IndepFun ξ V ν) (Θ : K → A → B)
    (c : K) (y : B) (hc : ν (ξ ⁻¹' {c}) ≠ 0) :
    IdentDistrib V V (ν[|roundRecord ξ V Θ ⁻¹' {(c, y)}]) (ν[|V ⁻¹' (Θ c ⁻¹' {y})]) := by
  refine ⟨hV.aemeasurable, hV.aemeasurable, ?_⟩
  ext s hs
  have hc' : ν (ξ ⁻¹' {c}) ≠ ⊤ := measure_ne_top _ _
  rw [Measure.map_apply hV hs, Measure.map_apply hV hs, roundRecord_preimage,
    cond_apply ((hξ (.singleton c)).inter (hV .of_discrete)), cond_apply (hV .of_discrete),
    Set.inter_assoc, ← Set.preimage_inter,
    hind.measure_inter_preimage_eq_mul _ _ (.singleton c) .of_discrete,
    hind.measure_inter_preimage_eq_mul _ _ (.singleton c) .of_discrete,
    ENNReal.mul_inv (Or.inl hc) (Or.inl hc'), mul_mul_mul_comm, ENNReal.inv_mul_cancel hc hc',
    one_mul]

end Duality
