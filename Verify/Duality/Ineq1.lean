import Verify.Duality.Cited
import Mathlib.FieldTheory.Finite.Basic

/-!
# Inequality (1) of `approximate-duality.pdf` (p. 1)

> For an independent copy Z′ of Z, put g(Z) = H(Z + Z′) − H(Z).
> [...] Since H(Z) ≤ H(π_W Z) + dim W, we obtain
>     H(π_W Z) ≤ 10 g(Z),   dim W ≤ H(Z) + 10 g(Z).          (1)

**Units.** PFR's entropy is in nats, so `dim W` (bits) becomes `dim W · log 2`.

**Route.** The paper derives (1) from the boxed specialization
`2H(π_W Z) + dim W − H(Z) ≤ 10 g(Z)` (blueprint item 1.1). We go straight from Liao's
inequality instead, with the same W:
* `H(π_W Z) ≤ 2 d(Z, U_W)` (PFR `ent_of_proj_le`) `≤ 10 g(Z)`;
* `dim W · log 2 − H(Z) = H(U_W) − H(Z) ≤ 2 d(Z, U_W)` (PFR `diff_ent_le_rdist`) `≤ 10 g(Z)`.
Item 1.1 itself is therefore not needed on the critical path.

`π_W` is `QuotientAddGroup.mk' W.toAddSubgroup`, as in PFR's `ent_of_proj_le`.
-/

open MeasureTheory ProbabilityTheory Real

namespace Duality

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [AddCommGroup G] [Module (ZMod 2) G] [Finite G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- `g(Z) = H(Z + Z′) − H(Z)`, defined as the Ruzsa self-distance `d[Z # Z]`; see
`g_eq_entropy_add` for the paper's form with an independent copy. -/
noncomputable def g (Z : Ω → G) (μ : Measure Ω) : ℝ := d[Z ; μ # Z ; μ]

/-- The paper's definition: for an independent copy `Z′` of `Z`, `g(Z) = H(Z + Z′) − H(Z)`. -/
lemma g_eq_entropy_add [IsProbabilityMeasure μ] {Z Z' : Ω → G}
    (hZ : Measurable Z) (hZ' : Measurable Z') (hind : IndepFun Z Z' μ)
    (hid : IdentDistrib Z' Z μ μ) :
    g Z μ = H[Z + Z' ; μ] - H[Z ; μ] := by
  have h1 : g Z μ = d[Z ; μ # Z' ; μ] :=
    (IdentDistrib.refl hZ.aemeasurable).rdist_congr hid.symm
  have h2 : H[Z' ; μ] = H[Z ; μ] := hid.entropy_congr
  have h3 : Z - Z' = Z + Z' := by
    funext ω; simp [ZModModule.sub_eq_add]
  rw [h1, hind.rdist_eq hZ hZ', h3, h2]
  ring

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- `log |W| = dim W · log 2` for a subspace of a finite `F₂`-space. -/
lemma log_ncard_submodule (W : Submodule (ZMod 2) G) :
    log ((W : Set G).ncard) = Module.finrank (ZMod 2) W * log 2 := by
  classical
  have : Fintype W := Fintype.ofFinite W
  rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  push_cast
  rw [Real.log_pow]

/-- **Inequality (1)**, p. 1 (in nats): for every `Z` there is a subspace `W` with
`H(π_W Z) ≤ 10 g(Z)` and `dim W · log 2 ≤ H(Z) + 10 g(Z)`. -/
theorem ineq1 [IsProbabilityMeasure μ] {Z : Ω → G} (hZ : Measurable Z) :
    ∃ W : Submodule (ZMod 2) G,
      H[QuotientAddGroup.mk' W.toAddSubgroup ∘ Z ; μ] ≤ 10 * g Z μ ∧
      Module.finrank (ZMod 2) W * log 2 ≤ H[Z ; μ] + 10 * g Z μ := by
  obtain ⟨W, hW⟩ := Cited.liao_entropic_pfr (μ.map Z) (μ.map Z)
  set ν := uniformOn (W : Set G) with hν
  have hWfin : (W : Set G).Finite := Set.toFinite _
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn hWfin ⟨0, W.zero_mem⟩
  have hunif : IsUniform (W : Set G) id ν := isUniform_uniformOn
  -- Liao for `P = Q = law(Z)`: `d(Z, U_W) ≤ 5 g(Z)`.
  have hd : d[Z ; μ # id ; ν] = d[id ; μ.map Z # id ; ν] := by
    rw [rdist_eq_rdist_id_map, Measure.map_id]
  have hg : g Z μ = d[id ; μ.map Z # id ; μ.map Z] := rdist_eq_rdist_id_map
  have hdg : 2 * d[Z ; μ # id ; ν] ≤ 10 * g Z μ := by
    rw [hd, hg]; linarith
  refine ⟨W, ?_, ?_⟩
  · -- `H(π_W Z) ≤ 2 d(Z, U_W)`
    have := ent_of_proj_le (μ := μ) (μ' := ν) hZ measurable_id (H := W.toAddSubgroup)
      hWfin hunif
    linarith
  · -- `|H(Z) − H(U_W)| ≤ 2 d(Z, U_W)` and `H(U_W) = log |W| = dim W · log 2`
    have h1 := diff_ent_le_rdist (μ := μ) (μ' := ν) hZ measurable_id
    have h2 : H[id ; ν] = Module.finrank (ZMod 2) W * log 2 := by
      rw [hunif.entropy_eq' hWfin measurable_id, log_ncard_submodule]
    rw [h2] at h1
    linarith [neg_abs_le (H[Z ; μ] - Module.finrank (ZMod 2) W * log 2)]

end Duality

#print axioms Duality.g_eq_entropy_add
#print axioms Duality.ineq1
