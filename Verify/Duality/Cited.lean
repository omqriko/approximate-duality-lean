import PFR.ImprovedPFR

/-!
# Cited results for `papers/approximate-duality.pdf`

The paper ("Approximate duality via random partial sums", research draft 3 Dec 2026) has a
single external input. Its closing status note says: "The conjecture is cited for its
statement. The entropic inequality on page 1 is the external structural input."

* [BZ] Ben-Sasson–Ron-Zewi, Conjecture 1.1: cited only for its statement (it is what Theorem 1
  proves), so it is not assumed anywhere.
* [L] Liao, Conjecture 3 and Theorem 4: **proved here from PFR** (`entropic_PFR_conjecture_improv`,
  `PFR/ImprovedPFR.lean`), so it is no longer an axiom. This file has no axioms.

Units: PFR's entropy `H[·]` uses natural logarithms, the paper uses bits. The inequality below
is homogeneous in entropy (both sides scale by `log 2`), so the two readings agree.
-/

open MeasureTheory ProbabilityTheory

namespace Duality.Cited

/-- Type synonym of `G` carrying the first law, so that two `MeasureSpace` structures on `G`
can coexist (PFR's `refPackage` needs two probability spaces). -/
def Copy₁ (G : Type*) := G
/-- Type synonym of `G` carrying the second law. -/
def Copy₂ (G : Type*) := G

/-- **Liao's theorem (cited result of the paper), proved from PFR.**
Source: Jyun-Jie Liao, *Improved Exponent for Marton's Conjecture in F₂ⁿ*, arXiv:2404.09639,
2024, Conjecture 3 and Theorem 4, p. 2.
Quoted in `approximate-duality.pdf`, Section 1, p. 1:

> Indeed, Liao gives d(P, U_W) + d(Q, U_W) ≤ 10 d(P, Q) for some W, where
> d(P, Q) = H(P ∗ Q) − (H(P) + H(Q))/2, P ∗ Q uses independent samples and U_W is uniform on W.

Encoding: laws are probability measures `P, Q` on a finite `F₂`-vector space `G`.
`d[id ; P # id ; Q]` is PFR's Ruzsa distance `H(P' − Q') − H(P)/2 − H(Q)/2` with independent
samples; in characteristic 2, `P' − Q' = P' + Q'`. `U_W` is `uniformOn (W : Set G)`.
The statement is unchanged from the axiom version reviewed earlier. -/
theorem liao_entropic_pfr {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Finite G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (P Q : Measure G) [hP : IsProbabilityMeasure P] [hQ : IsProbabilityMeasure Q] :
    ∃ W : Submodule (ZMod 2) G,
      d[id ; P # id ; uniformOn (W : Set G)] + d[id ; Q # id ; uniformOn (W : Set G)]
        ≤ 10 * d[id ; P # id ; Q] := by
  let _ : MeasureSpace (Copy₁ G) :=
    { toMeasurableSpace := (inferInstance : MeasurableSpace G), volume := P }
  let _ : MeasureSpace (Copy₂ G) :=
    { toMeasurableSpace := (inferInstance : MeasurableSpace G), volume := Q }
  have : IsProbabilityMeasure (ℙ : Measure (Copy₁ G)) := hP
  have : IsProbabilityMeasure (ℙ : Measure (Copy₂ G)) := hQ
  let p : refPackage (Copy₁ G) (Copy₂ G) G :=
    { X₀₁ := fun x ↦ (x : G), X₀₂ := fun x ↦ (x : G),
      hmeas1 := measurable_id, hmeas2 := measurable_id,
      η := 1 / 8, hη := by norm_num, hη' := by norm_num }
  obtain ⟨H, Ω, mΩ, U, hΩ, hU, hunif, hsum, -, -⟩ := entropic_PFR_conjecture_improv (p := p) rfl
  refine ⟨H, ?_⟩
  have hmap : (ℙ : Measure Ω).map U = uniformOn (H : Set G) :=
    hunif.map_eq_uniformOn hU (Set.toFinite _) ⟨0, H.zero_mem⟩
  have m1 : (ℙ : Measure (Copy₁ G)).map p.X₀₁ = P := Measure.map_id (μ := P)
  have m2 : (ℙ : Measure (Copy₂ G)).map p.X₀₂ = Q := Measure.map_id (μ := Q)
  have e1 : d[p.X₀₁ # U] = d[id ; P # id ; uniformOn (H : Set G)] := by
    rw [rdist_eq_rdist_id_map, hmap, m1]
  have e2 : d[p.X₀₂ # U] = d[id ; Q # id ; uniformOn (H : Set G)] := by
    rw [rdist_eq_rdist_id_map, hmap, m2]
  have e3 : d[p.X₀₁ # p.X₀₂] = d[id ; P # id ; Q] := by
    rw [rdist_eq_rdist_id_map, m1, m2]
  rw [← e1, ← e2, ← e3]
  exact hsum

end Duality.Cited

#print axioms Duality.Cited.liao_entropic_pfr
