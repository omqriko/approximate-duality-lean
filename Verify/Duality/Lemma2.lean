import Verify.Duality.Ineq1

/-!
# Lemma 2 (Conditional doubling) of `approximate-duality.pdf` (p. 2)

> Fix a positive integer t. Let X = (X₁, …, X_t) have any joint law on Eᵗ. For a ∈ F₂ᵗ put
> S_a = Σᵢ aᵢXᵢ. Write h = 𝔼_a H(S_a), J = 𝔼_{a,b} I(S_a; S_b). The coefficients a, b are
> independent and uniform on F₂ᵗ. [...]
>
> **Lemma 2 (Conditional doubling).** For each fixed a, b, form the conditional law of S_b given
> S_a = z for every z of positive probability. Then
>     𝔼_{a,b} 𝔼_{z∼S_a} g(L(S_b | S_a = z)) ≤ 3J.

**Encoding.** The tuple is a family `X : Fin t → Ω → G` on one probability space, so its joint
law is arbitrary. `𝔼_{a,b}` is the normalized sum over `(Fin t → ZMod 2)²`. `𝔼_{z∼S_a}` is the
integral against the law of `S_a`, as in PFR's `ent_bsg`. `L(S_b | S_a = z)` is `S_b` under
`μ[|S_a ⁻¹' {z}]`. Values of `z` of probability zero have weight zero.

**Proof.** We don't reproduce the paper's argument with conditionally independent copies.
Fix a, b and put `U = S_b`, `V = S_{a+b}`, so `U + V = S_a` (characteristic 2).
* Given `U + V = z`, `V = U + z`, so `d[U|z # V|z] = d[U|z # U|z] = g(L(U | S_a = z))`.
* PFR's `ent_bsg`: `𝔼_z d[U|z # V|z] ≤ 3I(U;V) + 2H(U+V) − H(U) − H(V)`. This equals the
  paper's per-pair bound `2I(U;V) + H(Z) − H(U|Z)`.
* Averaging over `(a, b)`: `(a,b) ↦ (b, a+b)` and `a ↦ a+b` are bijections, so the right side
  averages to `3J + 2h − h − h = 3J`.

The `t ≥ 1` hypothesis of the paper is not needed.
-/

open MeasureTheory ProbabilityTheory Real

namespace Duality

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [AddCommGroup G] [Module (ZMod 2) G] [Finite G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {t : ℕ}

/-- Partial sum `S_a = Σᵢ aᵢ Xᵢ`. -/
def S (X : Fin t → Ω → G) (a : Fin t → ZMod 2) : Ω → G := fun ω ↦ ∑ i, a i • X i ω

/-- `h = 𝔼_a H(S_a)`. -/
noncomputable def hAvg (X : Fin t → Ω → G) (μ : Measure Ω) : ℝ :=
  (∑ a : Fin t → ZMod 2, H[S X a ; μ]) / 2 ^ t

/-- `J = 𝔼_{a,b} I(S_a; S_b)`. -/
noncomputable def JAvg (X : Fin t → Ω → G) (μ : Measure Ω) : ℝ :=
  (∑ a : Fin t → ZMod 2, ∑ b : Fin t → ZMod 2, I[S X a : S X b ; μ]) / (2 ^ t) ^ 2

omit [MeasurableSpace Ω] [Finite G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- In characteristic 2, `S_b + S_{a+b} = S_a`. -/
lemma S_add_S (X : Fin t → Ω → G) (a b : Fin t → ZMod 2) :
    S X b + S X (a + b) = S X a := by
  funext ω
  simp only [S, Pi.add_apply, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  generalize a i = x; generalize b i = y
  fin_cases x <;> fin_cases y <;> rfl

lemma measurable_S {X : Fin t → Ω → G} (hX : ∀ i, Measurable (X i)) (a : Fin t → ZMod 2) :
    Measurable (S X a) := by
  unfold S
  fun_prop

/-- On the event `U + V = z`, `V = U + z`; hence `d[U|z # V|z] = d[U|z # U|z]`. -/
lemma rdist_cond_eq_self {U V : Ω → G} (hU : Measurable U) (hV : Measurable V)
    [IsProbabilityMeasure μ] (z : G) :
    d[U ; μ[|(U + V) ⁻¹' {z}] # V ; μ[|(U + V) ⁻¹' {z}]]
      = d[U ; μ[|(U + V) ⁻¹' {z}] # U ; μ[|(U + V) ⁻¹' {z}]] := by
  set ν := μ[|(U + V) ⁻¹' {z}]
  have hmeas : MeasurableSet ((U + V) ⁻¹' {z}) := (hU.add hV) (.singleton z)
  have hae : V =ᵐ[ν] U + fun _ ↦ z := by
    filter_upwards [ae_cond_mem hmeas] with ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Pi.add_apply] at hω ⊢
    calc V ω = U ω + U ω + V ω := by rw [ZModModule.add_self, zero_add]
      _ = U ω + z := by rw [add_assoc, hω]
  rw [(IdentDistrib.refl hU.aemeasurable).rdist_congr (IdentDistrib.of_ae_eq hV.aemeasurable hae),
    rdist_add_const hU hU]

/-- Sum over pairs, reindexed by the bijection `(a, b) ↦ (b, a + b)`. -/
lemma sum_pairs_shift {β : Type*} [AddCommMonoid β] (f : (Fin t → ZMod 2) → (Fin t → ZMod 2) → β) :
    ∑ a, ∑ b, f b (a + b) = ∑ a, ∑ b, f a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact Fintype.sum_equiv (Equiv.addRight b) _ _ (fun _ ↦ rfl)

/-- Sum over `a` of a function of `a + b`. -/
lemma sum_shift {β : Type*} [AddCommMonoid β] (f : (Fin t → ZMod 2) → β) (b : Fin t → ZMod 2) :
    ∑ a, f (a + b) = ∑ a, f a :=
  Fintype.sum_equiv (Equiv.addRight b) _ _ (fun _ ↦ rfl)

/-- **Lemma 2 (Conditional doubling)**, p. 2:
`𝔼_{a,b} 𝔼_{z∼S_a} g(L(S_b | S_a = z)) ≤ 3J`. -/
theorem lemma2 [IsProbabilityMeasure μ] {X : Fin t → Ω → G} (hX : ∀ i, Measurable (X i)) :
    (∑ a : Fin t → ZMod 2, ∑ b : Fin t → ZMod 2,
        (μ.map (S X a))[fun z ↦ g (S X b) μ[|S X a ⁻¹' {z}]]) / (2 ^ t) ^ 2
      ≤ 3 * JAvg X μ := by
  -- Per pair `(a, b)`: `ent_bsg` with `U = S_b`, `V = S_{a+b}`.
  have pair : ∀ a b : Fin t → ZMod 2,
      (μ.map (S X a))[fun z ↦ g (S X b) μ[|S X a ⁻¹' {z}]]
        ≤ 3 * I[S X b : S X (a + b) ; μ] + 2 * H[S X a ; μ]
          - H[S X b ; μ] - H[S X (a + b) ; μ] := by
    intro a b
    have hU := measurable_S hX b
    have hV := measurable_S hX (a + b)
    have key := ent_bsg (μ := μ) hU hV
    rw [S_add_S] at key
    convert key using 2
    funext z
    have := rdist_cond_eq_self (μ := μ) hU hV z
    rw [S_add_S] at this
    exact this.symm
  -- Sum the per-pair bounds.
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ pair a b
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  -- Reindex: the three entropy sums are equal and the mutual information sum is `Σ I(S_a;S_b)`.
  have eI : ∑ a : Fin t → ZMod 2, ∑ b : Fin t → ZMod 2, I[S X b : S X (a + b) ; μ]
      = ∑ a : Fin t → ZMod 2, ∑ b : Fin t → ZMod 2, I[S X a : S X b ; μ] :=
    sum_pairs_shift (fun a b ↦ I[S X a : S X b ; μ])
  have eH1 : ∑ a : Fin t → ZMod 2, ∑ b : Fin t → ZMod 2, H[S X b ; μ]
      = ∑ a : Fin t → ZMod 2, ∑ b : Fin t → ZMod 2, H[S X a ; μ] := Finset.sum_comm
  have eH2 : ∑ a : Fin t → ZMod 2, ∑ b : Fin t → ZMod 2, H[S X (a + b) ; μ]
      = ∑ a : Fin t → ZMod 2, ∑ b : Fin t → ZMod 2, H[S X a ; μ] := by
    calc ∑ a : Fin t → ZMod 2, ∑ b : Fin t → ZMod 2, H[S X (a + b) ; μ]
        = ∑ b : Fin t → ZMod 2, ∑ a : Fin t → ZMod 2, H[S X (a + b) ; μ] := Finset.sum_comm
      _ = ∑ b : Fin t → ZMod 2, ∑ a : Fin t → ZMod 2, H[S X a ; μ] :=
          Finset.sum_congr rfl fun b _ ↦ sum_shift (fun a ↦ H[S X a ; μ]) b
      _ = ∑ a : Fin t → ZMod 2, ∑ b : Fin t → ZMod 2, H[S X a ; μ] := Finset.sum_comm
  rw [eI, eH1, eH2] at hsum
  unfold JAvg
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

end Duality

#print axioms Duality.lemma2
