import Verify.Duality.Lemma2
import Verify.Duality.Transfer

/-!
# Lemma 3 of `approximate-duality.pdf` (p. 3), at the level of the tuple's law

> **Lemma 3.** There is a randomized record F and an F-measurable subspace W such that
>   I(X; F) ≤ 1200h,  𝔼 dim W ≤ (21/20)h,  𝔼_a H(π_W S_a | F) ≤ h/20.

**Setting.** The tuple is the identity on `A = Fin t → G` under a law `P`, with coordinates
`coord i`. A list `cs : Fin m → F₂ᵗ` of coefficient vectors gives the observation
`obs cs = (S_{cs 0}, …, S_{cs (m-1)})`.

Following the paper ("the subscripts on the expectations mean that the coefficient vectors are
fixed inside the entropy or mutual information, and then averaged", p. 2), the record
`F_m = (c₁, …, c_m, S_{c₁}, …, S_{c_m})` gives
  `h_m = 𝔼_cs 𝔼_a H(S_a | obs cs)`,   `J_m = 𝔼_cs 𝔼_{a,b} I(S_a; S_b | obs cs)`.
`Verify/Duality/Fresh.lean` justifies this: conditioning on a record with fresh coefficients
equals conditioning on the observation with those coefficients fixed. All entropies are in nats.
-/

open MeasureTheory ProbabilityTheory Real

set_option linter.unusedSectionVars false

namespace Duality

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Finite G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G] {t : ℕ}

/-- Coefficient vectors `F₂ᵗ`. -/
abbrev Coef (t : ℕ) := Fin t → ZMod 2

/-- Coordinates of the tuple space `A = Gᵗ`. -/
def coord : Fin t → (Fin t → G) → G := fun i x ↦ x i

/-- The observation `obs cs = (S_{cs 0}, …, S_{cs (m-1)})`. -/
def obs {m : ℕ} (cs : Fin m → Coef t) : (Fin t → G) → (Fin m → G) :=
  fun x k ↦ S (coord (G := G)) (cs k) x

/-- Normalizer `|F₂ᵗ| = 2ᵗ`. -/
noncomputable abbrev nC (t : ℕ) : ℝ := (2 : ℝ) ^ t

/-- `h_m = 𝔼_cs 𝔼_a H(S_a | obs cs)`. -/
noncomputable def hseq (P : Measure (Fin t → G)) (m : ℕ) : ℝ :=
  (∑ cs : Fin m → Coef t, ∑ a : Coef t, H[S coord a | obs cs ; P]) / nC t ^ m / nC t

/-- `J_m = 𝔼_cs 𝔼_{a,b} I(S_a; S_b | obs cs)`. -/
noncomputable def Jseq (P : Measure (Fin t → G)) (m : ℕ) : ℝ :=
  (∑ cs : Fin m → Coef t, ∑ a : Coef t, ∑ b : Coef t, I[S coord a : S coord b | obs cs ; P])
    / nC t ^ m / nC t ^ 2

/-- `𝔼_cs H(obs cs)` over lists of length `m`. -/
noncomputable def obsEnt (P : Measure (Fin t → G)) (m : ℕ) : ℝ :=
  (∑ cs : Fin m → Coef t, H[obs (G := G) cs ; P]) / nC t ^ m

omit [Finite G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
lemma obs_cons {m : ℕ} (c : Coef t) (cs : Fin m → Coef t) :
    obs (G := G) (Fin.cons c cs : Fin (m + 1) → Coef t)
      = (fun p : G × (Fin m → G) ↦ (Fin.cons p.1 p.2 : Fin (m + 1) → G))
        ∘ (fun x ↦ (S coord c x, obs cs x)) := by
  funext x k
  refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [obs]

lemma cons_pair_injective {m : ℕ} :
    Function.Injective (fun p : G × (Fin m → G) ↦ (Fin.cons p.1 p.2 : Fin (m + 1) → G)) := by
  intro p q h
  exact Prod.ext (Fin.cons_injective2 h).1 (Fin.cons_injective2 h).2

/-- Sum over lists of length `m+1`, split as a head and a tail. -/
lemma sum_cons {β : Type*} [AddCommMonoid β] {m : ℕ} (F : (Fin (m + 1) → Coef t) → β) :
    ∑ cs : Fin (m + 1) → Coef t, F cs = ∑ c : Coef t, ∑ cs : Fin m → Coef t, F (Fin.cons c cs) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Coef t) _ _ (fun _ ↦ rfl)).symm

/-- Conditioning on a constant does nothing. -/
lemma condEntropy_obs_zero (P : Measure (Fin t → G)) [IsProbabilityMeasure P]
    (X : (Fin t → G) → G) (cs : Fin 0 → Coef t) : H[X | obs cs ; P] = H[X ; P] := by
  rw [condEntropy_eq_sum_fintype _ _ _ .of_discrete, Fintype.sum_unique]
  have hpre : obs (G := G) cs ⁻¹' {default} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  rw [hpre, probReal_univ, one_mul, cond_univ]

/-- **Recursion** `h_{m+1} = h_m − J_m` (Lemma 3 proof, p. 3: "Using a fresh coefficient vector
independent of the tuple and history, h_{i+1} = h_i − J_i"). -/
lemma hseq_succ (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (m : ℕ) :
    hseq P (m + 1) = hseq P m - Jseq P m := by
  have key : ∀ (c : Coef t) (cs : Fin m → Coef t) (a : Coef t),
      H[S coord a | obs (Fin.cons c cs) ; P]
        = H[S coord a | obs cs ; P] - I[S coord a : S coord c | obs cs ; P] := by
    intro c cs a
    rw [obs_cons, condEntropy_of_injective' P .of_discrete .of_discrete _ cons_pair_injective
      .of_discrete, condMutualInfo_eq' .of_discrete .of_discrete .of_discrete]
    ring
  unfold hseq Jseq
  rw [sum_cons]
  simp_rw [key, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (γ := Coef t) (f := fun c cs ↦ ∑ a, H[S coord a | obs cs ; P])]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul]
  have hc : (Fintype.card (Coef t) : ℝ) = nC t := by simp [nC]
  have e2 : ∑ c : Coef t, ∑ cs : Fin m → Coef t, ∑ a : Coef t, I[S coord a : S coord c | obs cs ; P]
      = ∑ cs : Fin m → Coef t, ∑ a : Coef t, ∑ b : Coef t, I[S coord a : S coord b | obs cs ; P] := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun cs _ ↦ Finset.sum_comm
  rw [e2, ← Finset.mul_sum]
  push_cast
  set A := ∑ cs : Fin m → Coef t, ∑ a : Coef t, H[S coord a | obs cs ; P]
  set B := ∑ cs : Fin m → Coef t, ∑ a : Coef t, ∑ b : Coef t, I[S coord a : S coord b | obs cs ; P]
  have hn : (0 : ℝ) < nC t := by positivity
  have e3 : ((2 : ℝ) ^ t) = nC t := rfl
  rw [e3, pow_succ]
  field_simp

lemma Jseq_nonneg (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (m : ℕ) :
    0 ≤ Jseq P m := by
  unfold Jseq
  refine div_nonneg (div_nonneg ?_ (by positivity)) (by positivity)
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    condMutualInfo_nonneg .of_discrete .of_discrete

lemma hseq_nonneg (P : Measure (Fin t → G)) (m : ℕ) : 0 ≤ hseq P m := by
  unfold hseq
  refine div_nonneg (div_nonneg ?_ (by positivity)) (by positivity)
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ condEntropy_nonneg _ _ _

/-- `h_m = h_0 − Σ_{j<m} J_j`. -/
lemma hseq_eq_sub_sum (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (m : ℕ) :
    hseq P m = hseq P 0 - ∑ j ∈ Finset.range m, Jseq P j := by
  induction m with
  | zero => simp
  | succ m ih => rw [hseq_succ, ih, Finset.sum_range_succ]; ring

/-- `Σ_{j<m} J_j ≤ h` (p. 3: "Thus Σ_{i≥0} J_i ≤ h"). -/
lemma sum_Jseq_le (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (m : ℕ) :
    ∑ j ∈ Finset.range m, Jseq P j ≤ hseq P 0 := by
  linarith [hseq_eq_sub_sum P m, hseq_nonneg P m]

lemma hseq_le (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (m : ℕ) :
    hseq P m ≤ hseq P 0 := by
  rw [hseq_eq_sub_sum P m]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range m) ↦ Jseq_nonneg P j]

/-- Pigeonhole over adjacent pairs, for any `N ≥ 1`. -/
lemma exists_good_index_N (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (N : ℕ)
    (hN : 0 < N) : ∃ i < N, Jseq P i + Jseq P (i + 1) ≤ 2 * hseq P 0 / N := by
  by_contra! hall
  have hlt : ∑ i ∈ Finset.range N, 2 * hseq P 0 / N
      < ∑ i ∈ Finset.range N, (Jseq P i + Jseq P (i + 1)) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩
      fun i hi ↦ hall i (Finset.mem_range.mp hi)
  have h1 := sum_Jseq_le P N
  have h2 := sum_Jseq_le P (N + 1)
  rw [Finset.sum_add_distrib] at hlt
  rw [Finset.sum_range_succ'] at h2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hN'] at hlt
  have := Jseq_nonneg P 0
  linarith

/-- **Choice of i** (p. 3): "Choose a deterministic 0 ≤ i < 1200 with J_i + J_{i+1} ≤ 2h/1200,
by summing these adjacent pairs." -/
lemma exists_good_index (P : Measure (Fin t → G)) [IsProbabilityMeasure P] :
    ∃ i < 1200, Jseq P i + Jseq P (i + 1) ≤ 2 * hseq P 0 / 1200 := by
  have := exists_good_index_N P 1200 (by norm_num)
  simpa using this

/-- `𝔼 H(obs cs)` for lists of length `m` is `Σ_{j<m} h_j` (p. 3: "I(X; G) = Σ_{j=0}^i h_j"). -/
lemma obsEnt_eq_sum (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (m : ℕ) :
    obsEnt P m = ∑ j ∈ Finset.range m, hseq P j := by
  induction m with
  | zero =>
    have h0 : ∀ cs : Fin 0 → Coef t, H[obs (G := G) cs ; P] = 0 := by
      intro cs
      have : obs (G := G) cs = fun _ ↦ default := funext fun _ ↦ Subsingleton.elim _ _
      rw [this]; exact entropy_const _
    simp [obsEnt, h0]
  | succ m ih =>
    have key : ∀ (c : Coef t) (cs : Fin m → Coef t),
        H[obs (G := G) (Fin.cons c cs) ; P] = H[obs cs ; P] + H[S coord c | obs cs ; P] := by
      intro c cs
      rw [obs_cons, entropy_comp_of_injective P .of_discrete _ cons_pair_injective,
        chain_rule P .of_discrete .of_discrete]
    rw [Finset.sum_range_succ, ← ih]
    unfold obsEnt hseq
    rw [sum_cons]
    simp_rw [key, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun c cs ↦ H[S coord c | obs cs ; P])]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul]
    set A := ∑ cs : Fin m → Coef t, H[obs (G := G) cs ; P]
    set B := ∑ cs : Fin m → Coef t, ∑ c : Coef t, H[S coord c | obs cs ; P]
    have hn : (0 : ℝ) < nC t := by positivity
    have e3 : ((2 : ℝ) ^ t) = nC t := rfl
    push_cast
    rw [e3, pow_succ]
    field_simp

/-! ## Part 2: Lemma 2 given a history -/

section Part2

variable [Fintype G]

/-- Conditional law of the tuple given `obs cs = y`. -/
noncomputable def condM (P : Measure (Fin t → G)) {m : ℕ} (cs : Fin m → Coef t) (y : Fin m → G) :
    Measure (Fin t → G) := P[|obs cs ⁻¹' {y}]

/-- Weight `P(obs cs = y)`. -/
noncomputable def wt (P : Measure (Fin t → G)) {m : ℕ} (cs : Fin m → Coef t) (y : Fin m → G) :
    ℝ := P.real (obs cs ⁻¹' {y})

omit [Finite G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [Fintype G] in
lemma S_coord_add (a b : Coef t) : S (coord (G := G)) a + S coord b = S coord (a + b) := by
  funext x
  simp only [S, Pi.add_apply, ← Finset.sum_add_distrib, add_smul]

omit [Finite G] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- Sum over `G`-tuples of length `m+1`, split as head and tail. -/
lemma sum_cons_G {β : Type*} [AddCommMonoid β] {m : ℕ} (F : (Fin (m + 1) → G) → β) :
    ∑ y : Fin (m + 1) → G, F y = ∑ z : G, ∑ y : Fin m → G, F (Fin.cons z y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ G) _ _ (fun _ ↦ rfl)).symm

/-- Reordering a five-fold finite sum. -/
lemma sum_perm5 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (T : α → β → γ → δ → ε → ℝ) :
    ∑ c, ∑ cs, ∑ b, ∑ z, ∑ y, T c cs b z y = ∑ cs, ∑ y, ∑ c, ∑ b, ∑ z, T c cs b z y := by
  calc ∑ c, ∑ cs, ∑ b, ∑ z, ∑ y, T c cs b z y
      = ∑ cs, ∑ c, ∑ b, ∑ z, ∑ y, T c cs b z y := Finset.sum_comm
    _ = ∑ cs, ∑ c, ∑ b, ∑ y, ∑ z, T c cs b z y :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ cs, ∑ c, ∑ y, ∑ b, ∑ z, T c cs b z y :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ cs, ∑ y, ∑ c, ∑ b, ∑ z, T c cs b z y :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

omit [Finite G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [Fintype G] in
lemma obs_cons_preimage {m : ℕ} (c : Coef t) (cs : Fin m → Coef t) (z : G) (y : Fin m → G) :
    obs (G := G) (Fin.cons c cs) ⁻¹' {Fin.cons z y} = obs cs ⁻¹' {y} ∩ S coord c ⁻¹' {z} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, obs_cons,
    Function.comp_apply]
  constructor
  · intro h; exact ⟨(Fin.cons_injective2 h).2, (Fin.cons_injective2 h).1⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

lemma wt_cons (P : Measure (Fin t → G)) [IsProbabilityMeasure P] {m : ℕ} (c : Coef t)
    (cs : Fin m → Coef t) (z : G) (y : Fin m → G) :
    wt P (Fin.cons c cs) (Fin.cons z y) = wt P cs y * (condM P cs y).real (S coord c ⁻¹' {z}) := by
  unfold wt condM
  rw [obs_cons_preimage, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
    mul_comm, cond_mul_eq_inter' .of_discrete (measure_ne_top _ _)]

lemma condM_cons (P : Measure (Fin t → G)) [IsProbabilityMeasure P] {m : ℕ} (c : Coef t)
    (cs : Fin m → Coef t) (z : G) (y : Fin m → G) :
    condM P (Fin.cons c cs) (Fin.cons z y) = (condM P cs y)[|S coord c ⁻¹' {z}] := by
  unfold condM
  rw [obs_cons_preimage, cond_cond_eq_cond_inter .of_discrete .of_discrete]

/-- Conditional entropy given `obs cs`, as a weighted sum over its values. -/
lemma condEntropy_obs_eq_sum (P : Measure (Fin t → G)) [IsProbabilityMeasure P] {m : ℕ}
    (X : (Fin t → G) → G) (cs : Fin m → Coef t) :
    H[X | obs cs ; P] = ∑ y, wt P cs y * H[X ; condM P cs y] :=
  condEntropy_eq_sum_fintype _ _ _ .of_discrete

/-- Conditional mutual information given `obs cs`, as a weighted sum over its values. -/
lemma condMutualInfo_obs_eq_sum (P : Measure (Fin t → G)) [IsProbabilityMeasure P] {m : ℕ}
    (X Y : (Fin t → G) → G) (cs : Fin m → Coef t) :
    I[X : Y | obs cs ; P] = ∑ y, wt P cs y * I[X : Y ; condM P cs y] :=
  condMutualInfo_eq_sum' .of_discrete

/-- `𝔼_{G,b} g(L(S_b | G))` for the record `G = (cs, obs cs)` with `cs` of length `m+1`. -/
noncomputable def Gbar (P : Measure (Fin t → G)) (m : ℕ) : ℝ :=
  (∑ cs : Fin (m + 1) → Coef t, ∑ b : Coef t, ∑ y : Fin (m + 1) → G,
      wt P cs y * g (S coord b) (condM P cs y)) / nC t ^ (m + 1) / nC t

/-- **Lemma 2 given a history** (p. 3: "Apply Lemma 2 given F_i, using the last coefficient in G
for its conditioning sum and a new independent uniform b for its second sum. Averaging gives
𝔼_{G,b} g(L(S_b | G)) ≤ 3J_i"). -/
lemma Gbar_le (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (m : ℕ) :
    Gbar P m ≤ 3 * Jseq P m := by
  -- Per history value `(cs, y)`: Lemma 2 for the conditional law, times its weight.
  have per : ∀ (cs : Fin m → Coef t) (y : Fin m → G),
      wt P cs y * (∑ c : Coef t, ∑ b : Coef t, ∑ z : G,
          (condM P cs y).real (S coord c ⁻¹' {z})
            * g (S coord b) ((condM P cs y)[|S coord c ⁻¹' {z}]))
        ≤ 3 * (wt P cs y * ∑ a : Coef t, ∑ b : Coef t, I[S coord a : S coord b ; condM P cs y]) := by
    intro cs y
    by_cases hw : P (obs cs ⁻¹' {y}) = 0
    · have : wt P cs y = 0 := by simp [wt, measureReal_def, hw]
      simp [this]
    have : IsProbabilityMeasure (condM P cs y) := cond_isProbabilityMeasure hw
    have hL := lemma2 (μ := condM P cs y) (X := coord (G := G)) (fun _ ↦ .of_discrete)
    unfold JAvg at hL
    have hn : (0 : ℝ) < ((2 : ℝ) ^ t) ^ 2 := by positivity
    have eq : ∀ c b, ((condM P cs y).map (S coord c))[fun z ↦
          g (S coord b) ((condM P cs y)[|S coord c ⁻¹' {z}])]
        = ∑ z : G, (condM P cs y).real (S coord c ⁻¹' {z})
            * g (S coord b) ((condM P cs y)[|S coord c ⁻¹' {z}]) := by
      intro c b
      rw [integral_fintype .of_finite]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [smul_eq_mul, map_measureReal_apply .of_discrete (.singleton z)]
    simp_rw [eq] at hL
    rw [div_le_iff₀ hn, mul_assoc, div_mul_cancel₀ _ hn.ne'] at hL
    have hw0 : 0 ≤ wt P cs y := measureReal_nonneg
    nlinarith
  -- Rearrange the record sum into history × (c, b, z).
  set T : Coef t → (Fin m → Coef t) → Coef t → G → (Fin m → G) → ℝ := fun c cs b z y ↦
    wt P cs y * ((condM P cs y).real (S coord c ⁻¹' {z})
      * g (S coord b) ((condM P cs y)[|S coord c ⁻¹' {z}])) with hT
  have lhs : (∑ cs : Fin (m + 1) → Coef t, ∑ b : Coef t, ∑ y : Fin (m + 1) → G,
        wt P cs y * g (S coord b) (condM P cs y))
      = ∑ cs : Fin m → Coef t, ∑ y : Fin m → G, wt P cs y * (∑ c : Coef t, ∑ b : Coef t, ∑ z : G,
          (condM P cs y).real (S coord c ⁻¹' {z})
            * g (S coord b) ((condM P cs y)[|S coord c ⁻¹' {z}])) := by
    have e1 : (∑ cs : Fin (m + 1) → Coef t, ∑ b : Coef t, ∑ y : Fin (m + 1) → G,
          wt P cs y * g (S coord b) (condM P cs y))
        = ∑ c, ∑ cs, ∑ b, ∑ z, ∑ y, T c cs b z y := by
      rw [sum_cons]
      simp_rw [sum_cons_G, wt_cons, condM_cons, hT, mul_assoc]
    have e2 : (∑ cs : Fin m → Coef t, ∑ y : Fin m → G, wt P cs y * (∑ c : Coef t, ∑ b : Coef t,
          ∑ z : G, (condM P cs y).real (S coord c ⁻¹' {z})
            * g (S coord b) ((condM P cs y)[|S coord c ⁻¹' {z}])))
        = ∑ cs, ∑ y, ∑ c, ∑ b, ∑ z, T c cs b z y := by
      simp_rw [hT, Finset.mul_sum]
    rw [e1, e2, sum_perm5]
  -- Collapse the right side to conditional mutual informations.
  have rhs_eq : ∀ cs : Fin m → Coef t,
      ∑ y, wt P cs y * ∑ a : Coef t, ∑ b : Coef t, I[S coord a : S coord b ; condM P cs y]
        = ∑ a : Coef t, ∑ b : Coef t, I[S coord a : S coord b | obs cs ; P] := by
    intro cs
    simp_rw [condMutualInfo_obs_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  have hsum : (∑ cs : Fin m → Coef t, ∑ y : Fin m → G, wt P cs y * (∑ c : Coef t,
        ∑ b : Coef t, ∑ z : G, (condM P cs y).real (S coord c ⁻¹' {z})
          * g (S coord b) ((condM P cs y)[|S coord c ⁻¹' {z}])))
      ≤ 3 * ∑ cs : Fin m → Coef t, ∑ a : Coef t, ∑ b : Coef t,
          I[S coord a : S coord b | obs cs ; P] := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun cs _ ↦ ?_
    rw [← rhs_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ per cs y
  unfold Gbar Jseq
  rw [lhs]
  have hD : nC t ^ (m + 1) * nC t = nC t ^ m * nC t ^ 2 := by ring
  rw [div_div, div_div, hD, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum (by positivity)

/-! ## Part 3: choice of `W`, the three bounds, and Lemma 3 -/

/-- The two conclusions of inequality (1) for `Z` under `μ`, with subspace `W`. -/
def GoodW (μ : Measure (Fin t → G)) (Z : (Fin t → G) → G) (W : Submodule (ZMod 2) G) : Prop :=
  H[piW W ∘ Z ; μ] ≤ 10 * g Z μ ∧ Module.finrank (ZMod 2) W * log 2 ≤ H[Z ; μ] + 10 * g Z μ

/-- `W = W(G, b)`: the subspace from (1) for the law `L(S_b | obs cs = y)`, with ties broken by
choice (p. 3: "Choose W = W(G, b) from (1) for this law, breaking ties deterministically"). -/
noncomputable def wSel (P : Measure (Fin t → G)) {m : ℕ} (cs : Fin m → Coef t) (b : Coef t)
    (y : Fin m → G) : Submodule (ZMod 2) G :=
  Classical.epsilon (GoodW (condM P cs y) (S coord b))

lemma wSel_spec (P : Measure (Fin t → G)) [IsProbabilityMeasure P] {m : ℕ} (cs : Fin m → Coef t)
    (b : Coef t) (y : Fin m → G) (hw : P (obs cs ⁻¹' {y}) ≠ 0) :
    GoodW (condM P cs y) (S coord b) (wSel P cs b y) := by
  have : IsProbabilityMeasure (condM P cs y) := cond_isProbabilityMeasure hw
  exact Classical.epsilon_spec (ineq1 (μ := condM P cs y) (Z := S coord b) .of_discrete)

/-- `𝔼 dim W · log 2` for the record `F = (cs, b, obs cs)`, `cs` of length `m+1`. -/
noncomputable def DimAvg (P : Measure (Fin t → G)) (m : ℕ) : ℝ :=
  (∑ cs : Fin (m + 1) → Coef t, ∑ b : Coef t, ∑ y : Fin (m + 1) → G,
      wt P cs y * (Module.finrank (ZMod 2) (wSel P cs b y) * log 2)) / nC t ^ (m + 1) / nC t

/-- `𝔼_a H(π_W S_a | F)` for the record `F = (cs, b, obs cs)`, `cs` of length `m+1`. -/
noncomputable def RAvg (P : Measure (Fin t → G)) (m : ℕ) : ℝ :=
  (∑ cs : Fin (m + 1) → Coef t, ∑ b : Coef t, ∑ y : Fin (m + 1) → G,
      wt P cs y * ((∑ a : Coef t, H[piW (wSel P cs b y) ∘ S coord a ; condM P cs y]) / nC t))
    / nC t ^ (m + 1) / nC t

lemma wt_zero {P : Measure (Fin t → G)} {m : ℕ} {cs : Fin m → Coef t} {y : Fin m → G}
    (hw : P (obs cs ⁻¹' {y}) = 0) : wt P cs y = 0 := by
  simp [wt, measureReal_def, hw]

/-- `𝔼 dim W ≤ h_{m+1} + 10 𝔼 g` (p. 3: "𝔼 dim W ≤ h_{i+1} + 30J_i"). -/
lemma DimAvg_le (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (m : ℕ) :
    DimAvg P m ≤ hseq P (m + 1) + 10 * Gbar P m := by
  have term : ∀ (cs : Fin (m + 1) → Coef t) (b : Coef t) (y : Fin (m + 1) → G),
      wt P cs y * (Module.finrank (ZMod 2) (wSel P cs b y) * log 2)
        ≤ wt P cs y * H[S coord b ; condM P cs y] + 10 * (wt P cs y * g (S coord b) (condM P cs y)) := by
    intro cs b y
    by_cases hw : P (obs cs ⁻¹' {y}) = 0
    · simp [wt_zero hw]
    have h := (wSel_spec P cs b y hw).2
    have hw0 : 0 ≤ wt P cs y := measureReal_nonneg
    nlinarith
  have hsum := Finset.sum_le_sum fun cs (_ : cs ∈ Finset.univ) ↦
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ term cs b y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp_rw [← condEntropy_obs_eq_sum] at hsum
  unfold DimAvg hseq Gbar
  rw [mul_div_assoc', mul_div_assoc', ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum (by positivity))
    (by positivity)

/-- `𝔼_a H(π_W S_a | F) ≤ J_{m+1} + 10 𝔼 g` (p. 3, "Transferring the bound to a fresh sum":
"𝔼_a H(π_W S_a | F) ≤ J_{i+1} + 30J_i"). -/
lemma RAvg_le (P : Measure (Fin t → G)) [IsProbabilityMeasure P] (m : ℕ) :
    RAvg P m ≤ Jseq P (m + 1) + 10 * Gbar P m := by
  have hn : (0 : ℝ) < nC t := by positivity
  -- Per record value: shift `a ↦ a + b`, transfer, and (1).
  have term : ∀ (cs : Fin (m + 1) → Coef t) (b : Coef t) (y : Fin (m + 1) → G),
      wt P cs y * ((∑ a : Coef t, H[piW (wSel P cs b y) ∘ S coord a ; condM P cs y]) / nC t)
        ≤ (∑ a : Coef t, wt P cs y * H[S coord (a + b) ; condM P cs y]) / nC t
          - wt P cs y * H[S coord b ; condM P cs y]
          + (∑ a : Coef t, wt P cs y * I[S coord a : S coord b ; condM P cs y]) / nC t
          + 10 * (wt P cs y * g (S coord b) (condM P cs y)) := by
    intro cs b y
    by_cases hw : P (obs cs ⁻¹' {y}) = 0
    · simp [wt_zero hw]
    have : IsProbabilityMeasure (condM P cs y) := cond_isProbabilityMeasure hw
    set W := wSel P cs b y
    set Q := condM P cs y
    have hshift : ∑ a : Coef t, H[piW W ∘ S coord a ; Q]
        = ∑ a : Coef t, H[piW W ∘ S coord (a + b) ; Q] :=
      (sum_shift (fun a ↦ H[piW W ∘ S coord a ; Q]) b).symm
    have htr : ∀ a : Coef t, H[piW W ∘ S coord (a + b) ; Q]
        ≤ H[S coord (a + b) ; Q] - H[S coord b ; Q] + I[S coord a : S coord b ; Q]
          + H[piW W ∘ S coord b ; Q] := by
      intro a
      have := transfer_ineq (μ := Q) (U := S coord a) (V := S coord b) .of_discrete .of_discrete W
      rwa [S_coord_add] at this
    have h1 := (wSel_spec P cs b y hw).1
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ htr a
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hsum
    have hcard : ((Fintype.card (Coef t) : ℕ) : ℝ) = nC t := by simp [nC]
    rw [hcard] at hsum
    have hw0 : 0 ≤ wt P cs y := measureReal_nonneg
    rw [← Finset.mul_sum, ← Finset.mul_sum, hshift]
    have key : (∑ a : Coef t, H[piW W ∘ S coord (a + b) ; Q]) / nC t
        ≤ (∑ a : Coef t, H[S coord (a + b) ; Q]) / nC t - H[S coord b ; Q]
          + (∑ a : Coef t, I[S coord a : S coord b ; Q]) / nC t + 10 * g (S coord b) Q := by
      rw [div_le_iff₀ hn]
      have : (( (∑ a : Coef t, H[S coord (a + b) ; Q]) / nC t - H[S coord b ; Q]
          + (∑ a : Coef t, I[S coord a : S coord b ; Q]) / nC t + 10 * g (S coord b) Q) * nC t)
          = (∑ a : Coef t, H[S coord (a + b) ; Q]) - nC t * H[S coord b ; Q]
            + (∑ a : Coef t, I[S coord a : S coord b ; Q]) + nC t * (10 * g (S coord b) Q) := by
        field_simp
      rw [this]
      nlinarith
    calc wt P cs y * ((∑ a : Coef t, H[piW W ∘ S coord (a + b) ; Q]) / nC t)
        ≤ wt P cs y * ((∑ a : Coef t, H[S coord (a + b) ; Q]) / nC t - H[S coord b ; Q]
          + (∑ a : Coef t, I[S coord a : S coord b ; Q]) / nC t + 10 * g (S coord b) Q) :=
          mul_le_mul_of_nonneg_left key hw0
      _ = _ := by ring
  -- Sum over record values and collapse to conditional quantities.
  have hsum := Finset.sum_le_sum fun cs (_ : cs ∈ Finset.univ) ↦
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ term cs b y
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum] at hsum
  have c1 : ∀ (cs : Fin (m + 1) → Coef t) (b : Coef t),
      ∑ y : Fin (m + 1) → G, wt P cs y * ∑ a : Coef t, H[S coord (a + b) ; condM P cs y]
        = ∑ a : Coef t, H[S coord (a + b) | obs cs ; P] := by
    intro cs b
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ (condEntropy_obs_eq_sum P _ cs).symm
  have c2 : ∀ (cs : Fin (m + 1) → Coef t) (b : Coef t),
      ∑ y : Fin (m + 1) → G, wt P cs y * ∑ a : Coef t, I[S coord a : S coord b ; condM P cs y]
        = ∑ a : Coef t, I[S coord a : S coord b | obs cs ; P] := by
    intro cs b
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ (condMutualInfo_obs_eq_sum P _ _ cs).symm
  simp_rw [c1, c2, ← condEntropy_obs_eq_sum] at hsum
  -- The unprojected entropies cancel: Σ_b Σ_a H(S_{a+b}) = nC · Σ_b H(S_b).
  have cancel : (∑ cs : Fin (m + 1) → Coef t, ∑ b : Coef t, ∑ a : Coef t,
        H[S coord (a + b) | obs cs ; P]) / nC t
      = ∑ cs : Fin (m + 1) → Coef t, ∑ b : Coef t, H[S coord b | obs cs ; P] := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun cs _ ↦ ?_
    simp_rw [sum_shift (fun a ↦ H[S coord a | obs cs ; P])]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : ((Fintype.card (Coef t) : ℕ) : ℝ) = nC t := by simp [nC]
    rw [hcard, mul_div_cancel_left₀ _ hn.ne']
  rw [cancel, sub_self, zero_add] at hsum
  have hI : ∑ cs : Fin (m + 1) → Coef t, ∑ b : Coef t, ∑ a : Coef t,
      I[S coord a : S coord b | obs cs ; P]
        = ∑ cs : Fin (m + 1) → Coef t, ∑ a : Coef t, ∑ b : Coef t,
            I[S coord a : S coord b | obs cs ; P] :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hI] at hsum
  unfold RAvg Jseq Gbar
  have hD : nC t ^ (m + 1) * nC t ^ 2 = nC t ^ (m + 1) * nC t * nC t := by ring
  calc _ ≤ ((∑ cs : Fin (m + 1) → Coef t, ∑ a : Coef t, ∑ b : Coef t,
            I[S coord a : S coord b | obs cs ; P]) / nC t
          + 10 * ∑ cs : Fin (m + 1) → Coef t, ∑ b : Coef t, ∑ y : Fin (m + 1) → G,
            wt P cs y * g (S coord b) (condM P cs y)) / nC t ^ (m + 1) / nC t :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum (by positivity))
          (by positivity)
    _ = _ := by field_simp

/-- **Lemma 3** (p. 3), law level. For the record `F = (cs, b, S_{cs})` with `cs` uniform of length
`i+1` and `b` uniform, and `W = wSel(cs, b, S_{cs})`:
* `I(X; F) = 𝔼_cs H(obs cs) ≤ 1200 h`,
* `𝔼 dim W · log 2 ≤ (21/20) h`,
* `𝔼_a H(π_W S_a | F) ≤ h / 20`.
Here `h = h_0 = 𝔼_a H(S_a)` (in nats). `Verify/Duality/Fresh.lean` relates these averages to the
conditional quantities given a record with fresh coefficients. -/
theorem lemma3_law (P : Measure (Fin t → G)) [IsProbabilityMeasure P] :
    ∃ i < 1200, obsEnt P (i + 1) ≤ 1200 * hseq P 0 ∧
      DimAvg P i ≤ 21 / 20 * hseq P 0 ∧ RAvg P i ≤ hseq P 0 / 20 := by
  obtain ⟨i, hi, hJ⟩ := exists_good_index P
  have hJ0 := Jseq_nonneg P i
  have hJ1 := Jseq_nonneg P (i + 1)
  have hh0 := hseq_nonneg P 0
  have hG := Gbar_le P i
  refine ⟨i, hi, ?_, ?_, ?_⟩
  · rw [obsEnt_eq_sum]
    calc ∑ j ∈ Finset.range (i + 1), hseq P j ≤ ∑ j ∈ Finset.range (i + 1), hseq P 0 :=
          Finset.sum_le_sum fun j _ ↦ hseq_le P j
      _ = (i + 1) * hseq P 0 := by simp
      _ ≤ 1200 * hseq P 0 := by
          apply mul_le_mul_of_nonneg_right _ hh0
          exact_mod_cast hi
  · have hD := DimAvg_le P i
    have := hseq_le P (i + 1)
    linarith
  · have hR := RAvg_le P i
    linarith

end Part2


end Duality

#print axioms Duality.lemma3_law
