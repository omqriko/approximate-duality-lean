import Verify.Duality.Main
import Verify.Duality.Stage

/-!
# Proof of Theorem 1 (`Duality.MainTheorem`)

p. 6 ("Proof of Theorem 1"), quoted:

> If β = 1 we are done. Multiply the original sign by sign(b), so the desired sign is positive.
> At each stage the two inputs retain their original identities and have independent conditional
> laws. In dimension N the sign has the form σ(X)τ(Y)(−1)^{v(Y)(u(X))} [...]. Initially the maps
> are identities and the sign factors are constant. [...] We handle the stopping cases in Section 7.
> Otherwise N ≥ 1, NL ≥ 1/100, and λ = 40000√(L/N) ≤ 1/2.

and p. 7 (the total loss).

Structure:
* `b₀ ∈ 𝔽₂` encodes `sign(b)`: the original sign times `sign(b)` is `(−1)^{y·x + b₀}`.
* The stage-0 invariant has `A = B = everything`, `u = v = id`, `σ ≡ (−1)^{b₀}`, `τ ≡ 1`,
  lower bound `γ₀ = β`, cost `0`.
* `iter` is strong induction on `N`. At stage `i`, `γ_i = β^{(36/25)^i}`,
  `L_i = (36/25)^i log₂(1/β)`, `N·2^i ≤ n`, and the cost is at most
  `40031 Σ_{j<i} √(⌊n/2^j⌋ L_j)`. Cases, in order:
  - `N = 0`: `zeroDimStopping`. Its 3 bits are paid by `3 ≤ 30√(n log₂(1/β))`, which holds
    because stage 0 was nonterminal (`n L₀ ≥ 1/100`).
  - `N L < 1/100`: `basisStopCost` (this includes `β = 1`, where `L = 0` and nothing is lost).
  - `λ > 1/2`: `partitionCell`, `partitionCost`.
  - otherwise `oneStage` and `stageCost`, then recurse with `d ≤ N/2`.
* The accumulated cost is bounded by `costSum`, with `1/(1 − √(18/25)) ≤ 7`. The constant is
  `C = 500000 ≥ 40031·7 + 160030 + 30`.
-/

open MeasureTheory ProbabilityTheory Real

set_option linter.unusedSectionVars false

namespace Duality

section Helpers

variable {n : ℕ}

/-- A cell of the original matrix on which `(−1)^{y·x + b₀} = 1`, with masses at least `m`. -/
def FinalCell (μ ν : Measure (Fin n → ZMod 2)) (b₀ : ZMod 2) (m : ℝ) : Prop :=
  ∃ A' B' : Set (Fin n → ZMod 2), (∀ x ∈ A', ∀ y ∈ B', y ⬝ᵥ x + b₀ = 0) ∧
    m ≤ μ.real A' ∧ m ≤ ν.real B'

lemma two_rpow_le_mul {x c s m : ℝ} (hm : (2 : ℝ) ^ (-s) ≤ m) (h : c + s ≤ x) :
    (2 : ℝ) ^ (-x) ≤ 2 ^ (-c) * m := by
  calc (2 : ℝ) ^ (-x) ≤ 2 ^ (-(c + s)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = 2 ^ (-c) * 2 ^ (-s) := by rw [← Real.rpow_add two_pos]; ring_nf
    _ ≤ 2 ^ (-c) * m := mul_le_mul_of_nonneg_left hm (by positivity)

/-- A positive cell for the conditional laws `μ[|A]`, `ν[|B]` gives a `FinalCell`. -/
lemma finalCell_of_cond {N : ℕ} (μ ν : Measure (Fin n → ZMod 2)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (b₀ : ZMod 2) (γ c : ℝ) (A B : Set (Fin n → ZMod 2))
    (u v : (Fin n → ZMod 2) → Fin N → ZMod 2) (sR sC : (Fin n → ZMod 2) → ZMod 2)
    (hinv : StageInv μ ν b₀ γ c N A B u v sR sC) (A'' B'' : Set (Fin n → ZMod 2))
    (hpos : ∀ x ∈ A'', ∀ y ∈ B'', signM sR sC u v x y = 1) (s x : ℝ)
    (hA : (2 : ℝ) ^ (-s) ≤ (μ[|A]).real A'') (hB : (2 : ℝ) ^ (-s) ≤ (ν[|B]).real B'')
    (hx : c + s ≤ x) : FinalCell μ ν b₀ ((2 : ℝ) ^ (-x)) := by
  obtain ⟨hsign, -, hmA, hmB⟩ := hinv
  refine ⟨A ∩ A'', B ∩ B'', ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [hsign x hx.1 y hy.1]
    have h1 := hpos x hx.2 y hy.2
    rw [signM_eq] at h1
    split_ifs at h1 with h
    · norm_num at h1
    · exact (zmod2_cases _).resolve_right h
  · rw [real_inter_eq_mul]
    exact (two_rpow_le_mul hA hx).trans (mul_le_mul_of_nonneg_right hmA measureReal_nonneg)
  · rw [real_inter_eq_mul]
    exact (two_rpow_le_mul hB hx).trans (mul_le_mul_of_nonneg_right hmB measureReal_nonneg)

lemma sides_of_prod {a b m : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h : m ≤ a * b) : m ≤ a ∧ m ≤ b :=
  ⟨h.trans (mul_le_of_le_one_right ha0 hb1), h.trans (mul_le_of_le_one_left hb0 ha1)⟩

lemma real_eq_sum_filter (μ : Measure (Fin n → ZMod 2)) [IsFiniteMeasure μ]
    (S : Set (Fin n → ZMod 2)) [DecidablePred (· ∈ S)] :
    μ.real S = ∑ x ∈ Finset.univ.filter (· ∈ S), μ.real {x} := by
  rw [sum_measureReal_singleton]; congr 1; ext x; simp

lemma signedExp_le_one {Ω₁ Ω₂ : Type} [Fintype Ω₁] [MeasurableSpace Ω₁]
    [DiscreteMeasurableSpace Ω₁] [Fintype Ω₂] [MeasurableSpace Ω₂] [DiscreteMeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    {N : ℕ} (u : Ω₁ → Fin N → ZMod 2) (v : Ω₂ → Fin N → ZMod 2) (sR : Ω₁ → ZMod 2)
    (sC : Ω₂ → ZMod 2) : signedExp μ ν (signM sR sC u v) ≤ 1 := by
  have e : signedExp μ ν (signM sR sC u v)
      = ∑ x, μ.real {x} * ∑ y, ν.real {y} * signM sR sC u v x y := by
    unfold signedExp
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; ring
  rw [e]
  refine (le_abs_self _).trans (abs_avg_le_one μ _ fun x ↦ abs_avg_le_one ν _ fun y ↦ ?_)
  rcases signM_cases sR sC u v x y with h | h <;> simp [h]

end Helpers

/-- **Theorem 1** (p. 1). -/
theorem main : MainTheorem := by
  refine ⟨500000, ?_⟩
  intro n hn P Q β hβ hβb
  classical
  set μ : Measure (Fin n → ZMod 2) := P.toMeasure with hμdef
  set ν : Measure (Fin n → ZMod 2) := Q.toMeasure with hνdef
  have hμs : ∀ x, μ.real {x} = (P x).toReal := fun x ↦ by
    rw [measureReal_def, hμdef, PMF.toMeasure_apply_singleton P x (measurableSet_singleton x)]
  have hνs : ∀ y, ν.real {y} = (Q y).toReal := fun y ↦ by
    rw [measureReal_def, hνdef, PMF.toMeasure_apply_singleton Q y (measurableSet_singleton y)]
  /- Reduction to a positive sign. -/
  set b := bias P Q with hbdef
  have hb0 : b ≠ 0 := by
    intro h; rw [h, abs_zero] at hβb; linarith
  set b₀ : ZMod 2 := if 0 < b then 0 else 1 with hb₀
  have hchr : chr b₀ = Real.sign b := by
    rcases lt_or_gt_of_ne hb0 with h | h
    · have : ¬ (0 < b) := not_lt.mpr h.le
      simp only [hb₀, this, ↓reduceIte, chr_one, Real.sign_of_neg h]
    · simp only [hb₀, h, ↓reduceIte, chr_zero, Real.sign_of_pos h]
  have hchrb : chr b₀ * b = |b| := by
    rw [hchr]
    rcases lt_or_gt_of_ne hb0 with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  set sR0 : (Fin n → ZMod 2) → ZMod 2 := fun _ ↦ b₀
  set sC0 : (Fin n → ZMod 2) → ZMod 2 := fun _ ↦ 0
  have hexp0 : signedExp μ ν (signM sR0 sC0 id id) = |b| := by
    rw [← hchrb, hbdef]
    unfold signedExp bias
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hμs, hνs]
    have e : signM sR0 sC0 id id x y = chr b₀ * entrySign x y := by
      show chr (b₀ + 0 + y ⬝ᵥ x) = chr b₀ * chr (y ⬝ᵥ x)
      rw [add_zero, chr_add]
    rw [e]; ring
  have hβ1 : β ≤ 1 := hβb.trans (hexp0 ▸ signedExp_le_one μ ν id id sR0 sC0)
  set L₀ := Real.logb 2 (1 / β) with hL₀def
  have hL₀ : 0 ≤ L₀ :=
    Real.logb_nonneg one_lt_two (by rw [one_div]; exact (one_le_inv₀ hβ).mpr hβ1)
  set S := √(n * L₀) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  /- The accumulated cost is at most `280217·S`. -/
  have hcostS : ∀ i, 40031 * ∑ j ∈ Finset.range i,
      √(((n / 2 ^ j : ℕ) : ℝ) * ((36 / 25 : ℝ) ^ j * L₀)) ≤ 280217 * S := by
    intro i
    have h := costSum n β (fun j ↦ n / 2 ^ j) i hβ hβ1 (fun j ↦ by
      have := Nat.cast_div_le (m := n) (n := 2 ^ j) (α := ℝ); push_cast at this ⊢; exact this)
    have hr : √(18 / 25 : ℝ) ≤ 6 / 7 := by
      rw [show (6 / 7 : ℝ) = √((6 / 7) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hC : 1 / (1 - √(18 / 25 : ℝ)) ≤ 7 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_right hC hS0
    nlinarith
  /- The iteration. -/
  have iter : ∀ N : ℕ, ∀ (i : ℕ) (c : ℝ) (A B : Set (Fin n → ZMod 2))
      (u v : (Fin n → ZMod 2) → Fin N → ZMod 2) (sR sC : (Fin n → ZMod 2) → ZMod 2),
      StageInv μ ν b₀ (β ^ ((36 / 25 : ℝ) ^ i)) c N A B u v sR sC → N * 2 ^ i ≤ n →
      (i = 0 → 1 ≤ N) → (i ≠ 0 → 1 / 100 ≤ n * L₀) →
      c ≤ 40031 * ∑ j ∈ Finset.range i, √(((n / 2 ^ j : ℕ) : ℝ) * ((36 / 25 : ℝ) ^ j * L₀)) →
      FinalCell μ ν b₀ ((2 : ℝ) ^ (-(500000 * S))) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro i c A B u v sR sC hinv hNi hi0 hi1 hc
    set γ := β ^ ((36 / 25 : ℝ) ^ i) with hγdef
    set L := (36 / 25 : ℝ) ^ i * L₀ with hLdef
    have hγ : 0 < γ := Real.rpow_pos_of_pos hβ _
    have hLγ : Real.logb 2 (1 / γ) = L := by
      rw [hγdef, one_div, ← Real.inv_rpow hβ.le,
        Real.logb_rpow_eq_mul_logb_of_pos (inv_pos.mpr hβ), hLdef, hL₀def, one_div]
    have hL0 : 0 ≤ L := mul_nonneg (by positivity) hL₀
    have hc' : c ≤ 280217 * S := hc.trans (hcostS i)
    -- `N L ≤ n L₀`
    have hNL : (N : ℝ) * L ≤ n * L₀ := by
      have h1 : (N : ℝ) * 2 ^ i ≤ n := by exact_mod_cast hNi
      have h2 : (36 / 25 : ℝ) ^ i = 2 ^ i * (18 / 25) ^ i := by rw [← mul_pow]; norm_num
      have h3 : (18 / 25 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [hLdef, h2]
      have : (N : ℝ) * (2 ^ i * (18 / 25) ^ i * L₀) = (N * 2 ^ i) * ((18 / 25) ^ i * L₀) := by
        ring
      rw [this]
      calc (N : ℝ) * 2 ^ i * ((18 / 25) ^ i * L₀) ≤ n * ((18 / 25) ^ i * L₀) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ n * (1 * L₀) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3 hL₀) (Nat.cast_nonneg _)
        _ = n * L₀ := by ring
    have hsqrtNL : √(N * L) ≤ S := Real.sqrt_le_sqrt hNL
    have hexp := hinv.2.1
    have hmA := hinv.2.2.1
    have hmB := hinv.2.2.2
    have hc2 : (0 : ℝ) < 2 ^ (-c) := Real.rpow_pos_of_pos two_pos _
    have hA0 : μ A ≠ 0 := fun h ↦ by
      have : μ.real A = 0 := by simp [measureReal_def, h]
      linarith
    have hB0 : ν B ≠ 0 := fun h ↦ by
      have : ν.real B = 0 := by simp [measureReal_def, h]
      linarith
    have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hA0
    have : IsProbabilityMeasure (ν[|B]) := cond_isProbabilityMeasure hB0
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · /- `N = 0`. -/
      subst hN0
      have hi : i ≠ 0 := fun h ↦ by have := hi0 h; omega
      have h100 := hi1 hi
      have hS10 : 1 / 10 ≤ S := tenth_le_sqrt (N := n) h100
      obtain ⟨A'', B'', hpos, hm⟩ := zeroDimStopping _ _ (μ[|A]) (ν[|B]) u v sR sC
        (by linarith)
      obtain ⟨hA, hB⟩ := sides_of_prod measureReal_nonneg measureReal_le_one measureReal_nonneg
        measureReal_le_one hm
      have h8 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
        rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]; norm_num
      exact finalCell_of_cond μ ν b₀ γ c A B u v sR sC hinv A'' B'' hpos 3 _
        (h8 ▸ hA) (h8 ▸ hB) (by nlinarith)
    by_cases hsmall : (N : ℝ) * L < 1 / 100
    · /- `N L < 1/100`: the basis argument. -/
      obtain ⟨-, A'', B'', hpos, hA, hB⟩ := basisStopCost _ _ (μ[|A]) (ν[|B]) N u v sR sC γ hγ
        hexp hNpos (by rw [hLγ]; exact hsmall)
      rw [hLγ] at hA hB
      exact finalCell_of_cond μ ν b₀ γ c A B u v sR sC hinv A'' B'' hpos _ _ hA hB
        (by nlinarith)
    rw [not_lt] at hsmall
    by_cases hlam : 40000 * √(L / N) ≤ 1 / 2
    · /- A nonterminal stage. -/
      obtain ⟨d, A', B', u', v', sR', sC', -, -, h2d, hinv'⟩ := oneStage n μ ν b₀ γ c N A B u v
        sR sC hinv hγ hNpos (by rw [hLγ]; exact hsmall) (by rw [hLγ]; exact hlam)
      rw [hLγ] at hinv'
      have hγnext : γ ^ ((36 : ℝ) / 25) = β ^ ((36 / 25 : ℝ) ^ (i + 1)) := by
        rw [hγdef, ← Real.rpow_mul hβ.le, pow_succ]
      rw [hγnext] at hinv'
      have hstage := stageCost N L hsmall hlam
      have hNdiv : N ≤ n / 2 ^ i := (Nat.le_div_iff_mul_le (by positivity)).mpr hNi
      have hsq : √(N * L) ≤ √(((n / 2 ^ i : ℕ) : ℝ) * ((36 / 25 : ℝ) ^ i * L₀)) := by
        rw [← hLdef]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hNdiv) hL0)
      refine ih d (by omega) (i + 1) _ A' B' u' v' sR' sC' hinv' ?_ (by omega) (fun _ ↦ ?_) ?_
      · calc d * 2 ^ (i + 1) = 2 * d * 2 ^ i := by ring
          _ ≤ N * 2 ^ i := Nat.mul_le_mul_right _ h2d
          _ ≤ n := hNi
      · linarith
      · rw [Finset.sum_range_succ, mul_add]
        linarith
    · /- `λ > 1/2`: partition by map value and sign. -/
      rw [not_le] at hlam
      obtain ⟨A'', B'', hpos, hm⟩ := partitionCell _ _ (μ[|A]) (ν[|B]) N u v sR sC
        (by linarith)
      obtain ⟨hA, hB⟩ := sides_of_prod measureReal_nonneg measureReal_le_one measureReal_nonneg
        measureReal_le_one hm
      have hpc := partitionCost N L hL0 hsmall hlam
      exact finalCell_of_cond μ ν b₀ γ c A B u v sR sC hinv A'' B'' hpos _ _ hA hB
        (by nlinarith)
  /- Stage 0. -/
  have hinv0 : StageInv μ ν b₀ (β ^ ((36 / 25 : ℝ) ^ 0)) 0 n Set.univ Set.univ id id sR0 sC0 := by
    refine ⟨fun x _ y _ ↦ ?_, ?_, ?_, ?_⟩
    · show y ⬝ᵥ x + b₀ = b₀ + 0 + y ⬝ᵥ x; ring
    · rw [pow_zero, Real.rpow_one, cond_univ, cond_univ, hexp0]; exact hβb
    · rw [neg_zero, Real.rpow_zero, probReal_univ]
    · rw [neg_zero, Real.rpow_zero, probReal_univ]
  obtain ⟨A', B', hAB, hA, hB⟩ := iter n 0 0 Set.univ Set.univ id id sR0 sC0 hinv0 (by simp)
    (fun _ ↦ hn) (fun h ↦ absurd rfl h) (by simp)
  /- Back to the original statement: finite sets inside the supports. -/
  set A'' := Finset.univ.filter (fun x ↦ x ∈ A' ∧ P x ≠ 0)
  set B'' := Finset.univ.filter (fun y ↦ y ∈ B' ∧ Q y ≠ 0)
  have hprobA : prob P A'' = μ.real A' := by
    rw [real_eq_sum_filter, prob, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hμs]
    by_cases hx : x ∈ A'
    · by_cases hP : P x = 0
      · simp [hx, hP]
      · simp [hx, hP]
    · simp [hx]
  have hprobB : prob Q B'' = ν.real B' := by
    rw [real_eq_sum_filter, prob, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hνs]
    by_cases hy : y ∈ B'
    · by_cases hQ : Q y = 0
      · simp [hy, hQ]
      · simp [hy, hQ]
    · simp [hy]
  refine ⟨A'', B'', ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [PMF.mem_support_iff]
    exact (Finset.mem_filter.mp hx).2.2
  · intro y hy
    rw [PMF.mem_support_iff]
    exact (Finset.mem_filter.mp hy).2.2
  · intro x hx y hy
    have h := hAB x (Finset.mem_filter.mp hx).2.1 y (Finset.mem_filter.mp hy).2.1
    have h' : y ⬝ᵥ x = b₀ := by
      rw [eq_neg_of_add_eq_zero_left h, ZMod.neg_eq_self_mod_two]
    rw [← hchr]
    show chr (y ⬝ᵥ x) = chr b₀
    rw [h']
  · rw [hprobA, hprobB]
    exact le_min hA hB

end Duality

#print axioms Duality.main
