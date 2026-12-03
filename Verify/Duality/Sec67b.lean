import Verify.Duality.Sec67

/-!
# Statements for the rest of §6–7: for review, no proofs yet

Same conventions as `Sec67.lean`: finite discrete probability spaces, sign bits,
`signM sR sC u v x y = (−1)^{sR x + sC y + v(y)·u(x)}`, `L = log₂(1/γ)`, `2^{…}` real powers.
The "mass" of a cell `A' × B'` is the product `Pr[X ∈ A']·Pr[Y ∈ B']`, which bounds each side.
-/

open MeasureTheory ProbabilityTheory Real

namespace Duality

/-! ## 1. The `N = 0` stopping case

p. 7, quoted:

> If N = 0, the sign is a product of individual signs, so a positive cell among at most four has
> mass at least 1/8. This case can occur only after at least one restriction.

With `N = 0` the pairing `v(y)·u(x)` is `0`, so the sign is `σ(x)τ(y)`. The four cells are
`{σ = ±1} × {τ = ±1}`. The hypothesis is that the signed expectation is positive, which is what
the invariant gives (`≥ γ > 0`). The second sentence is about where the case can occur, which
matters for the cost; it is not part of this statement. -/

/-- **`N = 0` stopping case** (p. 7). -/
def ZeroDimStopping : Prop :=
  ∀ (Ω₁ Ω₂ : Type) [Fintype Ω₁] [MeasurableSpace Ω₁] [DiscreteMeasurableSpace Ω₁]
    [Fintype Ω₂] [MeasurableSpace Ω₂] [DiscreteMeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    (u : Ω₁ → Fin 0 → ZMod 2) (v : Ω₂ → Fin 0 → ZMod 2) (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2),
    0 < signedExp μ ν (signM sR sC u v) →
    ∃ (A' : Set Ω₁) (B' : Set Ω₂),
      (∀ x ∈ A', ∀ y ∈ B', signM sR sC u v x y = 1) ∧
      1 / 8 ≤ μ.real A' * ν.real B'

/-! ## 2. The `λ > 1/2` partition case

p. 7, quoted:

> For NL ≥ 1/100 and λ > 1/2, partition each side by map value and sign. Some positive cell has
> mass at least 2^{−2N−3}, since at least half the mass is positive. Its cost is O(N) = O(√(NL))
> by the inequality on λ.

`PartitionCell` is the cell claim. Rows are split by `(u(x), σ(x))`, columns by `(v(y), τ(y))`,
which gives `2^{2N+2}` cells, each with constant sign. "At least half the mass is positive" only
needs a nonnegative signed expectation, so that is the hypothesis. `NL ≥ 1/100` and `λ > 1/2` are
not needed for the cell claim. They enter only in the cost, stated separately as `PartitionCost`
with an explicit constant: `λ = 40000√(L/N) > 1/2` gives `N < 80000√(NL)`, and `NL ≥ 1/100`
gives `3 ≤ 30√(NL)`. -/

/-- **Partition case, the cell** (p. 7). -/
def PartitionCell : Prop :=
  ∀ (Ω₁ Ω₂ : Type) [Fintype Ω₁] [MeasurableSpace Ω₁] [DiscreteMeasurableSpace Ω₁]
    [Fintype Ω₂] [MeasurableSpace Ω₂] [DiscreteMeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    (N : ℕ) (u : Ω₁ → Fin N → ZMod 2) (v : Ω₂ → Fin N → ZMod 2)
    (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2),
    0 ≤ signedExp μ ν (signM sR sC u v) →
    ∃ (A' : Set Ω₁) (B' : Set Ω₂),
      (∀ x ∈ A', ∀ y ∈ B', signM sR sC u v x y = 1) ∧
      (2 : ℝ) ^ (-(2 * (N : ℝ) + 3)) ≤ μ.real A' * ν.real B'

/-- **Partition case, the cost** (p. 7): "Its cost is O(N) = O(√(NL)) by the inequality on λ". -/
def PartitionCost : Prop :=
  ∀ (N : ℕ) (L : ℝ), 0 ≤ L → 1 / 100 ≤ N * L → 1 / 2 < 40000 * √(L / N) →
    2 * (N : ℝ) + 3 ≤ 160030 * √(N * L)

/-! ## 3. One stage of §6

`papers/prop4-rigorous.md` §5, quoted:

> The current rectangle is A_i × B_i, with conditional laws μ_i, ν_i (independent). There are maps
> u_i : A_i → F₂^{N_i} and v_i : B_i → (F₂^{N_i})*, and signs σ_i, τ_i, such that
> - on A_i × B_i the original sign times sign(b) equals σ_i(x) τ_i(y) (−1)^{v_i(y)(u_i(x))};
> - E_{μ_i ⊗ ν_i}[that sign] ≥ γ_i = β^{(36/25)^i};
> - μ(A_i), ν(B_i) ≥ 2^{−c_i}, with c_i the accumulated cost;
> - N_i ≤ 2^{−i} n. (Each stage gives d ≤ (144/25) t² L ≤ (144/25)(10002/40000)² N ≈ 0.3601 N
>   ≤ N/2, as in the paper.)
>
> One nonterminal stage maps the stage-i data to stage-(i+1) data with
> c_{i+1} − c_i ≤ λ_i N_i + O(1) + (6/5) L_i, where λ_i = 40000 √(L_i / N_i).

and p. 6 ("We handle the stopping cases in Section 7. Otherwise N ≥ 1, NL ≥ 1/100, and
λ = 40000√(L/N) ≤ 1/2."), p. 7 ("A nonterminal step costs at most λN + 3 + 6L/5 [...] per side").

Encoding:
* The original rows and columns are `Fin n → ZMod 2`, with laws `μ`, `ν`. The original sign
  times `sign(b)` is `(−1)^{y·x + b₀}`, where `b₀ ∈ 𝔽₂` encodes `sign(b)`.
* `StageInv` is the invariant at one stage, except `N_i ≤ 2^{−i}n`. That bound is tracked through
  the conclusion `2d ≤ N` of `OneStage`. The current lower bound `γ` and cost `c` are parameters:
  stage `i` has `γ = β^{(36/25)^i}`, and stage `i+1` has `γ^{36/25}`.
* `μ_i`, `ν_i` are `μ[|A]`, `ν[|B]`. The maps and signs are defined everywhere, but only their
  values on `A`, `B` matter.
* The cost increment is the paper's `λN + 3 + 6L/5`, applied to both sides. The row side actually
  costs `λN + 3 + L`, which is smaller. -/

/-- The §5 invariant (without `N_i ≤ 2^{−i}n`). -/
def StageInv {n : ℕ} (μ ν : Measure (Fin n → ZMod 2)) (b₀ : ZMod 2) (γ c : ℝ) (N : ℕ)
    (A B : Set (Fin n → ZMod 2)) (u v : (Fin n → ZMod 2) → Fin N → ZMod 2)
    (sR sC : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  (∀ x ∈ A, ∀ y ∈ B, y ⬝ᵥ x + b₀ = sR x + sC y + v y ⬝ᵥ u x) ∧
  γ ≤ signedExp (μ[|A]) (ν[|B]) (signM sR sC u v) ∧
  (2 : ℝ) ^ (-c) ≤ μ.real A ∧ (2 : ℝ) ^ (-c) ≤ ν.real B

/-- **One nonterminal stage of §6**: the invariant at stage `i` gives the invariant at stage `i+1`,
with dimension at most `N/2`, lower bound `γ^{36/25}`, and cost increased by `λN + 3 + 6L/5`. -/
def OneStage : Prop :=
  ∀ (n : ℕ) (μ ν : Measure (Fin n → ZMod 2)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b₀ : ZMod 2) (γ c : ℝ) (N : ℕ) (A B : Set (Fin n → ZMod 2))
    (u v : (Fin n → ZMod 2) → Fin N → ZMod 2) (sR sC : (Fin n → ZMod 2) → ZMod 2),
    StageInv μ ν b₀ γ c N A B u v sR sC →
    0 < γ → 1 ≤ N → 1 / 100 ≤ N * Real.logb 2 (1 / γ) →
    40000 * √(Real.logb 2 (1 / γ) / N) ≤ 1 / 2 →
    ∃ (d : ℕ) (A' B' : Set (Fin n → ZMod 2)) (u' v' : (Fin n → ZMod 2) → Fin d → ZMod 2)
      (sR' sC' : (Fin n → ZMod 2) → ZMod 2),
      A' ⊆ A ∧ B' ⊆ B ∧ 2 * d ≤ N ∧
      StageInv μ ν b₀ (γ ^ ((36 : ℝ) / 25))
        (c + 40000 * √(Real.logb 2 (1 / γ) / N) * N + 3 + 6 / 5 * Real.logb 2 (1 / γ))
        d A' B' u' v' sR' sC'

/-! ## 4. The final cost sum

p. 7, quoted:

> At step i, N_i ≤ n2^{−i} and L_i = (36/25)^i log(1/β). The total cost is at most a constant
> times √(n log(1/β)) Σ_{i≥0} (√(18/25))^i.

So `√(N_i L_i) ≤ √(n log₂(1/β))·(√(18/25))^i`. Summing the geometric series gives the constant
`C = 1/(1 − √(18/25)) ≈ 6.60`. Finite partial sums of any length `k` are stated. -/

/-- **Final cost sum** (p. 7), with the explicit constant `1/(1 − √(18/25))`. -/
def CostSum : Prop :=
  ∀ (n : ℕ) (β : ℝ) (N : ℕ → ℕ) (k : ℕ), 0 < β → β ≤ 1 →
    (∀ i, (N i : ℝ) ≤ n / 2 ^ i) →
    ∑ i ∈ Finset.range k, √(N i * ((36 / 25 : ℝ) ^ i * Real.logb 2 (1 / β)))
      ≤ 1 / (1 - √(18 / 25)) * √(n * Real.logb 2 (1 / β))

/-! ## 5. Cost of one nonterminal stage

p. 7, quoted: "A nonterminal step costs at most λN + 3 + 6L/5 = O(√(NL)) per side." Explicit
constant: `λN = 40000√(NL)`, `3 ≤ 30√(NL)` from `NL ≥ 1/100`, and `6L/5 ≤ √(NL)` from `λ ≤ 1/2`. -/

/-- **Stage cost** (p. 7). -/
def StageCost : Prop :=
  ∀ (N : ℕ) (L : ℝ), 1 / 100 ≤ N * L → 40000 * √(L / N) ≤ 1 / 2 →
    40000 * √(L / N) * N + 3 + 6 / 5 * L ≤ 40031 * √(N * L)

/-! ## 6. Cost of the basis stopping case

p. 7, quoted: "Since this loss in mass is below 1/2, its cost in bits is O(√(NL))." Explicit
constant: `δ ≤ (1 − γ)/2 ≤ (ln 2 / 2)L`, so `x = √((N+2)δ) ≤ 1.02√(NL) < 0.11` and
`−log₂(1 − x) ≤ x/((1 − x) ln 2) ≤ 2.45√(NL)`. The second conjunct combines this with
`BasisStopping`. -/

/-- **Basis stopping cost** (p. 7), under the `StoppingSmallLoss` hypotheses. -/
def BasisStopCost : Prop :=
  ∀ (Ω₁ Ω₂ : Type) [Fintype Ω₁] [MeasurableSpace Ω₁] [DiscreteMeasurableSpace Ω₁]
    [Fintype Ω₂] [MeasurableSpace Ω₂] [DiscreteMeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    (N : ℕ) (u : Ω₁ → Fin N → ZMod 2) (v : Ω₂ → Fin N → ZMod 2)
    (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2) (γ : ℝ),
    0 < γ → γ ≤ signedExp μ ν (signM sR sC u v) → 1 ≤ N → N * Real.logb 2 (1 / γ) < 1 / 100 →
    -Real.logb 2 (1 - √((N + 2) * negProb μ ν (signM sR sC u v)))
        ≤ 2.45 * √(N * Real.logb 2 (1 / γ)) ∧
    ∃ (A' : Set Ω₁) (B' : Set Ω₂),
      (∀ x ∈ A', ∀ y ∈ B', signM sR sC u v x y = 1) ∧
      (2 : ℝ) ^ (-(2.45 * √(N * Real.logb 2 (1 / γ)))) ≤ μ.real A' ∧
      (2 : ℝ) ^ (-(2.45 * √(N * Real.logb 2 (1 / γ)))) ≤ ν.real B'

end Duality
