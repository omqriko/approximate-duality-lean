import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Sign

/-!
# Main theorem of `papers/approximate-duality.pdf` (statement only)

Paper, Section 1, p. 1, word for word:

> **Theorem 1.** Let X, Y be independent on E = F₂ⁿ and E*, n ≥ 1, and let
>
>     b = 𝔼(−1)^{Y(X)},   0 < β ≤ |b|.
>
> There is an absolute C and a rectangle A′ × B′ in the two supports on which every sign equals
> sign(b), with
>
>     min{Pr[X ∈ A′], Pr[Y ∈ B′]} ≥ 2^{−C √(n log(1/β))}.

(Section 1 also says: "All logarithms are base two.")

This file has no `sorry`: CLAUDE.md forbids it. The theorem is recorded as a proposition
`Duality.MainTheorem : Prop`, to be proved later as `theorem main : Duality.MainTheorem`.

## Encoding choices (please check)
* `E = Fin n → ZMod 2`. The dual `E*` is identified with `Fin n → ZMod 2` through the dot product:
  `Y(X) = Y ⬝ᵥ X`. This is the standard isomorphism `E* ≅ F₂ⁿ` (dual basis), so it is a
  change of coordinates, not a special case.
* `X ~ P`, `Y ~ Q` with `P Q : PMF E`. Independence means the joint law is `P ⊗ Q`, so every
  expectation and probability is a double sum with weights `P x * Q y`.
* "sign" of the entry `(x, y)` is `(−1)^{y·x} ∈ {±1}`. `sign(b)` is `Real.sign b`, which is ±1
  because `b ≠ 0` (from `0 < β ≤ |b|`).
* "Rectangle in the two supports": `A′ ⊆ supp P` and `B′ ⊆ supp Q`, as `Finset`s.
* "There is an absolute C": `∃ C` comes first, before `n, P, Q, β`.
* `log` is `Real.logb 2`.
-/

open Matrix

namespace Duality

/-- The binary vector space `F₂ⁿ`. -/
abbrev E (n : ℕ) := Fin n → ZMod 2

/-- The sign `(−1)^{Y(X)}` of the entry `(x, y)`, with `Y(X) = y ⬝ᵥ x`. -/
noncomputable def entrySign {n : ℕ} (x y : E n) : ℝ := (-1) ^ (y ⬝ᵥ x).val

/-- `b = 𝔼(−1)^{Y(X)}` for independent `X ~ P`, `Y ~ Q`. -/
noncomputable def bias {n : ℕ} (P Q : PMF (E n)) : ℝ :=
  ∑ x, ∑ y, (P x).toReal * (Q y).toReal * entrySign x y

/-- `Pr[X ∈ A]` for `X ~ P`. -/
noncomputable def prob {n : ℕ} (P : PMF (E n)) (A : Finset (E n)) : ℝ :=
  ∑ x ∈ A, (P x).toReal

/-- **Theorem 1** of the paper, as a proposition. -/
def MainTheorem : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ), 1 ≤ n → ∀ (P Q : PMF (E n)) (β : ℝ),
    0 < β → β ≤ |bias P Q| →
    ∃ A' B' : Finset (E n),
      (↑A' ⊆ P.support) ∧ (↑B' ⊆ Q.support) ∧
      (∀ x ∈ A', ∀ y ∈ B', entrySign x y = Real.sign (bias P Q)) ∧
      (2 : ℝ) ^ (-(C * Real.sqrt (n * Real.logb 2 (1 / β)))) ≤ min (prob P A') (prob Q B')

end Duality
