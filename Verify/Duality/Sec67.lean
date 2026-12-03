import Verify.Duality.Thm5
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Statements for §6–7 of `approximate-duality.pdf`: for review, no proofs yet

Conventions:
* Probability spaces are finite types with the discrete σ-algebra and a probability measure.
* Binary spaces are `Fin N → ZMod 2`. The pairing of the space and its dual is the dot product
  `v ⬝ᵥ u`, so a map "to the dual" is again a map to `Fin N → ZMod 2`.
* A sign is written as a bit: `σ = (−1)^{sR}`, `τ = (−1)^{sC}`. The current sign is
  `σ(X)τ(Y)(−1)^{v(Y)(u(X))} = (−1)^{sR X + sC Y + v Y ⬝ᵥ u X}`.
* Probabilities like `2^{−λN}` are real powers of 2, and `L = log(1/γ)` is in bits (`logb 2`).
  `H∞` (`minEntropy`) is in nats, so Theorem 5's hypothesis carries `log 2`, as in `Thm5.lean`.
-/

open MeasureTheory ProbabilityTheory Real

namespace Duality

/-- The current sign `σ(x)τ(y)(−1)^{v(y)(u(x))}` as a real `±1`. -/
noncomputable def signM {Ω₁ Ω₂ : Type} {N : ℕ} (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2)
    (u : Ω₁ → Fin N → ZMod 2) (v : Ω₂ → Fin N → ZMod 2) (x : Ω₁) (y : Ω₂) : ℝ :=
  (-1 : ℝ) ^ (sR x + sC y + v y ⬝ᵥ u x).val

/-- Signed expectation `𝔼_{X∼μ, Y∼ν} M(X, Y)` for independent rows and columns. -/
noncomputable def signedExp {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ : Measure Ω₁) (ν : Measure Ω₂) (M : Ω₁ → Ω₂ → ℝ) : ℝ :=
  ∑ x, ∑ y, μ.real {x} * ν.real {y} * M x y

/-! ## (a) The restriction lemma

`papers/prop4-rigorous.md` §4, quoted:

> *Restriction lemma.* Let Ω carry a probability law, let u : Ω → x₀ + V₀ (dim V₀ = N) and
> s : Ω → [−1, 1] with E s ≥ γ > 0, and let 0 < λ ≤ 1/2. The greedy procedure of §6 yields a
> subset T ⊆ Ω and an affine space x + V with:
> - Pr[T] ≥ (γ/8)·2^{−λN};
> - u(T) ⊆ x + V;
> - Pr[u − x ∈ z + W | T] ≤ 2^{−λ(dim V − dim W)} for all W ≤ V and z ∈ V;
> - E[s | T] ≥ γ^{6/5}.

and p. 6 ("One restriction"):

> Start with all the current rows. While their remaining mass exceeds γ/8, choose an affine space
> x + V maximizing Pr[X remains, u(X) ∈ x + V] 2^{−λ dim V} and remove those remaining rows mapping
> into it as one class. [...] Comparison with the entire space makes each class mass at least
> (γ/8)2^{−λN}. For W ≤ V and z ∈ V, comparison with x + z + W shows that within this class
> Pr[u(X) − x ∈ z + W | class] ≤ 2^{−λ(dim V − dim W)}. [...] Some class has signed expectation
> at least (γ − γ/8)/(1 − γ/8) ≥ γ^{6/5}.

Encoding: `x₀ + V₀` is a whole `N`-dimensional space `A` (translating by `x₀` changes nothing).
`z + W` is `{y | y − z ∈ W}`. The statement is existential: the proof will run the greedy
procedure. -/

/-- **Restriction lemma** (prop4-rigorous.md §4; p. 6). -/
def RestrictionLemma : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Type) [AddCommGroup A] [Module (ZMod 2) A] [Fintype A]
    (u : Ω → A) (s : Ω → ℝ) (γ lam : ℝ),
    0 < γ → (∀ ω, |s ω| ≤ 1) → γ ≤ ∫ ω, s ω ∂μ → 0 < lam → lam ≤ 1 / 2 →
    ∃ (T : Set Ω) (x : A) (V : Submodule (ZMod 2) A),
      γ / 8 * (2 : ℝ) ^ (-(lam * Module.finrank (ZMod 2) A)) ≤ μ.real T ∧
      (∀ ω ∈ T, u ω - x ∈ V) ∧
      (∀ W : Submodule (ZMod 2) A, W ≤ V → ∀ z ∈ V,
        (μ[|T]).real {ω | u ω - x - z ∈ W}
          ≤ (2 : ℝ) ^ (-(lam * ((Module.finrank (ZMod 2) V : ℝ) - Module.finrank (ZMod 2) W)))) ∧
      γ ^ ((6 : ℝ) / 5) ≤ ∫ ω, s ω ∂(μ[|T])

/-! ## (b) The dimension bound

p. 6 ("Restricting the columns", last sentences) and p. 7 ("Bounding the remaining dimension"),
quoted:

> Both new map laws on the paired spaces of dimension d = dim W satisfy Theorem 5, and the
> signed expectation is at least γ^{36/25}.
>
> Let P, Q be the two map laws. Choose the smallest even integer t ≥ 10000/λ. For the current sign
> s(X,Y), first apply Jensen's inequality to 𝔼_X(𝔼_Y s(X,Y))^t. [...]
>   γ^{(36/25)t²} ≤ Σ_{a,c} P^{∗t}(a)Q^{∗t}(c)(−1)^{c(a)} ≤ 2^{d/2}‖P^{∗t}‖₂‖Q^{∗t}‖₂ ≤ 2^{−d/4}.
> [...] Each squared probability norm is bounded by the maximum atom, at most 2^{−3d/4} by
> Theorem 5. Hence d ≤ (144/25)t²L ≤ N/2, since t ≤ 10002/λ.

Here `L = log(1/γ)` in bits. **Note on the requested form.** You asked for "signed expectation
≥ γ′ ⟹ d ≤ (144/25)t²log(1/γ′)". The paper's bound is `γ′^{t²} ≤ 2^{−d/4}` with
`γ′ = γ^{36/25}`, which gives `d ≤ 4t²·log₂(1/γ′) = (144/25)t²·log₂(1/γ)`. So the factor 144/25
goes with `log(1/γ)`, not with `log(1/γ′)`. The statement below uses the paper's form, with
`γ^{36/25}` as the lower bound; `DimensionBound'` is the same bound in terms of `γ′`.

The step `≤ N/2` (which uses `t ≤ 10002/λ` and `λ = 40000√(L/N)`) is not included; it is
arithmetic in §6's parameters and will be stated with the §6 stage. -/

/-- **Dimension bound** (pp. 6–7), in the paper's form. -/
def DimensionBound : Prop :=
  ∀ (Ω₁ Ω₂ : Type) [Fintype Ω₁] [MeasurableSpace Ω₁] [DiscreteMeasurableSpace Ω₁]
    [Fintype Ω₂] [MeasurableSpace Ω₂] [DiscreteMeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    (d : ℕ) (u : Ω₁ → Fin d → ZMod 2) (v : Ω₂ → Fin d → ZMod 2)
    (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2) (lam γ : ℝ) (t : ℕ),
    0 < lam → lam ≤ 1 →
    (∀ V : Submodule (ZMod 2) (Fin d → ZMod 2),
      lam * ((d : ℝ) - Module.finrank (ZMod 2) V) * log 2 ≤ minEntropy ((μ.map u).map (piW V))) →
    (∀ V : Submodule (ZMod 2) (Fin d → ZMod 2),
      lam * ((d : ℝ) - Module.finrank (ZMod 2) V) * log 2 ≤ minEntropy ((ν.map v).map (piW V))) →
    Even t → 10000 / lam ≤ (t : ℝ) → 0 < γ →
    γ ^ ((36 : ℝ) / 25) ≤ signedExp μ ν (signM sR sC u v) →
    (d : ℝ) ≤ 144 / 25 * (t : ℝ) ^ 2 * Real.logb 2 (1 / γ)

/-- The same bound in terms of the signed-expectation lower bound `γ′ = γ^{36/25}`:
`d ≤ 4t²·log₂(1/γ′)`. -/
def DimensionBound' : Prop :=
  ∀ (Ω₁ Ω₂ : Type) [Fintype Ω₁] [MeasurableSpace Ω₁] [DiscreteMeasurableSpace Ω₁]
    [Fintype Ω₂] [MeasurableSpace Ω₂] [DiscreteMeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    (d : ℕ) (u : Ω₁ → Fin d → ZMod 2) (v : Ω₂ → Fin d → ZMod 2)
    (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2) (lam γ' : ℝ) (t : ℕ),
    0 < lam → lam ≤ 1 →
    (∀ V : Submodule (ZMod 2) (Fin d → ZMod 2),
      lam * ((d : ℝ) - Module.finrank (ZMod 2) V) * log 2 ≤ minEntropy ((μ.map u).map (piW V))) →
    (∀ V : Submodule (ZMod 2) (Fin d → ZMod 2),
      lam * ((d : ℝ) - Module.finrank (ZMod 2) V) * log 2 ≤ minEntropy ((ν.map v).map (piW V))) →
    Even t → 10000 / lam ≤ (t : ℝ) → 0 < γ' →
    γ' ≤ signedExp μ ν (signM sR sC u v) →
    (d : ℝ) ≤ 4 * (t : ℝ) ^ 2 * Real.logb 2 (1 / γ')

/-! ## (c) The near-unbiased stopping case: the basis argument

p. 7 (§7), quoted:

> For N ≥ 1 and NL < 1/100, let δ ≤ (1−γ)/2 ≤ L/2 be the negative-sign probability. If δ = 0
> stop. The indicator of a negative sign has binary rank at most N + 2, by expanding the pairing
> and the two individual sign bits. Discard rows of negative fraction exceeding √(δ/(N+2)).
> Markov's inequality discards at most √((N+2)δ) mass. From the remaining rows choose a binary
> basis, and discard every column negative on any basis row. The union bound discards at most
> √((N+2)δ) column mass. The basis property makes all retained entries positive. Since this
> loss in mass is below 1/2, its cost in bits is O(√(NL)).

`BasisStopping` is the basis argument. Its conclusion keeps row and column sets of mass
`≥ 1 − √((N+2)δ)` with every retained entry positive. It holds for every `N` and `δ`; the case
`δ = 0` is included, with nothing discarded outside null sets. `StoppingSmallLoss` is the step
from the hypotheses `E sign ≥ γ > 0`, `N ≥ 1`, `NL < 1/100` (`L = log₂(1/γ)`) to a loss below
1/2 on each side. It uses `δ ≤ (1 − γ)/2 ≤ L/2`. -/

/-- Negative-sign probability `δ = Pr[sign = −1]`. -/
noncomputable def negProb {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ : Measure Ω₁) (ν : Measure Ω₂) (M : Ω₁ → Ω₂ → ℝ) : ℝ :=
  ∑ x, ∑ y, μ.real {x} * ν.real {y} * (if M x y = -1 then 1 else 0)

/-- **Basis argument** (p. 7). -/
def BasisStopping : Prop :=
  ∀ (Ω₁ Ω₂ : Type) [Fintype Ω₁] [MeasurableSpace Ω₁] [DiscreteMeasurableSpace Ω₁]
    [Fintype Ω₂] [MeasurableSpace Ω₂] [DiscreteMeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    (N : ℕ) (u : Ω₁ → Fin N → ZMod 2) (v : Ω₂ → Fin N → ZMod 2)
    (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2),
    ∃ (A' : Set Ω₁) (B' : Set Ω₂),
      (∀ x ∈ A', ∀ y ∈ B', signM sR sC u v x y = 1) ∧
      1 - Real.sqrt ((N + 2) * negProb μ ν (signM sR sC u v)) ≤ μ.real A' ∧
      1 - Real.sqrt ((N + 2) * negProb μ ν (signM sR sC u v)) ≤ ν.real B'

/-- **Small loss in the stopping case** (p. 7): if `𝔼 sign ≥ γ > 0`, `N ≥ 1` and `N·L < 1/100`
with `L = log₂(1/γ)`, then `√((N+2)δ) < 1/2`. -/
def StoppingSmallLoss : Prop :=
  ∀ (Ω₁ Ω₂ : Type) [Fintype Ω₁] [MeasurableSpace Ω₁] [DiscreteMeasurableSpace Ω₁]
    [Fintype Ω₂] [MeasurableSpace Ω₂] [DiscreteMeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    (N : ℕ) (u : Ω₁ → Fin N → ZMod 2) (v : Ω₂ → Fin N → ZMod 2)
    (sR : Ω₁ → ZMod 2) (sC : Ω₂ → ZMod 2) (γ : ℝ),
    0 < γ → γ ≤ signedExp μ ν (signM sR sC u v) → 1 ≤ N → N * Real.logb 2 (1 / γ) < 1 / 100 →
    Real.sqrt ((N + 2) * negProb μ ν (signM sR sC u v)) < 1 / 2

end Duality
