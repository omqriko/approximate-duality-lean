import Verify.Duality.Ineq1

/-!
# Quotient instances and the transfer inequality (Lemma 3, p. 3)

> **Transferring the bound to a fresh sum.** Fix G, b, suppress the conditioning, and let a be a
> fresh index. For fixed a, conditioning on S_a and using translation gives
>   H(π_W S_{a+b}) ≤ H(S_{a+b}) − H(S_b | S_a, π_W S_b)
>                  ≤ H(S_{a+b}) − H(S_b) + I(S_a; S_b) + H(π_W S_b).

Stated here for arbitrary `U = S_a`, `V = S_b` (so `U + V = S_{a+b}`) under any probability
measure. `π_W` is `QuotientAddGroup.mk' W.toAddSubgroup`, as in `Duality.ineq1`.
-/

open MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

/-- Quotients of a discrete measurable group are discrete (PFR only builds this locally). -/
instance Duality.instDiscreteMeasurableSpaceQuot {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (H : AddSubgroup G) : DiscreteMeasurableSpace (G ⧸ H) :=
  ⟨fun _ ↦ measurableSet_quotient.mpr .of_discrete⟩

namespace Duality

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [AddCommGroup G] [Module (ZMod 2) G] [Finite G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The quotient map `π_W`. -/
abbrev piW (W : Submodule (ZMod 2) G) : G → G ⧸ W.toAddSubgroup :=
  QuotientAddGroup.mk' W.toAddSubgroup

/-- **Transfer inequality** (Lemma 3, p. 3):
`H(π_W(U+V)) ≤ H(U+V) − H(V) + I(U;V) + H(π_W V)`. -/
lemma transfer_ineq [IsProbabilityMeasure μ] {U V : Ω → G} (hU : Measurable U)
    (hV : Measurable V) (W : Submodule (ZMod 2) G) :
    H[piW W ∘ (U + V) ; μ] ≤ H[U + V ; μ] - H[V ; μ] + I[U : V ; μ] + H[piW W ∘ V ; μ] := by
  set p := piW W
  have hp : Measurable p := .of_discrete
  have hUV : Measurable (U + V) := hU.add hV
  have hpV : Measurable (p ∘ V) := hp.comp hV
  have hpUV : Measurable (p ∘ (U + V)) := hp.comp hUV
  -- H(U+V) = H(π(U+V)) + H(U+V | π(U+V))
  have s1 := condEntropy_comp_self (μ := μ) hUV hp
  -- H(U+V | π(U+V)) ≥ H(U+V | U, π(U+V))
  have s2 := entropy_submodular (μ := μ) hUV hU hpUV
  -- (U, π(U+V)) is an injective recoding of (U, πV)
  have s3a : H[U + V | ⟨U, p ∘ (U + V)⟩ ; μ] = H[U + V | ⟨U, p ∘ V⟩ ; μ] := by
    have hf : Function.Injective (fun x : G × (G ⧸ W.toAddSubgroup) ↦ (x.1, x.2 + p x.1)) := by
      intro x y h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1] at h2
      exact Prod.ext h1 (add_right_cancel h2)
    have := condEntropy_of_injective' (μ := μ) hUV (hU.prodMk hpV) _ hf (by fun_prop)
    convert this using 2
    funext ω
    simp [p, add_comm]
  -- given U, U+V determines V
  have s3b : H[U + V | ⟨U, p ∘ V⟩ ; μ] = H[V | ⟨U, p ∘ V⟩ ; μ] :=
    condEntropy_of_injective μ hV (hU.prodMk hpV) (fun y v ↦ y.1 + v)
      (fun y ↦ add_right_injective y.1)
  -- H(V | U, πV) ≥ H(V | U) − H(πV)
  have c1 := cond_chain_rule (μ := μ) hpV hV hU
  have c2 := cond_chain_rule (μ := μ) hV hpV hU
  have c3 : H[V | ⟨p ∘ V, U⟩ ; μ] = H[V | ⟨U, p ∘ V⟩ ; μ] := by
    have := condEntropy_of_injective' (μ := μ) hV (hU.prodMk hpV) Prod.swap Prod.swap_injective
      (by fun_prop)
    exact this
  have c0 : H[⟨p ∘ V, V⟩ | U ; μ] = H[⟨V, p ∘ V⟩ | U ; μ] := condEntropy_comm hpV hV μ
  have c4 := condEntropy_le_entropy (μ := μ) hpV hU
  have c5 := condEntropy_nonneg (p ∘ V) (⟨V, U⟩) μ
  -- H(V | U) = H(V) − I(U;V)
  have m1 := mutualInfo_eq_entropy_sub_condEntropy hV hU μ
  have m2 := mutualInfo_comm hU hV μ
  linarith

end Duality

#print axioms Duality.transfer_ineq
