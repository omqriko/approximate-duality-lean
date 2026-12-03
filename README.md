# Approximate duality over the binary field — Lean 4 verification

A Lean 4 formalization of the main theorem of the research draft
*Approximate duality via random partial sums* (`papers/approximate-duality.pdf`,
dated 3 December 2026), built on Mathlib and on the
[PFR project](https://github.com/teorth/pfr)'s entropy library.

> **Status: unreviewed.** See [Provenance](#provenance). The Lean kernel accepts the proof, but
> no human expert has yet checked that the Lean statements say what the paper means.

## The theorem

Let `E = F₂ⁿ` with `n ≥ 1`, and let `X`, `Y` be independent random variables on `E` and on its
dual `E*`. Put

    b = 𝔼 (−1)^{Y(X)},      0 < β ≤ |b|.

**Theorem 1.** There is an absolute constant `C` such that some rectangle `A′ × B′` inside the
two supports has every sign `(−1)^{y(x)}` equal to `sign(b)`, and

    min{ Pr[X ∈ A′], Pr[Y ∈ B′] } ≥ 2^{−C √(n log₂(1/β))}.

The Lean proof gives the explicit constant `C = 500000`.

## The Lean statement

`Verify/Duality/Main.lean`, printed with `#print`:

```lean
def Duality.MainTheorem : Prop :=
∃ C, ∀ (n : ℕ), 1 ≤ n →
  ∀ (P Q : PMF (Duality.E n)) (β : ℝ), 0 < β → β ≤ |Duality.bias P Q| →
    ∃ A' B', ↑A' ⊆ P.support ∧ ↑B' ⊆ Q.support ∧
      (∀ x ∈ A', ∀ y ∈ B', Duality.entrySign x y = (Duality.bias P Q).sign) ∧
      2 ^ (-(C * √(↑n * Real.logb 2 (1 / β)))) ≤ min (Duality.prob P A') (Duality.prob Q B')

@[reducible] def Duality.E : ℕ → Type := fun n => Fin n → ZMod 2

def Duality.bias : {n : ℕ} → PMF (Duality.E n) → PMF (Duality.E n) → ℝ :=
  fun {n} P Q => ∑ x, ∑ y, (P x).toReal * (Q y).toReal * Duality.entrySign x y

def Duality.entrySign : {n : ℕ} → Duality.E n → Duality.E n → ℝ :=
  fun {n} x y => (-1) ^ (y ⬝ᵥ x).val

def Duality.prob : {n : ℕ} → PMF (Duality.E n) → Finset (Duality.E n) → ℝ :=
  fun {n} P A => ∑ x ∈ A, (P x).toReal
```

Encoding choices:
* `E* ≅ F₂ⁿ` through the dot product, so `Y(X) = y ⬝ᵥ x`.
* `X ~ P` and `Y ~ Q` are independent, so expectations are double sums with weights
  `P x · Q y`.
* `sign(b)` is `Real.sign b`, which is `±1` because `b ≠ 0`.
* The rectangle lies inside the supports.
* `C` is quantified before `n, P, Q, β`.
* `log` is base 2.

The proof is `theorem Duality.main : Duality.MainTheorem` in `Verify/Duality/MainProof.lean`.

## Axioms

```
#print axioms Duality.main
'Duality.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. The proof uses no `sorry`, no extra axioms, no
`native_decide` and no `implemented_by`. The paper's one external input is Liao's entropic
inequality (Conjecture 3 / Theorem 4 of arXiv:2404.09639). It is **proved** in
`Verify/Duality/Cited.lean` from PFR's formalized `entropic_PFR_conjecture_improv`, not
assumed.

## Map from files to the paper

All files are in `Verify/Duality/`. Each Lean statement has the paper text it formalizes quoted
next to it.

| Paper | File | Main declaration |
|---|---|---|
| §1, Theorem 1 (statement) | `Main.lean` | `MainTheorem` |
| §1, cited result (Liao) | `Cited.lean` | `liao_entropic_pfr` (proved from PFR) |
| §1, inequality (1) | `Ineq1.lean` | `ineq1` |
| §2, Lemma 2 (conditional doubling) | `Lemma2.lean` | `lemma2` |
| §3, transfer inequality used in Lemma 3 | `Transfer.lean` | `transfer_ineq` |
| §3, Lemma 3 | `Lemma3.lean` | `lemma3_law` |
| §3–4, records with fresh randomness; Lemma A; Lemma 3 for records | `Fresh.lean`, `Bridge.lean` | `lemmaA`, `lemma3_record` |
| §4, Proposition 4 (iterated restriction; invariant in `papers/prop4-rigorous.md` §3) | `Prop4.lean` | `prop4` |
| KL-divergence facts K1–K4 used in Theorem 5 | `KL.lean` | `entropy_add_KLDiv_ge_minEntropy`, `KLDiv_map_le`, `sum_KLDiv_marginals_le`, `sum_cond_KLDiv` |
| §4, h ≤ D for the tuple conditioned on its most likely sum | `HleD.lean` | `h_le_D` |
| §5, Theorem 5 (min-entropy of convolutions) | `Thm5.lean` | `Theorem5`, `theorem5` |
| §6–7, statements | `Sec67.lean`, `Sec67b.lean` | `RestrictionLemma`, `DimensionBound`, `BasisStopping`, `ZeroDimStopping`, `PartitionCell`, `OneStage`, `CostSum`, … |
| §6, one restriction (greedy classes; `prop4-rigorous.md` §4) | `Restriction.lean` | `restrictionLemma` |
| §6, bounding the remaining dimension (Jensen, Walsh, Theorem 5) | `DimBound.lean` | `dimensionBound` |
| §6, one full stage (rows, then columns, then dimension; invariant in `prop4-rigorous.md` §5) | `Stage.lean` | `oneStage` |
| §7, rank-(N+2) basis argument | `Basis.lean` | `basisStopping` |
| §7, N = 0 and λ > 1/2 stopping cases; cost bounds; total loss | `Stopping.lean` | `zeroDimStopping`, `partitionCell`, `partitionCost`, `stageCost`, `basisStopCost`, `costSum` |
| §6–7, proof of Theorem 1 | `MainProof.lean` | `main` |

`Verify/Duality/Blueprint.md` is the dependency blueprint. `Verify/STATUS.md` is the
lemma-by-lemma log kept during the formalization, with modelling decisions and the axiom
report for each result. Some of its rows refer to earlier drafts that are not in this
repository. §8 of the paper (sharpness for constant bias) is not formalized.

## Relation to Ben-Sasson–Ron-Zewi, Conjecture 1.1

The paper states the connection on p. 1. Take uniform laws on arbitrary nonempty `A, B ⊆ F₂ⁿ`
and read `Y(X)` as the inner product mod 2. Then the two probabilities are the relative sizes
`|A′|/|A|` and `|B′|/|B|`. Theorem 1 becomes: if `|𝔼_{A×B} (−1)^{a·b}| ≥ ε`, there are
`A′ ⊆ A` and `B′ ⊆ B` with `a·b` constant on `A′ × B′`, and each relative size is at least
`2^{−C√(n log(1/ε))}`. This is the statement of the approximate duality conjecture,
Conjecture 1.1 of E. Ben-Sasson and N. Ron-Zewi, *From Affine to Two-Source Extractors via
Approximate Duality* (ECCC TR10-144), up to the base of the logarithms. §8 of the paper argues
that the order `√n` cannot be improved for fixed bias. That part is not formalized here.

This repository formalizes Theorem 1 in the general (non-uniform) form above. The uniform-set
specialization is a short corollary: apply `main` to the uniform PMFs on `A` and `B`. It is
not included as a separate file.

## Building

The project needs `elan`. The toolchain is pinned in `lean-toolchain`
(`leanprover/lean4:v4.37.0-rc1`). PFR is pinned to commit
`d22ce56dc815e4bc08c9577b2d77571ee218d46d`, which fixes the Mathlib version.

```sh
git clone <this repository>
cd approximate-duality-lean
lake exe cache get      # downloads prebuilt Mathlib
lake build Verify       # builds the needed parts of PFR, then this project
```

PFR has no prebuilt cache, so its modules are compiled locally the first time.

To check the axioms:

```lean
import Verify.Duality.MainProof
#print axioms Duality.main
```

To replay the proofs through the kernel, use the toolchain's `leanchecker` on a module, for
example `lake env leanchecker Verify.Duality.MainProof`.

## Provenance

* **The mathematical proof** in `papers/approximate-duality.pdf` was **generated by an AI system
  (ChatGPT)**. `papers/prop4-rigorous.md` writes out steps the draft only sketches.
* **The Lean formalization** was done with **Claude Code** (Anthropic), working one lemma at a
  time. Each statement was checked against the paper before it was proved.
* **No human expert has reviewed this work yet.** The kernel certifies that the Lean proof is
  correct for the Lean statement. It cannot certify that `Duality.MainTheorem` and the
  definitions it uses faithfully capture the intended theorem. Read the statement and the
  encoding choices above with care, and treat the result as unverified mathematics until an
  expert has checked them.
