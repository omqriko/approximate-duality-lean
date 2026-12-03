# Proposition 4 of "Approximate duality via random partial sums", written out

Notation is the paper's: E a finite F₂-vector space, X = (X₁,…,X_t) a random tuple on Eᵗ,
S_a = Σᵢ aᵢXᵢ for a ∈ F₂ᵗ, h = E_a H(S_a), logs base 2.

## 1. Definitions the paper leaves implicit

**Record.** A record is a random variable F = (F¹,…,Fᵐ) on a finite set, jointly distributed
with X, built in rounds. Round j consists of
- *fresh randomness* ξ_j, independent of (X, F¹,…,F^{j−1}) jointly, and
- an *observation* Y_j = φ_j(F^{<j}, ξ_j, X) for a deterministic function φ_j.

Set F^j = (ξ_j, Y_j). In Lemma 3, ξ consists of the uniform coefficient vectors c₁,…,c_{i+1} and b,
and the observations are the partial-sum values S_{c₁},…,S_{c_{i+1}}. Since i is chosen
deterministically from the law of X, it is not part of the record.

**F-measurable subspace.** A subspace-valued random variable W = w(F) for a deterministic map w.

**Conditional entropy in a random quotient.** For Z = ψ(X) and W = w(F),
H(π_W Z | F) := Σ_f Pr[F = f] · H(π_{w(f)} Z | F = f).
Each term is an ordinary entropy in the fixed space E / w(f). Conditional mutual information is
defined the same way, value by value.

## 2. The key claim (the step the paper only asserts)

**Lemma A (Markov property).** Fix a past record value f, and suppose round j's observation
depends on X only through a projection: Y_j = φ(f, ξ_j, π_{w(f)}X). Then, conditionally on
F^{<j} = f,
  I(X ; F^j | F^{<j} = f) = I(π_{w(f)}X ; F^j | F^{<j} = f).

*Proof.* Write X̄ = π_{w(f)}X and condition on F^{<j} = f throughout.
- ξ_j is independent of (X, F^{<j}). So, given F^{<j} = f, it is independent of X, and hence
  independent of X given X̄ as well (X̄ is a function of X).
- F^j = (ξ_j, φ(f, ξ_j, X̄)) is a function of (ξ_j, X̄). Therefore X → X̄ → F^j is a Markov chain
  given f, and I(X ; F^j | X̄, f) = 0.
- The chain rule gives I(X ; F^j | f) = I(X̄ ; F^j | f) + I(X ; F^j | X̄, f) = I(X̄ ; F^j | f).

The same holds after averaging over f.  ∎

So the paper's sentence is correct; it is a data-processing identity that needs one line of proof.

## 3. Proposition 4 with its induction invariant

**Invariant after j rounds.** There is a record F^{(j)} and an F^{(j)}-measurable subspace
W_j ≤ E such that, with r_l := E_a H(π_{W_l} S_a | F^{(l)}),
  (I_j)  I(X ; F^{(j)}) ≤ 1200 Σ_{l<j} r_l,
  (D_j)  E dim W_j ≤ (21/20) Σ_{l<j} r_l,
  (R_j)  r_j ≤ 20^{−j} h.

Start: F^{(0)} empty, W₀ = 0, r₀ = h.

**Step j → j+1.** Fix a value f of F^{(j)} with positive probability, and let X^f be the tuple
π_{w_j(f)}X conditioned on F^{(j)} = f. It is a tuple in E / w_j(f). Write h_f for its h-value.
Its partial sums are π_{w_j(f)}S_a, so E_f h_f = r_j.

Apply Lemma 3 to X^f. This gives a record G (fresh coefficients, partial-sum values of X^f, and b)
and a subspace W′ = w′(f, G) ≤ E / w_j(f) with
  I(X^f ; G) ≤ 1200 h_f,  E dim W′ ≤ (21/20) h_f,  E_a H(π_{W′} S^f_a | G) ≤ h_f / 20.

Set F^{(j+1)} = (F^{(j)}, G), and let W_{j+1} be the inverse image of W′ in E. Then:
- **Information.** By the chain rule and Lemma A (G observes X only through X^f),
  I(X ; F^{(j+1)}) = I(X ; F^{(j)}) + E_f I(X^f ; G) ≤ I(X ; F^{(j)}) + 1200 r_j.
- **Dimension.** The inverse image satisfies dim W_{j+1} = dim W_j + dim W′, so
  E dim W_{j+1} ≤ E dim W_j + (21/20) r_j.
- **Entropy.** π_{W_{j+1}} = π_{W′} ∘ π_{w_j(f)}, so
  r_{j+1} = E_f E_G E_a H(π_{W′} S^f_a | G) ≤ E_f h_f / 20 = r_j / 20.

This proves the invariant. Summing the geometric series (Σ_l 20^{−l} = 20/19) gives (2):
I(X;F) ≤ (24000/19)h and E dim W ≤ (21/19)h.

For (3): Xᵢ = S_a + S_{a+eᵢ}. Subadditivity in each fixed quotient gives
H(π_W Xᵢ | F) ≤ H(π_W S_a | F) + H(π_W S_{a+eᵢ} | F). Average over uniform a (a + eᵢ is uniform too)
to get H(π_W Xᵢ | F) ≤ 2 r_k ≤ 2·20^{−k} h.  ∎

## 4. The two "same argument" steps

**Lemma 2 given a history.** For a history F_i = f of positive probability, apply Lemma 2 to the
conditional law of X given F_i = f. Lemma 2 allows any joint law, and the fresh coefficients
a, b are independent of (X, F_i). Averaging the resulting inequality over f gives
E_{f,a,b} E_z g(L(S_b | S_a = z, F_i = f)) ≤ 3 J_i.

**Column restriction in §6.** State the restriction once, for one side:

*Restriction lemma.* Let Ω carry a probability law, let u : Ω → x₀ + V₀ (dim V₀ = N) and
s : Ω → [−1, 1] with E s ≥ γ > 0, and let 0 < λ ≤ 1/2. The greedy procedure of §6 yields a
subset T ⊆ Ω and an affine space x + V with:
- Pr[T] ≥ (γ/8)·2^{−λN};
- u(T) ⊆ x + V;
- Pr[u − x ∈ z + W | T] ≤ 2^{−λ(dim V − dim W)} for all W ≤ V and z ∈ V;
- E[s | T] ≥ γ^{6/5}.

The rows use Ω = rows, u = the row map, and s(x) = E_Y[sign(x, Y)]. The columns use Ω = columns,
the map v restricted to V (with values in V*), threshold γ^{6/5}, and s(y) = E_X[sign(X, y) | row class].

## 5. Invariant for §6 (stage i)

The current rectangle is A_i × B_i, with conditional laws μ_i, ν_i (independent). There are maps
u_i : A_i → F₂^{N_i} and v_i : B_i → (F₂^{N_i})*, and signs σ_i, τ_i, such that
- on A_i × B_i the original sign times sign(b) equals σ_i(x) τ_i(y) (−1)^{v_i(y)(u_i(x))};
- E_{μ_i ⊗ ν_i}[that sign] ≥ γ_i = β^{(36/25)^i};
- μ(A_i), ν(B_i) ≥ 2^{−c_i}, with c_i the accumulated cost;
- N_i ≤ 2^{−i} n. (Each stage gives d ≤ (144/25) t² L ≤ (144/25)(10002/40000)² N ≈ 0.3601 N ≤ N/2, as in the paper.)

One nonterminal stage maps the stage-i data to stage-(i+1) data with
c_{i+1} − c_i ≤ λ_i N_i + O(1) + (6/5) L_i, where λ_i = 40000 √(L_i / N_i).
