import Mathlib

/-!
# The Gram squeeze (A Short Proof of the Riemann Hypothesis, version 90.1)

Source: `a_short_proof.tex`,
Section "The matrix step in its minimal form: the Gram squeeze" (label `gram`), and
Proposition `c:squeeze` of `depth_section.tex` (Section 7).

* `GramSqueeze.prod_norm_embeddings`: the product formula used in the proof of Theorem `sq`:
  for `x` in a number field `E`, the product of `‖σ x‖` over the ring homomorphisms
  `σ : E →+* ℂ` (there are `finrank ℚ E` of them) is `|N_{E/ℚ}(x)|`.
* `GramSqueeze.log_sum_ge`: the first sentence of the proof of Theorem `sq`: if `g ≠ 0` and
  `D • g` is an algebraic integer (`D` a positive integer), then
  `∑_σ log |σ(g)| ≥ -f log D`, with `f = finrank ℚ E`.
* `GramSqueeze.gram_squeeze`: Theorem `sq` (the Gram squeeze), as stated in the paper.
  Differences of form: the numbers `A_σ, τ_σ, μ_σ` (for `σ ∈ T`) and `B_σ` (for `σ ∉ T`) are
  functions on all embeddings, only the stated values enter; the hypothesis `μ_σ ≥ 0` is kept
  for faithfulness but is not used by the proof; `n` is a natural number with `n ≥ 1`; `R` is
  an arbitrary real number, and the order of quantifiers is the paper's (all data fixed first).
  The statement has no slack.
* `GramSqueeze.twisted_chebyshev_in_depth`: Proposition `c:squeeze`, in the form its proof
  uses. Differences of form: the covolume enters as a real number `cov` with the bound
  `cov ≤ n (main - m rem + B)` as a hypothesis (in the paper this bound is derived from
  (size) by Hadamard's inequality, Lemma `ladderent`, which is not formalised here);
  (integrality) is the hypothesis `∀ c, cov ≤ c → d_T (main - B) ≤ c + 2δ`. The proof also
  needs facts the paper leaves implicit: `d_T > 0`, `n ≤ d_T` (the `y_i` are independent in a
  lattice of dimension `d_T`), `main ≥ 0` (from the notation), and `B ≥ 0`, `δ ≥ 0` (a budget
  and an index); these are hypotheses here. Without `B ≥ 0` the final step
  `(1 + d_T/n) B ≤ 3B` fails, and without `δ ≥ 0` the step `2δ/n ≤ 4δ/d_T` fails.
-/

open scoped NumberField
open Finset

namespace GramSqueeze

/-- The product formula: `∏_σ ‖σ x‖ = |N_{E/ℚ}(x)|` over the embeddings `σ : E →+* ℂ`. -/
theorem prod_norm_embeddings (E : Type*) [Field E] [NumberField E] (x : E) :
    ∏ σ : E →+* ℂ, ‖σ x‖ = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  have h2 : ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ = ∏ σ : E →ₐ[ℚ] ℂ, ‖σ x‖ := by
    rw [h, norm_prod]
  have h3 : ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
    rw [eq_ratCast, Complex.norm_ratCast]
  rw [← h3, h2]
  exact Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ) _ _ (fun σ => rfl)

/-- If `g ≠ 0` and `D g` is an algebraic integer, then `∑_σ log |σ g| ≥ -f log D`. -/
theorem log_sum_ge {E : Type*} [Field E] [NumberField E] (g : E) (D : ℕ) (hD : 0 < D)
    (hg : g ≠ 0) (hint : IsIntegral ℤ ((D : E) * g)) :
    -((Module.finrank ℚ E : ℝ) * Real.log D) ≤ ∑ σ : E →+* ℂ, Real.log ‖σ g‖ := by
  let y : 𝓞 E := ⟨(D : E) * g, hint⟩
  have hyc : ((y : 𝓞 E) : E) = (D : E) * g := rfl
  have hDg : (D : E) * g ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hg
  have hy : y ≠ 0 := by
    intro h
    apply hDg
    rw [← hyc, h]
    simp
  have hN : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ y : ℤ) : ℝ)| := by
    have := Int.one_le_abs hN
    exact_mod_cast this
  have hc : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ ((D : E) * g) := by
    rw [Algebra.coe_norm_int y, hyc]
  have hcR : ((Algebra.norm ℤ y : ℤ) : ℝ) = ((Algebra.norm ℚ ((D : E) * g) : ℚ) : ℝ) := by
    rw [← hc]
    norm_cast
  have hp := prod_norm_embeddings E ((D : E) * g)
  have hsplit : ∏ σ : E →+* ℂ, ‖σ ((D : E) * g)‖
      = (D : ℝ) ^ (Module.finrank ℚ E) * ∏ σ : E →+* ℂ, ‖σ g‖ := by
    simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      NumberField.Embeddings.card E ℂ]
  have hne : ∀ σ : E →+* ℂ, ‖σ g‖ ≠ 0 := fun σ =>
    norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr hg)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hge : 1 ≤ (D : ℝ) ^ (Module.finrank ℚ E) * ∏ σ : E →+* ℂ, ‖σ g‖ := by
    rw [← hsplit, hp, ← hcR]
    exact h1
  have hlog := Real.log_nonneg hge
  rw [Real.log_mul (pow_ne_zero _ hDpos.ne') (Finset.prod_ne_zero_iff.mpr fun σ _ => hne σ),
    Real.log_pow, Real.log_prod (fun σ _ => hne σ)] at hlog
  linarith

/-- **Theorem `sq` (the Gram squeeze).** `E` a number field of degree `f = finrank ℚ E`, `T` a
set of embeddings `E →+* ℂ` (the thick ones), (S1) `g ≠ 0` and `D g` integral, (S2) and (S3)
the bounds at the thick and thin places. Then
`R ∑_{σ∈T} μ_σ ≤ [∑_{σ∈T} A_σ + ∑_{σ∉T} B_σ + (f/n) log D] + ∑_{σ∈T} τ_σ`. -/
theorem gram_squeeze {E : Type*} [Field E] [NumberField E] [DecidableEq (E →+* ℂ)]
    (T : Finset (E →+* ℂ)) (g : E) (D : ℕ) (hD : 0 < D) (n : ℕ) (hn : 1 ≤ n) (R : ℝ)
    (A τ μ B : (E →+* ℂ) → ℝ) (_hμ : ∀ σ ∈ T, 0 ≤ μ σ)
    -- (S1) integrality
    (hg : g ≠ 0) (hint : IsIntegral ℤ ((D : E) * g))
    -- (S2) the thick places
    (hS2 : ∀ σ ∈ T, (1 / (n : ℝ)) * Real.log ‖σ g‖ ≤ A σ - μ σ * R + τ σ)
    -- (S3) the thin places
    (hS3 : ∀ σ ∉ T, (1 / (n : ℝ)) * Real.log ‖σ g‖ ≤ B σ) :
    R * ∑ σ ∈ T, μ σ ≤
      (∑ σ ∈ T, A σ + ∑ σ ∈ Tᶜ, B σ + (Module.finrank ℚ E : ℝ) / n * Real.log D)
        + ∑ σ ∈ T, τ σ := by
  set L : (E →+* ℂ) → ℝ := fun σ => Real.log ‖σ g‖ with hL
  have hk : -((Module.finrank ℚ E : ℝ) * Real.log D) ≤ ∑ σ, L σ := log_sum_ge g D hD hg hint
  have h2 : ∑ σ ∈ T, (1 / (n : ℝ)) * L σ ≤ ∑ σ ∈ T, (A σ - μ σ * R + τ σ) :=
    sum_le_sum hS2
  have h3 : ∑ σ ∈ Tᶜ, (1 / (n : ℝ)) * L σ ≤ ∑ σ ∈ Tᶜ, B σ :=
    sum_le_sum (fun σ hσ => hS3 σ (Finset.mem_compl.mp hσ))
  have e1 : ∑ σ ∈ T, (A σ - μ σ * R + τ σ)
      = ∑ σ ∈ T, A σ - (∑ σ ∈ T, μ σ) * R + ∑ σ ∈ T, τ σ := by
    rw [sum_add_distrib, sum_sub_distrib, sum_mul]
  have e2 : ∑ σ ∈ T, (1 / (n : ℝ)) * L σ + ∑ σ ∈ Tᶜ, (1 / (n : ℝ)) * L σ
      = (1 / (n : ℝ)) * ∑ σ, L σ := by
    rw [sum_add_sum_compl, mul_sum]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (1 / (n : ℝ)) * (-((Module.finrank ℚ E : ℝ) * Real.log D))
      ≤ (1 / (n : ℝ)) * ∑ σ, L σ :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have e3 : (Module.finrank ℚ E : ℝ) / n * Real.log D
      = -((1 / (n : ℝ)) * (-((Module.finrank ℚ E : ℝ) * Real.log D))) := by
    ring
  rw [e1] at h2
  rw [e3]
  linarith

/-- **Proposition `c:squeeze` (the twisted Chebyshev inequality in depth)**, in the form its
proof uses: the covolume bound `cov ≤ n (main - m rem + B)` (from (size) by Hadamard's
inequality in the paper) is a hypothesis, and (integrality) is `hint`. Then
`m rem ≤ 3B + 4δ/d_T`. -/
theorem twisted_chebyshev_in_depth (dT n m : ℕ) (rem main B δ cov : ℝ)
    (hdT : 0 < dT) (hn1 : dT ≤ 2 * n) (hn2 : n ≤ dT)
    (hmain : 0 ≤ main) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    -- covolume bound, from (size) by Hadamard's inequality
    (hcov : cov ≤ (n : ℝ) * (main - m * rem + B))
    -- (integrality)
    (hint : ∀ c : ℝ, cov ≤ c → (dT : ℝ) * (main - B) ≤ c + 2 * δ) :
    (m : ℝ) * rem ≤ 3 * B + 4 * δ / dT := by
  have hdTR : (0 : ℝ) < dT := by exact_mod_cast hdT
  have hn1R : (dT : ℝ) ≤ 2 * n := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ dT := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have hc := hint _ hcov
  have h' : (n : ℝ) * (m * rem) ≤ (n + dT) * B + 2 * δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn2R) hmain]
  have hX : (dT : ℝ) * (m * rem) ≤ 3 * B * dT + 4 * δ := by
    have h3 : (n : ℝ) * ((dT : ℝ) * (m * rem)) ≤ (n : ℝ) * (3 * B * dT + 4 * δ) := by
      nlinarith [mul_le_mul_of_nonneg_left h' hdTR.le,
        mul_nonneg (sub_nonneg.mpr hn1R) (mul_nonneg hdTR.le hB),
        mul_nonneg (sub_nonneg.mpr hn1R) hδ]
    exact le_of_mul_le_mul_left h3 hnpos
  have hne : (dT : ℝ) ≠ 0 := hdTR.ne'
  have h4 : (m : ℝ) * rem ≤ (3 * B * dT + 4 * δ) / dT := by
    rw [le_div_iff₀ hdTR]
    linarith
  calc (m : ℝ) * rem ≤ (3 * B * dT + 4 * δ) / dT := h4
    _ = 3 * B + 4 * δ / dT := by rw [add_div, mul_div_cancel_right₀ _ hne]

end GramSqueeze

#print axioms GramSqueeze.prod_norm_embeddings
#print axioms GramSqueeze.log_sum_ge
#print axioms GramSqueeze.gram_squeeze
#print axioms GramSqueeze.twisted_chebyshev_in_depth
