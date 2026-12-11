import Mathlib

/-!
# Ramanujan's system: the three brackets, Chazy's equation and the Möbius symmetry

Formalisation of the algebraic core of Section 8 of A Short Proof of the Riemann Hypothesis, version 90.1 (file `cm_chain.tex`).
Ramanujan's system is `12 X' = X^2 - Y`, `3 Y' = X Y - Z`, `2 Z' = X Z - Y^2`.

Part 1 (algebraic form). `R` is any commutative ring that is a `ℚ` algebra and `D` is any `ℚ` linear
derivation of `R`. This covers formal power series and analytic functions over any field of
characteristic zero (with `D = d/dw`), and also `q d/dq` on `ℚ[[q]]`.
* `rc_first`: the first identity of Lemma `cm:rc`, `Y = X^2 - 12 X'`.
* `rc_Y`: `4 Y Y'' - 5 Y'^2 = (5/9) (Y^3 - Z^2)` (Lemma `cm:rc`).
* `rc_Z`: `6 Z Z'' - 7 Z'^2 = -(7/4) Y (Y^3 - Z^2)` (Lemma `cm:rc`).
* `rc_bracket`: `[Z,Z]_4 = -(147/2) Y^2 (Y^3 - Z^2)` (Lemma `cm:rc`), where
  `[Z,Z]_4 = sum_{r=0}^{4} (-1)^r C(9,4-r) C(9,r) Z^(r) Z^(4-r)` is written out as its five terms
  with `C(9,4) C(9,0) = 126`, `C(9,3) C(9,1) = 756`, `C(9,2) C(9,2) = 1296`.
* `rc_recover_Y`, `rc_recover_Z_sq`: the two consequences stated in Lemma `cm:rc`. The first is stated
  in multiplied out form, `[Z,Z]_4 = Y * (42 (6 Z Z'' - 7 Z'^2))`, since `R` need not be a field;
  the paper's quotient `Y = [Z,Z]_4 / (42 (6 Z Z'' - 7 Z'^2))` follows wherever the divisor is a unit.
* `chazy`: Chazy's equation `2 X''' = 2 X X'' - 3 X'^2` (the display after Proposition `cm:sys`).
Rational constants act through the `ℚ` algebra structure (`(5/9 : ℚ) • _`), so the statements are
literally those of the paper.

Part 2 (analytic form, Lemma `cm:mob`). `𝕜` is any nontrivially normed field, so this covers `ℂ`
and `ℂ_p`. `IsSolAt X Y Z t` says that `X, Y, Z : 𝕜 → 𝕜` are differentiable at `t` and satisfy the
system at `t`. The statement is pointwise, which implies the statement for solutions on any open set.
* `mob_symmetry`: if `a d - b c = 1`, `c w + d ≠ 0` and `(X, Y, Z)` solves the system at
  `M w = (a w + b)/(c w + d)`, then `X(Mw)/(cw+d)^2 - 12c/(cw+d)`, `Y(Mw)/(cw+d)^4`,
  `Z(Mw)/(cw+d)^6` solve it at `w`.
* `scaling`: `(l^2 X(l^2 w), l^4 Y(l^2 w), l^6 Z(l^2 w))` solves the system at `w` whenever
  `(X, Y, Z)` solves it at `l^2 w`. The paper assumes `l ≠ 0`; the proof does not need it.
-/

namespace RamanujanSystem

/-! ## Part 1: identities in a differential `ℚ` algebra -/

section Algebraic

variable {R : Type*} [CommRing R] [Algebra ℚ R]

@[simp] lemma der_ofNat (δ : Derivation ℚ R R) (n : ℕ) [n.AtLeastTwo] :
    δ (no_index (OfNat.ofNat n : R)) = 0 := by
  rw [← map_ofNat (algebraMap ℚ R) n]
  exact δ.map_algebraMap _

lemma der_ofNat_mul (δ : Derivation ℚ R R) (n : ℕ) [n.AtLeastTwo] (a : R) :
    δ ((no_index (OfNat.ofNat n : R)) * a) = (OfNat.ofNat n : R) * δ a := by
  rw [Derivation.leibniz, der_ofNat, smul_zero, add_zero, smul_eq_mul]

/-- Twelve times `D`; it turns Ramanujan's system into one with integer coefficients. -/
def D12 (D : Derivation ℚ R R) : Derivation ℚ R R := (12 : ℚ) • D

lemma D12_apply (D : Derivation ℚ R R) (a : R) : D12 D a = 12 * D a := by
  rw [D12, Derivation.smul_apply, Algebra.smul_def, map_ofNat]

lemma D12_two (D : Derivation ℚ R R) (a : R) : D12 D (D12 D a) = 144 * D (D a) := by
  simp only [D12_apply, der_ofNat_mul]; ring

lemma D12_three (D : Derivation ℚ R R) (a : R) :
    D12 D (D12 D (D12 D a)) = 1728 * D (D (D a)) := by
  simp only [D12_apply, der_ofNat_mul]; ring

lemma D12_four (D : Derivation ℚ R R) (a : R) :
    D12 D (D12 D (D12 D (D12 D a))) = 20736 * D (D (D (D a))) := by
  simp only [D12_apply, der_ofNat_mul]; ring

lemma scaled_system (D : Derivation ℚ R R) (X Y Z : R)
    (h1 : 12 * D X = X ^ 2 - Y) (h2 : 3 * D Y = X * Y - Z) (h3 : 2 * D Z = X * Z - Y ^ 2) :
    D12 D X = X * X - Y ∧ D12 D Y = 4 * (X * Y - Z) ∧ D12 D Z = 6 * (X * Z - Y * Y) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [D12_apply]
  · linear_combination h1
  · linear_combination 4 * h2
  · linear_combination 6 * h3

lemma eq_smul_of_mul {a b : R} (q c : ℚ) (hc : c ≠ 0)
    (h : algebraMap ℚ R c * a = algebraMap ℚ R (c * q) * b) : a = q • b := by
  have ha : a = algebraMap ℚ R c⁻¹ * (algebraMap ℚ R c * a) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [ha, h, ← mul_assoc, ← map_mul, inv_mul_cancel_left₀ hc, Algebra.smul_def]

lemma cancel_ofRat {a b : R} (c : ℚ) (hc : c ≠ 0)
    (h : algebraMap ℚ R c * a = algebraMap ℚ R c * b) : a = b :=
  ((IsUnit.mk0 c hc).map (algebraMap ℚ R)).mul_left_cancel h

variable (D : Derivation ℚ R R) {X Y Z : R}

/-- Lemma `cm:rc`, first identity. -/
theorem rc_first (h1 : 12 * D X = X ^ 2 - Y) : Y = X ^ 2 - 12 * D X := by
  linear_combination h1

/-- Lemma `cm:rc`: `4 Y Y'' - 5 Y'^2 = (5/9) (Y^3 - Z^2)`. -/
theorem rc_Y (h1 : 12 * D X = X ^ 2 - Y) (h2 : 3 * D Y = X * Y - Z)
    (h3 : 2 * D Z = X * Z - Y ^ 2) :
    4 * Y * D (D Y) - 5 * (D Y) ^ 2 = (5 / 9 : ℚ) • (Y ^ 3 - Z ^ 2) := by
  obtain ⟨hX, hY, hZ⟩ := scaled_system D X Y Z h1 h2 h3
  have hb : 4 * Y * D12 D (D12 D Y) - 5 * (D12 D Y) ^ 2 = 80 * (Y ^ 3 - Z ^ 2) := by
    simp only [hX, hY, hZ, Derivation.leibniz, map_sub, der_ofNat, smul_eq_mul,
      mul_zero, add_zero]
    ring
  rw [D12_two, D12_apply] at hb
  refine eq_smul_of_mul (5 / 9) 144 (by norm_num) ?_
  rw [show (144 : ℚ) * (5 / 9) = 80 by norm_num]
  simp only [map_ofNat]
  linear_combination hb

/-- Lemma `cm:rc`: `6 Z Z'' - 7 Z'^2 = -(7/4) Y (Y^3 - Z^2)`. -/
theorem rc_Z (h1 : 12 * D X = X ^ 2 - Y) (h2 : 3 * D Y = X * Y - Z)
    (h3 : 2 * D Z = X * Z - Y ^ 2) :
    6 * Z * D (D Z) - 7 * (D Z) ^ 2 = (-7 / 4 : ℚ) • (Y * (Y ^ 3 - Z ^ 2)) := by
  obtain ⟨hX, hY, hZ⟩ := scaled_system D X Y Z h1 h2 h3
  have hb : 6 * Z * D12 D (D12 D Z) - 7 * (D12 D Z) ^ 2 = -252 * (Y * (Y ^ 3 - Z ^ 2)) := by
    simp only [hX, hY, hZ, Derivation.leibniz, map_sub, der_ofNat, smul_eq_mul,
      mul_zero, add_zero]
    ring
  rw [D12_two, D12_apply] at hb
  refine eq_smul_of_mul (-7 / 4) 144 (by norm_num) ?_
  rw [show (144 : ℚ) * (-7 / 4) = -252 by norm_num]
  simp only [map_neg, map_ofNat]
  linear_combination hb

/-- Lemma `cm:rc`: the bracket of Rankin and Cohen `[Z,Z]_4 = -(147/2) Y^2 (Y^3 - Z^2)`,
written out as its five terms `(-1)^r C(9,4-r) C(9,r) Z^(r) Z^(4-r)`, `r = 0, ..., 4`. -/
theorem rc_bracket (h1 : 12 * D X = X ^ 2 - Y) (h2 : 3 * D Y = X * Y - Z)
    (h3 : 2 * D Z = X * Z - Y ^ 2) :
    126 * Z * D (D (D (D Z))) - 756 * D Z * D (D (D Z)) + 1296 * D (D Z) * D (D Z)
      - 756 * D (D (D Z)) * D Z + 126 * D (D (D (D Z))) * Z
      = (-147 / 2 : ℚ) • (Y ^ 2 * (Y ^ 3 - Z ^ 2)) := by
  obtain ⟨hX, hY, hZ⟩ := scaled_system D X Y Z h1 h2 h3
  have hb : 126 * Z * D12 D (D12 D (D12 D (D12 D Z)))
      - 756 * D12 D Z * D12 D (D12 D (D12 D Z)) + 1296 * D12 D (D12 D Z) * D12 D (D12 D Z)
      - 756 * D12 D (D12 D (D12 D Z)) * D12 D Z + 126 * D12 D (D12 D (D12 D (D12 D Z))) * Z
      = -1524096 * (Y ^ 2 * (Y ^ 3 - Z ^ 2)) := by
    simp only [hX, hY, hZ, Derivation.leibniz, map_add, map_sub, der_ofNat, smul_eq_mul,
      mul_zero, add_zero]
    ring
  rw [D12_four, D12_three, D12_two, D12_apply] at hb
  refine eq_smul_of_mul (-147 / 2) 20736 (by norm_num) ?_
  rw [show (20736 : ℚ) * (-147 / 2) = -1524096 by norm_num]
  simp only [map_neg, map_ofNat]
  linear_combination hb

/-- Lemma `cm:rc`, consequence: `Y = [Z,Z]_4 / (42 (6 Z Z'' - 7 Z'^2))`, multiplied out. -/
theorem rc_recover_Y (h1 : 12 * D X = X ^ 2 - Y) (h2 : 3 * D Y = X * Y - Z)
    (h3 : 2 * D Z = X * Z - Y ^ 2) :
    126 * Z * D (D (D (D Z))) - 756 * D Z * D (D (D Z)) + 1296 * D (D Z) * D (D Z)
      - 756 * D (D (D Z)) * D Z + 126 * D (D (D (D Z))) * Z
      = Y * (42 * (6 * Z * D (D Z) - 7 * (D Z) ^ 2)) := by
  rw [rc_bracket D h1 h2 h3, rc_Z D h1 h2 h3]
  simp only [Algebra.smul_def]
  rw [show (-147 / 2 : ℚ) = 42 * (-7 / 4) by norm_num, map_mul, map_ofNat]
  ring

/-- Lemma `cm:rc`, consequence: `Z^2 = Y^3 - (9/5) (4 Y Y'' - 5 Y'^2)`. -/
theorem rc_recover_Z_sq (h1 : 12 * D X = X ^ 2 - Y) (h2 : 3 * D Y = X * Y - Z)
    (h3 : 2 * D Z = X * Z - Y ^ 2) :
    Z ^ 2 = Y ^ 3 - (9 / 5 : ℚ) • (4 * Y * D (D Y) - 5 * (D Y) ^ 2) := by
  rw [rc_Y D h1 h2 h3, smul_smul, show (9 / 5 : ℚ) * (5 / 9) = 1 by norm_num, one_smul]
  ring

/-- Chazy's equation `2 X''' = 2 X X'' - 3 X'^2` for the first component. -/
theorem chazy (h1 : 12 * D X = X ^ 2 - Y) (h2 : 3 * D Y = X * Y - Z)
    (h3 : 2 * D Z = X * Z - Y ^ 2) :
    2 * D (D (D X)) = 2 * X * D (D X) - 3 * (D X) ^ 2 := by
  obtain ⟨hX, hY, hZ⟩ := scaled_system D X Y Z h1 h2 h3
  have hb : 2 * D12 D (D12 D (D12 D X)) = 24 * X * D12 D (D12 D X) - 36 * (D12 D X) ^ 2 := by
    simp only [hX, hY, hZ, Derivation.leibniz, map_add, map_sub, der_ofNat, smul_eq_mul,
      mul_zero, add_zero]
    ring
  rw [D12_three, D12_two, D12_apply] at hb
  refine cancel_ofRat 1728 (by norm_num) ?_
  simp only [map_ofNat]
  linear_combination hb

end Algebraic

/-! ## Part 2: the Möbius symmetry over a nontrivially normed field -/

section Analytic

section FieldAlgebra

variable {𝕜 : Type*} [Field 𝕜]

lemma alg_X (S x1 Xm Ym c : 𝕜) (h : 12 * x1 = Xm ^ 2 - Ym) :
    12 * (x1 / S ^ 4 - 2 * c * Xm / S ^ 3 + 12 * c ^ 2 / S ^ 2)
      = (Xm / S ^ 2 - 12 * c / S) ^ 2 - Ym / S ^ 4 := by
  linear_combination h / S ^ 4

lemma alg_Y (S y1 Xm Ym Zm c : 𝕜) (h : 3 * y1 = Xm * Ym - Zm) :
    3 * (y1 / S ^ 6 - 4 * c * Ym / S ^ 5)
      = (Xm / S ^ 2 - 12 * c / S) * (Ym / S ^ 4) - Zm / S ^ 6 := by
  linear_combination h / S ^ 6

lemma alg_Z (S z1 Xm Ym Zm c : 𝕜) (h : 2 * z1 = Xm * Zm - Ym ^ 2) :
    2 * (z1 / S ^ 8 - 6 * c * Zm / S ^ 7)
      = (Xm / S ^ 2 - 12 * c / S) * (Zm / S ^ 6) - (Ym / S ^ 4) ^ 2 := by
  linear_combination h / S ^ 8

end FieldAlgebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- `(X, Y, Z)` is differentiable at `t` and satisfies Ramanujan's system there. -/
def IsSolAt (X Y Z : 𝕜 → 𝕜) (t : 𝕜) : Prop :=
  ∃ x1 y1 z1 : 𝕜, HasDerivAt X x1 t ∧ HasDerivAt Y y1 t ∧ HasDerivAt Z z1 t ∧
    12 * x1 = X t ^ 2 - Y t ∧ 3 * y1 = X t * Y t - Z t ∧ 2 * z1 = X t * Z t - Y t ^ 2

/-- The transformed first component `X(Mw)/(cw+d)^2 - 12c/(cw+d)`. -/
def mobX (X : 𝕜 → 𝕜) (a b c d : 𝕜) (w : 𝕜) : 𝕜 :=
  X ((a * w + b) / (c * w + d)) / (c * w + d) ^ 2 - 12 * c / (c * w + d)

/-- The transformed second component `Y(Mw)/(cw+d)^4`. -/
def mobY (Y : 𝕜 → 𝕜) (a b c d : 𝕜) (w : 𝕜) : 𝕜 :=
  Y ((a * w + b) / (c * w + d)) / (c * w + d) ^ 4

/-- The transformed third component `Z(Mw)/(cw+d)^6`. -/
def mobZ (Z : 𝕜 → 𝕜) (a b c d : 𝕜) (w : 𝕜) : 𝕜 :=
  Z ((a * w + b) / (c * w + d)) / (c * w + d) ^ 6

lemma hasDerivAt_lin (p q w : 𝕜) : HasDerivAt (fun t => p * t + q) p w :=
  (((hasDerivAt_id' (x := w)).const_mul p).add_const q).congr_deriv (mul_one p)

lemma hasDerivAt_weight {F : 𝕜 → 𝕜} {f1 a b c d w : 𝕜} (k : ℕ) (hdet : a * d - b * c = 1)
    (hs : c * w + d ≠ 0) (hF : HasDerivAt F f1 ((a * w + b) / (c * w + d))) :
    HasDerivAt (fun t => F ((a * t + b) / (c * t + d)) / (c * t + d) ^ (k + 1))
      (f1 / (c * w + d) ^ (k + 3)
        - ((k : 𝕜) + 1) * c * F ((a * w + b) / (c * w + d)) / (c * w + d) ^ (k + 2)) w := by
  have hM : HasDerivAt (fun t => (a * t + b) / (c * t + d)) ((c * w + d) ^ 2)⁻¹ w := by
    refine ((hasDerivAt_lin a b w).fun_div (hasDerivAt_lin c d w) hs).congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hs), inv_mul_cancel₀ (pow_ne_zero 2 hs)]
    linear_combination hdet
  have hFM := hF.comp w hM
  have hP : HasDerivAt (fun t => (c * t + d) ^ (k + 1))
      (((k + 1 : ℕ) : 𝕜) * (c * w + d) ^ (k + 1 - 1) * c) w :=
    (hasDerivAt_pow (k + 1) (c * w + d)).comp w (hasDerivAt_lin c d w)
  refine (hFM.fun_div hP (pow_ne_zero _ hs)).congr_deriv ?_
  simp only [Function.comp_apply, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- Lemma `cm:mob`, the Möbius symmetry. -/
theorem mob_symmetry {X Y Z : 𝕜 → 𝕜} {a b c d w : 𝕜} (hdet : a * d - b * c = 1)
    (hs : c * w + d ≠ 0) (hsol : IsSolAt X Y Z ((a * w + b) / (c * w + d))) :
    IsSolAt (mobX X a b c d) (mobY Y a b c d) (mobZ Z a b c d) w := by
  obtain ⟨x1, y1, z1, hX, hY, hZ, h1, h2, h3⟩ := hsol
  have hXw := hasDerivAt_weight 1 hdet hs hX
  have hYw := hasDerivAt_weight 3 hdet hs hY
  have hZw := hasDerivAt_weight 5 hdet hs hZ
  have hK : HasDerivAt (fun t => 12 * c / (c * t + d)) (-(12 * c * c) / (c * w + d) ^ 2) w := by
    refine ((hasDerivAt_const (x := w) (c := 12 * c)).fun_div (hasDerivAt_lin c d w)
      hs).congr_deriv ?_
    ring
  unfold IsSolAt
  refine ⟨x1 / (c * w + d) ^ 4 - 2 * c * X ((a * w + b) / (c * w + d)) / (c * w + d) ^ 3
      + 12 * c ^ 2 / (c * w + d) ^ 2,
    y1 / (c * w + d) ^ 6 - 4 * c * Y ((a * w + b) / (c * w + d)) / (c * w + d) ^ 5,
    z1 / (c * w + d) ^ 8 - 6 * c * Z ((a * w + b) / (c * w + d)) / (c * w + d) ^ 7,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hXw.sub hK).congr_deriv (by generalize c * w + d = S; push_cast; ring)
  · exact hYw.congr_deriv (by generalize c * w + d = S; push_cast; ring)
  · exact hZw.congr_deriv (by generalize c * w + d = S; push_cast; ring)
  · exact alg_X (c * w + d) x1 (X ((a * w + b) / (c * w + d))) (Y ((a * w + b) / (c * w + d)))
      c h1
  · exact alg_Y (c * w + d) y1 (X ((a * w + b) / (c * w + d))) (Y ((a * w + b) / (c * w + d)))
      (Z ((a * w + b) / (c * w + d))) c h2
  · exact alg_Z (c * w + d) z1 (X ((a * w + b) / (c * w + d))) (Y ((a * w + b) / (c * w + d)))
      (Z ((a * w + b) / (c * w + d))) c h3

/-- Lemma `cm:mob`, the scaling `(l^2 X(l^2 w), l^4 Y(l^2 w), l^6 Z(l^2 w))`. -/
theorem scaling {X Y Z : 𝕜 → 𝕜} (l w : 𝕜) (hsol : IsSolAt X Y Z (l ^ 2 * w)) :
    IsSolAt (fun t => l ^ 2 * X (l ^ 2 * t)) (fun t => l ^ 4 * Y (l ^ 2 * t))
      (fun t => l ^ 6 * Z (l ^ 2 * t)) w := by
  obtain ⟨x1, y1, z1, hX, hY, hZ, h1, h2, h3⟩ := hsol
  have hL : HasDerivAt (fun t => l ^ 2 * t) (l ^ 2) w :=
    ((hasDerivAt_id' (x := w)).const_mul (l ^ 2)).congr_deriv (mul_one _)
  unfold IsSolAt
  refine ⟨l ^ 2 * (x1 * l ^ 2), l ^ 4 * (y1 * l ^ 2), l ^ 6 * (z1 * l ^ 2),
    (hX.comp w hL).const_mul _, (hY.comp w hL).const_mul _, (hZ.comp w hL).const_mul _,
    ?_, ?_, ?_⟩
  · try dsimp only
    linear_combination l ^ 4 * h1
  · try dsimp only
    linear_combination l ^ 6 * h2
  · try dsimp only
    linear_combination l ^ 8 * h3

end Analytic

end RamanujanSystem

#print axioms RamanujanSystem.rc_first
#print axioms RamanujanSystem.rc_Y
#print axioms RamanujanSystem.rc_Z
#print axioms RamanujanSystem.rc_bracket
#print axioms RamanujanSystem.rc_recover_Y
#print axioms RamanujanSystem.rc_recover_Z_sq
#print axioms RamanujanSystem.chazy
#print axioms RamanujanSystem.mob_symmetry
#print axioms RamanujanSystem.scaling
