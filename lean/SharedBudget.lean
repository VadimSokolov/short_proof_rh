import Mathlib

/-!
# Elementary facts behind Theorem c:share of A Short Proof of the Riemann Hypothesis, version 90.1

Source: `depth_section.tex`, Theorem `c:share` ("the budget of the CM chain is shared") and its proof.
Only the elementary inputs of that proof are formalised here; the Euler product and the summation over
split primes (the `O(1/delta)` and `O(delta^{-2})` estimates) are not.

* `abs_sum_cos_le` : the bound "the inner sum is at most `1/|sin 4k theta|`" used in the proof of `c:share`,
  in the general form `|sum_{j=1}^{m} cos (j x)| <= 1/|sin (x/2)|` (take `x = 8 k theta`).
  Difference of form: the sum over `j = 1, ..., m` is written as a sum over `j in range m` of `cos ((j+1) x)`.
* `sin4_bound` : for integers `A, B` off the eight lines (`A, B, A - B, A + B` all nonzero) and
  `mu = min(|A|, |B|, |A - B|, |A + B|)`, `16 A^2 B^2 (A^2 - B^2)^2 >= mu^2 (A^2 + B^2)^3`.
  Since `Im z^4 = 4 A B (A^2 - B^2)` for `z = A + B i`, this is `|sin 4 arg z| >= mu / |z|`, i.e. the inequality
  `|sin 4k theta| >= c_1 mu(pi^k) p^(-k/2)` of the proof with the explicit constant `c_1 = 1`.
  Difference of form: stated squared, with no square roots.
* `gaussian_power_off_lines` : for a prime `p = 1 mod 4` and a Gaussian integer `pi` of norm `p`, every power
  `pi^k = A + B i` (`k >= 1`) satisfies `A != 0`, `B != 0`, `A != B`, `A != -B`: the statement
  "`pi^k` lies on none of the eight lines `R i^nu`, `R (1+i) i^nu`" of the proof. `one_le_mu` gives the
  consequence `mu(pi^k) >= 1` used there.
* `sin_bound` : the combination, `|sin (4 k theta)| >= mu(pi^k) / p^(k/2)` with `theta = arg pi`
  (here `p^(k/2)` is written `Real.sqrt (p^k)`).
-/

open Finset

/-! ## (1) The geometric sum of cosines -/

lemma two_sin_mul_sum_cos (x : ℝ) (m : ℕ) :
    2 * Real.sin (x / 2) * ∑ j ∈ range m, Real.cos (((j : ℝ) + 1) * x)
      = Real.sin (((m : ℝ) + 1 / 2) * x) - Real.sin (x / 2) := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_zero, mul_zero, Nat.cast_zero, zero_add]
    rw [show (1 : ℝ) / 2 * x = x / 2 by ring, sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : ((n : ℝ) + 1 / 2) * x = ((n : ℝ) + 1) * x - x / 2 := by ring
    have h2 : (((n + 1 : ℕ) : ℝ) + 1 / 2) * x = ((n : ℝ) + 1) * x + x / 2 := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

/-- Proof of `c:share`: `|sum_{j=1}^{m} cos (j x)| <= 1 / |sin (x/2)|`. -/
theorem abs_sum_cos_le (x : ℝ) (hx : Real.sin (x / 2) ≠ 0) (m : ℕ) :
    |∑ j ∈ range m, Real.cos (((j : ℝ) + 1) * x)| ≤ 1 / |Real.sin (x / 2)| := by
  have h := two_sin_mul_sum_cos x m
  have hpos : 0 < |Real.sin (x / 2)| := abs_pos.mpr hx
  have hb : |2 * Real.sin (x / 2) * ∑ j ∈ range m, Real.cos (((j : ℝ) + 1) * x)| ≤ 2 := by
    rw [h]
    apply abs_le.mpr
    constructor <;>
      linarith [Real.neg_one_le_sin (((m : ℝ) + 1 / 2) * x), Real.sin_le_one (((m : ℝ) + 1 / 2) * x),
        Real.neg_one_le_sin (x / 2), Real.sin_le_one (x / 2)]
  rw [abs_mul, abs_mul, abs_two] at hb
  rw [le_div_iff₀ hpos]
  nlinarith [abs_nonneg (∑ j ∈ range m, Real.cos (((j : ℝ) + 1) * x))]

/-! ## (2) Distance from the eight lines -/

/-- `mu(A + B i) = min(|A|, |B|, |A - B|, |A + B|)`. -/
def muAB (A B : ℤ) : ℤ := min (min |A| |B|) (min |A - B| |A + B|)

lemma muAB_nonneg (A B : ℤ) : 0 ≤ muAB A B :=
  le_min (le_min (abs_nonneg _) (abs_nonneg _)) (le_min (abs_nonneg _) (abs_nonneg _))

lemma key_pos (a b s : ℤ) (hb : 0 < b) (hab : b < a) (hs0 : 0 ≤ s) (hsb : s ≤ b)
    (hsab : s ≤ a - b) :
    s ^ 2 * (a ^ 2 + b ^ 2) ^ 3 ≤ 16 * a ^ 2 * b ^ 2 * (a ^ 2 - b ^ 2) ^ 2 := by
  have ha : 0 < a := lt_trans hb hab
  -- the larger of `b`, `a - b` is at least `a/2`
  have h1 : s * a ≤ 2 * b * (a - b) := by
    rcases le_or_gt (a - b) b with h | h
    · nlinarith [mul_le_mul_of_nonneg_right hsab ha.le,
        mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hab.le)]
    · nlinarith [mul_le_mul_of_nonneg_right hsb ha.le, mul_nonneg hb.le (sub_nonneg.mpr h.le)]
  have hQ : 0 ≤ 2 * a * (a + b) := by nlinarith
  have h2 : 2 * a * (a + b) * (s * a) ≤ 2 * a * (a + b) * (2 * b * (a - b)) :=
    mul_le_mul_of_nonneg_left h1 hQ
  have h3 : 0 ≤ 2 * a * (a + b) * (s * a) := mul_nonneg hQ (mul_nonneg hs0 ha.le)
  have h4 := mul_self_le_mul_self h3 h2
  -- `a >= |z|/sqrt 2` and `a + b >= |z|`, squared
  have h5 : (a ^ 2 + b ^ 2) ^ 2 ≤ 4 * a ^ 4 := by
    have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
    calc (a ^ 2 + b ^ 2) ^ 2 = (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) := by ring
      _ ≤ (2 * a ^ 2) * (2 * a ^ 2) := mul_self_le_mul_self (by positivity) (by linarith)
      _ = 4 * a ^ 4 := by ring
  have h6 : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith [mul_pos ha hb]
  have h7 : (a ^ 2 + b ^ 2) ^ 3 ≤ 4 * a ^ 4 * (a + b) ^ 2 := by
    calc (a ^ 2 + b ^ 2) ^ 3 = (a ^ 2 + b ^ 2) ^ 2 * (a ^ 2 + b ^ 2) := by ring
      _ ≤ (4 * a ^ 4) * (a + b) ^ 2 := mul_le_mul h5 h6 (by positivity) (by positivity)
  have h8 : s ^ 2 * (a ^ 2 + b ^ 2) ^ 3 ≤ s ^ 2 * (4 * a ^ 4 * (a + b) ^ 2) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  calc s ^ 2 * (a ^ 2 + b ^ 2) ^ 3 ≤ s ^ 2 * (4 * a ^ 4 * (a + b) ^ 2) := h8
    _ = (2 * a * (a + b) * (s * a)) * (2 * a * (a + b) * (s * a)) := by ring
    _ ≤ (2 * a * (a + b) * (2 * b * (a - b))) * (2 * a * (a + b) * (2 * b * (a - b))) := h4
    _ = 16 * a ^ 2 * b ^ 2 * (a ^ 2 - b ^ 2) ^ 2 := by ring

lemma key_sym (a b s : ℤ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hs0 : 0 ≤ s)
    (hsa : s ≤ a) (hsb : s ≤ b) (hsd : s ≤ |a - b|) :
    s ^ 2 * (a ^ 2 + b ^ 2) ^ 3 ≤ 16 * a ^ 2 * b ^ 2 * (a ^ 2 - b ^ 2) ^ 2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hd : |a - b| = b - a := by rw [abs_sub_comm]; exact abs_of_pos (sub_pos.mpr h)
    have := key_pos b a s ha h hs0 hsa (by rw [hd] at hsd; exact hsd)
    calc s ^ 2 * (a ^ 2 + b ^ 2) ^ 3 = s ^ 2 * (b ^ 2 + a ^ 2) ^ 3 := by ring
      _ ≤ 16 * b ^ 2 * a ^ 2 * (b ^ 2 - a ^ 2) ^ 2 := this
      _ = 16 * a ^ 2 * b ^ 2 * (a ^ 2 - b ^ 2) ^ 2 := by ring
  · have hd : |a - b| = a - b := abs_of_pos (sub_pos.mpr h)
    exact key_pos a b s hb h hs0 hsb (by rw [hd] at hsd; exact hsd)

/-- Proof of `c:share`, `|sin 4k theta| >= c_1 mu(pi^k) p^(-k/2)` with `c_1 = 1`, in squared form:
`16 A^2 B^2 (A^2 - B^2)^2 >= mu^2 (A^2 + B^2)^3`. -/
theorem sin4_bound (A B : ℤ) (hA : A ≠ 0) (hB : B ≠ 0) (h1 : A ≠ B) (h2 : A ≠ -B) :
    muAB A B ^ 2 * (A ^ 2 + B ^ 2) ^ 3 ≤ 16 * A ^ 2 * B ^ 2 * (A ^ 2 - B ^ 2) ^ 2 := by
  unfold muAB
  set s := min (min |A| |B|) (min |A - B| |A + B|) with hs
  have hs0 : 0 ≤ s :=
    le_min (le_min (abs_nonneg _) (abs_nonneg _)) (le_min (abs_nonneg _) (abs_nonneg _))
  have hsa : s ≤ |A| := le_trans (min_le_left _ _) (min_le_left _ _)
  have hsb : s ≤ |B| := le_trans (min_le_left _ _) (min_le_right _ _)
  have hsm : s ≤ |A - B| := le_trans (min_le_right _ _) (min_le_left _ _)
  have hsp : s ≤ |A + B| := le_trans (min_le_right _ _) (min_le_right _ _)
  have hne : |A| ≠ |B| := by
    intro h
    rcases abs_eq_abs.mp h with h' | h'
    · exact h1 h'
    · exact h2 h'
  have hcase : |(|A| - |B|)| = |A - B| ∨ |(|A| - |B|)| = |A + B| := by
    rcases le_total 0 A with hA' | hA' <;> rcases le_total 0 B with hB' | hB'
    · left; rw [abs_of_nonneg hA', abs_of_nonneg hB']
    · right; rw [abs_of_nonneg hA', abs_of_nonpos hB', sub_neg_eq_add]
    · right; rw [abs_of_nonpos hA', abs_of_nonneg hB', show -A - B = -(A + B) by ring, abs_neg]
    · left; rw [abs_of_nonpos hA', abs_of_nonpos hB', show -A - -B = -(A - B) by ring, abs_neg]
  have hsd : s ≤ |(|A| - |B|)| := by
    rcases hcase with h | h <;> rw [h]
    · exact hsm
    · exact hsp
  have key := key_sym |A| |B| s (abs_pos.mpr hA) (abs_pos.mpr hB) hne hs0 hsa hsb hsd
  rw [(sq_abs A).symm, (sq_abs B).symm]
  exact key

/-! ## (3) Powers of a split Gaussian prime avoid the eight lines -/

lemma irred_of_norm_prime (p : ℕ) (hp : p.Prime) (w : GaussianInt) (hw : w.norm = p) :
    Irreducible w := by
  have hpI : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  rw [irreducible_iff]
  constructor
  · intro hu
    rw [Zsqrtd.isUnit_iff_norm_isUnit, hw] at hu
    exact hpI.not_isUnit hu
  · intro x y hxy
    have h2 : (p : ℤ) = x.norm * y.norm := by rw [← hw, hxy, Zsqrtd.norm_mul]
    rcases hpI.isUnit_or_isUnit h2 with h | h
    · left; exact (Zsqrtd.isUnit_iff_norm_isUnit x).mpr h
    · right; exact (Zsqrtd.isUnit_iff_norm_isUnit y).mpr h

lemma norm_dvd_norm {w x : GaussianInt} (h : w ∣ x) : w.norm ∣ x.norm := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c.norm, Zsqrtd.norm_mul w c⟩

/-- `pi` and `conj pi` are not associate: `pi` does not divide `conj pi` (here `p` odd is used). -/
lemma not_dvd_star (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (w : GaussianInt)
    (hw : w.norm = p) : ¬ w ∣ star w := by
  intro h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h4 : ¬ (p : ℤ) ∣ 4 := by
    intro h'
    have h'' : p ∣ 4 := by exact_mod_cast h'
    have hle := Nat.le_of_dvd (by norm_num) h''
    have h2 := hp.two_le
    interval_cases p <;> omega
  have hsum : w ∣ w + star w := dvd_add (dvd_refl w) h
  have hdif : w ∣ w - star w := dvd_sub (dvd_refl w) h
  have nsum : (w + star w).norm = 4 * (w.re * w.re) := by
    rw [Zsqrtd.norm_def]
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_star, Zsqrtd.im_star]
    ring
  have ndif : (w - star w).norm = 4 * (w.im * w.im) := by
    rw [Zsqrtd.norm_def]
    simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star, Zsqrtd.im_star]
    ring
  have hnorm : w.re * w.re + w.im * w.im = p := by
    rw [← hw, Zsqrtd.norm_def]; ring
  have ha : (p : ℤ) ∣ w.re := by
    have := norm_dvd_norm hsum
    rw [nsum, hw] at this
    rcases hpZ.dvd_or_dvd this with h5 | h5
    · exact absurd h5 h4
    · rcases hpZ.dvd_or_dvd h5 with h6 | h6 <;> exact h6
  have hb : (p : ℤ) ∣ w.im := by
    have := norm_dvd_norm hdif
    rw [ndif, hw] at this
    rcases hpZ.dvd_or_dvd this with h5 | h5
    · exact absurd h5 h4
    · rcases hpZ.dvd_or_dvd h5 with h6 | h6 <;> exact h6
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [ha', hb'] at hnorm
  have e : (p : ℤ) * ((p : ℤ) * (a' * a' + b' * b')) = (p : ℤ) * 1 := by
    linear_combination hnorm
  have e2 := mul_left_cancel₀ hp0 e
  exact hpZ.not_isUnit (isUnit_of_dvd_one ⟨_, e2.symm⟩)

/-- A Gaussian integer on one of the eight lines divides its conjugate. -/
lemma dvd_star_of_on_line (z : GaussianInt)
    (h : z.re = 0 ∨ z.im = 0 ∨ z.re = z.im ∨ z.re = -z.im) : z ∣ star z := by
  rcases h with h | h | h | h
  · refine ⟨⟨-1, 0⟩, ?_⟩
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor <;> linarith
  · refine ⟨⟨1, 0⟩, ?_⟩
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor <;> linarith
  · refine ⟨⟨0, -1⟩, ?_⟩
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor <;> linarith
  · refine ⟨⟨0, 1⟩, ?_⟩
    rw [Zsqrtd.ext_iff]
    simp only [Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor <;> linarith

/-- Proof of `c:share`: for `p = 1 mod 4` prime and `N(pi) = p`, `pi^k = A + B i` (`k >= 1`) lies on none of
the eight lines, i.e. `A != 0`, `B != 0`, `A != B`, `A != -B`. -/
theorem gaussian_power_off_lines (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (w : GaussianInt)
    (hw : w.norm = p) (k : ℕ) (hk : 1 ≤ k) :
    (w ^ k).re ≠ 0 ∧ (w ^ k).im ≠ 0 ∧ (w ^ k).re ≠ (w ^ k).im ∧ (w ^ k).re ≠ -(w ^ k).im := by
  have hprime : Prime w := irreducible_iff_prime.1 (irred_of_norm_prime p hp w hw)
  have key : ¬ w ∣ star w := not_dvd_star p hp hp4 w hw
  suffices H : ¬ ((w ^ k).re = 0 ∨ (w ^ k).im = 0 ∨ (w ^ k).re = (w ^ k).im ∨
      (w ^ k).re = -(w ^ k).im) by
    tauto
  intro hline
  apply key
  have h1 : w ∣ w ^ k := dvd_pow_self w (by omega)
  have h2 : w ^ k ∣ star (w ^ k) := dvd_star_of_on_line _ hline
  rw [star_pow] at h2
  exact hprime.dvd_of_dvd_pow (h1.trans h2)

/-- Consequence used in the proof of `c:share`: `mu(pi^k) >= 1`. -/
theorem one_le_mu (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (w : GaussianInt)
    (hw : w.norm = p) (k : ℕ) (hk : 1 ≤ k) : 1 ≤ muAB (w ^ k).re (w ^ k).im := by
  obtain ⟨hA, hB, h1, h2⟩ := gaussian_power_off_lines p hp hp4 w hw k hk
  exact le_min (le_min (Int.one_le_abs hA) (Int.one_le_abs hB))
    (le_min (Int.one_le_abs (sub_ne_zero.mpr h1))
      (Int.one_le_abs (fun h => h2 (eq_neg_of_add_eq_zero_left h))))

/-! ## (4) The combination: `|sin 4k theta| >= mu(pi^k) / p^(k/2)` -/

lemma im_pow_four (u : GaussianInt) :
    (u ^ 4).im = 4 * u.re * u.im * (u.re ^ 2 - u.im ^ 2) := by
  rw [show u ^ 4 = u * u * u * u by ring]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

lemma norm_eq_sq (u : GaussianInt) : u.norm = u.re ^ 2 + u.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma norm_pow' (u : GaussianInt) (k : ℕ) : (u ^ k).norm = u.norm ^ k := by
  induction k with
  | zero => simp [Zsqrtd.norm_def]
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

lemma pow_polar (z : ℂ) (n : ℕ) :
    z ^ n = ((‖z‖ ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
  push_cast
  ring_nf

/-- Proof of `c:share`: `|sin (4 k theta)| >= mu(pi^k) / p^(k/2)`, `theta = arg pi`, for `p = 1 mod 4` prime,
`N(pi) = p` and `k >= 1`. -/
theorem sin_bound (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (w : GaussianInt)
    (hw : w.norm = p) (k : ℕ) (hk : 1 ≤ k) :
    (muAB (w ^ k).re (w ^ k).im : ℝ) / Real.sqrt ((p : ℝ) ^ k)
      ≤ |Real.sin (4 * k * Complex.arg (w : ℂ))| := by
  have hr2 : ‖(w : ℂ)‖ ^ 2 = (p : ℝ) := by
    have h := GaussianInt.intCast_real_norm w
    rw [hw, Complex.normSq_eq_norm_sq, Int.cast_natCast] at h
    exact h.symm
  have hcast : (((w ^ k) ^ 4 : GaussianInt) : ℂ) = ((‖(w : ℂ)‖ ^ (k * 4) : ℝ) : ℂ) *
      Complex.exp (((((k * 4 : ℕ) : ℝ) * Complex.arg (w : ℂ) : ℝ) : ℂ) * Complex.I) := by
    rw [map_pow, map_pow, ← pow_mul]
    exact pow_polar _ _
  have harg : ((k * 4 : ℕ) : ℝ) * Complex.arg (w : ℂ) = 4 * k * Complex.arg (w : ℂ) := by
    push_cast; ring
  have hN : ((((w ^ k) ^ 4).im : ℤ) : ℝ)
      = ‖(w : ℂ)‖ ^ (k * 4) * Real.sin (4 * k * Complex.arg (w : ℂ)) := by
    rw [GaussianInt.intCast_im, hcast, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, harg]
  have hnormk : (w ^ k).re ^ 2 + (w ^ k).im ^ 2 = (p : ℤ) ^ k := by
    rw [← norm_eq_sq, norm_pow', hw]
  obtain ⟨hA, hB, h1, h2⟩ := gaussian_power_off_lines p hp hp4 w hw k hk
  have hineq := sin4_bound (w ^ k).re (w ^ k).im hA hB h1 h2
  rw [hnormk] at hineq
  have hsq : 16 * (w ^ k).re ^ 2 * (w ^ k).im ^ 2 * ((w ^ k).re ^ 2 - (w ^ k).im ^ 2) ^ 2
      = (((w ^ k) ^ 4).im) ^ 2 := by
    rw [im_pow_four]; ring
  rw [hsq] at hineq
  have hR : ((muAB (w ^ k).re (w ^ k).im : ℤ) : ℝ) ^ 2 * ((p : ℝ) ^ k) ^ 3
      ≤ ((((w ^ k) ^ 4).im : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast hineq
  have hN2 : ((((w ^ k) ^ 4).im : ℤ) : ℝ) ^ 2
      = ((p : ℝ) ^ k) ^ 3 * ((p : ℝ) ^ k * Real.sin (4 * k * Complex.arg (w : ℂ)) ^ 2) := by
    rw [hN, mul_pow, ← pow_mul, ← hr2]; ring
  rw [hN2, mul_comm] at hR
  have hP : 0 < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  have hfin := le_of_mul_le_mul_left hR (pow_pos hP 3)
  have hsqrtP : 0 < Real.sqrt ((p : ℝ) ^ k) := Real.sqrt_pos.mpr hP
  have hmu0 : (0 : ℝ) ≤ (muAB (w ^ k).re (w ^ k).im : ℝ) := by
    exact_mod_cast muAB_nonneg _ _
  rw [div_le_iff₀ hsqrtP]
  calc (muAB (w ^ k).re (w ^ k).im : ℝ)
      = Real.sqrt ((muAB (w ^ k).re (w ^ k).im : ℝ) ^ 2) := (Real.sqrt_sq hmu0).symm
    _ ≤ Real.sqrt ((p : ℝ) ^ k * Real.sin (4 * k * Complex.arg (w : ℂ)) ^ 2) :=
        Real.sqrt_le_sqrt hfin
    _ = Real.sqrt ((p : ℝ) ^ k) * |Real.sin (4 * k * Complex.arg (w : ℂ))| := by
        rw [Real.sqrt_mul hP.le, Real.sqrt_sq_eq_abs]
    _ = |Real.sin (4 * k * Complex.arg (w : ℂ))| * Real.sqrt ((p : ℝ) ^ k) := mul_comm _ _

#print axioms abs_sum_cos_le
#print axioms sin4_bound
#print axioms gaussian_power_off_lines
#print axioms one_le_mu
#print axioms sin_bound
