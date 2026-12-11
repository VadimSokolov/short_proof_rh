import Mathlib

/-!
# Elementary facts behind Theorems cm:splithalf and cm:inerthalf of the short proof paper (v90.2)

Source: Section 8 (`cm_chain.tex`) of version 90.2, subsection "The boundary circle", Theorem `cm:splithalf` (the split half) and
Theorem `cm:inerthalf` (the inert half) and their proofs. Only the finite, elementary steps of these two proofs
are formalised here. Nothing about elliptic curves over `p`-adic rings, the Gauss and Manin connection,
canonical subgroups, quasi canonical lifts, crystalline cohomology, the hypergeometric functions `u_1`, `u_2`,
the map `Psi` or the Katz input `Psi(s) = +- s^p mod p` is formalised, and nothing `p`-adic beyond the
ultrametric inequality `|x + y| <= max(|x|, |y|)` is used: the valued field is an abstract normed field with
`IsUltrametricDist` (for example `Q_p`, `C_p`).

* `pow_eq_neg_of_mod_four_eq_three`, `pow_eq_self_of_mod_four_eq_one`, `pow_eq_sq_of_mod_three_eq_two`,
  `pow_eq_self_of_mod_three_eq_one` : the sign of the Frobenius twist. In any commutative ring, `i^2 = -1`
  gives `i^p = -i` for `p % 4 = 3` and `i^p = i` for `p % 4 = 1`; `z^3 = 1` gives `z^p = z^2` (`= z^(-1)`)
  for `p % 3 = 2` and `z^p = z` for `p % 3 = 1`. This is the statement "`[i]^(p) = -[i]` because `p` is
  inert" of the proof of `cm:inerthalf` (and its split analogue "Frobenius fixes `[i]`", and the `rho` case).
* `OnCurve`, `aut_on_curve`, `conj_aut_on_curve`, `frob_aut_twist`, `frob_on_curve` : for the curve
  `y^2 = x^3 - x`, the map `(x, y) -> (-x, i y)` preserves it; its Frobenius conjugate
  `(x, y) -> (-x, i^p y)` equals `(x, y) -> (-x, -i y)` when `p % 4 = 3`; the `p`-power map
  `F(x, y) = (x^p, y^p)` of a ring of characteristic `p` preserves the curve and satisfies
  `F o [i] = [i^p] o F`. Difference of form: the conjugation `F [i] F^(-1)` is stated as the intertwining
  relation `F o [i] = [i^p] o F` (equivalent when `F` is bijective, as on `bar F_p`).
* `inert_no_sqrt`, `inert_i_not_in_Fp` : for `p % 4 = 3` there is no `i` with `i^2 = -1` in `Z/p`, once by
  the quadratic character criterion of Mathlib and once from the twist (`i^p = -i` against Fermat `i^p = i`).
* `ultra_norm_tsum_le`, `tsum_ne_zero_of_dominant` : in an ultrametric normed field a convergent series
  with one term strictly larger in norm than every bound of the other terms has nonzero sum.
* `newton_dominant` : the Newton polygon location step of the proof of `cm:splithalf`, for a power series
  `P(s) = sum_k a_k s^k` (summable at `s`): if `a_0 = 0`, `|a_1| = c`, `|a_k| <= c` for `1 < k < p`,
  `|a_p| = 1`, `|a_k| <= 1` for `k > p`, then every zero `s` with `0 < |s| < 1` has `|s|^(p-1) = c`.
  `newton_dominant_poly` is the polynomial case (`a_k = 0` for `k > N`, no summability hypothesis);
  `newton_dominant_inv_p`, `newton_dominant_radius` are the case `c = 1/p` and the form
  "`r^(p-1) = 1/p` implies `|s| = r`" (the circle `|s| = p^(-1/(p-1))`). Difference of form: `v_p` of the
  coefficients is replaced by the absolute value, with `v_p(a_1) = 1`, `v_p(a_p) = 0`, `v_p(a_k) >= 1` for
  `1 < k < p` becoming `|a_1| = c`, `|a_p| = 1`, `|a_k| <= c` with `c = 1/p`. NOT proved here: that
  `Psi` has exactly `p - 1` zeros in `0 < |s| < 1` (the counting half of the Newton polygon theorem), only
  that every zero lies on the circle. In the inert half, `cm:inerthalf` quotes Lemma `cm:np` for the zero
  count of `F_1`; it is not proved here either.
* `inv_neg_involution`, `orbit_count_inert`, `orbit_count_split` : the count of orbits of `[i]` on the
  `p + 1` lines of `F_p^2`. The lines are modelled as `P^1(F_p) = {inf} + F_p` (`Option (ZMod p)`, slope of
  the line `y = t x`, `none` the line `x = 0`); `[i]` is the matrix `(x, y) -> (-y, x)`, which sends the
  slope `t` to `-1/t` (`0 <-> inf`). `card_pairs` is the general count for an involution: the number of
  2-element orbits is `(|X| - |Fix|) / 2`. Inert (`p % 4 = 3`): no fixed line, `(p+1)/2` pairs
  (the `(p+1)/2` classes `{C, iC}` behind the `(p+1)/2` quasi canonical coordinates `z_C`). Split
  (`p % 4 = 1`): exactly two fixed lines (the eigenlines, that is `ker pi` and `ker bar pi`), and `(p-1)/2`
  pairs `{C, iC}` among the other `p - 1` lines (the `(p-1)/2` numbers `s_C^2`). NOT proved: the case of
  `rho` (`p + 1` lines under the order 3 automorphism, orbits of size 3), and that the pairs `{C, iC}` give
  distinct `s_C^2` (an arithmetic fact about the modular curve).
-/

open Finset

namespace BoundaryCircle

/-! ## (1) The sign of the Frobenius twist -/

section Twist

variable {R : Type*} [CommRing R]

theorem pow_eq_neg_of_mod_four_eq_three (i : R) (h : i ^ 2 = -1) (p : ℕ) (hp : p % 4 = 3) :
    i ^ p = -i := by
  have hp' : p = 4 * (p / 4) + 3 := by omega
  have h4 : i ^ 4 = 1 := by
    calc i ^ 4 = (i ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h]; norm_num
  rw [hp', pow_add, pow_mul, h4, one_pow, one_mul]
  calc i ^ 3 = i ^ 2 * i := by ring
    _ = -i := by rw [h]; ring

theorem pow_eq_self_of_mod_four_eq_one (i : R) (h : i ^ 2 = -1) (p : ℕ) (hp : p % 4 = 1) :
    i ^ p = i := by
  have hp' : p = 4 * (p / 4) + 1 := by omega
  have h4 : i ^ 4 = 1 := by
    calc i ^ 4 = (i ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h]; norm_num
  rw [hp', pow_add, pow_mul, h4, one_pow, one_mul, pow_one]

theorem pow_eq_sq_of_mod_three_eq_two (z : R) (h : z ^ 3 = 1) (p : ℕ) (hp : p % 3 = 2) :
    z ^ p = z ^ 2 := by
  have hp' : p = 3 * (p / 3) + 2 := by omega
  rw [hp', pow_add, pow_mul, h, one_pow, one_mul]

theorem pow_eq_self_of_mod_three_eq_one (z : R) (h : z ^ 3 = 1) (p : ℕ) (hp : p % 3 = 1) :
    z ^ p = z := by
  have hp' : p = 3 * (p / 3) + 1 := by omega
  rw [hp', pow_add, pow_mul, h, one_pow, one_mul, pow_one]

/-- The curve `y^2 = x^3 - x`. -/
def OnCurve (x y : R) : Prop := y ^ 2 = x ^ 3 - x

/-- `(x, y) -> (-x, i y)` preserves the curve when `i^2 = -1`. -/
theorem aut_on_curve (i x y : R) (hi : i ^ 2 = -1) (h : OnCurve x y) : OnCurve (-x) (i * y) := by
  unfold OnCurve at *
  calc (i * y) ^ 2 = i ^ 2 * y ^ 2 := by ring
    _ = -(x ^ 3 - x) := by rw [hi, h]; ring
    _ = (-x) ^ 3 - -x := by ring

/-- The Frobenius conjugate `(x, y) -> (-x, i^p y)` is `(x, y) -> (-x, -i y)` for `p % 4 = 3`, and it also
preserves the curve. -/
theorem conj_aut_on_curve (i : R) (hi : i ^ 2 = -1) (p : ℕ) (hp : p % 4 = 3) (x y : R)
    (h : OnCurve x y) :
    i ^ p * y = (-i) * y ∧ OnCurve (-x) (i ^ p * y) := by
  have hip := pow_eq_neg_of_mod_four_eq_three i hi p hp
  refine ⟨by rw [hip], ?_⟩
  rw [hip]
  have h2 : (-i) ^ 2 = -1 := by rw [neg_sq]; exact hi
  exact aut_on_curve (-i) x y h2 h

/-- `F o [i] = [i^p] o F` for the `p`-power map `F`, `p` odd; for `p % 4 = 3` this reads
`F o [i] = [-i] o F`, the sign of the twist. -/
theorem frob_aut_twist (i x y : R) (p : ℕ) (hp : Odd p) :
    ((-x) ^ p, (i * y) ^ p) = (-(x ^ p), i ^ p * y ^ p) := by
  rw [hp.neg_pow, mul_pow]

theorem frob_aut_twist_mod_four (i : R) (hi : i ^ 2 = -1) (x y : R) (p : ℕ) (hp : p % 4 = 3) :
    ((-x) ^ p, (i * y) ^ p) = (-(x ^ p), (-i) * y ^ p) := by
  rw [frob_aut_twist i x y p (by rw [Nat.odd_iff]; omega), pow_eq_neg_of_mod_four_eq_three i hi p hp]

/-- In characteristic `p` the `p`-power map preserves the curve. -/
theorem frob_on_curve (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R) (h : OnCurve x y) :
    OnCurve (x ^ p) (y ^ p) := by
  unfold OnCurve at *
  calc (y ^ p) ^ 2 = (y ^ 2) ^ p := by ring
    _ = (x ^ 3 - x) ^ p := by rw [h]
    _ = (x ^ p) ^ 3 - x ^ p := by rw [sub_pow_char, ← pow_mul, ← pow_mul, mul_comm]

end Twist

/-- For `p % 4 = 3` there is no square root of `-1` in `Z/p` (quadratic character criterion). -/
theorem inert_no_sqrt (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) : ¬ ∃ i : ZMod p, i ^ 2 = -1 := by
  rintro ⟨i, hi⟩
  have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 ⟨i, by rw [← hi]; ring⟩
  exact this hp

/-- Same, from the twist: `i in Z/p` would give `i = i^p = -i`, so `i = 0`, against `i^2 = -1`. -/
theorem inert_i_not_in_Fp (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) : ¬ ∃ i : ZMod p, i ^ 2 = -1 := by
  rintro ⟨i, hi⟩
  have h1 := pow_eq_neg_of_mod_four_eq_three i hi p hp
  have h2 : i ^ p = i := ZMod.pow_card i
  have h3 : i = -i := h2.symm.trans h1
  have h4 : (2 : ZMod p) * i = 0 := by
    calc (2 : ZMod p) * i = i + i := by ring
      _ = i + -i := by rw [← h3]
      _ = 0 := by ring
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this
    exact hp2 this
  have hi0 : i = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h h2ne
    · exact h
  rw [hi0] at hi
  norm_num at hi

/-! ## (2) Dominant terms and the Newton polygon location step -/

section Ultra

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem ultra_norm_sum_range_le {f : ℕ → K} {M : ℝ} (hM : 0 ≤ M) (n : ℕ)
    (h : ∀ k, ‖f k‖ ≤ M) : ‖∑ k ∈ range n, f k‖ ≤ M := by
  induction n with
  | zero => simpa using hM
  | succ n ih =>
    rw [sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (h n))

/-- A series all of whose terms have norm at most `M` has sum of norm at most `M`. -/
theorem ultra_norm_tsum_le {f : ℕ → K} {M : ℝ} (hM : 0 ≤ M) (h : ∀ k, ‖f k‖ ≤ M) :
    ‖∑' k, f k‖ ≤ M := by
  by_cases hs : Summable f
  · exact le_of_tendsto ((continuous_norm.tendsto _).comp hs.hasSum.tendsto_sum_nat)
      (Filter.Eventually.of_forall fun n => ultra_norm_sum_range_le hM n h)
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]; exact hM

/-- A sum with a strictly dominant term is nonzero. -/
theorem tsum_ne_zero_of_dominant {a : ℕ → K} (hs : Summable a) (j : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : M < ‖a j‖) (h : ∀ k, k ≠ j → ‖a k‖ ≤ M) : ∑' k, a k ≠ 0 := by
  intro h0
  rw [hs.tsum_eq_add_tsum_ite j] at h0
  have hb : ‖∑' k, (if k = j then 0 else a k)‖ ≤ M := by
    apply ultra_norm_tsum_le hM0
    intro k
    by_cases hk : k = j
    · simp [hk, hM0]
    · simp [hk, h k hk]
  have : a j = -(∑' k, (if k = j then 0 else a k)) := eq_neg_of_add_eq_zero_left h0
  rw [this, norm_neg] at hM
  exact absurd (hb.trans_lt hM) (lt_irrefl _)

/-- The Newton polygon location step of the proof of `cm:splithalf`, series form. -/
theorem newton_dominant (p : ℕ) (hp : 2 ≤ p) (c : ℝ) (hc : 0 < c) (a : ℕ → K)
    (h0 : a 0 = 0) (h1 : ‖a 1‖ = c) (hmid : ∀ k, 1 < k → k < p → ‖a k‖ ≤ c)
    (hp' : ‖a p‖ = 1) (hhi : ∀ k, p < k → ‖a k‖ ≤ 1)
    (s : K) (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (hsum : Summable (fun k => a k * s ^ k))
    (hz : ∑' k, a k * s ^ k = 0) : ‖s‖ ^ (p - 1) = c := by
  set ρ := ‖s‖ with hρ
  have hρ0 : 0 ≤ ρ := hs0.le
  have hpow : ρ ^ p = ρ ^ (p - 1) * ρ := by
    rw [← pow_succ]; congr 1; omega
  have hnorm : ∀ k, ‖a k * s ^ k‖ = ‖a k‖ * ρ ^ k := fun k => by rw [norm_mul, norm_pow]
  have hmono : ∀ m n : ℕ, m ≤ n → ρ ^ n ≤ ρ ^ m := fun m n hmn =>
    pow_le_pow_of_le_one hρ0 hs1.le hmn
  have hρp : 0 < ρ ^ p := pow_pos hs0 p
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `|s|^(p-1) < c`: the term `a_1 s` dominates
    have hρ2 : ρ ^ 2 < ρ := by nlinarith
    have hA : c * ρ ^ 2 < c * ρ := by nlinarith
    have hB : ρ ^ p < c * ρ := by rw [hpow]; nlinarith
    refine tsum_ne_zero_of_dominant hsum 1 (M := max (c * ρ ^ 2) (ρ ^ p)) ?_ ?_ ?_ hz
    · exact le_max_of_le_right hρp.le
    · rw [hnorm, h1, pow_one]; exact max_lt hA hB
    · intro k hk
      rw [hnorm]
      rcases Nat.lt_or_ge k p with hkp | hkp
      · rcases Nat.lt_or_ge k 1 with hk1 | hk1
        · have : k = 0 := by omega
          subst this
          rw [h0, norm_zero, zero_mul]; exact le_max_of_le_right hρp.le
        · have hk2 : 1 < k := by omega
          refine le_max_of_le_left ?_
          calc ‖a k‖ * ρ ^ k ≤ c * ρ ^ k := by gcongr; exact hmid k hk2 hkp
            _ ≤ c * ρ ^ 2 := mul_le_mul_of_nonneg_left (hmono 2 k hk2) hc.le
      · refine le_max_of_le_right ?_
        rcases Nat.eq_or_lt_of_le hkp with hkp' | hkp'
        · subst hkp'; rw [hp', one_mul]
        · calc ‖a k‖ * ρ ^ k ≤ 1 * ρ ^ k := by gcongr; exact hhi k hkp'
            _ ≤ ρ ^ p := by rw [one_mul]; exact hmono p k hkp
  · -- `|s|^(p-1) > c`: the term `a_p s^p` dominates
    have hA : c * ρ < ρ ^ p := by rw [hpow]; nlinarith
    have hB : ρ ^ (p + 1) < ρ ^ p := by
      rw [pow_succ]; nlinarith
    refine tsum_ne_zero_of_dominant hsum p (M := max (c * ρ) (ρ ^ (p + 1))) ?_ ?_ ?_ hz
    · exact le_max_of_le_right (pow_pos hs0 _).le
    · rw [hnorm, hp', one_mul]; exact max_lt hA hB
    · intro k hk
      rw [hnorm]
      rcases Nat.lt_or_ge k p with hkp | hkp
      · rcases Nat.lt_or_ge k 1 with hk1 | hk1
        · have : k = 0 := by omega
          subst this
          rw [h0, norm_zero, zero_mul]; exact le_max_of_le_right (pow_pos hs0 _).le
        · refine le_max_of_le_left ?_
          rcases Nat.eq_or_lt_of_le hk1 with hk1' | hk1'
          · subst hk1'; rw [h1, pow_one]
          · calc ‖a k‖ * ρ ^ k ≤ c * ρ ^ k := by gcongr; exact hmid k hk1' hkp
              _ ≤ c * ρ ^ 1 := mul_le_mul_of_nonneg_left (hmono 1 k hk1) hc.le
              _ = c * ρ := by rw [pow_one]
      · refine le_max_of_le_right ?_
        have hkp' : p < k := lt_of_le_of_ne hkp (fun h => hk h.symm)
        calc ‖a k‖ * ρ ^ k ≤ 1 * ρ ^ k := by gcongr; exact hhi k hkp'
          _ ≤ ρ ^ (p + 1) := by rw [one_mul]; exact hmono (p + 1) k hkp'

/-- Polynomial case: `a_k = 0` for `k > N`; no summability hypothesis. -/
theorem newton_dominant_poly (p N : ℕ) (hp : 2 ≤ p) (c : ℝ) (hc : 0 < c) (a : ℕ → K)
    (hN : ∀ k, N < k → a k = 0)
    (h0 : a 0 = 0) (h1 : ‖a 1‖ = c) (hmid : ∀ k, 1 < k → k < p → ‖a k‖ ≤ c)
    (hp' : ‖a p‖ = 1) (hhi : ∀ k, p < k → ‖a k‖ ≤ 1)
    (s : K) (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1)
    (hz : ∑ k ∈ range (N + 1), a k * s ^ k = 0) : ‖s‖ ^ (p - 1) = c := by
  have hout : ∀ k ∉ range (N + 1), a k * s ^ k = 0 := by
    intro k hk
    rw [mem_range, not_lt] at hk
    rw [hN k (by omega), zero_mul]
  refine newton_dominant p hp c hc a h0 h1 hmid hp' hhi s hs0 hs1
    (summable_of_ne_finset_zero hout) ?_
  rw [tsum_eq_sum hout]; exact hz

/-- Case `c = 1/p` of the polynomial version. -/
theorem newton_dominant_inv_p (p N : ℕ) (hp : 2 ≤ p) (a : ℕ → K)
    (hN : ∀ k, N < k → a k = 0)
    (h0 : a 0 = 0) (h1 : ‖a 1‖ = 1 / (p : ℝ)) (hmid : ∀ k, 1 < k → k < p → ‖a k‖ ≤ 1 / (p : ℝ))
    (hp' : ‖a p‖ = 1) (hhi : ∀ k, p < k → ‖a k‖ ≤ 1)
    (s : K) (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1)
    (hz : ∑ k ∈ range (N + 1), a k * s ^ k = 0) : ‖s‖ ^ (p - 1) = 1 / (p : ℝ) :=
  newton_dominant_poly p N hp (1 / (p : ℝ)) (by positivity) a hN h0 h1 hmid hp' hhi s hs0 hs1 hz

/-- Every zero lies on the circle `|s| = r` with `r^(p-1) = 1/p`, that is `r = p^(-1/(p-1))`. -/
theorem newton_dominant_radius (p N : ℕ) (hp : 2 ≤ p) (r : ℝ) (hr : 0 < r)
    (hrp : r ^ (p - 1) = 1 / (p : ℝ)) (a : ℕ → K)
    (hN : ∀ k, N < k → a k = 0)
    (h0 : a 0 = 0) (h1 : ‖a 1‖ = 1 / (p : ℝ)) (hmid : ∀ k, 1 < k → k < p → ‖a k‖ ≤ 1 / (p : ℝ))
    (hp' : ‖a p‖ = 1) (hhi : ∀ k, p < k → ‖a k‖ ≤ 1)
    (s : K) (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1)
    (hz : ∑ k ∈ range (N + 1), a k * s ^ k = 0) : ‖s‖ = r := by
  have h := newton_dominant_inv_p p N hp a hN h0 h1 hmid hp' hhi s hs0 hs1 hz
  rw [← hrp] at h
  exact (pow_left_inj₀ hs0.le hr.le (by omega)).1 h

end Ultra

/-! ## (3) Orbits of `[i]` on the lines of `F_p^2` -/

section Involution

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For an involution `σ`, the number of 2-element orbits is `(|X| - |Fix σ|) / 2`. -/
theorem card_pairs (σ : X → X) (hσ : ∀ x, σ (σ x) = x) :
    2 * ((univ.filter (fun x => σ x ≠ x)).image (fun x => ({x, σ x} : Finset X))).card
      + (univ.filter (fun x => σ x = x)).card = Fintype.card X := by
  set N := univ.filter (fun x => σ x ≠ x) with hN
  set f : X → Finset X := fun x => {x, σ x} with hf
  have hfib : ∀ a ∈ N.image f, (N.filter (fun y => f y = a)).card = 2 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    have hxne : σ x ≠ x := (Finset.mem_filter.1 hx).2
    have : N.filter (fun y => f y = f x) = {x, σ x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hN, mem_univ, true_and]
      constructor
      · rintro ⟨_, hy⟩
        have : y ∈ f x := by rw [← hy]; simp [hf]
        simpa [hf] using this
      · rintro (rfl | rfl)
        · exact ⟨hxne, rfl⟩
        · refine ⟨by rw [hσ]; exact hxne.symm, ?_⟩
          simp only [hf, hσ]; exact Finset.pair_comm _ _
    rw [this, Finset.card_pair hxne.symm]
  have h1 : N.card = ∑ a ∈ N.image f, (N.filter (fun y => f y = a)).card :=
    Finset.card_eq_sum_card_image f N
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset X)) (fun x => σ x = x)
  have h3 : (univ.filter (fun x => ¬ σ x = x)) = N := rfl
  rw [h3, Finset.card_univ] at h2
  omega

end Involution

section Lines

variable (p : ℕ) [Fact p.Prime]

/-- `P^1(F_p) = {inf} + F_p`, the lines of `F_p^2` (the line `y = t x` is `some t`, the line `x = 0` is
`none`). `[i]: (x, y) -> (-x... )` i.e. `(x, y) -> (-y, x)` sends the slope `t` to `-1/t`. -/
noncomputable def sigma : Option (ZMod p) → Option (ZMod p)
  | none => some 0
  | some t => if t = 0 then none else some (-t⁻¹)

theorem inv_neg_involution (x : Option (ZMod p)) : sigma p (sigma p x) = x := by
  cases x with
  | none => simp [sigma]
  | some t =>
    by_cases ht : t = 0
    · simp [sigma, ht]
    · have : -t⁻¹ ≠ 0 := by simpa using ht
      simp [sigma, ht, this]

theorem card_lines : Fintype.card (Option (ZMod p)) = p + 1 := by
  simp [Fintype.card_option, ZMod.card]

theorem sigma_fixed_iff (x : Option (ZMod p)) :
    sigma p x = x ↔ ∃ t : ZMod p, x = some t ∧ t ^ 2 = -1 := by
  cases x with
  | none => simp [sigma]
  | some t =>
    by_cases ht : t = 0
    · subst ht; simp [sigma]
    · have hs : sigma p (some t) = some (-t⁻¹) := by simp [sigma, ht]
      rw [hs]
      constructor
      · intro h
        have h' : -t⁻¹ = t := Option.some.inj h
        have h2 : t * (-t⁻¹) = -1 := by rw [mul_neg, mul_inv_cancel₀ ht]
        rw [h'] at h2
        exact ⟨t, rfl, by rw [sq]; exact h2⟩
      · rintro ⟨t', ht', h⟩
        have e : t = t' := (Option.some.inj ht')
        subst e
        have : t⁻¹ = -t := inv_eq_of_mul_eq_one_right (by linear_combination -h)
        rw [this, neg_neg]

open Classical in
theorem orbit_count_inert (hp : p % 4 = 3) :
    2 * ((univ.filter (fun x => sigma p x ≠ x)).image
      (fun x => ({x, sigma p x} : Finset (Option (ZMod p))))).card = p + 1 := by
  have h := card_pairs (sigma p) (inv_neg_involution p)
  rw [card_lines] at h
  have : (univ.filter (fun x => sigma p x = x)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    obtain ⟨t, -, ht⟩ := (sigma_fixed_iff p x).1 hx
    exact inert_no_sqrt p hp ⟨t, ht⟩
  omega

open Classical in
theorem orbit_count_split (hp : p % 4 = 1) :
    2 * ((univ.filter (fun x => sigma p x ≠ x)).image
      (fun x => ({x, sigma p x} : Finset (Option (ZMod p))))).card + 2 = p + 1 := by
  have h := card_pairs (sigma p) (inv_neg_involution p)
  rw [card_lines] at h
  obtain ⟨i, hi⟩ : ∃ i : ZMod p, i ^ 2 = -1 := by
    have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
    obtain ⟨y, hy⟩ := this
    exact ⟨y, by rw [sq, ← hy]⟩
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  have hi0 : i ≠ 0 := by
    rintro rfl; norm_num at hi
  have hne : some i ≠ (some (-i) : Option (ZMod p)) := by
    intro h
    have h' : i = -i := Option.some.inj h
    have : (2 : ZMod p) * i = 0 := by
      calc (2 : ZMod p) * i = i + i := by ring
        _ = i + -i := by rw [← h']
        _ = 0 := by ring
    rcases mul_eq_zero.1 this with h | h
    · exact h2ne h
    · exact hi0 h
  have hfix : univ.filter (fun x => sigma p x = x) = {some i, some (-i)} := by
    ext x
    simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      sigma_fixed_iff]
    constructor
    · rintro ⟨t, rfl, ht⟩
      have : (t - i) * (t + i) = 0 := by linear_combination ht - hi
      rcases mul_eq_zero.1 this with h | h
      · left; rw [sub_eq_zero.1 h]
      · right; rw [eq_neg_of_add_eq_zero_left h]
    · rintro (rfl | rfl)
      · exact ⟨i, rfl, hi⟩
      · exact ⟨-i, rfl, by rw [neg_sq]; exact hi⟩
  rw [hfix, Finset.card_pair hne] at h
  omega

end Lines

#print axioms pow_eq_neg_of_mod_four_eq_three
#print axioms pow_eq_self_of_mod_four_eq_one
#print axioms pow_eq_sq_of_mod_three_eq_two
#print axioms pow_eq_self_of_mod_three_eq_one
#print axioms aut_on_curve
#print axioms conj_aut_on_curve
#print axioms frob_aut_twist
#print axioms frob_aut_twist_mod_four
#print axioms frob_on_curve
#print axioms inert_no_sqrt
#print axioms inert_i_not_in_Fp
#print axioms tsum_ne_zero_of_dominant
#print axioms newton_dominant
#print axioms newton_dominant_poly
#print axioms newton_dominant_inv_p
#print axioms newton_dominant_radius
#print axioms card_pairs
#print axioms inv_neg_involution
#print axioms card_lines
#print axioms sigma_fixed_iff
#print axioms orbit_count_inert
#print axioms orbit_count_split

end BoundaryCircle
