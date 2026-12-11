import New.Reduction.OneSidedBound

/-!
# The last step of "A Short Proof of the Riemann Hypothesis" (version 90.3), through the paper's statements

`ShortProof.lean` checks the route (M) ⟹ (M♭) ⟹ `c:robust` ⟹ `c:RH`, with the last step taken by the
edition's one sided criterion `New.LFunction_ne_zero_of_primeRemainder_le`. This file takes the last
step through the paper's own statements.

* Part 1 repeats verbatim, from `ShortProof.lean` (lines 47 to 386 and 476 to 509), the definitions
  and proofs of (M♭), of (M) ⟹ (M♭) (`mflat_of_edition`), of `c:robust` (`robust_paper_form`) and of
  the passage from `ζ` to `RiemannHypothesis`. The Hopper tool compiles each file on its own, and
  `ShortProof.lean` is not a module of the edition, so it cannot be imported.
* Part 2 defines the paper's notation for a modulus `q` and a prime `d`: the weight `λ_d` (`lamd`),
  `Z`, `Z_d`, the orders `m`, `m_d` (`mZ`, `mZd`), `D_d` (`Dd`), `c_d` (`cd`) and the remainder `R_d`
  (`Rd`). It proves that `R_d` is the edition's `primeRemainder d q` (`Rd_eq_primeRemainder`), that
  `m` and `m_d` are the sums of the orders of the `L` functions (`mZ_eq_sum`, `mZd_eq_sum`), and the
  one sided bound of Lemma `lip` (`Rd_le_Rd_add_log`).
* Part 3 proves Proposition `means` (i) for `k = 0` (`means_i`) from the edition's transform of the
  remainder (`isPolar_primeRemainder`, the content of Lemma `rand` (iii), (iv)) and Landau's lemma
  (`IsPolar.landau`).
* Part 4 proves Corollary `liuform` for `Θ = 1/2` in case (P) with `k = 0` (`liuform_half`), as in the
  proof of the Main Theorem, with the edition's `exists_entireL_quadTwist_ne_zero` (a prime of the
  class whose twists have no zero in the box) in place of Proposition `anyq`.
* Part 5 derives (E_{1/2}) in case (P) from `c:robust` (`eHalfP_of_mflatNumbers`) and Corollary `c:RH`
  through `liuform_half`, ending in Mathlib's `RiemannHypothesis`
  (`riemannHypothesis_short_proof_via_means`).

Theorem A on windows, Lemma `heat`, the Cesàro means `R_d^(k)` with `k ≥ 1`, case (W) and the count of
Proposition `anyq` are not formalised; Corollary `c:RH` does not use them.
-/

/-! ## Part 1. Repeated from `ShortProof.lean` -/

open Filter Finset Real

namespace New.ShortProof.Bridge

/-! ### The parameters for `q₀ = 18480` and a prime `d ≡ 9239 mod 18480` -/

/-- The edition's `Parameters` for `q₀ = 18480` and a prime `d ≡ 9239 = 18480 / 2 - 1` modulo
`18480`. The edition states the congruence as `q₀ ∣ 2 (d + 1)` and `q₀ ∤ d + 1`, which is
equivalent; `dvd_two_mul_succ_and_not_dvd_succ` converts. -/
def params (d : ℕ) (hd : d.Prime) (hmod : d ≡ 9239 [MOD 18480]) : Parameters where
  q₀ := 18480
  d := d
  dvd_q₀ := dvd_rfl
  d_prime := hd
  q₀_dvd_and_not_dvd :=
    dvd_two_mul_succ_and_not_dvd_succ (by norm_num) (by norm_num) (by simpa using hmod)


/-! ### The statement (M♭) -/

/-- The six clauses of (M♭) for admissible data `D` at the integer `x`, with constants `ε`, `C`.
Clause by clause, with `L = log b = D.logB`:
* `D.x = x`: the data are at scale `x`;
* `m ≥ √x · L ^ (-C)`;
* `log b ≤ x ^ (C ε)`;
* `log x₁ ≥ x ^ (ε / C)`;
* `f ≤ φ(q₀) L ^ C #Φ_b`;
* `#Φ_a ≤ L ^ C #Φ_b`;
* `m · rem ≤ f a L ^ C`, with the paper's remainder written out as in the notation paragraph of
  `depth_min.tex`: `rem = a (#Φ_b (R_{q₀}(x) - R_{q₀}(x₁)) + #Φ_a R_1(x₁))`. The edition's
  `D.totalRemainder` (the sum over `Φ_a` of the prime sums less the main prime sum) equals this by
  `New.Data.totalRemainder_eq`, which is the paper's Lemma computing `rem`. -/
def FlatAt {P : Parameters} (D : Data P) (ε C : ℝ) (x : ℕ) : Prop :=
  D.x = x ∧
  Real.sqrt (x : ℝ) * D.logB ^ (-C) ≤ D.m ∧
  D.logB ≤ (x : ℝ) ^ (C * ε) ∧
  (x : ℝ) ^ (ε / C) ≤ D.logX₁ ∧
  (D.f : ℝ) ≤ P.q₀.totient * D.logB ^ C * #D.bPlaces ∧
  (#D.aPlaces : ℝ) ≤ D.logB ^ C * #D.bPlaces ∧
  D.m * (D.a * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) +
    #D.aPlaces * primeRemainder P.d 1 D.x₁)) ≤ D.f * D.a * D.logB ^ C

/-- (M♭) of `depth_min.tex` for one prime `d ≡ 9239 mod 18480`, with the edition's data: for every
large integer `x` there are admissible data (the edition's `Data` over `params d`, so with the CM
field, the places, the chain of `m` lifts and the main amount of the source) at scale `x`
satisfying the clauses of `FlatAt`. Besides the clauses, `Data` forces `√x ≤ m ≤ 2 √x`, `m` a
power of two, `(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b` and `(log x₁) ^ 6 ≤ log b`; the
deduction uses none of these (it runs on `FlatNumbers`). -/
def MFlatAt (d : ℕ) (hd : d.Prime) (hmod : d ≡ 9239 [MOD 18480]) (ε C : ℝ) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∃ D : Data (params d hd hmod), FlatAt D ε C x

/-- **(M♭)** of `depth_min.tex`, for constants `ε` and `C`, with the edition's data: `MFlatAt` for
`q₀ = 18480` and every prime `d ≡ 9239 mod 18480`. -/
def MFlat (ε C : ℝ) : Prop :=
  ∀ (d : ℕ) (hd : d.Prime) (hmod : d ≡ 9239 [MOD 18480]), MFlatAt d hd hmod ε C

/-! ### (M♭) with the paper's numbers only -/

/-- The paper's numbers at the integer `x`, for `q₀ = 18480` and the prime `d`, satisfying the six
clauses of (M♭) with constants `ε`, `C`, and nothing else: `m` (the number of lifts), `a = x b`,
`f`, `#Φ_a = cardA`, `#Φ_b = cardB`, `L = log b` and `log x₁` (so `x₁ = exp logX₁`), the positivity
of `m`, `a`, `#Φ_a` and `L`, and the clauses, with
`rem = a (#Φ_b (R_{q₀}(x) - R_{q₀}(x₁)) + #Φ_a R_1(x₁))` written through `primeRemainder d 18480`
and `primeRemainder d 1`. Unlike the edition's `Data`, this does not assume `√x ≤ m ≤ 2 √x`, that
`m` is a power of two, or `(log b) ^ 100 ≤ x`. -/
structure FlatNumbers (d : ℕ) [Fact d.Prime] (ε C : ℝ) (x : ℕ) where
  /-- The number `m` of lifts. -/
  m : ℕ
  /-- The weight `a = x b`. -/
  a : ℕ
  /-- The number `f` of infinite places of the CM field. -/
  f : ℕ
  /-- `#Φ_a`. -/
  cardA : ℕ
  /-- `#Φ_b`. -/
  cardB : ℕ
  /-- `L = log b`. -/
  L : ℝ
  /-- `log x₁`. -/
  logX₁ : ℝ
  m_pos : 0 < m
  a_pos : 0 < a
  cardA_pos : 0 < cardA
  L_pos : 0 < L
  /-- `m ≥ √x · L ^ (-C)`. -/
  m_ge : Real.sqrt (x : ℝ) * L ^ (-C) ≤ m
  /-- `log b ≤ x ^ (C ε)`. -/
  L_le : L ≤ (x : ℝ) ^ (C * ε)
  /-- `log x₁ ≥ x ^ (ε / C)`. -/
  logX₁_ge : (x : ℝ) ^ (ε / C) ≤ logX₁
  /-- `f ≤ φ(q₀) L ^ C #Φ_b`. -/
  f_le : (f : ℝ) ≤ ((18480 : ℕ).totient : ℝ) * L ^ C * cardB
  /-- `#Φ_a ≤ L ^ C #Φ_b`. -/
  cardA_le : (cardA : ℝ) ≤ L ^ C * cardB
  /-- `m · rem ≤ f a L ^ C`. -/
  rem_le : (m : ℝ) * (a * (cardB * (primeRemainder d 18480 x - primeRemainder d 18480 (exp logX₁)) +
    cardA * primeRemainder d 1 (exp logX₁))) ≤ f * a * L ^ C

/-- (M♭) for one prime `d` in the bare-number form: for every large integer `x` there are numbers
satisfying the clauses (`FlatNumbers`). -/
def MFlatNumbersAt (d : ℕ) [Fact d.Prime] (ε C : ℝ) : Prop :=
  ∀ᶠ x : ℕ in atTop, Nonempty (FlatNumbers d ε C x)

/-- **(M♭) in the bare-number form**: `MFlatNumbersAt` for every prime `d ≡ 9239 mod 18480`. -/
def MFlatNumbers (ε C : ℝ) : Prop :=
  ∀ d : Nat.Primes, (d : ℕ) ≡ 9239 [MOD 18480] → MFlatNumbersAt d ε C

/-- Admissible data satisfying the clauses of (M♭) give the paper's numbers satisfying them: the
deduction needs nothing of `Data` beyond these numbers. -/
noncomputable def FlatAt.toFlatNumbers {d : ℕ} [hd : Fact d.Prime] {hmod : d ≡ 9239 [MOD 18480]}
    {D : Data (params d hd.out hmod)} {ε C : ℝ} {x : ℕ} (h : FlatAt D ε C x) :
    FlatNumbers d ε C x where
  m := D.m
  a := D.a
  f := D.f
  cardA := #D.aPlaces
  cardB := #D.bPlaces
  L := D.logB
  logX₁ := D.logX₁
  m_pos := Nat.cast_pos.1 (Data.HasLogBound.pos D : (0 : ℝ) < D.m)
  a_pos := Nat.cast_pos.1 (Data.HasLogBound.pos D : (0 : ℝ) < D.a)
  cardA_pos := by
    have h_pos : (0 : ℝ) < #D.aPlaces := by
      rw [D.card_aPlaces]
      exact Data.HasLogBound.pos D
    exact Nat.cast_pos.1 h_pos
  L_pos := Data.HasLogBound.pos D
  m_ge := h.2.1
  L_le := h.2.2.1
  logX₁_ge := h.2.2.2.1
  f_le := h.2.2.2.2.1
  cardA_le := h.2.2.2.2.2.1
  rem_le := by
    have h_rem := h.2.2.2.2.2.2
    rw [h.1] at h_rem
    exact h_rem

/-- (M♭) with the edition's data implies (M♭) in the bare-number form, for one prime `d`. -/
lemma mflatNumbersAt_of_mflatAt {d : ℕ} [hd : Fact d.Prime] {hmod : d ≡ 9239 [MOD 18480]}
    {ε C : ℝ} (h : MFlatAt d hd.out hmod ε C) : MFlatNumbersAt d ε C :=
  Filter.Eventually.mono h fun _ ⟨_, hD⟩ ↦ ⟨hD.toFlatNumbers⟩

/-- (M♭) with the edition's data implies (M♭) in the bare-number form. -/
lemma mflatNumbers_of_mflat {ε C : ℝ} (h : MFlat ε C) : MFlatNumbers ε C :=
  fun d hmod ↦ mflatNumbersAt_of_mflatAt (h d d.prop hmod)

/-! ### (M) implies (M♭) -/

/-- The data of `eventually_exists_data_scales` (the edition's form of (M)) satisfy the clauses of
(M♭) with `C = 12`, once `x ^ (11 ε) ≥ 2`. Here `L ≥ 1` since `L ≥ (log x₁) ^ 6` and
`log x₁ ≥ x ^ (ε / 12) ≥ 1`. -/
lemma flatAt_of_scales {P : Parameters} {ε : ℝ} (hε : 0 < ε) {x : ℕ} (hx_one : 1 ≤ x)
    (hx_two : (2 : ℝ) ≤ (x : ℝ) ^ (11 * ε)) (D : Data P) (hx_eq : D.x = x)
    (h_logB : D.logB ≤ 2 * (x : ℝ) ^ ε) (hm : (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m)
    (h_logX₁ : (x : ℝ) ^ (ε / 12) ≤ D.logX₁) : FlatAt D ε 12 x := by
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  have hX₁_one : 1 ≤ D.logX₁ := (one_le_rpow hx_ge (by positivity)).trans h_logX₁
  have hL_one : 1 ≤ D.logB :=
    (one_le_pow₀ hX₁_one : (1 : ℝ) ≤ D.logX₁ ^ 6).trans D.logX₁_pow_le_logB
  have ha_pos : (0 : ℝ) < D.a := Data.HasLogBound.pos D
  have hL12 : D.logB ≤ D.logB ^ (12 : ℝ) :=
    calc D.logB = D.logB ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ D.logB ^ (12 : ℝ) := rpow_le_rpow_of_exponent_le hL_one (by norm_num)
  have hL5 : D.logB ^ 5 ≤ D.logB ^ (12 : ℝ) := by
    rw [show D.logB ^ 5 = D.logB ^ ((5 : ℕ) : ℝ) from (rpow_natCast _ 5).symm]
    exact rpow_le_rpow_of_exponent_le hL_one (by norm_num)
  have h_card0 : (#D.aPlaces : ℝ) ≤ #D.bPlaces * D.logB := by
    rw [D.card_aPlaces]
    exact D.towerDeg_le_card_bPlaces_mul
  have h_card : (#D.aPlaces : ℝ) ≤ D.logB ^ (12 : ℝ) * #D.bPlaces :=
    calc (#D.aPlaces : ℝ) ≤ #D.bPlaces * D.logB := h_card0
      _ ≤ #D.bPlaces * D.logB ^ (12 : ℝ) := mul_le_mul_of_nonneg_left hL12 (Nat.cast_nonneg _)
      _ = D.logB ^ (12 : ℝ) * #D.bPlaces := mul_comm _ _
  unfold FlatAt
  refine ⟨hx_eq, ?_, ?_, h_logX₁, ?_, h_card, ?_⟩
  · -- `√x · L ^ (-12) ≤ √x ≤ m`.
    have h1 : D.logB ^ (-(12 : ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL_one (by norm_num)
    calc Real.sqrt (x : ℝ) * D.logB ^ (-(12 : ℝ)) ≤ Real.sqrt (x : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = (x : ℝ) ^ (1 / 2 : ℝ) := by rw [mul_one, Real.sqrt_eq_rpow]
      _ ≤ D.m := hm
  · -- `log b ≤ 2 x ^ ε ≤ x ^ (11 ε) x ^ ε = x ^ (12 ε)`.
    calc D.logB ≤ 2 * (x : ℝ) ^ ε := h_logB
      _ ≤ (x : ℝ) ^ (11 * ε) * (x : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hx_two (rpow_nonneg hx_pos.le _)
      _ = (x : ℝ) ^ (12 * ε) := by
          rw [← rpow_add hx_pos]
          congr 1
          ring
  · -- `f = φ(q₀) #Φ_a ≤ φ(q₀) L #Φ_b ≤ φ(q₀) L ^ 12 #Φ_b`.
    rw [D.f_eq_card_aPlaces_mul, Nat.cast_mul]
    calc (#D.aPlaces : ℝ) * P.q₀.totient ≤ (D.logB ^ (12 : ℝ) * #D.bPlaces) * P.q₀.totient :=
          mul_le_mul_of_nonneg_right h_card (Nat.cast_nonneg _)
      _ = P.q₀.totient * D.logB ^ (12 : ℝ) * #D.bPlaces := by ring
  · -- The main inequality `m · rem ≤ f a L ^ 5 ≤ f a L ^ 12`, with `rem` by `totalRemainder_eq`.
    have h_star := star_inequality D
    rw [D.totalRemainder_eq] at h_star
    exact h_star.trans (mul_le_mul_of_nonneg_left hL5 (by positivity))

/-- **(M) implies (M♭)**, with `C = 12`: the paragraph after (M♭) in `depth_min.tex`. For every
`0 < ε < 1/100`, the edition's admissible data (`eventually_exists_data_scales`, whose main
inequality is `star_inequality`) satisfy (M♭). -/
theorem mflat_of_edition {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100) : MFlat ε 12 := by
  intro d hd hmod
  unfold MFlatAt
  have h_two : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ (11 * ε) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [eventually_exists_data_scales (params d hd hmod) hε hε_lt, h_two,
    eventually_ge_atTop 1] with x ⟨D, hx_eq, h_logB, hm, h_logX₁⟩ hx_two hx_one
  exact ⟨D, flatAt_of_scales hε hx_one hx_two D hx_eq h_logB hm h_logX₁⟩

/-! ### (M♭) suffices: Proposition `c:robust` -/

/-- The algebra of the first step of the proof of `c:robust`: from `m · rem ≤ f a u`,
`f ≤ φ u #Φ_b` and `#Φ_a ≤ u #Φ_b` (with `u = L ^ C`), where
`rem = a (#Φ_b (R - R') + #Φ_a R₁)`, it follows that `R ≤ φ u² / m + |R'| + u |R₁|`. -/
lemma remainder_bound_aux {R R' R₁ m a f Aa Bb u φ : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < Bb)
    (hu : 0 ≤ u) (hAa : 0 ≤ Aa) (hf : f ≤ φ * u * Bb) (hcard : Aa ≤ u * Bb)
    (hrem : m * (a * (Bb * (R - R') + Aa * R₁)) ≤ f * a * u) :
    R ≤ φ * u * u / m + |R'| + u * |R₁| := by
  have hA : m * (Bb * (R - R') + Aa * R₁) ≤ f * u := by
    have h' : a * (m * (Bb * (R - R') + Aa * R₁)) ≤ a * (f * u) := by linarith
    exact le_of_mul_le_mul_left h' ha
  have hfu : f * u ≤ φ * u * Bb * u := mul_le_mul_of_nonneg_right hf hu
  have h2 : Bb * (R - R') + Aa * R₁ ≤ φ * u * u * Bb / m := by
    rw [le_div_iff₀ hm]
    linarith
  have h3 : -(Aa * R₁) ≤ u * Bb * |R₁| :=
    calc -(Aa * R₁) ≤ Aa * |R₁| := by
          have := mul_le_mul_of_nonneg_left (neg_le_abs R₁) hAa
          linarith
      _ ≤ u * Bb * |R₁| := mul_le_mul_of_nonneg_right hcard (abs_nonneg _)
  have h4 : Bb * (R - R') ≤ Bb * (φ * u * u / m + u * |R₁|) := by
    have e : Bb * (φ * u * u / m + u * |R₁|) = φ * u * u * Bb / m + u * Bb * |R₁| := by ring
    rw [e]
    linarith
  have h5 := le_of_mul_le_mul_left h4 hb
  linarith [le_abs_self R']


/-- Proposition `c:robust` at integers, on the paper's numbers: if (M♭) holds in the bare-number
form with `ε > 0` and `C > 0` for the prime `d ≡ 9239 mod 18480`, then
`R_{q₀}(x) ≤ (φ(q₀) + 2) x ^ (-1/2 + 3 C² ε)` for all large integers `x`. The proof follows the
edition's `eventually_primeRemainder_natCast_le`, with the constants weakened by powers of `L`, and
uses the edition's prime number theorem (`eventually_abs_primeRemainder_exp_le`) at `x₁`; the
primality and the congruence of `d` enter only there. -/
lemma eventually_primeRemainder_natCast_le_of_flatNumbers {d : ℕ} [hd : Fact d.Prime]
    (hmod : d ≡ 9239 [MOD 18480]) {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (h : MFlatNumbersAt d ε C) :
    ∀ᶠ x : ℕ in atTop, primeRemainder d 18480 x ≤
      (((18480 : ℕ).totient : ℝ) + 2) * (x : ℝ) ^ (-1 / 2 + 3 * (C * C * ε)) := by
  have hε' : 0 < 12 * ε / C := by positivity
  filter_upwards [h, eventually_abs_primeRemainder_exp_le (params d hd.out hmod) hε',
    eventually_ge_atTop 1] with x ⟨N⟩ h_at hx_one
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  have h12 : 12 * ε / C / 12 = ε / C := by ring
  obtain ⟨h_q, h_one⟩ : |primeRemainder d 18480 (exp N.logX₁)| ≤ (x : ℝ) ^ (-2 : ℝ) ∧
      |primeRemainder d 1 (exp N.logX₁)| ≤ (x : ℝ) ^ (-2 : ℝ) :=
    h_at N.logX₁ (by rw [h12]; exact N.logX₁_ge)
  have hm := N.m_ge
  have h_logB := N.L_le
  have h_card := N.cardA_le
  have hL_pos : 0 < N.L := N.L_pos
  have ha_pos : (0 : ℝ) < N.a := Nat.cast_pos.2 N.a_pos
  have hm_pos : (0 : ℝ) < N.m := Nat.cast_pos.2 N.m_pos
  have h_aPl_pos : (0 : ℝ) < N.cardA := Nat.cast_pos.2 N.cardA_pos
  have hu_pos : 0 < N.L ^ C := rpow_pos_of_pos hL_pos C
  have hb_pos : (0 : ℝ) < N.cardB := by
    by_contra hcon
    have h0 : (N.cardB : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at h_card
    linarith
  -- Step 1: `R_{q₀}(x) ≤ φ(q₀) u² / m + |R_{q₀}(x₁)| + u |R₁(x₁)|` with `u = L ^ C`.
  have h_step := remainder_bound_aux hm_pos ha_pos hb_pos hu_pos.le (Nat.cast_nonneg _) N.f_le
    h_card N.rem_le
  -- Step 2: the sizes. `u ≤ w = x ^ (C² ε)` and `√x ≤ m u`.
  set u := N.L ^ C with hu_def
  set w := (x : ℝ) ^ (C * C * ε) with hw_def
  set φ : ℝ := ((18480 : ℕ).totient : ℝ) with hφ_def
  have hφ : 0 ≤ φ := Nat.cast_nonneg _
  have hw_nonneg : 0 ≤ w := rpow_nonneg hx_pos.le _
  have hu_le : u ≤ w := by
    calc u ≤ ((x : ℝ) ^ (C * ε)) ^ C := rpow_le_rpow hL_pos.le h_logB hC.le
      _ = w := by
          rw [← rpow_mul hx_pos.le]
          congr 1
          ring
  have hsx_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 hx_pos
  have hm' : Real.sqrt (x : ℝ) ≤ N.m * u := by
    have h1 := mul_le_mul_of_nonneg_right hm hu_pos.le
    rwa [rpow_neg hL_pos.le, mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one] at h1
  have hT1 : φ * u * u / N.m ≤ φ * u * u * u / Real.sqrt (x : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hsx_pos]
    have := mul_le_mul_of_nonneg_left hm' (by positivity : (0 : ℝ) ≤ φ * u * u)
    linarith
  have hT1' : φ * u * u * u / Real.sqrt (x : ℝ) ≤ φ * (w * w * w / Real.sqrt (x : ℝ)) :=
    calc φ * u * u * u / Real.sqrt (x : ℝ) ≤ φ * w * w * w / Real.sqrt (x : ℝ) := by gcongr
      _ = φ * (w * w * w / Real.sqrt (x : ℝ)) := by ring
  set E : ℝ := -1 / 2 + 3 * (C * C * ε) with hE_def
  have hCCε : 0 ≤ C * C * ε := by positivity
  have hw3 : w * w * w / Real.sqrt (x : ℝ) = (x : ℝ) ^ E := by
    rw [Real.sqrt_eq_rpow, hw_def, ← rpow_add hx_pos, ← rpow_add hx_pos, ← rpow_sub hx_pos, hE_def]
    congr 1
    ring
  have hT2 : |primeRemainder d 18480 (exp N.logX₁)| ≤ (x : ℝ) ^ E :=
    h_q.trans (rpow_le_rpow_of_exponent_le hx_ge (by rw [hE_def]; linarith))
  have hT3 : u * |primeRemainder d 1 (exp N.logX₁)| ≤ (x : ℝ) ^ E :=
    calc u * |primeRemainder d 1 (exp N.logX₁)| ≤ w * (x : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul hu_le h_one (abs_nonneg _) hw_nonneg
      _ = (x : ℝ) ^ (C * C * ε + -2) := by rw [hw_def, ← rpow_add hx_pos]
      _ ≤ (x : ℝ) ^ E := rpow_le_rpow_of_exponent_le hx_ge (by rw [hE_def]; linarith)
  calc primeRemainder d 18480 x
      ≤ φ * u * u / N.m + |primeRemainder d 18480 (exp N.logX₁)| +
          u * |primeRemainder d 1 (exp N.logX₁)| := h_step
    _ ≤ φ * (x : ℝ) ^ E + (x : ℝ) ^ E + (x : ℝ) ^ E := by
        have := hT1.trans hT1'
        rw [hw3] at this
        linarith
    _ = (φ + 2) * (x : ℝ) ^ E := by ring

/-- **Proposition `c:robust`, in the paper's form**: if (M♭) holds in the bare-number form with
`ε > 0` and `C > 0` for the prime `d ≡ 9239 mod 18480`, then `R_{q₀}(x) ≤ x ^ (-1/2 + 4 C² ε)` for
all large integers `x` (here `q₀ = 18480`). The constant `φ(q₀) + 2` of
`eventually_primeRemainder_natCast_le_of_flatNumbers` is absorbed by `x ^ (C² ε)`. -/
theorem robust_paper_form {d : ℕ} [Fact d.Prime] (hmod : d ≡ 9239 [MOD 18480]) {ε C : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (h : MFlatNumbersAt d ε C) :
    ∀ᶠ x : ℕ in atTop, primeRemainder d 18480 x ≤ (x : ℝ) ^ (-1 / 2 + 4 * C ^ 2 * ε) := by
  have hCε : 0 < C ^ 2 * ε := by positivity
  have h_large : ∀ᶠ x : ℕ in atTop, ((18480 : ℕ).totient : ℝ) + 2 ≤ (x : ℝ) ^ (C ^ 2 * ε) :=
    ((tendsto_rpow_atTop hCε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_primeRemainder_natCast_le_of_flatNumbers hmod hε hC h, h_large,
    eventually_ge_atTop 1] with x hx h_big hx_one
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.2 (by omega)
  calc primeRemainder d 18480 x
      ≤ (((18480 : ℕ).totient : ℝ) + 2) * (x : ℝ) ^ (-1 / 2 + 3 * (C * C * ε)) := hx
    _ ≤ (x : ℝ) ^ (C ^ 2 * ε) * (x : ℝ) ^ (-1 / 2 + 3 * (C * C * ε)) :=
        mul_le_mul_of_nonneg_right h_big (rpow_nonneg hx_pos.le _)
    _ = (x : ℝ) ^ (-1 / 2 + 4 * C ^ 2 * ε) := by
        rw [← rpow_add hx_pos]
        congr 1
        ring

/-- Non-vanishing of all `L(s, ψ)`, `ψ` modulo `18480`, gives `ζ(s) ≠ 0` for `re s > 1/2`, `s ≠ 1`:
for the principal character `χ₀` modulo `18480`, `L(s, χ₀) = ζ(s) ∏_{p ∣ 18480} (1 - p ^ (-s))`. -/
lemma zeta_ne_zero_of_LFunction_ne_zero
    (h : ∀ ψ : DirichletCharacter ℂ 18480, ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → ψ.LFunction s ≠ 0)
    (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hL := h ((1 : DirichletCharacter ℂ 1).changeLevel (one_dvd 18480)) s hs hs1
  rw [DirichletCharacter.LFunction_changeLevel _ _ (Or.inr hs1)] at hL
  have hz := left_ne_zero_of_mul hL
  simpa using hz

open Complex in
/-- If `ζ(s) ≠ 0` for `re s > 1/2`, `s ≠ 1`, then Mathlib's `RiemannHypothesis` holds: the zeros of
`ζ` outside `{1, -2, -4, …}` have real part `1/2`. The symmetry `s ↦ 1 - s` of the completed zeta
function is the argument of the edition's `New.zeta_zeros_on_line`, restricted to `ζ`. -/
lemma riemannHypothesis_of_zeta_ne_zero
    (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s h_zero h_nontriv hs1
  have hs0 : s ≠ 0 := by grind [riemannZeta_zero]
  -- The poles of `Gammaℝ` are `0, -2, -4, …`, all excluded.
  have h_gamma : Gammaℝ s ≠ 0 := by
    intro h_pole
    obtain ⟨_ | n, rfl⟩ := Gammaℝ_eq_zero_iff.1 h_pole <;> grind
  -- So `s` is a zero of the completed zeta function, which is symmetric under `s ↦ 1 - s`.
  have h_completed : completedRiemannZeta s = 0 := by
    simpa [riemannZeta_def_of_ne_zero hs0, h_gamma] using h_zero
  have h_zero' : riemannZeta (1 - s) = 0 := by
    simp [riemannZeta_def_of_ne_zero (sub_ne_zero.2 hs1.symm), completedRiemannZeta_one_sub,
      h_completed]
  -- Neither zero lies to the right of `1 / 2`.
  have h_le (z : ℂ) (hz1 : z ≠ 1) (hz : riemannZeta z = 0) : z.re ≤ 1 / 2 :=
    le_of_not_gt fun hlt ↦ h z hlt hz1 hz
  have h_upper : s.re ≤ 1 / 2 := h_le s hs1 h_zero
  have h_lower : 1 - s.re ≤ 1 / 2 := by simpa using h_le (1 - s) (by simpa using hs0) h_zero'
  linarith


/-! ## Part 2. The paper's notation for a modulus `q` and a prime `d` -/

section Notation

variable (q : ℕ) [NeZero q] (d : ℕ) [Fact d.Prime]

/-- The paper's weight `λ_d(n) = 1{n ≡ 1 mod q} Λ(n) (1 - ψ_d(n))`, with `ψ_d = (·/d)` the Legendre
symbol (Notation of `a_short_proof.tex`). -/
noncomputable def lamd (n : ℕ) : ℝ :=
  (if (n : ZMod q) = 1 then ArithmeticFunction.vonMangoldt n else 0) * (1 - (legendreSym d n : ℝ))

/-- The paper's `Z(s) = (s - 1) ∏_{χ mod q} L(s, χ)`, as an entire function: the product of the
edition's `entireL χ`, which is `L(s, χ)` for `χ` not principal and the continuation of
`(s - 1) L(s, χ)` for the principal character (`Z_eq_mul_prod_LFunction`). -/
noncomputable def Z (s : ℂ) : ℂ := ∏ χ : DirichletCharacter ℂ q, entireL χ s

/-- The paper's `Z_d(s) = ∏_{χ mod q} L(s, χ ψ_d)`; `quadTwist χ d` is the character `χ ψ_d` modulo
`q d` (`Zd_eq_prod_LFunction`). -/
noncomputable def Zd (s : ℂ) : ℂ := ∏ χ : DirichletCharacter ℂ q, entireL (quadTwist χ d) s

/-- The paper's `m(ρ)`: the order of vanishing of `Z` at `ρ`. -/
noncomputable def mZ (ρ : ℂ) : ℕ := analyticOrderNatAt (Z q) ρ

/-- The paper's `m_d(ρ)`: the order of vanishing of `Z_d` at `ρ`. -/
noncomputable def mZd (ρ : ℂ) : ℕ := analyticOrderNatAt (Zd q d) ρ

/-- The paper's `D_d = Z_d'/Z_d - Z'/Z`. -/
noncomputable def Dd (s : ℂ) : ℂ := logDeriv (Zd q d) s - logDeriv (Z q) s

/-- The paper's `c_d = (D_d(1) - 1) / φ(q)`, taken here as the real part of that number, as the
edition does. The paper's definition takes no real part; the number is real (the characters come in
conjugate pairs), so the two agree, but this reality is not proved here. -/
noncomputable def cd : ℝ := ((Dd q d 1 - 1) / (Nat.totient q : ℂ)).re

/-- The paper's remainder `R_d(x) = ∑_{n ≤ x} λ_d(n) (1/n - 1/x) - log x / φ(q) - c_d`. -/
noncomputable def Rd (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, lamd q d n * (1 / (n : ℝ) - 1 / x) - Real.log x / (Nat.totient q : ℝ) - cd q d

omit [NeZero q] in
/-- The paper's weight is the edition's `lambdaKResidueClass`. -/
lemma lamd_eq_lambdaKResidueClass (n : ℕ) : lamd q d n = lambdaKResidueClass d q n := by
  rw [lamd, lambdaKResidueClass, chiK_eq_legendreSym]
  by_cases h : (n : ZMod q) = 1
  · simp [ArithmeticFunction.vonMangoldt.residueClass, h]
  · simp [ArithmeticFunction.vonMangoldt.residueClass, h]

omit [NeZero q] in
lemma lamd_nonneg (n : ℕ) : 0 ≤ lamd q d n := by
  rw [lamd_eq_lambdaKResidueClass]
  exact lambdaKResidueClass_nonneg d q n

lemma Z_eq_prod : Z q = ∏ χ : DirichletCharacter ℂ q, entireL χ := by
  funext s
  simp [Z, Finset.prod_apply]

lemma Zd_eq_prod : Zd q d = ∏ χ : DirichletCharacter ℂ q, entireL (quadTwist χ d) := by
  funext s
  simp [Zd, Finset.prod_apply]

/-- Away from `s = 1`, `Z(s) = (s - 1) ∏_{χ mod q} L(s, χ)`, the paper's definition. -/
lemma Z_eq_mul_prod_LFunction {s : ℂ} (hs : s ≠ 1) :
    Z q s = (s - 1) * ∏ χ : DirichletCharacter ℂ q, χ.LFunction s := by
  classical
  have h_one : entireL (1 : DirichletCharacter ℂ q) s =
      (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s := by
    rw [entireL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
  rw [Z, Fintype.prod_eq_mul_prod_compl (1 : DirichletCharacter ℂ q) (fun χ ↦ entireL χ s),
    Fintype.prod_eq_mul_prod_compl (1 : DirichletCharacter ℂ q) (fun χ ↦ χ.LFunction s), h_one,
    mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun χ hχ ↦ ?_
  have hχ1 : χ ≠ 1 := by simpa using hχ
  rw [entireL, ite_eq_right hχ1]

/-- `Z_d(s) = ∏_{χ mod q} L(s, χ ψ_d)`, the paper's definition: the twists are not principal. -/
lemma Zd_eq_prod_LFunction (hd2 : d ≠ 2) (hcop : q.Coprime d) (s : ℂ) :
    Zd q d s = ∏ χ : DirichletCharacter ℂ q, (quadTwist χ d).LFunction s := by
  unfold Zd
  refine Finset.prod_congr rfl fun χ _ ↦ ?_
  rw [entireL, ite_eq_right (quadTwist_ne_one χ d hd2 hcop)]

/-- The order of a finite product of analytic functions of finite order is the sum of the orders. -/
lemma analyticOrderAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) z₀) (hfin : ∀ i, analyticOrderAt (f i) z₀ ≠ ⊤) :
    analyticOrderAt (fun z ↦ ∏ i ∈ s, f i z) z₀ =
      ((∑ i ∈ s, analyticOrderNatAt (f i) z₀ : ℕ) : ℕ∞) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
    exact analyticOrderAt_eq_zero.2 (Or.inr (by simp))
  · intro a s ha ih
    have h_eq : (fun z ↦ ∏ i ∈ insert a s, f i z) = f a * fun z ↦ ∏ i ∈ s, f i z := by
      funext z
      simp [Finset.prod_insert ha]
    rw [h_eq, analyticOrderAt_mul (hf a) (Finset.analyticAt_fun_prod s fun i _ ↦ hf i), ih,
      Finset.sum_insert ha, Nat.cast_add, Nat.cast_analyticOrderNatAt (hfin a)]

/-- `m(ρ)` is the sum over the characters `χ` modulo `q` of the orders of `L(s, χ)` (of
`(s - 1) L(s, χ)` for the principal character) at `ρ`. -/
lemma mZ_eq_sum (ρ : ℂ) :
    mZ q ρ = ∑ χ : DirichletCharacter ℂ q, analyticOrderNatAt (entireL χ) ρ := by
  have h := analyticOrderAt_finset_prod (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ ↦ analyticAt_entireL χ ρ) (fun χ ↦ analyticOrderAt_entireL_ne_top χ ρ)
  rw [mZ, analyticOrderNatAt,
    show Z q = fun z ↦ ∏ χ : DirichletCharacter ℂ q, entireL χ z from rfl, h, ENat.toNat_natCast]

/-- `m_d(ρ)` is the sum over the characters `χ` modulo `q` of the orders of `L(s, χ ψ_d)` at `ρ`. -/
lemma mZd_eq_sum (ρ : ℂ) :
    mZd q d ρ = ∑ χ : DirichletCharacter ℂ q, analyticOrderNatAt (entireL (quadTwist χ d)) ρ := by
  have h := analyticOrderAt_finset_prod (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ ↦ analyticAt_entireL (quadTwist χ d) ρ)
    (fun χ ↦ analyticOrderAt_entireL_ne_top (quadTwist χ d) ρ)
  rw [mZd, analyticOrderNatAt,
    show Zd q d = fun z ↦ ∏ χ : DirichletCharacter ℂ q, entireL (quadTwist χ d) z from rfl, h,
    ENat.toNat_natCast]

lemma logDeriv_Z_one :
    logDeriv (Z q) 1 = ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) 1 := by
  rw [Z_eq_prod]
  exact logDeriv_prod (fun χ _ ↦ entireL_ne_zero χ (by simp))
    (fun χ _ ↦ (analyticAt_entireL χ 1).differentiableAt)

lemma logDeriv_Zd_one :
    logDeriv (Zd q d) 1 = ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL (quadTwist χ d)) 1 := by
  rw [Zd_eq_prod]
  exact logDeriv_prod (fun χ _ ↦ entireL_ne_zero (quadTwist χ d) (by simp))
    (fun χ _ ↦ (analyticAt_entireL (quadTwist χ d) 1).differentiableAt)

/-- The paper's constant `c_d` is the edition's constant `re G_q(1)` of `primeRemainder`. -/
lemma cd_eq_re_logDerivMean : cd q d = (logDerivMean d q 1).re := by
  rw [cd, Dd, logDeriv_Zd_one, logDeriv_Z_one, logDerivMean, Finset.sum_sub_distrib]

/-- **The paper's remainder is the edition's**: `R_d = primeRemainder d q`, for every real `x`. So
the hypothesis of the edition's criterion and of `c:robust` is a bound on the paper's `R_d`. -/
lemma Rd_eq_primeRemainder (x : ℝ) : Rd q d x = primeRemainder d q x := by
  rw [Rd, primeRemainder, lambdaKSum, lambdaKSum, cd_eq_re_logDerivMean]
  congr 2
  simp only [pow_zero, mul_one, div_one, pow_one, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Finset.mem_Icc.1 hn).1; omega)
  rw [lamd_eq_lambdaKResidueClass]
  rw [div_mul_cancel₀ _ hn0]
  ring

omit [NeZero q] in
lemma sum_le_sum_of_le {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, lamd q d n * (1 / (n : ℝ) - 1 / y) ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, lamd q d n * (1 / (n : ℝ) - 1 / x) := by
  have hx : 0 < x := hy.trans_le hyx
  have h_xy : 1 / x ≤ 1 / y := one_div_le_one_div_of_le hy hyx
  calc ∑ n ∈ Icc 1 ⌊y⌋₊, lamd q d n * (1 / (n : ℝ) - 1 / y)
      ≤ ∑ n ∈ Icc 1 ⌊y⌋₊, lamd q d n * (1 / (n : ℝ) - 1 / x) :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (by linarith) (lamd_nonneg q d n)
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, lamd q d n * (1 / (n : ℝ) - 1 / x) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.floor_mono hyx)) fun n hn _ ↦ ?_
        obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.1 hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hn_le : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).1 hnx
        exact mul_nonneg (lamd_nonneg q d n)
          (by linarith [one_div_le_one_div_of_le hn_pos hn_le])

/-- **Lemma `lip`, the left inequality**: for `0 < y ≤ x`,
`R_d(x) - R_d(y) ≥ -(1/φ(q)) log (x/y)`, from `λ_d ≥ 0` alone. -/
lemma Rd_le_Rd_add_log {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    Rd q d y ≤ Rd q d x + Real.log (x / y) / (Nat.totient q : ℝ) := by
  have hx : 0 < x := hy.trans_le hyx
  have h_sum := sum_le_sum_of_le q d hy hyx
  rw [Real.log_div hx.ne' hy.ne', sub_div]
  unfold Rd
  linarith

/-! ## Part 3. Proposition `means` (i), for `k = 0` -/

/-- **Proposition `means` (i) of `a_short_proof.tex`, for `k = 0`**: let `d ≡ 7 mod 8` be a prime
prime to `q`, and `β > 0`. If `R_d(x) ≤ C x ^ (β - 1)` for all large `x` and `m_d ≤ m` on `(β, 1)`,
then `m(ρ) = m_d(ρ)` for every `ρ` with `re ρ > β`. (The paper also assumes `β < 1`, which the proof
does not need.) The proof is the paper's: the transform of `R_d` has at most simple poles in
`re s > 0`, with residue `(m(ρ) - m_d(ρ)) / (φ(q) ρ (1 - ρ))` at `ρ ≠ 1` (Lemma `rand`, in the
edition's `isPolar_primeRemainder`), the residues at real points right of `β` are `≥ 0`, and Landau's
lemma (`IsPolar.landau`) leaves no pole right of `β`. -/
theorem means_i (hd : d % 8 = 7) (hcop : q.Coprime d) {β C : ℝ} (hβ : 0 < β)
    (hR : ∀ᶠ x : ℝ in atTop, Rd q d x ≤ C * x ^ (β - 1))
    (hb : ∀ σ : ℝ, β < σ → σ < 1 → mZd q d σ ≤ mZ q σ) {ρ : ℂ} (hρ : β < ρ.re) :
    mZ q ρ = mZd q d ρ := by
  -- At `re s ≥ 1` neither `Z` nor `Z_d` vanishes.
  have h_one (s : ℂ) (hs : 1 ≤ s.re) : mZ q s = 0 ∧ mZd q d s = 0 := by
    refine ⟨?_, ?_⟩
    · rw [mZ_eq_sum]
      exact Finset.sum_eq_zero fun χ _ ↦
        (analyticOrderNatAt_entireL_eq_zero_iff χ s).2 (entireL_ne_zero χ hs)
    · rw [mZd_eq_sum]
      exact Finset.sum_eq_zero fun χ _ ↦
        (analyticOrderNatAt_entireL_eq_zero_iff (quadTwist χ d) s).2
          (entireL_ne_zero (quadTwist χ d) hs)
  rcases le_or_gt 1 ρ.re with hρ1 | hρ1
  · rw [(h_one ρ hρ1).1, (h_one ρ hρ1).2]
  -- An exponent `β'` between `β` and `re ρ` absorbs the constant `C`.
  obtain ⟨β', hβ', hβ'ρ⟩ : ∃ β' : ℝ, β < β' ∧ β' < ρ.re := exists_between hρ
  -- Lemma `rand` (iii), (iv): the transform of `R_d` and its residues.
  obtain ⟨r, h_polar, hr⟩ : ∃ r : ℂ → ℂ,
      IsPolar (fun v : ℝ ↦ primeRemainder d q (Real.exp v)) r ∧
      ∀ s : ℂ, r s = ((mZ q s : ℂ) - (mZd q d s : ℂ)) / (Nat.totient q : ℂ) / (s * (1 - s)) := by
    refine ⟨_, isPolar_primeRemainder hd hcop, fun s ↦ ?_⟩
    simp only [mZ_eq_sum, mZd_eq_sum, Nat.cast_sum, Finset.sum_sub_distrib]
  -- The residues at real points right of `β'` are `≥ 0`.
  have h_nonneg (x : ℝ) (hx : β' < x) : 0 ≤ (r x).re := by
    rcases lt_or_ge x 1 with hx1 | hx1
    · have h_real : r x = ((((mZ q x : ℝ) - (mZd q d x : ℝ)) / (Nat.totient q : ℝ) /
          (x * (1 - x)) : ℝ) : ℂ) := by
        rw [hr x]
        push_cast
        ring
      rw [h_real, Complex.ofReal_re]
      have h1 : (mZd q d x : ℝ) ≤ mZ q x := by exact_mod_cast hb x (by linarith) hx1
      have h2 : 0 < x * (1 - x) := mul_pos (by linarith) (by linarith)
      exact div_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) h2.le
    · have h := h_one x (by simpa using hx1)
      rw [hr x, h.1, h.2]
      simp
  -- The bound with constant `1` at the exponent `β'`.
  have h_C : ∀ᶠ x : ℝ in atTop, C * x ^ (β - 1) ≤ x ^ (β' - 1) := by
    filter_upwards [(tendsto_rpow_atTop (by linarith : 0 < β' - β)).eventually_ge_atTop C,
      eventually_gt_atTop 0] with x hx hx0
    calc C * x ^ (β - 1) ≤ x ^ (β' - β) * x ^ (β - 1) :=
          mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _)
      _ = x ^ (β' - 1) := by rw [← Real.rpow_add hx0]; congr 1; ring
  have h_exp : ∀ᶠ v : ℝ in atTop, primeRemainder d q (Real.exp v) ≤ Real.exp ((β' - 1) * v) := by
    filter_upwards [Real.tendsto_exp_atTop.eventually (hR.and h_C)] with v hv
    rw [← Rd_eq_primeRemainder, mul_comm (β' - 1) v, Real.exp_mul]
    exact hv.1.trans hv.2
  -- Landau's lemma: no pole right of `β'`, so the residue at `ρ` vanishes.
  have h_landau : r ρ = 0 := h_polar.landau (by linarith) h_nonneg h_exp hβ'ρ
  have hρ0 : ρ ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hρ1' : ρ * (1 - ρ) ≠ 0 := by
    refine mul_ne_zero hρ0 (sub_ne_zero.2 fun h ↦ ?_)
    rw [← h] at hρ1
    simp at hρ1
  have hφ : (Nat.totient q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.totient_pos.2 (NeZero.pos q)).ne'
  rw [hr ρ, div_eq_zero_iff, div_eq_zero_iff] at h_landau
  rcases h_landau with (h | h) | h
  · exact_mod_cast sub_eq_zero.1 h
  · exact absurd h hφ
  · exact absurd h hρ1'

end Notation

/-! ## Part 4. Corollary `liuform`, for `Θ = 1/2`, case (P), `k = 0` -/

/-- **Hypothesis `(E_{1/2})` in case (P), with `k = 0`**, for one prime `d`: for every `ε > 0` there
are a set `X` and a number `x₀` with `R_d(x) ≤ x ^ (-1/2 + ε)` for every `x ∈ X`, and `X` meets every
interval `[y, y + y ^ (1/2)]` with `y ≥ x₀`. -/
def EHalfP (q : ℕ) [NeZero q] (d : ℕ) [Fact d.Prime] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (X : Set ℝ) (x₀ : ℝ), (∀ x ∈ X, Rd q d x ≤ x ^ (-1 / 2 + ε)) ∧
    ∀ y : ℝ, x₀ ≤ y → ∃ x ∈ X, y ≤ x ∧ x ≤ y + y ^ (1 / 2 : ℝ)

/-- **Corollary `liuform` of `a_short_proof.tex`, for `Θ = 1/2`, in case (P) with `k = 0`**, for a
modulus `q₀` divisible by `8` and the class of `d₀ ≡ 7 mod 8` (the paper: `q₀ = 18480`,
`d₀ = 9239`): if `(E_{1/2})` holds for every prime `d ≡ d₀ mod q₀`, then `Z` has no zero in
`re s > 1/2`. The proof is that of the Main Theorem: for a zero `ρ` choose `β ∈ (1/2, re ρ)` and a
prime `d` of the class with `Z_d` free of zeros in `re s ≥ β`, `|im s| ≤ |im ρ|` (the edition's
`exists_entireL_quadTwist_ne_zero`, in place of Proposition `anyq`); `(E_{1/2})` with
`ε = β - 1/2` and Lemma `lip` give `R_d(y) ≤ 2 y ^ (β - 1)` for all large `y`, and Proposition
`means` (i) gives `m(ρ) = m_d(ρ) = 0`. -/
theorem liuform_half {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ} (hd₀_mod : d₀ % 8 = 7)
    (hd₀_cop : d₀.Coprime q₀) (hE : ∀ d : Nat.Primes, (d : ℕ) ≡ d₀ [MOD q₀] → EHalfP q₀ d)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) : Z q₀ ρ ≠ 0 := by
  obtain ⟨β, hβ, hβρ'⟩ : ∃ β : ℝ, 1 / 2 < β ∧ β < min ρ.re 1 :=
    exists_between (lt_min hρ (by norm_num))
  have hβρ : β < ρ.re := hβρ'.trans_le (min_le_left _ _)
  have hβ1 : β < 1 := hβρ'.trans_le (min_le_right _ _)
  have h_mod (d : Nat.Primes) (hd : ((d : ℕ) : ZMod q₀) = d₀) : (d : ℕ) ≡ d₀ [MOD q₀] :=
    (ZMod.natCast_eq_natCast_iff d d₀ q₀).1 hd
  have h_class (d : Nat.Primes) (hd : ((d : ℕ) : ZMod q₀) = d₀) :
      (d : ℕ) % 8 = 7 ∧ q₀.Coprime d := by
    have h_mod_eight : (d : ℕ) % 8 = d₀ % 8 := (h_mod d hd).of_dvd hq₀
    exact ⟨h_mod_eight.trans hd₀_mod, Nat.Coprime.symm ((h_mod d hd).gcd_eq.trans hd₀_cop)⟩
  -- A prime `d` of the class whose `Z_d` has no zero in the box.
  obtain ⟨d, hd, h_twist⟩ : ∃ d : Nat.Primes, ((d : ℕ) : ZMod q₀) = d₀ ∧
      ∀ (χ : DirichletCharacter ℂ q₀) (s : ℂ),
        β ≤ s.re → |s.im| ≤ |ρ.im| → entireL (quadTwist χ d) s ≠ 0 :=
    exists_entireL_quadTwist_ne_zero |ρ.im| hβ ((ZMod.isUnit_iff_coprime d₀ q₀).2 hd₀_cop) h_class
  obtain ⟨hd_mod, hd_cop⟩ := h_class d hd
  have h_md (s : ℂ) (hs : β ≤ s.re) (hs_im : |s.im| ≤ |ρ.im|) : mZd q₀ d s = 0 := by
    rw [mZd_eq_sum]
    exact Finset.sum_eq_zero fun χ _ ↦
      (analyticOrderNatAt_entireL_eq_zero_iff (quadTwist χ d) s).2 (h_twist χ s hs hs_im)
  -- `(E_{1/2})` with `ε = β - 1/2`, and Lemma `lip`: `R_d(y) ≤ 2 y ^ (β - 1)` for large `y`.
  obtain ⟨X, x₀, hX, h_meets⟩ := hE d (h_mod d hd) (β - 1 / 2) (by linarith)
  have h_bound : ∀ᶠ y : ℝ in atTop, Rd q₀ d y ≤ 2 * y ^ (β - 1) := by
    filter_upwards [eventually_ge_atTop (max x₀ 1)] with y hy
    have hy1 : 1 ≤ y := le_of_max_le_right hy
    have hy_pos : 0 < y := one_pos.trans_le hy1
    obtain ⟨x, hxX, hyx, hxy⟩ := h_meets y (le_of_max_le_left hy)
    have hx_pos : 0 < x := hy_pos.trans_le hyx
    have hRx : Rd q₀ d x ≤ y ^ (β - 1) := by
      have h1 := hX x hxX
      rw [show (-1 / 2 + (β - 1 / 2) : ℝ) = β - 1 by ring] at h1
      exact h1.trans (Real.rpow_le_rpow_of_nonpos hy_pos hyx (by linarith))
    have h_lip := Rd_le_Rd_add_log q₀ d hy_pos hyx
    have h_sq : y ^ (-1 / 2 : ℝ) * y = y ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_add hy_pos (-1 / 2 : ℝ) 1
      rw [Real.rpow_one] at h
      rw [← h]
      norm_num
    have h_log : Real.log (x / y) ≤ y ^ (β - 1) := by
      have h1 : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
      have h2 : x / y ≤ 1 + y ^ (-1 / 2 : ℝ) := by
        rw [div_le_iff₀ hy_pos, add_mul, one_mul]
        linarith
      have h3 : y ^ (-1 / 2 : ℝ) ≤ y ^ (β - 1) :=
        Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
      linarith
    have h_log_nonneg : 0 ≤ Real.log (x / y) :=
      Real.log_nonneg ((le_div_iff₀ hy_pos).2 (by linarith))
    have hφ : (1 : ℝ) ≤ (Nat.totient q₀ : ℝ) :=
      Nat.one_le_cast.2 (Nat.totient_pos.2 (NeZero.pos q₀))
    have h_div : Real.log (x / y) / (Nat.totient q₀ : ℝ) ≤ Real.log (x / y) :=
      div_le_self h_log_nonneg hφ
    linarith
  -- Hypothesis (b) of Proposition `means`: `m_d = 0` on `(β, 1)`.
  have h_b (σ : ℝ) (hσ : β < σ) (_ : σ < 1) : mZd q₀ d σ ≤ mZ q₀ σ := by
    rw [h_md σ (by simpa using hσ.le) (by simp)]
    exact Nat.zero_le _
  have h_m : mZ q₀ ρ = 0 := by
    rw [means_i q₀ d hd_mod hd_cop (by linarith) h_bound h_b hβρ]
    exact h_md ρ hβρ.le le_rfl
  rw [mZ_eq_sum, Finset.sum_eq_zero_iff] at h_m
  rw [Z, Finset.prod_ne_zero_iff]
  exact fun χ _ ↦ (analyticOrderNatAt_entireL_eq_zero_iff χ ρ).1 (h_m χ (Finset.mem_univ χ))

/-- Corollary `liuform` for `q = 18480`, read for the `L` functions: if `(E_{1/2})` holds in case (P)
with `k = 0` for every prime `d ≡ 9239 mod 18480`, then `L(s, ψ) ≠ 0` for every Dirichlet character
`ψ` modulo `18480` and every `s ≠ 1` with `re s > 1/2` (the factors of `Z`). -/
theorem LFunction_ne_zero_of_EHalfP
    (hE : ∀ d : Nat.Primes, (d : ℕ) ≡ 9239 [MOD 18480] → EHalfP 18480 d)
    (ψ : DirichletCharacter ℂ 18480) (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    ψ.LFunction s ≠ 0 := by
  have hZ := liuform_half (q₀ := 18480) (d₀ := 9239) (by norm_num) (by norm_num) (by norm_num) hE hs
  rw [Z, Finset.prod_ne_zero_iff] at hZ
  have h := hZ ψ (Finset.mem_univ ψ)
  rw [entireL] at h
  split_ifs at h with hψ
  · subst hψ
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1] at h
    exact right_ne_zero_of_mul h
  · exact h

/-! ## Part 5. `c:robust` gives `(E_{1/2})`, and Corollary `c:RH` through `liuform_half` -/

/-- **From `c:robust` to `(E_{1/2})` in case (P)**, as in the proof of Corollary `c:RH`: given
(M♭) in the bare number form with `C > 0` for every `ε ∈ (0, 1/100)`, every prime
`d ≡ 9239 mod 18480` satisfies `(E_{1/2})` with `k = 0` and `X` the large integers
(`robust_paper_form` with `4 C² δ ≤ ε`). -/
theorem eHalfP_of_mflatNumbers {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlatNumbers ε C) (d : Nat.Primes)
    (hd : (d : ℕ) ≡ 9239 [MOD 18480]) : EHalfP 18480 d := by
  intro ε hε
  have hC2 : 0 < 4 * C ^ 2 := by positivity
  set δ : ℝ := min (1 / 200) (ε / (4 * C ^ 2)) with hδ_def
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hC2)
  have hδ_lt : δ < 1 / 100 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_ε : 4 * C ^ 2 * δ ≤ ε :=
    calc 4 * C ^ 2 * δ ≤ 4 * C ^ 2 * (ε / (4 * C ^ 2)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC2.le
      _ = ε := by field_simp
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 (robust_paper_form hd hδ_pos hC (h δ hδ_pos hδ_lt d hd))
  refine ⟨{x : ℝ | ∃ n : ℕ, max N 1 ≤ n ∧ x = n}, ((max N 1 : ℕ) : ℝ), ?_, ?_⟩
  · rintro x ⟨n, hn, rfl⟩
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (le_of_max_le_right hn)
    rw [Rd_eq_primeRemainder]
    exact (hN n (le_of_max_le_left hn)).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  · intro y hy
    have hy1 : (1 : ℝ) ≤ y := (Nat.one_le_cast.2 (le_max_right N 1)).trans hy
    refine ⟨(⌈y⌉₊ : ℝ), ⟨⌈y⌉₊, Nat.cast_le.1 (hy.trans (Nat.le_ceil y)), rfl⟩, Nat.le_ceil y, ?_⟩
    have h_ceil : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
    have h_one : (1 : ℝ) ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
    linarith

/-- **Corollary `c:RH` through the paper's statements**: given (M♭) in the bare number form with
`C > 0` for every `ε ∈ (0, 1/100)`, Mathlib's `RiemannHypothesis` holds. The route is `c:robust`
(`robust_paper_form`), `(E_{1/2})` in case (P) (`eHalfP_of_mflatNumbers`), Corollary `liuform`
(`liuform_half`, through Proposition `means` (i), `means_i`), and the passage from the principal
character to `ζ`. -/
theorem riemannHypothesis_of_mflatNumbers_via_means {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlatNumbers ε C) : RiemannHypothesis :=
  riemannHypothesis_of_zeta_ne_zero (zeta_ne_zero_of_LFunction_ne_zero
    (LFunction_ne_zero_of_EHalfP fun d hd ↦ eHalfP_of_mflatNumbers hC h d hd))

/-- `riemannHypothesis_of_mflatNumbers_via_means` with the hypothesis stated with the edition's
data. -/
theorem riemannHypothesis_of_mflat_via_means {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlat ε C) : RiemannHypothesis :=
  riemannHypothesis_of_mflatNumbers_via_means hC fun ε hε hε_lt ↦
    mflatNumbers_of_mflat (h ε hε hε_lt)

/-- **The Riemann Hypothesis**, as stated in Mathlib, along the paper's route (M) ⟹ (M♭) ⟹
`c:robust` ⟹ `(E_{1/2})` ⟹ Corollary `liuform` (through Proposition `means` (i)) ⟹ `c:RH`. -/
theorem riemannHypothesis_short_proof_via_means : RiemannHypothesis :=
  riemannHypothesis_of_mflat_via_means (C := 12) (by norm_num) fun _ hε hε_lt ↦
    mflat_of_edition hε hε_lt

/-- **Corollary `c:RH`, its main conclusion, through the paper's statements**: given (M♭) in the bare
number form with `C > 0` for every `ε ∈ (0, 1/100)`, no `L(s, ψ)`, `ψ` a Dirichlet character modulo
`18480`, vanishes in `re s > 1/2` (apart from the pole `s = 1` of the principal character). The
route is that of `riemannHypothesis_of_mflatNumbers_via_means`; at `s = 1` with `ψ ≠ 1` it is
Mathlib's `LFunction_apply_one_ne_zero`. -/
theorem LFunction_ne_zero_of_mflatNumbers_via_means {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlatNumbers ε C) (ψ : DirichletCharacter ℂ 18480)
    (s : ℂ) (hs : 1 / 2 < s.re) (hψs : ψ ≠ 1 ∨ s ≠ 1) : ψ.LFunction s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · exact DirichletCharacter.LFunction_apply_one_ne_zero (hψs.resolve_right fun h ↦ h rfl)
  · exact LFunction_ne_zero_of_EHalfP (fun d hd ↦ eHalfP_of_mflatNumbers hC h d hd) ψ s hs hs1

/-- `LFunction_ne_zero_of_mflatNumbers_via_means` with the hypothesis stated with the edition's
data. -/
theorem LFunction_ne_zero_of_mflat_via_means {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlat ε C) (ψ : DirichletCharacter ℂ 18480)
    (s : ℂ) (hs : 1 / 2 < s.re) (hψs : ψ ≠ 1 ∨ s ≠ 1) : ψ.LFunction s ≠ 0 :=
  LFunction_ne_zero_of_mflatNumbers_via_means hC
    (fun ε hε hε_lt ↦ mflatNumbers_of_mflat (h ε hε hε_lt)) ψ s hs hψs

/-- **Corollary `c:RH`, its main conclusion**, unconditionally relative to the edition: no
`L(s, ψ)`, `ψ` modulo `18480`, vanishes in `re s > 1/2` (apart from the pole of the principal
character), along the route (M) ⟹ (M♭) ⟹ `c:robust` ⟹ `(E_{1/2})` ⟹ Corollary `liuform`
(through Proposition `means` (i)). -/
theorem LFunction_ne_zero_short_proof_via_means (ψ : DirichletCharacter ℂ 18480) (s : ℂ)
    (hs : 1 / 2 < s.re) (hψs : ψ ≠ 1 ∨ s ≠ 1) : ψ.LFunction s ≠ 0 :=
  LFunction_ne_zero_of_mflat_via_means (C := 12) (by norm_num)
    (fun _ hε hε_lt ↦ mflat_of_edition hε hε_lt) ψ s hs hψs

end New.ShortProof.Bridge

#print axioms New.ShortProof.Bridge.mflat_of_edition
#print axioms New.ShortProof.Bridge.robust_paper_form
#print axioms New.ShortProof.Bridge.lamd_eq_lambdaKResidueClass
#print axioms New.ShortProof.Bridge.Z_eq_mul_prod_LFunction
#print axioms New.ShortProof.Bridge.Zd_eq_prod_LFunction
#print axioms New.ShortProof.Bridge.mZ_eq_sum
#print axioms New.ShortProof.Bridge.mZd_eq_sum
#print axioms New.ShortProof.Bridge.cd_eq_re_logDerivMean
#print axioms New.ShortProof.Bridge.Rd_eq_primeRemainder
#print axioms New.ShortProof.Bridge.Rd_le_Rd_add_log
#print axioms New.ShortProof.Bridge.means_i
#print axioms New.ShortProof.Bridge.liuform_half
#print axioms New.ShortProof.Bridge.LFunction_ne_zero_of_EHalfP
#print axioms New.ShortProof.Bridge.eHalfP_of_mflatNumbers
#print axioms New.ShortProof.Bridge.riemannHypothesis_of_mflatNumbers_via_means
#print axioms New.ShortProof.Bridge.riemannHypothesis_of_mflat_via_means
#print axioms New.ShortProof.Bridge.riemannHypothesis_short_proof_via_means
#print axioms New.ShortProof.Bridge.LFunction_ne_zero_of_mflatNumbers_via_means
#print axioms New.ShortProof.Bridge.LFunction_ne_zero_of_mflat_via_means
#print axioms New.ShortProof.Bridge.LFunction_ne_zero_short_proof_via_means
