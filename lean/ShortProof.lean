import New.Reduction.OneSidedBound

/-!
# Lean as part of "A Short Proof of the Riemann Hypothesis" (version 90.3)

This file formalises the deduction of the short paper on top of the formal edition of Alpöge and
Claude's proof (readable edition at commit 72fead1). It imports the edition's reduction and checks
the route (M) ⟹ (M♭) ⟹ `c:robust` ⟹ `c:RH`. The last step does not follow the paper's Theorem A
and Corollary `liuform`: it uses the edition's one sided criterion
`New.LFunction_ne_zero_of_primeRemainder_le` (Landau's lemma over the twists by `(·/d)`), which
plays the same role.

* `FlatNumbers d ε C x`: the paper's numbers at the integer `x` (`m`, `a`, `f`, `#Φ_a`, `#Φ_b`,
  `L = log b`, `log x₁`), their positivity, and the six clauses of (M♭), with nothing else.
  `MFlatNumbersAt d ε C` and `MFlatNumbers ε C` are (M♭) in this bare-number form.
* `MFlat ε C` (and `MFlatAt` per prime `d`): (M♭) stated with the edition's admissible data
  `New.Data`, for `q₀ = 18480` and every prime `d ≡ 9239 mod 18480`. `FlatAt.toFlatNumbers` and
  `mflatNumbers_of_mflat` forget the data down to the numbers. The edition's `Data` also forces
  `√x ≤ m ≤ 2 √x`, `m` a power of two and `(log b) ^ 100 ≤ x` (with more structure), which the
  bare-number form does not assume; the deduction runs on `FlatNumbers`, so it needs none of it.
* `mflat_of_edition`: (M) implies (M♭) with `C = 12`, from the edition's
  `eventually_exists_data_scales`, `star_inequality` and the data lemmas.
* `robust_paper_form`: Proposition `c:robust` in the paper's form,
  `R_{q₀}(x) ≤ x ^ (-1/2 + 4 C² ε)` for all large integers `x`.
* `primeRemainder_le_of_mflatNumbers`: `c:robust` in the form used by the criterion,
  `R_{q₀}(y) ≤ y ^ (-1/2 + ε)` for every `ε > 0` and all large real `y`, for one prime `d`.
* `LFunction_ne_zero_of_mflatNumbers`, `zeta_ne_zero_of_mflatNumbers`,
  `riemannHypothesis_of_mflatNumbers`: Corollary `c:RH` for every Dirichlet character modulo
  `18480`, for `ζ`, and Mathlib's `RiemannHypothesis`; the versions `..._of_mflat` take the
  hypothesis with the edition's data.
* `LFunction_ne_zero_short_proof`, `riemannZeta_ne_zero_right_of_half` and
  `riemannHypothesis_short_proof`: the unconditional statements, combining the two.

Notation of the paper and the edition's names (see `New.Reduction.OneSidedBound`):
* `R_q(y) = primeRemainder d q y = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q`, with
  `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1 mod q` and `0` otherwise. The paper's `R_{q₀}` is
  `primeRemainder d 18480`, and the paper's `R_1` (modulus `1`) is `primeRemainder d 1`.
* For admissible data `D : Data P`: `x = D.x`, `x₁ = D.x₁ = exp D.logX₁`, `b = D.b`,
  `L = log b = D.logB`, `log x₁ = D.logX₁`, `a = x b = D.a`, `m = D.m` (the number of theta lifts),
  `f = D.f` (the number of infinite places of the CM field `D.E`), `Φ_a = D.aPlaces`,
  `Φ_b = D.bPlaces`.
-/

open Filter Finset Real

namespace New.ShortProof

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

/-- `robust_paper_form` with the hypothesis stated with the edition's data. -/
theorem robust_paper_form_of_mflat {d : ℕ} [hd : Fact d.Prime] {hmod : d ≡ 9239 [MOD 18480]}
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) (h : MFlatAt d hd.out hmod ε C) :
    ∀ᶠ x : ℕ in atTop, primeRemainder d 18480 x ≤ (x : ℝ) ^ (-1 / 2 + 4 * C ^ 2 * ε) :=
  robust_paper_form hmod hε hC (mflatNumbersAt_of_mflatAt h)

/-- **Proposition `c:robust`** in the form used by the criterion, on the paper's numbers: if
`C > 0` and (M♭) holds in the bare-number form with `C` for the prime `d ≡ 9239 mod 18480` and every
`ε ∈ (0, 1/100)`, then for every `ε > 0`, `R_{18480}(y) ≤ y ^ (-1/2 + ε)` for all large real `y`.
The passage from integers to reals is the edition's (`primeRemainder_sub_primeRemainder_floor_le`,
`natFloor_rpow_le_two_mul_rpow`), as in `eventually_primeRemainder_le_rpow`. -/
theorem primeRemainder_le_of_mflatNumbers {C : ℝ} (hC : 0 < C) (d : ℕ) [Fact d.Prime]
    (hmod : d ≡ 9239 [MOD 18480]) (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlatNumbersAt d ε C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder d 18480 y ≤ y ^ (-1 / 2 + ε) := by
  set K : ℝ := 3 * (C * C) + 1 with hK_def
  have hK_pos : 0 < K := by positivity
  -- Choose `δ ∈ (0, 1/100)` with `K δ ≤ ε` and `K δ ≤ 1/2`.
  obtain ⟨δ, hδ, hδ_lt, hδε, hδ_half⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 100 ∧ K * δ ≤ ε ∧ K * δ ≤ 1 / 2 := by
    have hmin_pos : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    refine ⟨min (1 / 200) (min ε (1 / 2) / K), lt_min (by norm_num) (div_pos hmin_pos hK_pos),
      (min_le_left _ _).trans_lt (by norm_num), ?_, ?_⟩
    · calc K * min (1 / 200) (min ε (1 / 2) / K) ≤ K * (min ε (1 / 2) / K) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
        _ = min ε (1 / 2) := by field_simp
        _ ≤ ε := min_le_left _ _
    · calc K * min (1 / 200) (min ε (1 / 2) / K) ≤ K * (min ε (1 / 2) / K) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
        _ = min ε (1 / 2) := by field_simp
        _ ≤ 1 / 2 := min_le_right _ _
  set Cst : ℝ := ((18480 : ℕ).totient : ℝ) + 2 with hCst_def
  set t : ℝ := -1 / 2 + 3 * (C * C * δ) with ht_def
  have hKδ : K * δ = 3 * (C * C * δ) + δ := by rw [hK_def]; ring
  have hCCδ : 0 ≤ C * C * δ := by positivity
  have ht_ge : -1 ≤ t := by rw [ht_def]; linarith
  have ht_le : t ≤ 0 := by rw [ht_def]; linarith
  have h_nat := eventually_primeRemainder_natCast_le_of_flatNumbers hmod hδ hC (h δ hδ hδ_lt)
  have h_floor : ∀ᶠ y : ℝ in atTop, primeRemainder d 18480 ⌊y⌋₊ ≤ Cst * (⌊y⌋₊ : ℝ) ^ t :=
    tendsto_nat_floor_atTop.eventually h_nat
  have h_large : ∀ᶠ y : ℝ in atTop, 2 * Cst + 26 ≤ y ^ δ :=
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (2 * Cst + 26)
  filter_upwards [h_floor, h_large, eventually_ge_atTop 2] with y hy_floor hy_large hy
  have hy_one : 1 ≤ y := one_le_two.trans hy
  have hy_pos : 0 < y := one_pos.trans_le hy_one
  have hCst : 0 ≤ Cst := by rw [hCst_def]; positivity
  calc primeRemainder d 18480 y
      ≤ primeRemainder d 18480 ⌊y⌋₊ + 26 / y :=
        sub_le_iff_le_add'.1 (primeRemainder_sub_primeRemainder_floor_le hy)
    _ ≤ Cst * (⌊y⌋₊ : ℝ) ^ t + 26 * y ^ (-1 : ℝ) := by
        grw [hy_floor, rpow_neg_one, div_eq_mul_inv]
    _ ≤ Cst * (2 * y ^ t) + 26 * y ^ t := by
        gcongr
        exact natFloor_rpow_le_two_mul_rpow hy ht_ge ht_le
    _ = (2 * Cst + 26) * y ^ t := by ring
    _ ≤ y ^ δ * y ^ t := by gcongr
    _ = y ^ (δ + t) := (rpow_add hy_pos δ t).symm
    _ ≤ y ^ (-1 / 2 + ε) := rpow_le_rpow_of_exponent_le hy_one (by rw [ht_def]; linarith)

/-- `primeRemainder_le_of_mflatNumbers` with the hypothesis stated with the edition's data, for the
given prime `d` only. -/
theorem primeRemainder_le_of_mflat {C : ℝ} (hC : 0 < C) (d : ℕ) [hd_fact : Fact d.Prime]
    (hmod : d ≡ 9239 [MOD 18480])
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlatAt d hd_fact.out hmod ε C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder d 18480 y ≤ y ^ (-1 / 2 + ε) :=
  primeRemainder_le_of_mflatNumbers hC d hmod
    (fun ε' hε' hε'_lt ↦ mflatNumbersAt_of_mflatAt (h ε' hε' hε'_lt)) hε

/-! ### Corollary `c:RH` -/

/-- **Corollary `c:RH`**: given (M♭) in the bare-number form with `C > 0` for every
`ε ∈ (0, 1/100)`, `L(s, ψ) ≠ 0` for every Dirichlet character `ψ` modulo `18480` and every `s ≠ 1`
with `re s > 1/2`. This is the edition's one sided criterion
`New.LFunction_ne_zero_of_primeRemainder_le` (Landau's lemma over the twists by `(·/d)`), with
`q₀ = 18480` and `d₀ = 9239`, fed with `primeRemainder_le_of_mflatNumbers`; the paper reaches the
same conclusion through its Theorem A and Corollary `liuform`. -/
theorem LFunction_ne_zero_of_mflatNumbers {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlatNumbers ε C) (ψ : DirichletCharacter ℂ 18480)
    (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : ψ.LFunction s ≠ 0 := by
  obtain ⟨β, hβ, hβs⟩ : ∃ β : ℝ, 1 / 2 < β ∧ β < s.re := exists_between hs
  have h_bound (d : Nat.Primes) (hd : (d : ℕ) ≡ 9239 [MOD 18480]) :
      ∀ᶠ x : ℝ in atTop, primeRemainder d 18480 x ≤ x ^ (β - 1) := by
    have h_exp : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
    rw [h_exp]
    exact primeRemainder_le_of_mflatNumbers hC d hd
      (fun ε hε hε_lt ↦ h ε hε hε_lt d hd) (sub_pos.2 hβ)
  exact LFunction_ne_zero_of_primeRemainder_le (q₀ := 18480) (d₀ := 9239) (by norm_num)
    (by norm_num) (by norm_num) hβ h_bound ψ hs1 hβs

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

/-- **Corollary `c:RH`, for `ζ`**: given (M♭) in the bare-number form with `C > 0` for every
`ε ∈ (0, 1/100)`, `ζ(s) ≠ 0` for `re s > 1/2` (with `s ≠ 1`). -/
theorem zeta_ne_zero_of_mflatNumbers {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlatNumbers ε C) (s : ℂ) (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_LFunction_ne_zero (LFunction_ne_zero_of_mflatNumbers hC h) s hs hs1

/-- **Corollary `c:RH`**, "in particular the Riemann Hypothesis holds": given (M♭) in the
bare-number form with `C > 0` for every `ε ∈ (0, 1/100)`, Mathlib's `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_mflatNumbers {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlatNumbers ε C) : RiemannHypothesis :=
  riemannHypothesis_of_zeta_ne_zero (zeta_ne_zero_of_mflatNumbers hC h)

/-- `LFunction_ne_zero_of_mflatNumbers` with the hypothesis stated with the edition's data. -/
theorem LFunction_ne_zero_of_mflat {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlat ε C) (ψ : DirichletCharacter ℂ 18480) (s : ℂ)
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : ψ.LFunction s ≠ 0 :=
  LFunction_ne_zero_of_mflatNumbers hC (fun ε hε hε_lt ↦ mflatNumbers_of_mflat (h ε hε hε_lt)) ψ s
    hs hs1

/-- `zeta_ne_zero_of_mflatNumbers` with the hypothesis stated with the edition's data. -/
theorem zeta_ne_zero_of_mflat {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlat ε C) (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_LFunction_ne_zero (LFunction_ne_zero_of_mflat hC h) s hs hs1

/-- `riemannHypothesis_of_mflatNumbers` with the hypothesis stated with the edition's data. -/
theorem riemannHypothesis_of_mflat {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → MFlat ε C) : RiemannHypothesis :=
  riemannHypothesis_of_zeta_ne_zero (zeta_ne_zero_of_mflat hC h)

/-! ### The unconditional statements -/

/-- `L(s, ψ) ≠ 0` for every Dirichlet character `ψ` modulo `18480` and every `s ≠ 1` with
`re s > 1/2`: (M) implies (M♭) with `C = 12` (`mflat_of_edition`), and (M♭) gives the
non-vanishing (`LFunction_ne_zero_of_mflat`). -/
theorem LFunction_ne_zero_short_proof (ψ : DirichletCharacter ℂ 18480) (s : ℂ)
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : ψ.LFunction s ≠ 0 :=
  LFunction_ne_zero_of_mflat (by norm_num) (fun _ hε hε_lt ↦ mflat_of_edition hε hε_lt) ψ s hs hs1

/-- `ζ(s) ≠ 0` for `re s > 1/2`, `s ≠ 1`: (M) implies (M♭) with `C = 12`
(`mflat_of_edition`), and (M♭) gives the non-vanishing (`zeta_ne_zero_of_mflat`). -/
theorem riemannZeta_ne_zero_right_of_half (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_mflat (by norm_num) (fun _ hε hε_lt ↦ mflat_of_edition hε hε_lt) s hs hs1

/-- **The Riemann Hypothesis**, as stated in Mathlib, through the paper's route (M) ⟹ (M♭) ⟹
`c:robust` ⟹ `c:RH` (the last step by the edition's one sided criterion). -/
theorem riemannHypothesis_short_proof : RiemannHypothesis :=
  riemannHypothesis_of_mflat (by norm_num) fun _ hε hε_lt ↦ mflat_of_edition hε hε_lt

end New.ShortProof

#print axioms New.ShortProof.FlatAt.toFlatNumbers
#print axioms New.ShortProof.mflatNumbers_of_mflat
#print axioms New.ShortProof.mflat_of_edition
#print axioms New.ShortProof.robust_paper_form
#print axioms New.ShortProof.robust_paper_form_of_mflat
#print axioms New.ShortProof.primeRemainder_le_of_mflatNumbers
#print axioms New.ShortProof.primeRemainder_le_of_mflat
#print axioms New.ShortProof.LFunction_ne_zero_of_mflatNumbers
#print axioms New.ShortProof.zeta_ne_zero_of_mflatNumbers
#print axioms New.ShortProof.riemannHypothesis_of_mflatNumbers
#print axioms New.ShortProof.LFunction_ne_zero_of_mflat
#print axioms New.ShortProof.zeta_ne_zero_of_mflat
#print axioms New.ShortProof.riemannHypothesis_of_mflat
#print axioms New.ShortProof.LFunction_ne_zero_short_proof
#print axioms New.ShortProof.riemannZeta_ne_zero_right_of_half
#print axioms New.ShortProof.riemannHypothesis_short_proof
