import New.Reduction.Zeros.PrimeError

/-! Development file for Part 0b of `Bridge.lean` (Lemma `rand` (iii), (iv)); compiled on its own. -/

/-! ## Part 0b. Lemma `rand` (iii), (iv): the transform of `R_d` and its residues, from Mathlib

The statement `Rand.isPolar_primeRemainder` is, word for word, that of the edition's
`New.isPolar_primeRemainder` (`New/Reduction/Zeros/PrimeError.lean`, line 414). The proof follows
the edition's route and uses only Mathlib lemmas and the edition's *definitions* (`entireL`,
`quadTwist`, `chiK`, `lambdaKResidueClass`, `lambdaKSum`, `logDerivMean`, `primeRemainder`,
`IsPolar`): `-L'/L(s, χ)` is the Dirichlet series of `χ Λ` on `re s > 1`
(`LSeries_twist_vonMangoldt_eq`), orthogonality of the characters mod `q` writes the Dirichlet series
of `λ_d` through these, partial summation (`LSeries_eq_mul_integral'`) and `t = e^v` give the
transform of `R_d`, which is `(G(s)/s - c_d)/(s - 1)`, meromorphic on `ℂ`; `L(s, χ) ≠ 0` on
`re s ≥ 1` (`LFunction_ne_zero_of_one_le_re`) makes `G` analytic there, the reality of `G(1)`
(identity theorem) removes the pole at `1`, and the residues of `L'/L` are the orders of the zeros
(`analyticOrderAt`). -/

noncomputable section

namespace New.ShortProof.Rand

section EntireL

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric
  ProbabilityTheory Nat Topology Real

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

lemma chiK_eq_legendre (n : ℕ) : chiK d n = legendreSym d n := by simp [chiK, legendreSym]

/-- The twist `ψ χ_K` takes the value `ψ(n) (n/d)` at an integer `n`. -/
lemma twist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n := by
  rw [show (legendreSym d n : ℂ) = (chiK d).ringHomComp (algebraMap ℤ ℂ) n from rfl]
  by_cases h_cop : IsCoprime n (N * d : ℕ)
  · rw [quadTwist, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h_cop,
      changeLevel_eq_cast_of_dvd' _ _ h_cop]
  · rw [(apply_eq_zero_iff (quadTwist χ d) n).2 h_cop, zero_eq_mul, apply_eq_zero_iff,
      apply_eq_zero_iff]
    rwa [Nat.cast_mul, IsCoprime.mul_right_iff, not_and_or] at h_cop

/-- For an odd prime `d` prime to `N`, the twist `ψ χ_K` is not principal. -/
lemma twist_ne_one (hd : d ≠ 2) (hN : N.Coprime d) : quadTwist χ d ≠ 1 := by
  intro h_one
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, (hn_N : n ≡ 1 [MOD N]), (hn_d : n ≡ a.val [MOD d])⟩ := chineseRemainder hN 1 a.val
  have hn_one : (n : ZMod N) = 1 := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_N
  have hn_a : (n : ZMod d) = a := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_d
  have h_val : quadTwist χ d n = -1 := by
    simpa [hn_one, legendreSym, hn_a, ha] using twist_apply χ d n
  have h_sq : quadTwist χ d n * quadTwist χ d n = quadTwist χ d n := by
    simp [← MulChar.mul_apply, h_one]
  norm_num [h_val] at h_sq

variable {E : ℝ → ℝ} {s : ℂ}

lemma laplace_integrableOn {C : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ E v * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  calc
    ‖E v * cexp ((1 - s) * v)‖ = |E v| * ((1 - s.re) * v).exp := by simp [norm_exp]
    _ ≤ C * v.exp * ((1 - s.re) * v).exp := by grw [hE_growth v hv.le]
    _ = C * ((2 - s.re) * v).exp := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- For `re s > 0`, `∫₀^∞ t^k e^{-st} dt = k!/s^(k+1)`. -/
lemma laplace_pow_eq (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hs_neg : (-s).re < 0 := neg_neg_of_pos hs
  have h_int : (-s).re ∈ interior (integrableExpSet id μ) :=
    interior_maximal (fun a ha ↦ integrableOn_exp_mul_Ioi ha 0) isOpen_Iio hs_neg
  have h_eq : EqOn (complexMGF id μ) (fun z ↦ -z⁻¹) {z | z.re < 0} :=
    fun z hz ↦ (integral_exp_mul_complex_Ioi hz 0).trans (by simp [neg_div])
  rw [show ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = iteratedDeriv k (complexMGF id μ) (-s)
      from (iteratedDeriv_complexMGF h_int k).symm,
    h_eq.iteratedDeriv_of_isOpen (isOpen_re_lt 0) k hs_neg]
  simp [iteratedDeriv_eq_iterate, zpow_sub₀ (neg_ne_zero.2 (ne_zero_of_re_pos hs)), neg_pow s,
    field, pow_succ]

variable [NeZero N]

lemma entireL_differentiable : Differentiable ℂ (entireL χ) := by
  rw [entireL]
  split_ifs with hχ
  exacts [differentiable_LFunctionTrivChar₁ N, differentiable_LFunction hχ]

lemma entireL_analyticAt (s : ℂ) : AnalyticAt ℂ (entireL χ) s :=
  (entireL_differentiable χ).analyticAt s

/-- `entireL χ` (`L(s, χ)`, times `s - 1` for `χ = 1`) has no zero in `re s ≥ 1`. -/
lemma entireL_ne_zero_of_re (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]
  split_ifs with hχ
  · obtain rfl | hs_ne := eq_or_ne s 1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne hs_ne]
      exact mul_ne_zero (sub_ne_zero.2 hs_ne) (LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne) hs)
  · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

lemma logDeriv_entireL_analyticAt (hs : 1 ≤ s.re) : AnalyticAt ℂ (logDeriv (entireL χ)) s :=
  (entireL_analyticAt χ s).deriv.div (entireL_analyticAt χ s) (entireL_ne_zero_of_re χ hs)

lemma logDeriv_entireL_meromorphicAt (x : ℂ) : MeromorphicAt (logDeriv (entireL χ)) x :=
  (entireL_analyticAt χ x).deriv.meromorphicAt.div (entireL_analyticAt χ x).meromorphicAt

/-- For `re s > 1`, `∑ χ(n) Λ(n) n^{-s} = [χ = 1]/(s - 1) - (entireL χ)'/(entireL χ)(s)`. -/
lemma entireL_LSeriesHasSum (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * Λ n) s
      ((if χ = 1 then 1 else 0) / (s - 1) - logDeriv (entireL χ) s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  have hs_ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  have h_series : LSeries (fun n : ℕ ↦ χ n * Λ n) s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  have hL_ne : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inr hs_ne) hs.le
  rw [h_series, entireL, logDeriv_apply]
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [ite_eq_left rfl, ite_eq_left rfl, deriv_LFunctionTrivChar₁_apply_of_ne_one N hs_ne,
      LFunctionTrivChar₁, Function.update_of_ne hs_ne, LFunctionTrivChar]
    field_simp [sub_ne_zero.2 hs_ne]
    ring
  · simp [hχ, neg_div]

lemma residue_zero_of_continuousAt {f : ℂ → ℂ} (hf : ContinuousAt f s) :
    Tendsto (fun z : ℂ ↦ (z - s) * f z) (𝓝[≠] s) (𝓝 0) := by
  simpa using ((tendsto_id.sub_const s).mul hf).mono_left nhdsWithin_le_nhds

lemma entireL_analyticOrderAt_ne_top (s : ℂ) : analyticOrderAt (entireL χ) s ≠ ⊤ := by
  intro h_top
  have h_on : AnalyticOnNhd ℂ (entireL χ) univ := fun z _ ↦ entireL_analyticAt χ z
  have h_zero : ∀ z, entireL χ z = 0 := fun z ↦ by
    have h_ev : entireL χ =ᶠ[𝓝 s] 0 := analyticOrderAt_eq_top.1 h_top
    exact h_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ s) h_ev (mem_univ z)
  exact entireL_ne_zero_of_re χ (s := 1) (by simp) (h_zero 1)

lemma entireL_orderNat_eq_zero_iff (s : ℂ) :
    analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0 := by
  rw [← (entireL_analyticAt χ s).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (entireL_analyticOrderAt_ne_top χ s), Nat.cast_eq_zero]

/-- The residue of `(entireL χ)'/(entireL χ)` at `s` is the order of `entireL χ` at `s`. -/
lemma entireL_residue_logDeriv (s : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt (entireL χ) s : ℂ)) := by
  set n : ℕ := analyticOrderNatAt (entireL χ) s
  obtain ⟨g, hg, hg_ne, h_eq⟩ :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧ entireL χ =ᶠ[𝓝 s] fun z ↦ (z - s) ^ n • g z :=
    (entireL_analyticAt χ s).analyticOrderAt_ne_top.1 (entireL_analyticOrderAt_ne_top χ s)
  have h_lim : Tendsto (fun z : ℂ ↦ n + (z - s) * logDeriv g z) (𝓝[≠] s) (𝓝 (n : ℂ)) := by
    have h_cont : ContinuousAt (logDeriv g) s := (hg.deriv.div hg hg_ne).continuousAt
    simpa using (residue_zero_of_continuousAt h_cont).const_add (n : ℂ)
  refine h_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds h_eq.deriv, nhdsWithin_le_nhds h_eq,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg_ne),
    nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin]
    with z hz_deriv hz hgz hg_an (hzs : z ≠ s)
  symm
  calc
    (z - s) * logDeriv (entireL χ) z = (z - s) * logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z := by
      simp only [logDeriv_apply, hz, hz_deriv, smul_eq_mul]
    _ = (z - s) * (n / (z - s) + logDeriv g z) := by
      have h_mul : logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z =
          logDeriv (fun w : ℂ ↦ (w - s) ^ n) z + logDeriv g z :=
        logDeriv_mul z (pow_ne_zero n (sub_ne_zero.2 hzs)) hgz (by fun_prop) hg_an.differentiableAt
      rw [h_mul, logDeriv_fun_pow (by fun_prop)]
      simp [logDeriv_apply, div_eq_mul_inv]
    _ = n + (z - s) * logDeriv g z := by field_simp [sub_ne_zero.2 hzs]

end EntireL

section Remainder

open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real Topology
  vonMangoldt

variable {d : ℕ} [Fact d.Prime] {q : ℕ}

lemma one_sub_chiK_mem (n : ℕ) : 1 - (chiK d n : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
  obtain h_val | h_val | h_val :
      legendreSym d n = 0 ∨ legendreSym d n = 1 ∨ legendreSym d n = -1 :=
    quadraticChar_isQuadratic (ZMod d) ((n : ℤ) : ZMod d) <;>
    norm_num [chiK_eq_legendre, h_val]

lemma lam_nonneg (n : ℕ) : 0 ≤ lambdaKResidueClass d q n :=
  mul_nonneg (residueClass_nonneg 1 n) (one_sub_chiK_mem n).1

lemma lam_le_two_mul (n : ℕ) : lambdaKResidueClass d q n ≤ 2 * n := by
  obtain ⟨h_chi_nonneg, h_chi_le⟩ := one_sub_chiK_mem (d := d) n
  have h1 : lambdaKResidueClass d q n ≤ 2 * vonMangoldt n := by
    rw [lambdaKResidueClass, mul_comm 2]
    exact mul_le_mul (residueClass_le 1 n) h_chi_le h_chi_nonneg vonMangoldt_nonneg
  calc
    lambdaKResidueClass d q n ≤ 2 * vonMangoldt n := h1
    _ ≤ 2 * Real.log n := mul_le_mul_of_nonneg_left vonMangoldt_le_log zero_le_two
    _ ≤ 2 * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) zero_le_two

lemma lamSum_abs_le (r : ℕ) (v : ℝ) : |lambdaKSum d q r (rexp v)| ≤ 2 * rexp v := by
  have h_term (n : ℕ) (hn : n ∈ Icc 1 ⌊rexp v⌋₊) :
      |lambdaKResidueClass d q n / n * n ^ r| ≤ 2 * rexp v ^ r := by
    have hn_le : (n : ℝ) ≤ rexp v := (le_floor_iff (exp_nonneg v)).1 (mem_Icc.1 hn).2
    have h_div : lambdaKResidueClass d q n / n ≤ 2 :=
      div_le_of_le_mul₀ n.cast_nonneg zero_le_two (lam_le_two_mul (d := d) (q := q) n)
    rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg (lam_nonneg (d := d) (q := q) n)]
    gcongr
  rw [lambdaKSum, abs_div, abs_pow, Real.abs_exp, div_le_iff₀ (by positivity), mul_assoc,
    mul_left_comm]
  calc |∑ n ∈ Icc 1 ⌊rexp v⌋₊, lambdaKResidueClass d q n / n * n ^ r|
      ≤ ∑ _n ∈ Icc 1 ⌊rexp v⌋₊, 2 * rexp v ^ r :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum h_term)
    _ = ⌊rexp v⌋₊ * (2 * rexp v ^ r) := by simp
    _ ≤ rexp v * (2 * rexp v ^ r) :=
      mul_le_mul_of_nonneg_right (floor_le (exp_nonneg v)) (by positivity)

variable [NeZero q]

lemma logDerivMean_eq (s : ℂ) : logDerivMean d q s =
    ((∑ ψ : DirichletCharacter ℂ q,
      (logDeriv (entireL (quadTwist ψ d)) s - logDeriv (entireL ψ) s)) - 1) / φ q := rfl

lemma totient_ne_zero' : (φ q : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.totient_pos.2 (NeZero.pos q)).ne'

/-- `G_q = logDerivMean d q` is analytic in `re s ≥ 1`. -/
lemma logDerivMean_analyticAt {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (logDerivMean d q) s := by
  have h_sum : AnalyticAt ℂ (∑ ψ : DirichletCharacter ℂ q, fun z : ℂ ↦
      logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z) s :=
    Finset.sum_induction _ (fun g : ℂ → ℂ ↦ AnalyticAt ℂ g s) (fun _ _ ha hb ↦ ha.add hb)
      analyticAt_const fun ψ _ ↦
        (logDeriv_entireL_analyticAt _ hs).sub (logDeriv_entireL_analyticAt _ hs)
  have h_eq : logDerivMean d q = fun z ↦ ((∑ ψ : DirichletCharacter ℂ q, fun z : ℂ ↦
      logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z) z - 1) / φ q := by
    funext z
    rw [logDerivMean_eq, Finset.sum_apply]
  rw [h_eq]
  exact (h_sum.sub analyticAt_const).div analyticAt_const totient_ne_zero'

lemma logDerivMean_meromorphicAt (x : ℂ) : MeromorphicAt (logDerivMean d q) x := by
  have h_sum : MeromorphicAt (∑ ψ : DirichletCharacter ℂ q, fun z : ℂ ↦
      logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z) x :=
    Finset.sum_induction _ (fun g : ℂ → ℂ ↦ MeromorphicAt g x) (fun _ _ ha hb ↦ ha.add hb)
      (MeromorphicAt.const 0 x) fun ψ _ ↦
        (logDeriv_entireL_meromorphicAt _ x).sub (logDeriv_entireL_meromorphicAt _ x)
  have h_eq : logDerivMean d q = fun z ↦ ((∑ ψ : DirichletCharacter ℂ q, fun z : ℂ ↦
      logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z) z - 1) / φ q := by
    funext z
    rw [logDerivMean_eq, Finset.sum_apply]
  rw [h_eq]
  exact (h_sum.sub (MeromorphicAt.const 1 x)).div (MeromorphicAt.const _ x)

/-- `|R_q(e^v)| ≤ (|re G_q(1)| + 5) e^v` for `v ≥ 0`. -/
lemma primeRemainder_abs_le {v : ℝ} (hv : 0 ≤ v) :
    |primeRemainder d q (rexp v)| ≤ (|re (logDerivMean d q 1)| + 5) * rexp v := by
  have h_log : |v / φ q| ≤ rexp v := by
    rw [abs_of_nonneg (by positivity)]
    linarith [div_le_self hv (mod_cast NeZero.one_le : (1 : ℝ) ≤ φ q), add_one_le_exp v]
  set c : ℝ := re (logDerivMean d q 1) with hc
  calc
    |primeRemainder d q (rexp v)|
        ≤ |lambdaKSum d q 0 (rexp v)| + |lambdaKSum d q 1 (rexp v)| + |v / φ q| + |c| := by
      grw [primeRemainder, Real.log_exp, ← hc, abs_sub, abs_sub, abs_sub]
    _ ≤ 2 * rexp v + 2 * rexp v + rexp v + |c| * rexp v := by
      gcongr
      exacts [lamSum_abs_le 0 v, lamSum_abs_le 1 v,
        le_mul_of_one_le_right (abs_nonneg c) (one_le_exp hv)]
    _ = (|c| + 5) * rexp v := by ring

omit [NeZero q] in
/-- Partial summation: `∑ λ(n) n^{-s} = (s + r - 1) ∫₀^∞ lambdaKSum r (e^v) e^{(1-s)v} dv`. -/
lemma lam_LSeries_eq_laplace {s : ℂ} (hs : 2 < s.re) (r : ℕ) :
    LSeries (fun n : ℕ ↦ lambdaKResidueClass d q n) s =
      (s + r - 1) *
        ∫ v : ℝ in Set.Ioi 0, lambdaKSum d q r (rexp v) * Complex.exp ((1 - s) * v) := by
  let f (n : ℕ) : ℂ := lambdaKResidueClass d q n / n * n ^ r
  have h_sum : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 + r : ℝ) := by
    refine .of_bound 2 ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := mod_cast hn
    have h_bound := lamSum_abs_le (d := d) (q := q) r (Real.log n)
    rw [Real.exp_log hn_pos] at h_bound
    simpa [f, abs_of_nonneg, lam_nonneg, lambdaKSum, hn, div_le_iff₀, abs_div,
      rpow_add, field] using h_bound
  have h_re : 1 + (r : ℝ) < (s + r - 1).re := by
    linarith [show (s + r - 1).re = s.re + r - 1 by simp]
  have h_subst (v : ℝ) :
      rexp v • ((∑ k ∈ Icc 1 ⌊rexp v⌋₊, f k) * (rexp v : ℂ) ^ (-(s + r - 1 + 1))) =
        lambdaKSum d q r (rexp v) * cexp ((1 - s) * v) := by
    simp [f, lambdaKSum, field, cpow_add, cpow_neg, sub_mul, Complex.exp_sub, cpow_def _ s,
      Complex.log_exp, mul_comm s, le_of_lt, pi_pos]
  calc
    LSeries (fun n : ℕ ↦ lambdaKResidueClass d q n) s = LSeries f (s + r - 1) := by
      refine tsum_congr fun n ↦ ?_
      obtain rfl | hn := eq_or_ne n 0 <;> simp [f, cpow_sub, cpow_add, field, *]
    _ = (s + r - 1) * ∫ t in .Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + r - 1 + 1)) :=
      LSeries_eq_mul_integral' f (by positivity) h_re h_sum
    _ = (s + r - 1) * ∫ v : ℝ in .Ioi 0, lambdaKSum d q r (rexp v) * cexp ((1 - s) * v) := by
      simp only [← Real.exp_zero, ← integral_comp_exp_Ioi, h_subst]

/-- Orthogonality: for odd `d` prime to `q` and `re s > 1`,
`∑ λ(n) n^{-s} = s / (φ(q) (s - 1)) + G_q(s)`. -/
lemma lam_LSeries_eq_logDerivMean (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ lambdaKResidueClass d q n) s =
      s / (φ q * (s - 1)) + logDerivMean d q s := by
  let a (ψ : DirichletCharacter ℂ q) : ℕ → ℂ :=
    (fun n : ℕ ↦ ψ n * vonMangoldt n) - fun n : ℕ ↦ quadTwist ψ d n * vonMangoldt n
  have h_orth (n : ℕ) :
      (lambdaKResidueClass d q n : ℂ) = ((φ q : ℂ)⁻¹ • ∑ ψ : DirichletCharacter ℂ q, a ψ) n := by
    have h_twist (ψ : DirichletCharacter ℂ q) : quadTwist ψ d n = ψ n * legendreSym d n :=
      mod_cast twist_apply ψ d n
    simp [a, lambdaKResidueClass, chiK_eq_legendre, residueClass_apply, h_twist, ← sum_mul,
      field]
  let D (ψ : DirichletCharacter ℂ q) : ℂ :=
    logDeriv (entireL (quadTwist ψ d)) s - logDeriv (entireL ψ) s
  have h_series (ψ : DirichletCharacter ℂ q) :
      LSeriesHasSum (a ψ) s ((if ψ = 1 then 1 else 0) / (s - 1) + D ψ) := by
    convert (entireL_LSeriesHasSum ψ hs).sub (entireL_LSeriesHasSum (quadTwist ψ d) hs)
    rw [ite_eq_right (twist_ne_one ψ d hd h_cop)]
    ring
  have h_total : LSeriesHasSum (∑ ψ : DirichletCharacter ℂ q, a ψ) s (1 / (s - 1) + ∑ ψ, D ψ) := by
    simpa [sum_add_distrib, ite_div] using LSeriesHasSum.sum (S := univ) fun ψ _ ↦ h_series ψ
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs.ne')
  rw [LSeries_congr (fun _ ↦ h_orth _), (h_total.smul (φ q : ℂ)⁻¹).LSeries_eq, logDerivMean]
  field

/-- For odd `d` prime to `q` and `re s > 2`, the transform of `v ↦ R_q(e^v)` is
`(G_q(s)/s - re G_q(1))/(s - 1)`. -/
lemma primeRemainder_laplace (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ} (hs : 2 < s.re) :
    ∫ v : ℝ in Set.Ioi 0, primeRemainder d q (Real.exp v) * Complex.exp ((1 - s) * v) =
      (logDerivMean d q s / s - re (logDerivMean d q 1)) / (s - 1) := by
  have hs_one : 1 < s.re := by linarith
  let F (r : ℕ) (v : ℝ) : ℂ := lambdaKSum d q r (rexp v) * cexp ((1 - s) * v)
  let P (k : ℕ) (v : ℝ) : ℂ := v ^ k * cexp ((1 - s) * v)
  let c : ℂ := re (logDerivMean d q 1)
  have hF_val (r : ℕ) :
      s / (φ q * (s - 1)) + logDerivMean d q s = (s + r - 1) * ∫ v in Set.Ioi 0, F r v :=
    (lam_LSeries_eq_logDerivMean hd h_cop hs_one).symm.trans (lam_LSeries_eq_laplace hs r)
  have hF_int (r : ℕ) : IntegrableOn (F r) (Set.Ioi 0) := laplace_integrableOn
    (by fun_prop [lambdaKSum]) (fun v _ ↦ lamSum_abs_le r v) hs
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs_one.ne')
  have hs_ne : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hP_val (k : ℕ) : ∫ v in Set.Ioi 0, P k v = k ! / (s - 1) ^ (k + 1) := by
    simpa only [neg_sub] using laplace_pow_eq (s := s - 1) (by simpa using hs_one) k
  have hP_int (k : ℕ) : IntegrableOn (P k) (Set.Ioi 0) :=
    .of_integral_ne_zero (by simp [hP_val, k.factorial_ne_zero, hs_sub_ne])
  have h_split (v : ℝ) : primeRemainder d q (rexp v) * cexp ((1 - s) * v) =
      F 0 v - F 1 v - (φ q : ℂ)⁻¹ * P 1 v - c * P 0 v := by
    simp [F, P, c, primeRemainder, field]
  have h_integral : ∫ v : ℝ in Set.Ioi 0, primeRemainder d q (rexp v) * cexp ((1 - s) * v) =
      (∫ v in Set.Ioi 0, F 0 v) - (∫ v in Set.Ioi 0, F 1 v) -
        (φ q : ℂ)⁻¹ * (∫ v in Set.Ioi 0, P 1 v) - c * ∫ v in Set.Ioi 0, P 0 v := by
    unfold IntegrableOn at hF_int hP_int
    simp (disch := fun_prop) only [h_split, integral_sub, integral_const_mul]
  have hF_zero : ∫ v in Set.Ioi 0, F 0 v =
      (s / (φ q * (s - 1)) + logDerivMean d q s) / (s - 1) := by simp [hF_val 0, hs_sub_ne]
  have hF_one : ∫ v in Set.Ioi 0, F 1 v = (s / (φ q * (s - 1)) + logDerivMean d q s) / s := by
    simp [hF_val 1, hs_ne]
  simp [h_integral, hF_zero, hF_one, hP_val, field]

/-- For odd `d` prime to `q`, `G_q(1)` is real (identity theorem from `(2, ∞)`). -/
lemma logDerivMean_one_real (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ((logDerivMean d q 1).re : ℂ) = logDerivMean d q 1 := by
  let F (s : ℂ) : ℂ := logDerivMean d q s / s - re (logDerivMean d q 1)
  have hF : AnalyticOnNhd ℂ F (ofReal '' Set.Ici 1) := by
    rintro _ ⟨x, hx : 1 ≤ x, rfl⟩
    exact ((logDerivMean_analyticAt (d := d) (q := q) (by simpa)).div analyticAt_id
      (ofReal_ne_zero.2 (by positivity))).sub analyticAt_const
  have h_real (x : ℝ) (hx : 2 < x) : (F x).im = 0 := by
    have h_eq : F x =
        (∫ v : ℝ in .Ioi 0, primeRemainder d q (rexp v) * cexp ((1 - x : ℂ) * v)) * (x - 1) := by
      rw [primeRemainder_laplace hd h_cop (by simpa),
        div_mul_cancel₀ _ (mod_cast (by linarith : 0 < x - 1).ne')]
    rw [h_eq]
    norm_cast
  have h_im : Set.EqOn (fun x : ℝ ↦ (F x).im) 0 (.Ici 1) :=
    hF.im_ofReal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici
      (z₀ := 3) (by simp) ((lt_mem_nhds (by norm_num)).mono h_real)
  exact Complex.ext (ofReal_re _) (by simpa [F, eq_comm] using h_im Set.self_mem_Ici)

/-- The residue of `G_q` at `ρ` is the mean over `ψ` of `ord_ρ E_{ψ χ_K} - ord_ρ E_ψ`. -/
lemma logDerivMean_residue (ρ : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * logDerivMean d q z) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entireL ψ) ρ : ℂ)) / φ q)) := by
  have h_term (ψ : DirichletCharacter ℂ q) : Tendsto
      (fun z : ℂ ↦ (z - ρ) * (logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z))
      (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entireL ψ) ρ)) := by
    simpa only [mul_sub] using
      (entireL_residue_logDeriv (quadTwist ψ d) ρ).sub (entireL_residue_logDeriv ψ ρ)
  have h_sub : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝[≠] ρ) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds
  have h_eq (z : ℂ) : (z - ρ) * logDerivMean d q z =
      (∑ ψ : DirichletCharacter ℂ q, (z - ρ) *
        (logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z) - (z - ρ)) / φ q := by
    simp [logDerivMean, ← mul_sum, field]
  simpa only [h_eq, sub_zero] using
    ((tendsto_finsetSum univ fun ψ _ ↦ h_term ψ).sub h_sub).div_const (φ q : ℂ)

/-- At `ρ ≠ 0, 1`, `(G_q(z)/z - κ)/(z - 1)` has residue
`∑_ψ (ord_ρ E_ψ - ord_ρ E_{ψ χ_K}) / (φ(q) ρ (1 - ρ))`. -/
lemma logDerivMean_residue_kernel (κ : ℂ) {ρ : ℂ} (hρ₀ : ρ ≠ 0) (hρ₁ : ρ ≠ 1) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * ((logDerivMean d q z / z - κ) / (z - 1))) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) ρ - analyticOrderNatAt (entireL (quadTwist ψ d)) ρ : ℂ)) /
        φ q / (ρ * (1 - ρ)))) := by
  let m : ℂ := (∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
    analyticOrderNatAt (entireL ψ) ρ : ℂ)) / φ q
  have h_id : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] ρ) (𝓝 ρ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h_lim : Tendsto (fun z : ℂ ↦ ((z - ρ) * logDerivMean d q z / z - (z - ρ) * κ) / (z - 1))
      (𝓝[≠] ρ) (𝓝 ((m / ρ - (ρ - ρ) * κ) / (ρ - 1))) :=
    (((logDerivMean_residue ρ).div h_id hρ₀).sub ((h_id.sub_const ρ).mul_const κ)).div
      (h_id.sub_const 1) (sub_ne_zero.2 hρ₁)
  convert h_lim using 2 with z
  · ring
  · simp only [m, sum_sub_distrib]
    field [sub_ne_zero.2 hρ₁, sub_ne_zero.2 hρ₁.symm]

/-- **Lemma `rand` (iii), (iv)**, with the statement of the edition's `isPolar_primeRemainder`:
for a prime `d ≡ 7 mod 8` prime to `q ≥ 1`, the transform `∫₀^∞ R_q(e^v) e^{(1-s)v} dv` of the
remainder continues meromorphically to `ℂ`, with at most simple poles in `re s > 0`, none at `1`,
and residue `∑_ψ (ord_s E_ψ - ord_s E_{ψ χ_K}) / (φ(q) s (1 - s))` at `s ≠ 1`. -/
theorem isPolar_primeRemainder (hd : d % 8 = 7) (h_cop : q.Coprime d) :
    IsPolar (fun v : ℝ ↦ primeRemainder d q (Real.exp v)) fun s : ℂ ↦
      (∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) s - analyticOrderNatAt (entireL (quadTwist ψ d)) s : ℂ)) /
        φ q / (s * (1 - s)) := by
  have hd_ne : d ≠ 2 := by lia
  let c : ℝ := re (logDerivMean d q 1)
  let F (s : ℂ) : ℂ := logDerivMean d q s / s - c
  have h_meas : Measurable fun v : ℝ ↦ primeRemainder d q (rexp v) := by
    fun_prop [primeRemainder, lambdaKSum]
  have h_mero : Meromorphic fun s : ℂ ↦ F s / (s - 1) := fun x ↦ by
    have hG := logDerivMean_meromorphicAt (d := d) (q := q) x
    exact ((hG.div (MeromorphicAt.id x)).sub
      (MeromorphicAt.const (c : ℂ) x)).div ((MeromorphicAt.id x).sub (MeromorphicAt.const 1 x))
  have h_transform (s : ℂ) (hs : 2 < s.re) : F s / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, primeRemainder d q (rexp v) * cexp ((1 - s) * v) :=
    (primeRemainder_laplace hd_ne h_cop hs).symm
  have h_growth (v : ℝ) (hv : 0 ≤ v) : |primeRemainder d q (rexp v)| ≤ (|c| + 5) * rexp v :=
    primeRemainder_abs_le hv
  refine ⟨h_meas, |c| + 5, fun s ↦ F s / (s - 1), h_mero, h_growth, h_transform, fun ρ hρ ↦ ?_⟩
  obtain rfl | hρ₁ := eq_or_ne ρ 1
  · have hF : AnalyticAt ℂ F 1 := ((logDerivMean_analyticAt (d := d) (q := q) one_re.ge).div
      analyticAt_id one_ne_zero).sub analyticAt_const
    have hF_one : F 1 = 0 := by simp [F, c, logDerivMean_one_real hd_ne h_cop]
    have h_lim : Tendsto F (𝓝[≠] 1) (𝓝 0) := by
      simpa [hF_one] using hF.continuousAt.continuousWithinAt.tendsto
    simp only [sub_self, mul_zero, div_zero]
    exact h_lim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
      (mul_div_cancel₀ (F z) (sub_ne_zero.2 hz)).symm)
  · exact logDerivMean_residue_kernel c (ne_zero_of_re_pos hρ) hρ₁

end Remainder

end New.ShortProof.Rand

end

namespace New.ShortProof.Check

open Lean Elab Command

/-- The constants occurring in the type and in the value (for definitions, theorems and opaque
constants) of a constant. -/
def usedConsts (ci : ConstantInfo) : Array Name :=
  let val : Option Expr := match ci with
    | .defnInfo v => some v.value
    | .thmInfo v => some v.value
    | .opaqueInfo v => some v.value
    | _ => none
  let acc := ci.type.foldConsts #[] fun c cs => cs.push c
  match val with
  | some e => e.foldConsts acc fun c cs => cs.push c
  | none => acc

/-- The dependency closure of a constant, as an array without repetitions. -/
def depClosure (env : Environment) (start : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut todo : Array Name := #[start]
  while 0 < todo.size do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      out := out.push n
      if let some ci := env.find? n then
        todo := todo ++ usedConsts ci
  return out

/-- `#assert_avoids D : n₁ … nₖ` fails unless no `nᵢ` is in the dependency closure of `D`. -/
elab "#assert_avoids " d:ident " : " ns:ident+ : command => do
  let env ← getEnv
  let dn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
  let cl := depClosure env dn
  let mut bad : Array Name := #[]
  for i in ns do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
    if cl.contains n then bad := bad.push n
  if bad.isEmpty then
    logInfo m!"{dn} avoids all {ns.size} named declarations ({cl.size} constants in its closure)"
  else
    throwError m!"{dn} uses {bad}"

/-- `#report_uses D : n₁ … nₖ` reports, for each `nᵢ`, whether it is in the dependency closure of `D`. -/
elab "#report_uses " d:ident " : " ns:ident+ : command => do
  let env ← getEnv
  let dn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
  let cl := depClosure env dn
  let mut used : Array Name := #[]
  let mut unused : Array Name := #[]
  for i in ns do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
    if cl.contains n then used := used.push n else unused := unused.push n
  logInfo m!"{dn}: uses {used.toList}; does not use {unused.toList}"

/-- `#edition_inputs D`: the declarations of the edition used directly by this file on the way to
`D`, and the number of the edition's constants in the closure of `D`. -/
elab "#edition_inputs " d:ident : command => do
  let env ← getEnv
  let dn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
  let cl := depClosure env dn
  let ours (n : Name) : Bool := (`New.ShortProof).isPrefixOf n
  let edition (n : Name) : Bool := n.getRoot == `New && !ours n
  let mut inputs : NameSet := {}
  let mut arr : Array Name := #[]
  for n in cl do
    if ours n then
      if let some ci := env.find? n then
        for m in usedConsts ci do
          if edition m && !inputs.contains m then
            inputs := inputs.insert m
            arr := arr.push m
  let nEd := (cl.filter edition).size
  let sorted := arr.qsort (fun a b => a.toString < b.toString)
  logInfo m!"{dn}: {nEd} constants of the edition in the closure; used directly by this file \
    ({sorted.size}): {sorted.toList}"

end New.ShortProof.Check

/-- The statement is the edition's, verbatim (checked by elaboration; the edition lemma is not used
by any declaration). -/
example : type_of% @New.ShortProof.Rand.isPolar_primeRemainder =
    type_of% @New.isPolar_primeRemainder := rfl

#print axioms New.ShortProof.Rand.isPolar_primeRemainder

#print axioms New.ShortProof.Rand.entireL_orderNat_eq_zero_iff
#print axioms New.ShortProof.Rand.entireL_ne_zero_of_re

#assert_avoids New.ShortProof.Rand.isPolar_primeRemainder : New.isPolar_primeRemainder
  New.integral_primeRemainder New.abs_primeRemainder_exp_le New.analyticAt_entireL
  New.entireL_ne_zero New.LSeriesHasSum_mul_vonMangoldt
  New.tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt New.quadTwist_ne_one New.quadTwist_apply

#edition_inputs New.ShortProof.Rand.isPolar_primeRemainder
