import New.Reduction.OneSidedBound

/-!
# The last step of "A Short Proof of the Riemann Hypothesis" (version 100 draft), through the paper's statements

This is the bridge file of version 99 (`misc/papers/short_proof_lean/Bridge.lean`) with these changes
of dependence: **Landau's theorem is proved here from Mathlib** (Part 0), **Lemma `rand` (iii), (iv)
is proved here from Mathlib** (Part 0b, `Rand.isPolar_primeRemainder`, the statement of the
edition's `isPolar_primeRemainder`), and Proposition `means` (i) (`means_i`) uses these proofs
instead of the edition's `IsPolar.landau` and `isPolar_primeRemainder`; the choice of the prime is
reduced to a count of exceptional primes (Part 4), and **the count is proved here** (Part 0d,
`Anyq.zero_density_quadTwist`, v103). Parts 1 to 5 are otherwise those of version 99.

* Part 0 proves Landau's theorem for one sided remainders (`Landau.landau`), with the statement of
  the edition's `IsPolar.landau`: if the transform of `E` continues meromorphically with at most
  simple poles of residue `r` in `re s > 0` (`IsPolar E r`, a definition of the edition), `E v ≤
  e^{(β-1)v}` for large `v` and the residues at real points right of `β` have real part `≥ 0`, then
  `r ρ = 0` for `re ρ > β`. The proof is Widder's (Montgomery and Vaughan, Lemma 15.1): the
  nonnegative density `K e^{βv} - E(v) e^v` defines a measure whose Laplace transform is a moment
  generating function; at the abscissa of convergence a Taylor expansion with nonnegative terms
  (Pringsheim) shows that the transform is singular, while the sign of the residues excludes a pole
  there. It uses Mathlib only (`complexMGF`, `analyticAt_complexMGF`, `iteratedDeriv_complexMGF`,
  Taylor series on balls, the identity theorem for meromorphic functions); the Lean proof is adapted
  from the edition's `Lib/Analytic/Landau.lean`, which takes the same route, and uses none of its
  lemmas (checked at the end of the file by `#assert_avoids`).
* Part 1 repeats verbatim, from `ShortProof.lean` (lines 47 to 386 and 476 to 509), the definitions
  and proofs of (M♭), of (M) ⟹ (M♭) (`mflat_of_edition`), of `c:robust` (`robust_paper_form`) and of
  the passage from `ζ` to `RiemannHypothesis`. The Hopper tool compiles each file on its own, and
  `ShortProof.lean` is not a module of the edition, so it cannot be imported.
* Part 2 defines the paper's notation for a modulus `q` and a prime `d`: the weight `λ_d` (`lamd`),
  `Z`, `Z_d`, the orders `m`, `m_d` (`mZ`, `mZd`), `D_d` (`Dd`), `c_d` (`cd`) and the remainder `R_d`
  (`Rd`). It proves that the number defining `c_d` is real (`cd_real`), that `R_d` is the edition's
  `primeRemainder d q` (`Rd_eq_primeRemainder`), that
  `m` and `m_d` are the sums of the orders of the `L` functions (`mZ_eq_sum`, `mZd_eq_sum`), and the
  one sided bound of Lemma `lip` (`Rd_le_Rd_add_log`).
* Part 0b proves Lemma `rand` (iii), (iv) (`Rand.isPolar_primeRemainder`): the transform of
  `v ↦ R_d(e^v)` continues meromorphically, with at most simple poles in `re s > 0`, none at `1`,
  and residue `(m(ρ) - m_d(ρ))/(φ(q) ρ (1 - ρ))`. It uses Mathlib and only the *definitions* of the
  edition (`entireL`, `quadTwist`, `chiK`, `lambdaKResidueClass`, `lambdaKSum`, `logDerivMean`,
  `primeRemainder`, `IsPolar`); the Lean proof is adapted from the edition's
  `New/Reduction/Zeros/PrimeError.lean` and `Lib/Analytic/EntireLFunction.lean` and uses none of
  their lemmas (checked in Part 6).
* Part 0c proves the prime number theorem for `R_q` with an error `(log y) ^ (-B)` for every `B`
  (`Pnt.eventually_abs_primeRemainder_le`, the statement of the edition's lemma of that name), and
  its form at the scale `x₁` used in `c:robust` (`Pnt.eventually_abs_primeRemainder_exp_le`), from
  Mathlib and Part 0b: growth of `L(s, χ)` by the three-lines theorem, a zero-free region
  `re s ≥ 1 - l⁻²⁵`, `|s| ≤ e^l` from the 3-4-1 inequality, and a Tauberian theorem. The Lean proof
  is adapted from the edition's `Lib/Analytic/PrimeNumberTheorem/*.lean` and
  `New/Reduction/Zeros/PrimeNumberTheorem.lean` and uses none of their lemmas (checked in Part 6).
  Part 1 uses it in place of the edition's `eventually_abs_primeRemainder_exp_le`, and proves the
  congruence bookkeeping `q0_dvd_and_not_dvd` in place of `dvd_two_mul_succ_and_not_dvd_succ`.
* Part 0d proves Proposition `anyq` as a count (`Anyq.zero_density_quadTwist`: the primes
  `d ≤ X` of a class `≡ 7 mod 8` for which some twist `L(s, ξ (·/d))` has a zero in the box
  `re s ≥ 1/2 + 9 δ`, `|im s| ≤ H` number `O(X ^ (1 - δ / 2))`), from Mathlib: theta series of
  real characters, their functional equation (Poisson summation, Gauss sums), a mollifier and the
  three lines theorem, and the mean square of Jacobi symbol sums by Pólya–Vinogradov. The Lean proof
  is the edition's (`Lib/Analytic/{ZeroSymmetry,PolyaVinogradov,DirichletTheta,QuadraticTwist}.lean`),
  copied into our namespace with the two lemmas of the edition it used (`quadTwist_apply`,
  `quadTwist_ne_one`) replaced by Part 0b; it uses no lemma of the edition (checked in Part 6).
* Part 3 proves Proposition `means` (i) for `k = 0` (`means_i`) from Part 0b and Landau's theorem
  of Part 0.
* Part 4 proves Corollary `liuform` for `Θ = 1/2` in case (P) with `k = 0` (`liuform_half`), as in the
  proof of the Main Theorem, with Proposition `anyq` as the count of Part 0d and Dirichlet's
  theorem (Mathlib) choosing a prime of the class whose twists have no zero in the box.
* Part 5 derives (E_{1/2}) in case (P) from `c:robust` (`eHalfP_of_mflatNumbers`) and Corollary `c:RH`
  through `liuform_half`, ending in Mathlib's `RiemannHypothesis`
  (`riemannHypothesis_short_proof_via_means`).
* Part 6 checks mechanically, by a traversal of the dependency closure, that the route uses none of
  the declarations of the edition's `Lib/Analytic/Landau.lean`, and lists the declarations of the
  edition that this file uses directly.

Theorem A on windows, Lemma `heat`, the Cesàro means `R_d^(k)` with `k ≥ 1`, and case (W) are not
formalised; Corollary `c:RH` does not use them.
-/

/-! ## Part 0. Landau's theorem, from Mathlib -/

namespace New.ShortProof.Landau

open Complex Set Filter MeasureTheory Metric ProbabilityTheory Nat Topology ComplexOrder
  AnalyticOnNhd Real

variable {E : ℝ → ℝ}

/-- A function continuous at `s` has residue `0` there. -/
lemma residue_eq_zero_of_continuousAt {f : ℂ → ℂ} {s : ℂ} (hf : ContinuousAt f s) :
    Tendsto (fun z : ℂ ↦ (z - s) * f z) (𝓝[≠] s) (𝓝 0) := by
  simpa using ((tendsto_id.sub_const s).mul hf).mono_left nhdsWithin_le_nhds

/-- If `|E v| ≤ C e^v` for `v ≥ 0`, the transform `∫₀^∞ E(v) e^{(1-s)v} dv` converges for
`re s > 2`. -/
lemma integrableOn_transform {C : ℝ} {s : ℂ} (hE : Measurable E)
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

/-- **Pringsheim's step.** Let `X ≤ 0` and let `g` agree near a real `z` with the moment generating
function `s ↦ ∫ exp (s X) ∂μ`, convergent near `z`. If the Taylor series of `g` at `z` converges at a
real `σ ≤ z`, the moment generating function converges at `σ`: its Taylor coefficients are integrals
of nonnegative functions, so monotone convergence applies. -/
lemma mem_integrableExpSet_of_taylor {μ : Measure ℝ} {X : ℝ → ℝ} (hX : Measurable X)
    (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {z σ : ℝ} (hz : z ∈ interior (integrableExpSet X μ)) {g : ℂ → ℂ}
    (hg_eq : g =ᶠ[𝓝 (z : ℂ)] complexMGF X μ) (hσ_le : σ ≤ z)
    (hg : Summable fun k : ℕ ↦ (k ! : ℂ)⁻¹ • (σ - z : ℂ) ^ k • iteratedDeriv k g z) :
    σ ∈ integrableExpSet X μ := by
  let term (k : ℕ) (y : ℝ) : ℝ := ((σ - z) * X y) ^ k / k ! * (z * X y).exp
  have term_nonneg (k : ℕ) (y : ℝ) : 0 ≤ term k y := by
    positivity [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hσ_le) (hX_nonpos y)]
  have tsum_term (y : ℝ) : ∑' k : ℕ, term k y = Real.exp (σ * X y) := by
    simp [term, tsum_mul_right, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,
      ← Real.exp_eq_exp_ℝ, sub_mul, Real.exp_sub]
  let taylor (k : ℕ) : ℝ := ((k ! : ℂ)⁻¹ • (σ - z : ℂ) ^ k • iteratedDeriv k g z).re
  have lintegral_term (k : ℕ) : ∫⁻ y : ℝ, ‖term k y‖ₑ ∂μ = ENNReal.ofReal (taylor k) := by
    have term_eq : term k =
        fun y : ℝ ↦ (k ! : ℝ)⁻¹ * ((σ - z) ^ k * (X y ^ k * Real.exp (z * X y))) :=
      funext fun y ↦ by simp [term, mul_pow, field]
    have integrable : Integrable (term k) μ := by
      simpa only [term_eq] using
        ((integrable_pow_mul_exp_of_mem_interior_integrableExpSet hz k).const_mul _).const_mul _
    have taylor_eq : taylor k = ∫ y : ℝ, term k y ∂μ := by
      simp_rw [taylor, hg_eq.iteratedDeriv_eq, iteratedDeriv_complexMGF (z := z) hz, term_eq,
        integral_const_mul, smul_eq_mul, ← ofReal_natCast]
      norm_cast
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm integrable,
      Real.norm_of_nonneg (term_nonneg _ _), taylor_eq]
  change Integrable (fun y : ℝ ↦ (σ * X y).exp) μ
  refine ⟨by fun_prop, ?_⟩
  calc
    ∫⁻ y, ‖(σ * X y).exp‖ₑ ∂μ = ∫⁻ y, ‖∑' k, term k y‖ₑ ∂μ := by simp only [tsum_term]
    _ ≤ ∫⁻ y, ∑' k, ‖term k y‖ₑ ∂μ := lintegral_mono fun y ↦ enorm_tsum_le_tsum_enorm
    _ = ∑' k, .ofReal (taylor k) := by rw [lintegral_tsum (by fun_prop), tsum_congr lintegral_term]
    _ < ⊤ := (hasSum_re hg.hasSum).summable.tsum_ofReal_lt_top

/-- The one sided bound with constant `1` for large `v`, and the growth bound for small `v`, give
`E(v) e^v ≤ K e^{βv}` for all `v > 0`. -/
lemma exists_density_bound {C β : ℝ} (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v)
    (hβ : 0 < β) (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v)) :
    ∃ K : ℝ, ∀ v : ℝ, 0 < v → E v * Real.exp v ≤ K * Real.exp (β * v) := by
  obtain ⟨Y, hY⟩ := hE_le.exists_forall_of_atTop
  refine ⟨max 1 (|C| * Y.exp ^ 2), fun v hv ↦ ?_⟩
  obtain hYv | hvY := le_total Y v
  · calc
      E v * v.exp ≤ Real.exp ((β - 1) * v) * v.exp := by grw [hY v hYv]
      _ = Real.exp (β * v) := by rw [← Real.exp_add, sub_one_mul, sub_add_cancel]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · calc
      E v * v.exp ≤ |C| * v.exp * v.exp := by
        grw [le_abs_self (E v), hE_growth v hv.le, le_abs_self C]
      _ ≤ max 1 (|C| * Y.exp ^ 2) := by grw [mul_assoc, ← sq, hvY, ← le_max_right]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

/-- **The measure of the remainder.** With `K` as above, the density `K e^{βv} - E(v) e^v ≥ 0` on
`v > 0` defines a measure `μ`; for `re s > β + 2` its moment generating function in `X(v) = -|v|`
converges and equals `K / (s - β) - ∫₀^∞ E(v) e^{(1-s)v} dv`. -/
lemma exists_measure_transform {C β : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hβ : 0 < β)
    (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v)) :
    ∃ (μ : Measure ℝ) (K : ℝ), ∀ s : ℂ, β + 2 < s.re →
      s.re ∈ integrableExpSet (fun v : ℝ ↦ -|v|) μ ∧
      complexMGF (fun v : ℝ ↦ -|v|) μ s =
        K / (s - β) - ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v) := by
  obtain ⟨K, hK⟩ := exists_density_bound hE_growth hβ hE_le
  let density (v : ℝ) : ℝ := K * Real.exp (β * v) - E v * Real.exp v
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (density v).toNNReal
  refine ⟨μ, K, fun s hs ↦ ?_⟩
  have hsβ : (β - s).re < 0 := by grind [sub_re, ofReal_re]
  have int_exp : Integrable (fun v : ℝ ↦ K * cexp ((β - s) * v)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_complex_Ioi hsβ 0).const_mul K
  have int_E := integrableOn_transform hE hE_growth (s := s) (by linarith)
  have integrand_eq :
      (fun v : ℝ ↦ K * cexp ((β - s) * v) - E v * cexp ((1 - s) * v)) =ᵐ[volume.restrict (Ioi 0)]
        fun v : ℝ ↦ (density v).toNNReal • cexp (s * (-|v| : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [NNReal.smul_def, Real.coe_toNNReal (density v) (sub_nonneg.2 (hK v hv))]
    simp [density, abs_of_pos hv, sub_mul, Complex.exp_sub, Complex.exp_neg, field]
  have int_μ : Integrable (fun v : ℝ ↦ cexp (s * (-|v| : ℝ))) μ :=
    (integrable_withDensity_iff_integrable_smul (by fun_prop)).2
      ((int_exp.sub int_E).congr integrand_eq)
  refine ⟨int_μ.norm.congr (by simp [norm_exp]), ?_⟩
  calc
    complexMGF (fun v : ℝ ↦ -|v|) μ s
        = ∫ v : ℝ in Ioi 0, (density v).toNNReal • cexp (s * (-|v| : ℝ)) :=
      integral_withDensity_eq_integral_smul (by fun_prop) _
    _ = ∫ v : ℝ in Ioi 0, (K * cexp ((β - s) * v) - E v * cexp ((1 - s) * v)) :=
      (integral_congr_ae integrand_eq).symm
    _ = _ := by
      rw [integral_sub int_exp int_E, integral_const_mul, integral_exp_mul_complex_Ioi hsβ,
        ← neg_sub s, neg_div_neg_eq]
      simp [div_eq_mul_inv]

/-- **Identity theorem.** Two functions meromorphic on `re z > a` that agree far to the right agree
on a punctured neighbourhood of every point of the half plane. -/
lemma eventuallyEq_of_eq_right {f g : ℂ → ℂ} {a b : ℝ} (hf : MeromorphicOn f {z : ℂ | a < z.re})
    (hg : MeromorphicOn g {z : ℂ | a < z.re}) (hfg : ∀ z : ℂ, b < z.re → f z = g z) {ρ : ℂ}
    (hρ : a < ρ.re) :
    f =ᶠ[𝓝[≠] ρ] g := by
  obtain ⟨s₀, has₀, hbs₀⟩ : ∃ s₀ : ℝ, a < s₀ ∧ b < s₀ := by simpa using exists_gt (max a b)
  have order_s₀ : meromorphicOrderAt (f - g) s₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr <| eventually_nhdsWithin_of_eventually_nhds <|
      mem_of_superset ((isOpen_re_gt b).mem_nhds hbs₀) fun z hz ↦ sub_eq_zero.mpr (hfg z hz)
  exact eventuallyEq_iff_sub.mpr <| meromorphicOrderAt_eq_top_iff.mp <| by_contra fun hne ↦
    (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt a).isPreconnected hρ has₀ hne order_s₀

/-- **Landau's theorem, analytic form.** Let `X ≤ 0` and let the moment generating function of `μ`
converge on `(a, ∞)`. If near the real points right of `a` it agrees with a function analytic at
`a`, it converges on a larger half line. -/
lemma exists_lt_of_analyticAt {μ : Measure ℝ} {X : ℝ → ℝ}
    (hX : Measurable X) (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {a : ℝ}
    (ha : Ioi a ⊆ interior (integrableExpSet X μ)) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g a)
    (hg_eq : ∀ᶠ x : ℝ in 𝓝[>] a, g =ᶠ[𝓝 (x : ℂ)] complexMGF X μ) :
    ∃ b : ℝ, b < a ∧ Ioi b ⊆ integrableExpSet X μ := by
  obtain ⟨ε, hε, hg_ball⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨z, hgz, haz, hz⟩ :=
    (hg_eq.and (Ioo_mem_nhdsGT (by linarith : a < a + ε / 2))).exists
  refine ⟨z - ε / 2, by linarith, fun σ (hσ : z - ε / 2 < σ) ↦ ?_⟩
  obtain hσa | haσ := le_or_gt σ a
  · have hza : dist (z : ℂ) a < ε / 2 := by grind [isometry_ofReal.dist_eq, Real.dist_eq]
    have hσz : dist (σ : ℂ) z < ε / 2 := by grind [isometry_ofReal.dist_eq, Real.dist_eq]
    exact mem_integrableExpSet_of_taylor hX hX_nonpos (ha haz) hgz (hσa.trans haz.le)
      (hasSum_taylorSeries_on_ball (hg_ball.mono (ball_half_subset _ hza)).differentiableOn
        (mem_ball.2 hσz)).summable
  · exact interior_subset (ha haσ)

/-- **Landau's theorem at a simple pole.** As above, with `Ψ` meromorphic at `a`, equal to the moment
generating function near every real `x > a`, and `(z - a) Ψ z → c` with `re c ≤ 0`. Then the
moment generating function converges on a larger half line: a residue `c` with `re c < 0` would make
the nonnegative values at real `x > a` tend to `-∞`, so `c = 0` and `Ψ` is analytic at `a`. -/
lemma exists_lt_of_residue {μ : Measure ℝ} {X : ℝ → ℝ} (hX : Measurable X)
    (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {a : ℝ} (ha : Ioi a ⊆ interior (integrableExpSet X μ))
    {Ψ : ℂ → ℂ} (hΨ : MeromorphicAt Ψ a)
    (hΨ_eq : ∀ x : ℝ, a < x → Ψ =ᶠ[𝓝[≠] (x : ℂ)] complexMGF X μ) {c : ℂ} (hc : c.re ≤ 0)
    (hΨ_res : Tendsto (fun z : ℂ ↦ (z - a) * Ψ z) (𝓝[≠] a) (𝓝 c)) :
    ∃ b : ℝ, b < a ∧ Ioi b ⊆ integrableExpSet X μ := by
  have tendsto_real : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] a) (𝓝[≠] a) :=
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  have eq_near : ∀ᶠ x : ℝ in 𝓝[>] a, Ψ =ᶠ[𝓝 (x : ℂ)] complexMGF X μ := by
    filter_upwards [tendsto_real.eventually hΨ.eventually_analyticAt, self_mem_nhdsWithin]
      with x hΨx hx using (hΨx.frequently_eq_iff_eventually_eq (analyticAt_complexMGF (ha hx))).mp
        (hΨ_eq x hx).frequently
  have c_nonneg : 0 ≤ c := by
    refine ge_of_tendsto (hΨ_res.comp tendsto_real) ?_
    filter_upwards [eq_near, self_mem_nhdsWithin] with x hΨx (hx : a < x)
    simp [hΨx.self_of_nhds, complexMGF_ofReal, mul_nonneg, hx.le, mgf_nonneg]
  obtain rfl : c = 0 := Complex.ext (le_antisymm hc c_nonneg.1) c_nonneg.2.symm
  let G (z : ℂ) : ℂ := (z - a) * Ψ z
  obtain ⟨p, hp⟩ : AnalyticAt ℂ G a :=
    MeromorphicAt.analyticAt (by fun_prop) (by simpa [continuousAt_iff_punctured_nhds, G])
  refine exists_lt_of_analyticAt hX hX_nonpos ha
    hp.has_fpower_series_dslope_fslope.analyticAt ?_
  filter_upwards [eq_near, self_mem_nhdsWithin] with x hΨx (hx : a < x) using
    ((eqOn_dslope_sub_smul Ψ a).eventuallyEq_of_mem
      (isOpen_ne.mem_nhds (ofReal_injective.ne hx.ne'))).trans hΨx

/-- **Landau's theorem** (the form used by Proposition `means` of the paper; Montgomery and Vaughan,
Lemma 15.1). Suppose `IsPolar E r`: `|E v| ≤ C e^v` for `v ≥ 0`, and `∫₀^∞ E(v) e^{(1-s)v} dv`
continues meromorphically with at most simple poles of residue `r ρ` in `re ρ > 0`. Let `β > 0`. If
`E(v) ≤ e^{(β-1)v}` for all large `v` and `re (r x) ≥ 0` at real `x > β`, then `r ρ = 0` for every
`ρ` with `re ρ > β`. The statement is that of the edition's `IsPolar.landau`; the proof uses only
Mathlib and the lemmas above. -/
theorem landau {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re) (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : β < ρ.re) :
    r ρ = 0 := by
  obtain ⟨hE, C, Φ, hΦ, hE_growth, Φ_eq, Φ_res⟩ := h
  obtain ⟨μ, K, hμ⟩ : ∃ (μ : Measure ℝ) (K : ℝ), ∀ s : ℂ, β + 2 < s.re →
      s.re ∈ integrableExpSet (fun v : ℝ ↦ -|v|) μ ∧ complexMGF (fun v : ℝ ↦ -|v|) μ s =
        K / (s - β) - ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v) :=
    exists_measure_transform hE hE_growth hβ hE_le
  -- `S`: the real points where the transform `F` of the measure converges; `Ψ` continues `F`.
  let S : Set ℝ := integrableExpSet (fun v ↦ -|v|) μ
  let F : ℂ → ℂ := complexMGF (fun v ↦ -|v|) μ
  let Ψ (s : ℂ) : ℂ := K / (s - β) - Φ s
  have far_right (s : ℂ) (hs : β + 2 < s.re) : Ψ s = F s := by
    simp [Ψ, F, hμ s hs, Φ_eq s (by linarith)]
  have Ψ_res (ρ : ℂ) (hρ : β < ρ.re) : Tendsto (fun z ↦ (z - ρ) * Ψ z) (𝓝[≠] ρ) (𝓝 (-r ρ)) := by
    have hK : ContinuousAt (fun s : ℂ ↦ K / (s - β)) ρ := by
      fun_prop (disch := exact sub_ne_zero.2 fun h_eq ↦ by simp [h_eq] at hρ)
    simpa [Ψ, mul_sub] using (residue_eq_zero_of_continuousAt hK).sub (Φ_res ρ (hβ.trans hρ))
  -- `a`: the larger of `β` and the abscissa of convergence of `F`.
  have bdd : BddAbove Sᶜ := ⟨β + 2, fun x hx ↦ le_of_not_gt fun hlt ↦ hx (hμ x hlt).1⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, IsLUB (insert β Sᶜ) a := Real.exists_isLUB (by simp) (bdd.insert β)
  have Ioi_subset : Ioi a ⊆ interior S := interior_maximal
    (fun x hx ↦ of_not_not fun hxS ↦ hx.not_ge (ha.1 (mem_insert_of_mem β hxS))) isOpen_Ioi
  have F_analytic {ρ : ℂ} (hρ : a < ρ.re) : AnalyticAt ℂ F ρ :=
    analyticAt_complexMGF (Ioi_subset hρ)
  have Ψ_eq {ρ : ℂ} (hρ : a < ρ.re) : Ψ =ᶠ[𝓝[≠] ρ] F := eventuallyEq_of_eq_right
    (fun z _ ↦ by fun_prop) (fun z hz ↦ (F_analytic hz).meromorphicAt) far_right hρ
  obtain rfl | hβa : β = a ∨ β < a := (ha.1 (mem_insert β Sᶜ)).eq_or_lt
  · -- `F` is analytic right of `β`, so the residue `-r ρ` of `Ψ` at `ρ` is `0`.
    simpa using tendsto_nhds_unique ((Ψ_res ρ hρ).congr' (Ψ_eq hρ).mul_left)
      (residue_eq_zero_of_continuousAt (F_analytic hρ).continuousAt)
  · -- The residue `-r a` has real part `≤ 0`, so `F` converges left of `a`: a contradiction.
    have res_nonpos : (-r a).re ≤ 0 := by simpa using hr a hβa
    obtain ⟨b, hba, hb⟩ : ∃ b : ℝ, b < a ∧ Ioi b ⊆ S :=
      exists_lt_of_residue (by fun_prop) (by simp) Ioi_subset (Ψ := Ψ) (by fun_prop)
        (fun x hx ↦ Ψ_eq hx) res_nonpos (Ψ_res a hβa)
    obtain ⟨σ, hσ, hσ_gt, -⟩ : ∃ σ ∈ insert β Sᶜ, max β b < σ ∧ σ ≤ a :=
      ha.exists_between (max_lt hβa hba)
    obtain ⟨hβσ, hbσ⟩ : β < σ ∧ b < σ := max_lt_iff.mp hσ_gt
    exact absurd (hb hbσ) (hσ.resolve_left hβσ.ne')

end New.ShortProof.Landau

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

/-! ## Part 0c. The prime number theorem for `R_d`, from Mathlib

`Pnt.eventually_abs_primeRemainder_exp_le` is the input of Proposition `c:robust` at the scale `x₁`:
for a prime `d ≡ 9239 mod 18480` and `ε > 0`, for all large integers `x` and all `l ≥ x ^ (ε / 12)`,
`|R_{18480}(e^l)| ≤ x ^ (-2)` and `|R_1(e^l)| ≤ x ^ (-2)`. Since `ε` is arbitrary, this needs
`|R_q(y)| ≤ (log y) ^ (-B)` for every `B` (`Pnt.eventually_abs_primeRemainder_le`): neither `o(1)`
nor a Chebyshev bound suffices. Mathlib (commit 56a00585) has Chebyshev's bounds
(`Mathlib.NumberTheory.Chebyshev`) and Dirichlet's theorem (`PrimesInAP`), but no prime number
theorem; so it is proved here. The route is the edition's (`Lib/Analytic/PrimeNumberTheorem/*.lean`,
`New/Reduction/Zeros/PrimeNumberTheorem.lean`), copied with its lemmas renamed into this namespace
and its uses of the edition's lemmas replaced by those of Part 0b:
* growth: `|L(s, χ)| ≪ l²` for `re s ≥ 1 - 1/l`, `|s| ≤ 3 e^l`, by partial summation and the
  three-lines theorem (Montgomery–Vaughan, Lemma 10.15, with a square);
* zero-free region: `L(s, χ) ≠ 0` and `|L'/L(s, χ)| ≤ 2 l²⁵` on `re s ≥ 1 - l⁻²⁵`, `|s| ≤ e^l`, from
  `|L(σ)³ L(σ + it, χ)⁴ L(σ + 2it, χ²)| ≥ 1` (Mathlib's `norm_LSeries_product_ge_one`) and Cauchy's
  estimate for `L'`;
* Tauberian theorem: a Lipschitz `R` whose transform is `(F(s) - F(1))/(s - 1)` with `F`
  holomorphic and `≤ l^A` on that region is `O(v^{-B})` for every `B` (one Taylor coefficient of the
  transform at `1 + H`, read as a Gamma-mean of `R` and bounded by Cauchy's estimate);
* the transform of `v ↦ R_q(e^v)` is `(G_q(s)/s - c_q)/(s - 1)` (Part 0b,
  `Rand.primeRemainder_laplace`, `Rand.logDerivMean_one_real`), and `R_q(e^v)` is Lipschitz in `v`
  by Chebyshev's bound (Mathlib's `Chebyshev.psi_le_const_mul_self`). -/

noncomputable section

namespace New.ShortProof.Pnt

section Tauberian

open Complex Filter MeasureTheory Metric Set Topology

open scoped Nat Real


/-- Differentiation under the integral sign. Let `R` be measurable with `|R v| ≤ C e^v` for
`v ≥ 0`, and let `Φ s` be its transform `∫₀^∞ R(v) e^{(1 - s) v} dv` in `re s > 2`. Then, for such
`s`, the function `(-v)^k R(v) e^{(1 - s) v}` is integrable on `(0, ∞)`, and its integral is the
`k`-th derivative of `Φ` at `s`. -/
lemma iteratedDeriv_transform {R : ℝ → ℝ} {C : ℝ} {Φ : ℂ → ℂ} (hR : Measurable R)
    (R_le : ∀ v : ℝ, 0 ≤ v → |R v| ≤ C * rexp v)
    (Φ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v)) (k : ℕ) (s : ℂ)
    (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ (-v) ^ k * R v * cexp ((1 - s) * v)) (Ioi 0) ∧
      iteratedDeriv k Φ s = ∫ v in Ioi (0 : ℝ), (-v) ^ k * R v * cexp ((1 - s) * v) := by
  induction k generalizing s with
  | zero => simp [Rand.laplace_integrableOn hR R_le hs, Φ_eq s hs]
  | succ k ih =>
    obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, 2 * ε < s.re - 2 := exists_pos_mul_lt (sub_pos.2 hs) 2
    have h_nhds : {z : ℂ | 2 < z.re} ∈ 𝓝 s := (isOpen_re_gt _).mem_nhds hs
    let G (z : ℂ) (v : ℝ) : ℂ := (-v) ^ k * R v * cexp ((1 - z) * v)
    -- On `re z > 2 ε + 2` the derivative in `z` is dominated by `‖G (ε + 2)‖ / ε`, since
    -- `ε v ≤ e^{ε v}`.
    have h_dom (v : ℝ) (hv : 0 < v) (z : ℂ) (hz : 2 * ε + 2 < z.re) :
        ‖-v * G z v‖ ≤ ‖G (ε + 2) v‖ / ε := by
      have h_exp_le : v * ε * rexp ((1 - z.re) * v) ≤ rexp ((1 - (ε + 2)) * v) := by
        grw [lt_add_one (v * ε), Real.add_one_le_exp, ← Real.exp_add, Real.exp_le_exp]
        nlinarith
      have h_norm (w : ℂ) : ‖G w v‖ = v ^ k * |R v| * rexp ((1 - w.re) * v) := by
        simp [G, abs_of_pos hv, norm_exp]
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hv.le, h_norm, h_norm, add_re,
        ofReal_re, re_ofNat, le_div_iff₀ hε]
      calc v * (v ^ k * |R v| * rexp ((1 - z.re) * v)) * ε
          = v ^ k * |R v| * (v * ε * rexp ((1 - z.re) * v)) := by ring
        _ ≤ v ^ k * |R v| * rexp ((1 - (ε + 2)) * v) := by gcongr
    have h_diff (v : ℝ) (z : ℂ) : HasDerivAt (fun z : ℂ ↦ G z v) (-v * G z v) z := by
      simpa [G, mul_comm, mul_left_comm] using
        (((hasDerivAt_id z).const_sub 1).mul_const (v : ℂ)).cexp.const_mul ((-v : ℂ) ^ k * R v)
    have h_meas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (G z) (volume.restrict (Ioi 0)) :=
      .mono h_nhds fun z hz ↦ (ih z hz).left.aestronglyMeasurable
    have h_bound_int : IntegrableOn (fun v : ℝ ↦ ‖G (ε + 2) v‖ / ε) (Ioi 0) :=
      (ih (ε + 2) (by simpa)).left.norm.div_const ε
    obtain ⟨h_int, h_deriv⟩ : IntegrableOn (fun v : ℝ ↦ -v * G s v) (Ioi 0) volume ∧
        HasDerivAt (fun z : ℂ ↦ ∫ v in Ioi 0, G z v) (∫ v in Ioi 0, -v * G s v) s :=
      hasDerivAt_integral_of_dominated_loc_of_deriv_le
        ((isOpen_re_gt _).mem_nhds (lt_tsub_iff_right.1 hεs)) h_meas (ih s hs).left (by fun_prop)
        (ae_restrict_of_forall_mem measurableSet_Ioi h_dom) h_bound_int
        (.of_forall fun v z _ ↦ h_diff v z)
    have h_eq : iteratedDeriv k Φ =ᶠ[𝓝 s] fun z : ℂ ↦ ∫ v in Ioi 0, G z v :=
      .mono h_nhds fun z hz ↦ (ih z hz).right
    have h_succ (v : ℝ) : (-v : ℂ) ^ (k + 1) * R v * cexp ((1 - s) * v) = -v * G s v := by
      simp [G, pow_succ', mul_assoc]
    simp only [h_succ, iteratedDeriv_succ]
    exact ⟨h_int, (h_deriv.congr_of_eventuallyEq h_eq).deriv⟩

/-- For `H > 0` the moments of `e^{-H v}` on `(0, ∞)` exist: the function `v ^ j e^{-H v}` is
integrable there, with integral `j! / H ^ (j + 1)`. -/
lemma integrableOn_and_integral_pow_mul_exp_neg_mul {H : ℝ} (hH : 0 < H) (j : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ j * rexp (-H * v)) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), v ^ j * rexp (-H * v) = j ! / H ^ (j + 1) := by
  have h_eq : ∫ v in Ioi (0 : ℝ), v ^ j * rexp (-H * v) = j ! / H ^ (j + 1) :=
    mod_cast Rand.laplace_pow_eq (s := H) (by simpa) j
  exact ⟨.of_integral_ne_zero (h_eq.trans_ne (by positivity)), h_eq⟩

/-- For `H > 0` and the mean `u = (k + 1) / H` of the Gamma density
`H ^ (k + 1) v ^ k e^{-H v} / k!`, the function `v ^ k e^{-H v} (a + b (v - u)²)` is integrable on
`(0, ∞)`, with integral `k! / H ^ (k + 1) (a + b (k + 1) / H²)`. -/
lemma integrableOn_and_integral_gamma_mul_quadratic {H : ℝ} (hH : 0 < H) (k : ℕ) (a b : ℝ) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * rexp (-H * v) * (a + b * (v - (k + 1) / H) ^ 2)) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * (a + b * (v - (k + 1) / H) ^ 2) =
        k ! / H ^ (k + 1) * (a + b * ((k + 1) / H ^ 2)) := by
  let f (j : ℕ) (v : ℝ) : ℝ := v ^ j * rexp (-H * v)
  have h_moment (j : ℕ) : IntegrableOn (f j) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), f j v = j ! / H ^ (j + 1) :=
    integrableOn_and_integral_pow_mul_exp_neg_mul hH j
  have h_expand (v : ℝ) : v ^ k * rexp (-H * v) * (a + b * (v - (k + 1) / H) ^ 2) =
      (a + b * ((k + 1) / H) ^ 2) * f k v - 2 * b * ((k + 1) / H) * f (k + 1) v +
        b * f (k + 2) v := by ring
  have h_int (j : ℕ) (c : ℝ) : IntegrableOn (fun v : ℝ ↦ c * f j v) (Ioi 0) :=
    (h_moment j).left.const_mul c
  simp only [h_expand]
  refine ⟨((h_int k _).sub (h_int (k + 1) _)).add (h_int (k + 2) _), ?_⟩
  rw [integral_add ((h_int k _).sub' (h_int (k + 1) _)) (h_int (k + 2) _),
    integral_sub (h_int k _) (h_int (k + 1) _)]
  simp only [integral_const_mul, (h_moment _).right, Nat.factorial_succ]
  push_cast
  field

variable {R : ℝ → ℝ} {F Φ : ℂ → ℂ} {C L : ℝ}

/-- Let `R` be measurable with `|R v| ≤ C e^v` for `v ≥ 0`, let `Φ s` be its transform
`∫₀^∞ R(v) e^{(1 - s) v} dv` in `re s > 2`, and let `H > 1`. The number
`(-H) ^ k H Φ⁽ᵏ⁾(1 + H) / k!` is the mean of `R` for the Gamma density
`H ^ (k + 1) v ^ k e^{-H v} / k!`, which has mean `(k + 1) / H` and variance `(k + 1) / H²`. So if
`|R v - c| ≤ a + b (v - (k + 1) / H)²` for all `v > 0`, it is within `a + b (k + 1) / H²` of `c`. -/
lemma norm_taylorCoeff_transform_sub_le (hR : Measurable R)
    (R_le : ∀ v : ℝ, 0 ≤ v → |R v| ≤ C * rexp v)
    (Φ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    {H a b c : ℝ} (hH : 1 < H) (k : ℕ)
    (h_near : ∀ v : ℝ, 0 < v → |R v - c| ≤ a + b * (v - (k + 1) / H) ^ 2) :
    ‖(-H) ^ k * H / k ! * iteratedDeriv k Φ (1 + H) - c‖ ≤ a + b * ((k + 1) / H ^ 2) := by
  have hH_pos : 0 < H := one_pos.trans hH
  obtain ⟨moment_int, moment⟩ := integrableOn_and_integral_pow_mul_exp_neg_mul hH_pos k
  obtain ⟨int_major, major_integral⟩ :=
    integrableOn_and_integral_gamma_mul_quadratic hH_pos k a b
  have hH_re : 2 < (1 + H : ℂ).re := by simpa using (by linarith : 2 < 1 + H)
  obtain ⟨h_int, h_deriv⟩ := iteratedDeriv_transform hR R_le Φ_eq k (1 + H) hH_re
  have h_real (v : ℝ) : (-v) ^ k * R v * cexp ((1 - (1 + H)) * v) =
      (-1) ^ k * (v ^ k * rexp (-H * v) * R v : ℝ) := by
    push_cast
    ring_nf
  simp only [h_real] at h_int h_deriv
  rw [IntegrableOn, integrable_const_mul_iff (by simp)] at h_int
  -- The difference is the mean of `R - c`.
  have h_split : ∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * (R v - c) =
      (∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * R v) - k ! / H ^ (k + 1) * c := by
    simp only [mul_sub]
    rw [integral_sub (mod_cast h_int.re) (moment_int.mul_const c), integral_mul_const, moment]
  have h_mean : (-H) ^ k * H / k ! * iteratedDeriv k Φ (1 + H) - c =
      (H ^ (k + 1) / k ! * ∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * (R v - c) : ℝ) := by
    have h_pow : ((-H) ^ k * (-1) ^ k : ℂ) = H ^ k := by simp [← mul_pow]
    have h_sign (z : ℂ) : (-H) ^ k * H / k ! * ((-1) ^ k * z) = H ^ (k + 1) / k ! * z := by
      linear_combination (H / k ! * z) * h_pow
    have h_mass : H ^ (k + 1) / k ! * (k ! / H ^ (k + 1) * c) = c := by field
    rw [h_deriv, integral_const_mul, integral_complex_ofReal, h_sign, h_split, mul_sub, h_mass]
    norm_num
  rw [h_mean, norm_real, norm_mul, Real.norm_of_nonneg (by positivity)]
  calc H ^ (k + 1) / k ! * ‖∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * (R v - c)‖
      ≤ H ^ (k + 1) / k ! *
        ∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * (a + b * (v - (k + 1) / H) ^ 2) := by
        gcongr
        refine norm_integral_le_of_norm_le int_major
          (ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_)
        grw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, h_near v hv]
    _ = a + b * ((k + 1) / H ^ 2) := by
        rw [major_integral]
        field

/-- Cauchy's estimate for the derivatives of the slope `(F s - F 1) / (s - 1)`, written
`dslope F 1`, at `1 + H`: if `F` is holomorphic and at most `M` in norm on the disc of radius
`H + η` about `1 + H`, the `k`-th one is at most `k! (2 M / η) / (H + η) ^ k`. Indeed
`|s - 1| ≥ η` on the boundary of the disc. -/
lemma norm_iteratedDeriv_dslope_le {H η M : ℝ} (hH : 0 ≤ H) (hη : 0 < η)
    (hF : ∀ s ∈ closedBall (1 + H : ℂ) (H + η), DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k (dslope F 1) (1 + H)‖ ≤ k ! * (2 * M / η) / (H + η) ^ k := by
  have h_one : (1 : ℂ) ∈ ball (1 + H : ℂ) (H + η) := by
    simp [dist_eq_norm, abs_of_nonneg hH, hη]
  have h_nhds : closedBall (1 + H : ℂ) (H + η) ∈ 𝓝 1 :=
    mem_of_superset (isOpen_ball.mem_nhds h_one) ball_subset_closedBall
  have h_diff : DifferentiableOn ℂ (dslope F 1) (closedBall (1 + H) (H + η)) :=
    (differentiableOn_dslope h_nhds).2 fun s hs ↦ (hF s hs).left.differentiableWithinAt
  refine norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity)
    (h_diff.diffContOnCl_ball le_rfl) fun s hs ↦ ?_
  have h_centre : dist (1 : ℂ) (1 + H) = H := by simp [dist_eq_norm, hH]
  have h_far : η ≤ ‖s - 1‖ := by
    linarith [dist_triangle s 1 (1 + H), mem_sphere.1 hs, dist_eq_norm s 1]
  rw [le_div_iff₀' hη]
  calc η * ‖dslope F 1 s‖ ≤ ‖(s - 1) • dslope F 1 s‖ := by grw [norm_smul, h_far]
    _ = ‖F s - F 1‖ := by rw [sub_smul_dslope]
    _ ≤ ‖F s‖ + ‖F 1‖ := norm_sub_le _ _
    _ ≤ 2 * M := by
        linarith [(hF s (sphere_subset_closedBall hs)).right,
          (hF 1 (ball_subset_closedBall h_one)).right]

/-- The normalised Taylor coefficient `(-H) ^ k H / k! · g⁽ᵏ⁾(1 + H)` of the slope `g = dslope F 1`,
that is `(F s - F 1) / (s - 1)`, is at most `4 M H / η · exp (-(k + 1) η / (2 H))` in norm if `F`
is holomorphic and at most `M` in norm on the disc about `1 + H` that reaches to `1 - η`, with
`0 < η ≤ H`. The exponential bounds the gain `(H / (H + η)) ^ (k + 1)`. -/
lemma norm_taylorCoeff_dslope_le {H η M : ℝ} (hη : 0 < η) (hηH : η ≤ H)
    (hF : ∀ s ∈ closedBall (1 + H : ℂ) (H + η), DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M) (k : ℕ) :
    ‖(-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)‖ ≤
      4 * M * H / η * rexp (-((k + 1) * (η / (2 * H)))) := by
  have hH : 0 < H := hη.trans_le hηH
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF _ (mem_closedBall_self (by positivity))).right
  have h_ratio : H / (H + η) ≤ rexp (-(η / (2 * H))) :=
    calc H / (H + η) = 1 - η / (H + η) := by field
      _ ≤ 1 - η / (2 * H) := by
        gcongr
        linarith
      _ ≤ rexp (-(η / (2 * H))) := Real.one_sub_le_exp_neg _
  calc ‖(-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)‖
      = H ^ k * H / k ! * ‖iteratedDeriv k (dslope F 1) (1 + H)‖ := by simp [abs_of_pos hH]
    _ ≤ H ^ k * H / k ! * (k ! * (2 * M / η) / (H + η) ^ k) := by
        gcongr
        exact norm_iteratedDeriv_dslope_le hH.le hη hF k
    _ = 2 * M / η * (H + η) * (H / (H + η)) ^ (k + 1) := by
        rw [div_pow]
        field
    _ ≤ 2 * M / η * (H + H) * rexp (-(η / (2 * H))) ^ (k + 1) := by gcongr
    _ = 4 * M * H / η * rexp (-((k + 1) * (η / (2 * H)))) := by
        rw [← Real.exp_nat_mul, Nat.cast_succ]
        ring_nf

/-- If `|R v - R u| ≤ L (v - u)` for all steps `0 ≤ u ≤ v ≤ u + 1`, then `R` is Lipschitz with
constant `L` on `[0, ∞)`. -/
lemma abs_sub_le_of_unit_steps
    (h_step_le : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u)) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : |R v - R u| ≤ L * |v - u| := by
  wlog huv : u ≤ v generalizing u v with h_ordered
  · simpa only [abs_sub_comm] using h_ordered hv hu (le_of_not_ge huv)
  -- Cut the interval from `u` to `v` into `n` steps of length `t ≤ 1`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v - u < n := exists_nat_gt (v - u)
  have hn_pos : (0 : ℝ) < n := (sub_nonneg.2 huv).trans_lt hn
  let t : ℝ := (v - u) / n
  have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.2 huv) hn_pos.le
  have ht_le_one : t ≤ 1 := (div_le_one hn_pos).2 hn.le
  have h_step (i : ℕ) : dist (R (u + i * t)) (R (u + (i + 1 : ℕ) * t)) ≤ L * t := by
    rw [dist_comm, Real.dist_eq, Nat.cast_succ, add_one_mul, ← add_assoc]
    simpa using
      h_step_le (u + i * t) (u + i * t + t) (by positivity) (by linarith) (by linarith)
  calc |R v - R u| = dist (R (u + (0 : ℕ) * t)) (R (u + n * t)) := by
        simp [t, mul_div_cancel₀ _ hn_pos.ne', Real.dist_eq, abs_sub_comm]
    _ ≤ ∑ _ ∈ Finset.range n, L * t :=
        dist_le_range_sum_of_dist_le (f := fun i : ℕ ↦ R (u + i * t)) n fun _ ↦ h_step _
    _ = L * |v - u| := by simp [abs_of_nonneg (sub_nonneg.2 huv), t, field]

/-- Let `R` be measurable and Lipschitz with constant `L` on `[0, ∞)`, with transform
`Φ s = ∫₀^∞ R(v) e^{(1 - s) v} dv` in `re s > 2`, and let `u, δ > 0` and `H = (k + 1) / u > 1`. The
number `(-H) ^ k H Φ⁽ᵏ⁾(1 + H) / k!` is within `L (δ + u² / ((k + 1) δ))` of `R(u)`, because the
Gamma density has mean `u` and variance `u² / (k + 1)`. -/
lemma norm_taylorCoeff_transform_sub_le_of_lipschitz (hR : Measurable R)
    (h_lip : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → |R y - R x| ≤ L * |y - x|)
    (Φ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    {u δ H : ℝ} {k : ℕ} (hu : 0 < u) (hδ : 0 < δ) (H_eq : H = (k + 1) / u) (hH : 1 < H) :
    ‖(-H) ^ k * H / k ! * iteratedDeriv k Φ (1 + H) - R u‖ ≤ L * (δ + u ^ 2 / (k + 1) / δ) := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h_lip 0 le_rfl 1 zero_le_one)
  have R_le (v : ℝ) (hv : 0 ≤ v) : |R v| ≤ (|R 0| + L) * rexp v := by
    have h_sub : |R v - R 0| ≤ L * v := by simpa [abs_of_nonneg hv] using h_lip 0 le_rfl v hv
    nlinarith [abs_sub_abs_le_abs_sub (R v) (R 0), Real.add_one_le_exp v, abs_nonneg (R 0)]
  have h_near (v : ℝ) (hv : 0 < v) : |R v - R u| ≤ L * δ + L / δ * (v - (k + 1) / H) ^ 2 := by
    have h_amgm : |v - u| ≤ δ + (v - u) ^ 2 / δ := by
      field_simp
      nlinarith [sq_nonneg (|v - u| - δ), abs_nonneg (v - u), sq_abs (v - u)]
    rw [H_eq, div_div_cancel₀ (by positivity)]
    calc |R v - R u| ≤ L * |v - u| := h_lip u hu.le v hv.le
      _ ≤ L * (δ + (v - u) ^ 2 / δ) := by gcongr
      _ = L * δ + L / δ * (v - u) ^ 2 := by ring
  refine (norm_taylorCoeff_transform_sub_le hR R_le Φ_eq hH k h_near).trans_eq ?_
  rw [H_eq]
  field

/-- For large `u` an even power of `c log u` is at most `u`, and a power of `u` is at most
`exp (√u / 2)`. -/
lemma eventually_log_pow_le_and_pow_le_exp_sqrt (c : ℝ) (A j : ℕ) : ∀ᶠ u : ℝ in atTop,
    (c * u.log) ^ (2 * A) ≤ u ∧ u ^ j ≤ rexp (√u / 2) := by
  have h_log : (fun u : ℝ ↦ (c * u.log) ^ (2 * A)) =o[atTop] id := by
    simpa [mul_pow] using
      (Real.isLittleO_pow_log_id_atTop (n := 2 * A)).const_mul_left (c ^ (2 * A))
  have h_exp : ∀ᶠ t : ℝ in atTop, ‖t ^ (2 * j)‖ ≤ ‖rexp (2⁻¹ * t)‖ :=
    (isLittleO_pow_exp_pos_mul_atTop _ (by norm_num)).eventuallyLE
  filter_upwards [h_log.eventuallyLE, Real.tendsto_sqrt_atTop.eventually h_exp,
    eventually_ge_atTop 0] with u h_log_le h_exp_le hu
  refine ⟨(le_abs_self _).trans (h_log_le.trans_eq (abs_of_nonneg hu)), ?_⟩
  simpa [pow_mul, Real.sq_sqrt hu, abs_of_nonneg hu, div_eq_inv_mul] using h_exp_le

/-- Every point `s` of the disc of radius `H + η` about `1 + H` has `re s ≥ 1 - η` and
`|s| ≤ 2 H + η + 1`, for `H ≥ 0`. -/
lemma one_sub_le_re_and_norm_le_of_mem_closedBall {H η : ℝ} (hH : 0 ≤ H) {s : ℂ}
    (hs : s ∈ closedBall (1 + H : ℂ) (H + η)) : 1 - η ≤ s.re ∧ ‖s‖ ≤ 2 * H + η + 1 := by
  rw [mem_closedBall_iff_norm] at hs
  have h_re : |s.re - (1 + H)| ≤ H + η := by simpa using (abs_re_le_norm _).trans hs
  have h_centre : ‖(1 + H : ℂ)‖ = 1 + H := mod_cast Real.norm_of_nonneg (by linarith)
  exact ⟨by linarith [abs_le.1 h_re], by linarith [norm_le_norm_sub_add s (1 + H)]⟩

/-- Let `l ≥ 1`, let `H = (k + 1) / u > 1` with `4 H ≤ u ^ (2 B + 5)`, and let `F` be holomorphic
and at most `l ^ A` on the disc of radius `H + l ^ (-A)` about `1 + H`. If `l ^ (2 A) ≤ u` and
`u ^ (3 B + 7) ≤ exp (√u / 2)`, the normalised Taylor coefficient of `dslope F 1` at `1 + H` is at
most `u ^ (-(B + 1))`: the gain is `exp (-u / (2 l ^ A)) ≤ exp (-√u / 2)`. -/
lemma norm_taylorCoeff_dslope_le_inv_pow {u l H : ℝ} {A B k : ℕ} (hu : 0 < u) (hl : 1 ≤ l)
    (H_eq : H = (k + 1) / u) (hH : 1 < H) (hH_le : 4 * H ≤ u * u ^ (2 * B + 4))
    (h_pow : l ^ (2 * A) ≤ u) (h_exp : u ^ (3 * B + 7) ≤ rexp (√u / 2))
    (hF : ∀ s ∈ closedBall (1 + H : ℂ) (H + 1 / l ^ A), DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ A) :
    ‖(-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)‖ ≤ 1 / u ^ (B + 1) := by
  have hη_le : 1 / l ^ A ≤ H := by grw [← one_le_pow₀ hl, ← hH, div_one]
  have h_sqrt : l ^ A ≤ √u := Real.le_sqrt_of_sq_le (by rwa [← pow_mul, mul_comm])
  have h_gain : √u / 2 ≤ (k + 1) * (1 / l ^ A / (2 * H)) :=
    calc √u / 2 = u / √u / 2 := by rw [Real.div_sqrt]
      _ ≤ u / l ^ A / 2 := by gcongr
      _ = (k + 1) * (1 / l ^ A / (2 * H)) := by
        rw [H_eq]
        field
  calc ‖(-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)‖
      ≤ 4 * l ^ A * H / (1 / l ^ A) * rexp (-((k + 1) * (1 / l ^ A / (2 * H)))) :=
        norm_taylorCoeff_dslope_le (by positivity) hη_le hF k
    _ = l ^ (2 * A) * (4 * H) / rexp ((k + 1) * (1 / l ^ A / (2 * H))) := by
        rw [Real.exp_neg]
        field
    _ ≤ u * (u * u ^ (2 * B + 4)) / u ^ (3 * B + 7) := by
        grw [h_pow, hH_le, ← h_gain, ← h_exp]
    _ = 1 / u ^ (B + 1) := by field

/-- **Tauberian theorem.** Let `R` be measurable and Lipschitz on `v ≥ 0` (it suffices to test steps
of length at most `1`), with transform `∫₀^∞ R(v) e^{(1 - s) v} dv = (F s - F 1) / (s - 1)` in
`re s > 2`. Suppose that for all large `l` the function `F` is holomorphic and at most `l ^ A` on
`re s ≥ 1 - l ^ (-A)`, `|s| ≤ e ^ l`. Then `|R(u)| ≤ u ^ (-B)` for every `B` and all large `u`. -/
theorem eventually_abs_le_inv_pow_of_transform (hR : Measurable R)
    (h_lip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u))
    (h_transform : ∀ s : ℂ, 2 < s.re →
      (F s - F 1) / (s - 1) = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v)) {A : ℕ}
    (hF : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ A) (B : ℕ) :
    ∀ᶠ u : ℝ in atTop, |R u| ≤ 1 / u ^ B := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h_lip 0 1 le_rfl zero_le_one (by simp))
  have Φ_eq (s : ℂ) (hs : 2 < s.re) :
      dslope F 1 s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v) := by
    have hs_ne : s ≠ 1 := fun h ↦ by norm_num [h] at hs
    rw [← h_transform s hs, dslope_of_ne _ hs_ne, slope_def_field]
  have h_log : Tendsto (fun u : ℝ ↦ (2 * B + 5 : ℕ) * u.log) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by positivity)
  -- Compare `R u` with one normalised Taylor coefficient of `dslope F 1` at a point `1 + H`: the
  -- two differ by `O(u ^ (-(B + 1)))`, and Cauchy's estimate makes the coefficient as small.
  filter_upwards [h_log.eventually hF, h_log.eventually_ge_atTop 1, eventually_ge_atTop (2 * L + 8),
    eventually_log_pow_le_and_pow_le_exp_sqrt (2 * B + 5 : ℕ) A (3 * B + 7)]
    with u hF_region hl_one hu_large ⟨h_log_pow_le, h_pow_le_exp⟩
  -- Take `k + 1 ≈ u ^ (2 B + 4)` and `H = (k + 1) / u`, so that the Gamma density has mean `u` and
  -- standard deviation `u / √(k + 1) ≤ u ^ (-(B + 1))`. With `l = (2 B + 5) log u` and
  -- `η = l ^ (-A)` the disc of radius `H + η` about `1 + H` lies in the region of `hF_region`.
  set l : ℝ := (2 * B + 5 : ℕ) * u.log with l_def
  have hu_one : 1 ≤ u := by linarith
  have hu_pos : 0 < u := one_pos.trans_le hu_one
  let k : ℕ := ⌊u ^ (2 * B + 4)⌋₊
  have hk_ge : u ^ (2 * B + 4) ≤ k + 1 := (Nat.lt_floor_add_one _).le
  have hk_le : (k : ℝ) ≤ u ^ (2 * B + 4) := Nat.floor_le (by positivity)
  let H : ℝ := (k + 1) / u
  have hH_gt : 1 < H :=
    (one_lt_div hu_pos).2 ((lt_self_pow₀ (by linarith) (by omega)).trans_le hk_ge)
  have hH_le : H ≤ 2 * u ^ (2 * B + 4) :=
    (div_le_self (by positivity) hu_one).trans (by linarith [one_le_pow₀ hu_one (n := 2 * B + 4)])
  let η : ℝ := 1 / l ^ A
  have hη_le : η ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ hl_one)
  let coeff : ℂ := (-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)
  -- As `u ≥ 8`, the factor `u` absorbs the numerical constants below.
  have h_const_mul_le : 8 * u ^ (2 * B + 4) ≤ u * u ^ (2 * B + 4) := by nlinarith
  have h_close : ‖coeff - R u‖ ≤ 2 * L / u ^ (B + 1) :=
    calc ‖coeff - R u‖ ≤ L * (1 / u ^ (B + 1) + u ^ 2 / (k + 1) / (1 / u ^ (B + 1))) :=
          norm_taylorCoeff_transform_sub_le_of_lipschitz hR
            (fun x hx y hy ↦ abs_sub_le_of_unit_steps h_lip hx hy) Φ_eq hu_pos (by positivity)
            rfl hH_gt
      _ ≤ L * (1 / u ^ (B + 1) + u ^ 2 / u ^ (2 * B + 4) / (1 / u ^ (B + 1))) := by gcongr
      _ = 2 * L / u ^ (B + 1) := by field
  have h_disc (s : ℂ) (hs : s ∈ closedBall (1 + H : ℂ) (H + η)) :
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ A := by
    obtain ⟨h_re, h_norm⟩ := one_sub_le_re_and_norm_le_of_mem_closedBall (by positivity) hs
    refine hF_region s h_re (h_norm.trans ?_)
    rw [l_def, Real.exp_nat_mul, Real.exp_log hu_pos, pow_succ']
    linarith
  have h_small : ‖coeff‖ ≤ 1 / u ^ (B + 1) :=
    norm_taylorCoeff_dslope_le_inv_pow hu_pos hl_one rfl hH_gt (by linarith) h_log_pow_le
      h_pow_le_exp h_disc
  calc |R u| = ‖coeff - (coeff - R u)‖ := by simp
    _ ≤ 1 / u ^ (B + 1) + 2 * L / u ^ (B + 1) := norm_sub_le_of_le h_small h_close
    _ = (1 + 2 * L) / u / u ^ B := by field
    _ ≤ 1 / u ^ B := by grw [(div_le_one hu_pos).2 (by linarith : 1 + 2 * L ≤ u)]

end Tauberian

section Growth

open Complex Real Set Filter Topology MeasureTheory Metric Asymptotics DirichletCharacter
  HadamardThreeLines
open scoped Classical


section Transform

variable {r : ℝ → ℂ} {C : ℝ} {s : ℂ}

/-- If `|r| ≤ C` on `(1, ∞)`, then the integrand of `∫₁^∞ r(t) t ^ (-s - 1) dt` is dominated by
`C t ^ (-re s - 1)`. -/
lemma norm_mul_cpow_neg_add_one_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) {t : ℝ} (ht : 1 < t) :
    ‖r t * t ^ (-(s + 1))‖ ≤ C * t ^ (-(s.re + 1)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (one_pos.trans ht), neg_re, add_re, one_re]
  exact mul_le_mul_of_nonneg_right (h_bound t ht) (by positivity)

/-- For a bounded measurable `r`, the integral `∫₁^∞ r(t) t ^ (-s - 1) dt` converges in
`re s > 0`. -/
lemma integrableOn_mul_cpow_of_bounded (hr : Measurable r) (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C)
    (hs : 0 < s.re) : IntegrableOn (fun t : ℝ ↦ r t * t ^ (-(s + 1))) (Ioi 1) := by
  have h_exp : -(s.re + 1) < -1 := by linarith
  exact ((integrableOn_Ioi_rpow_of_lt h_exp one_pos).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)

/-- If `|r| ≤ C` on `(1, ∞)`, then `|∫₁^∞ r(t) t ^ (-s - 1) dt| ≤ C / re s` for `re s > 0`. -/
lemma norm_integral_mul_cpow_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) (hs : 0 < s.re) :
    ‖∫ t : ℝ in Ioi (1 : ℝ), r t * t ^ (-(s + 1))‖ ≤ C / s.re := by
  have h_exp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), C * t ^ (-(s.re + 1)) :=
      norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt h_exp one_pos).const_mul C)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)
    _ = C / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt h_exp one_pos, Real.one_rpow, neg_add,
        neg_add_cancel_right, neg_div_neg_eq, mul_one_div]

/-- For a bounded measurable `r`, the integral `∫₁^∞ r(t) t ^ (-s - 1) dt` is holomorphic in
`re s > 0`. -/
lemma differentiableAt_integral_mul_cpow (hr : Measurable r)
    (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∫ t : ℝ in Ioi (1 : ℝ), r t * t ^ (-(z + 1))) s := by
  -- The integral is the Mellin transform at `-z` of `r` cut off below `1`. This function is
  -- bounded and vanishes near `0`, so its transform is holomorphic to the left of `0`.
  let f : ℝ → ℂ := (Ioi 1).indicator r
  have h_mellin (z : ℂ) : ∫ t in Ioi (1 : ℝ), r t * t ^ (-(z + 1)) = mellin f (-z) := by
    rw [mellin, ← inter_eq_right.2 (Ioi_subset_Ioi zero_le_one),
      ← setIntegral_indicator measurableSet_Ioi]
    simp [f, indicator, mul_comm, sub_eq_add_neg, add_comm]
  have f_bound (t : ℝ) : ‖f t‖ ≤ |C| := by
    by_cases ht : 1 < t <;> simp [f, ht, (h_bound t _).trans (le_abs_self C)]
  have f_loc : LocallyIntegrable f :=
    (locallyIntegrable_const |C|).mono (hr.indicator measurableSet_Ioi).aestronglyMeasurable
      (.of_forall fun t ↦ by simpa using f_bound t)
  have f_top : f =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    .of_bound |C| (.of_forall fun t ↦ by simpa using f_bound t)
  have f_bot : f =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(-s.re - 1)) := by
    refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t (ht : t < 1)
    simp [f, ht.le]
  simp only [h_mellin]
  exact (mellin_differentiableAt_of_isBigO_rpow (f_loc.locallyIntegrableOn _) f_top
    (by simpa : (-s).re < 0) f_bot (by simp)).comp s differentiableAt_id.neg

end Transform

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}

/-- The mean value of a Dirichlet character over the classes modulo `N`. -/
def charMean : ℂ := (∑ a : ZMod N, χ a) / N

/-- The mean value of a Dirichlet character has absolute value at most `1`. -/
lemma norm_charMean_le_one : ‖charMean χ‖ ≤ 1 := by
  have h_sum : ‖∑ a : ZMod N, χ a‖ ≤ N := by
    simpa using norm_sum_le_of_le Finset.univ fun a _ ↦ χ.norm_le_one a
  rw [charMean, norm_div, Complex.norm_natCast]
  exact div_le_one_of_le₀ h_sum N.cast_nonneg

/-- The mean value of a nonprincipal Dirichlet character is `0`. -/
lemma charMean_eq_zero (hχ : χ ≠ 1) : charMean χ = 0 := by
  rw [charMean, MulChar.sum_eq_zero_of_ne_one hχ, zero_div]

/-- A sum of `χ` over `N` consecutive integers is `N` times the mean value `charMean χ` of `χ`,
that is, the sum over all classes modulo `N`. -/
lemma sum_range_char_add (M : ℕ) :
    ∑ n ∈ Finset.range N, χ (M + n : ℕ) = N * charMean χ := by
  rw [charMean, mul_div_cancel₀ _ (NeZero.natCast_ne N ℂ),
    ← Equiv.sum_comp (Equiv.addLeft (M : ZMod N))]
  -- `n ↦ n mod N` is a bijection from `{0, …, N - 1}` to `ZMod N`.
  have val_natCast : ∀ n ∈ Finset.range N, (n : ZMod N).val = n :=
    fun n hn ↦ ZMod.val_natCast_of_lt (Finset.mem_range.1 hn)
  exact Finset.sum_nbij' (fun n ↦ (n : ZMod N)) ZMod.val (by simp) (by simp [ZMod.val_lt])
    val_natCast (fun a _ ↦ ZMod.natCast_zmod_val a) (by simp)

/-- The sum of the values of `χ` up to `x` differs from `x` times the mean value `charMean χ` by at
most `2 N`. -/
lemma norm_sum_char_sub_le {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n - charMean χ * x‖ ≤ 2 * N := by
  -- The sums `S M` of `χ` less its mean have period `N`, so fewer than `N` terms count.
  let S (M : ℕ) : ℂ := ∑ n ∈ Finset.range M, (χ (1 + n : ℕ) - charMean χ)
  have S_periodic : Function.Periodic S N := by
    intro M
    -- The `N` terms by which `S (M + N)` exceeds `S M` add up to `0`.
    simp only [S, Finset.sum_range_add, add_eq_left, ← add_assoc]
    rw [Finset.sum_sub_distrib, sum_range_char_add, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sub_self]
  have S_le (M : ℕ) : ‖S M‖ ≤ 2 * M := by
    have term_le (n : ℕ) : ‖χ (1 + n : ℕ) - charMean χ‖ ≤ 2 :=
      (norm_sub_le_of_le (χ.norm_le_one _) (norm_charMean_le_one χ)).trans_eq one_add_one_eq_two
    exact (norm_sum_le_of_le (Finset.range M) fun n _ ↦ term_le n).trans_eq (by simp [mul_comm])
  have h_mod : ((⌊x⌋₊ % N : ℕ) : ℝ) + 1 ≤ N := mod_cast Nat.mod_lt _ (NeZero.pos N)
  have h_split : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n - charMean χ * x =
      S ⌊x⌋₊ - charMean χ * (x - ⌊x⌋₊ : ℝ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [S, Finset.sum_sub_distrib]
    ring
  calc
    _ ≤ ‖S (⌊x⌋₊ % N)‖ + ‖charMean χ‖ * |x - ⌊x⌋₊| := by
      rw [h_split, S_periodic.map_mod_nat, ← Real.norm_eq_abs, ← norm_real, ← norm_mul]
      exact norm_sub_le _ _
    _ ≤ 2 * (⌊x⌋₊ % N : ℕ) + 1 * 1 := by
      gcongr
      exacts [S_le _, norm_charMean_le_one χ, Nat.abs_sub_floor_le hx]
    _ ≤ 2 * N := by linarith

omit [NeZero N] in
/-- If `re s ≥ 1 + 1 / A` with `A > 0`, then `|L(s, χ)| ≤ 1 + A`, since the Dirichlet series of
`χ` is dominated by `ζ(re s)`. -/
lemma norm_LSeries_char_le {A : ℝ} (hA : 0 < A) (hs : 1 + 1 / A ≤ s.re) :
    ‖LSeries (fun n : ℕ ↦ χ n) s‖ ≤ 1 + A := by
  have hs_one : 1 < s.re := by linarith [one_div_pos.2 hA]
  have h_summable : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ s.re :=
    Real.summable_one_div_nat_rpow.2 hs_one
  have term_le (n : ℕ) : ‖LSeries.term (χ ·) s n‖ ≤ 1 / (n : ℝ) ^ s.re := by
    rw [LSeries.norm_term_eq]
    split_ifs
    · positivity
    · exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
  -- `ζ(σ) - 1 / (σ - 1) = 1 - σ T` with `T ≥ 0`
  have zeta_le : ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s.re ≤ 1 + 1 / (s.re - 1) := by
    have h_nonneg : 0 ≤ s.re * ZetaAsymptotics.termTSum s.re :=
      mul_nonneg (by linarith) (tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg _ _)
    linarith [ZetaAsymptotics.zeta_limit_aux1 hs_one]
  calc
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := tsum_of_norm_bounded h_summable.hasSum term_le
    _ = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s.re := by
      rw [h_summable.tsum_eq_zero_add]
      simp [Real.zero_rpow (one_pos.trans hs_one).ne']
    _ ≤ 1 + 1 / (s.re - 1) := zeta_le
    _ ≤ 1 + A := by linarith [(one_div_le hA (sub_pos.2 hs_one)).1 (by linarith)]

/-- `𝖿_χ(s)` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal. The entire function `entireL χ`
has the factor `s - 1` in that case; dividing by `s` keeps the size of `L(s, χ)` for large `|s|`. -/
def regularL (s : ℂ) : ℂ := entireL χ s / if χ = 1 then s else 1

/-- `𝖿_χ` (`regularL χ`: `L(s, χ)`, times `(s - 1) / s` if `χ` is principal) is holomorphic in
`re s > 0`. -/
lemma differentiableAt_regularL (hs : 0 < s.re) : DifferentiableAt ℂ (regularL χ) s := by
  have h_denom_diff : DifferentiableAt ℂ (fun z : ℂ ↦ if χ = 1 then z else 1) s := by
    split_ifs <;> fun_prop
  have h_denom_ne : (if χ = 1 then s else 1) ≠ 0 := by
    split_ifs
    exacts [ne_zero_of_re_pos hs, one_ne_zero]
  exact (Rand.entireL_analyticAt χ s).differentiableAt.div h_denom_diff h_denom_ne

/-- In `re s > 1` the regularised function `𝖿_χ` (`regularL χ`) is `L(s, χ) (s - δ) / s`, with
`δ = 1` if `χ` is principal and `δ = 0` otherwise. -/
lemma regularL_eq (hs : 1 < s.re) :
    regularL χ s = LSeries (fun n : ℕ ↦ χ n) s / s * (s - if χ = 1 then 1 else 0) := by
  have hs_zero : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  rw [regularL, entireL, ← χ.LFunction_eq_LSeries hs]
  split_ifs with hχ
  · rw [hχ, LFunctionTrivChar₁, Function.update_of_ne (ne_of_apply_ne re hs.ne')]
    ring
  · field

/-- `|s - δ| ≤ |s|` in `re s ≥ 1 / 2`, where `δ` is `1` or `0` as the proposition `p` holds or
not (in the uses, `p` says that a character is principal). -/
lemma norm_sub_ite_le {p : Prop} [Decidable p] (hs : 1 / 2 ≤ s.re) :
    ‖s - if p then 1 else 0‖ ≤ ‖s‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  split_ifs
  · simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im]
    -- For `δ = 1` this is `(re s - 1)² ≤ (re s)²`.
    linarith
  · simp

/-- Partial summation: `|𝖿_χ(s)| ≤ 1 + 4 N |s|` in `re s ≥ 1 / 2`, where `𝖿_χ` (`regularL χ`) is
`L(s, χ)`, times `(s - 1) / s` if `χ` is principal, and `N` is the modulus of `χ`. -/
lemma norm_regularL_le_linear (hs : 1 / 2 ≤ s.re) : ‖regularL χ s‖ ≤ 1 + 4 * N * ‖s‖ := by
  -- Write `∑_{n ≤ t} χ(n) = κ t + r(t)` with `|r| ≤ 2 N`. Then `𝖿_χ = κ + (s - δ) Φ`, where
  -- `Φ(s) = ∫₁^∞ r(t) t ^ (-s - 1) dt`, first in `re s > 1` and then, by the identity theorem,
  -- in `re s > 0`.
  let κ : ℂ := charMean χ
  let δ : ℂ := if χ = 1 then 1 else 0
  let r (t : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n - κ * t
  let Φ (z : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), r t * t ^ (-(z + 1))
  have r_meas : Measurable r :=
    ((measurable_of_countable fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, χ n).comp
      Nat.measurable_floor).sub (by fun_prop)
  have r_le (t : ℝ) (ht : 1 < t) : ‖r t‖ ≤ 2 * N := norm_sum_char_sub_le χ (by linarith)
  have series_eq (z : ℂ) (hz : 1 < z.re) :
      LSeries (fun n : ℕ ↦ χ n) z = z * (Φ z + κ / (z - 1)) := by
    have h_exp : (-z).re < -1 := by simpa
    have h_sum : (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, ‖χ n‖) =O[atTop]
        fun M : ℕ ↦ (M : ℝ) ^ (1 : ℝ) := by
      refine isBigO_of_le _ fun M ↦ ?_
      have sum_le : ∑ n ∈ Finset.Icc 1 M, ‖χ n‖ ≤ M := by
        simpa using (Finset.Icc 1 M).sum_le_card_nsmul _ 1 fun n _ ↦ χ.norm_le_one n
      simpa [abs_of_nonneg, Finset.sum_nonneg] using sum_le
    have h_main : κ / (z - 1) = ∫ t in Ioi (1 : ℝ), κ * t ^ (-z) := by
      rw [integral_const_mul, integral_Ioi_cpow_of_lt h_exp one_pos, ofReal_one, one_cpow,
        neg_add_eq_sub, ← neg_sub z, neg_div_neg_eq, mul_one_div]
    have h_int_r : IntegrableOn (fun t : ℝ ↦ r t * t ^ (-(z + 1))) (Ioi 1) :=
      integrableOn_mul_cpow_of_bounded r_meas r_le (by linarith)
    have h_int_main : IntegrableOn (fun t : ℝ ↦ κ * t ^ (-z)) (Ioi 1) :=
      (integrableOn_Ioi_cpow_of_lt h_exp one_pos).const_mul κ
    rw [LSeries_eq_mul_integral' _ zero_le_one hz h_sum, h_main,
      ← integral_add h_int_r h_int_main]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans ht).ne'
    simp only [r, neg_add, cpow_add _ _ ht_ne, cpow_neg_one]
    field
  have far_right (z : ℂ) (hz : 1 < z.re) : regularL χ z = κ + Φ z * (z - δ) := by
    have hz_one : z - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hz)
    rw [regularL_eq χ hz, series_eq z hz, mul_div_cancel_left₀ _ (ne_zero_of_re_pos (by linarith))]
    by_cases hχ : χ = 1
    · simp only [δ, ite_eq_left hχ]
      field
    · simp [δ, κ, ite_eq_right hχ, charMean_eq_zero χ hχ]
  have identity : EqOn (regularL χ) (fun z ↦ κ + Φ z * (z - δ)) {z : ℂ | 0 < z.re} := by
    have analytic {F : ℂ → ℂ} (hF : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ F z) :
        AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} :=
      DifferentiableOn.analyticOnNhd (fun z hz ↦ (hF z hz).differentiableWithinAt) (isOpen_re_gt 0)
    have h_right : AnalyticOnNhd ℂ (fun z ↦ κ + Φ z * (z - δ)) {z : ℂ | 0 < z.re} :=
      analytic fun z hz ↦
        ((differentiableAt_integral_mul_cpow r_meas r_le hz).mul (by fun_prop)).const_add κ
    have h_near_two : regularL χ =ᶠ[𝓝 2] fun z ↦ κ + Φ z * (z - δ) :=
      eventually_of_mem ((isOpen_re_gt 1).mem_nhds (by simp)) far_right
    exact (analytic fun z ↦ differentiableAt_regularL χ).eqOn_of_preconnected_of_eventuallyEq
      h_right (convex_halfSpace_re_gt 0).isPreconnected (by simp) h_near_two
  have hs_pos : 0 < s.re := by linarith
  calc
    ‖regularL χ s‖ ≤ ‖κ‖ + ‖Φ s‖ * ‖s - δ‖ := by
      rw [identity hs_pos, ← norm_mul]
      exact norm_add_le _ _
    _ ≤ 1 + 2 * N / s.re * ‖s‖ := by
      gcongr
      exacts [norm_charMean_le_one χ, norm_integral_mul_cpow_le r_le hs_pos, norm_sub_ite_le hs]
    _ ≤ 1 + 2 * N / (1 / 2) * ‖s‖ := by gcongr
    _ = 1 + 4 * N * ‖s‖ := by ring

/-- For `l ≥ 1` and `re s > 1`, at distance at least `1 / l` from `1` if `χ` is principal, we have
`|L(s, χ)| ≤ 2 l |𝖿_χ(s)|`, where `𝖿_χ` (`regularL χ`) is `L(s, χ)`, times `(s - 1) / s` if `χ` is
principal. -/
lemma norm_LSeries_le_mul_norm_regularL (hs : 1 < s.re) (hl : 1 ≤ l)
    (h_far : χ = 1 → 1 / l ≤ ‖s - 1‖) :
    ‖LSeries (fun n : ℕ ↦ χ n) s‖ ≤ 2 * l * ‖regularL χ s‖ := by
  have hs_norm : 1 < ‖s‖ := hs.trans_le (re_le_norm s)
  have norm_le : ‖s‖ ≤ 2 * l * ‖s - if χ = 1 then 1 else 0‖ := by
    split_ifs with hχ
    · have h_one : 1 ≤ ‖s - 1‖ * l := (div_le_iff₀ (by linarith)).1 (h_far hχ)
      nlinarith [norm_nonneg (s - 1), norm_le_norm_sub_add s 1, norm_one (α := ℂ)]
    · simpa using le_mul_of_one_le_left (norm_nonneg s) (by linarith : 1 ≤ 2 * l)
  calc
    ‖LSeries (χ ·) s‖ = ‖LSeries (χ ·) s‖ / ‖s‖ * ‖s‖ := by field
    _ ≤ ‖LSeries (χ ·) s‖ / ‖s‖ * (2 * l * ‖s - if χ = 1 then 1 else 0‖) := by gcongr
    _ = 2 * l * ‖regularL χ s‖ := by simp [regularL_eq χ hs]; ring

/-- If `l ≥ 10¹⁰` and the modulus `N` is at most `e^l`, then `|𝖿_χ(s)| ≤ l²` for
`re s ≥ 1 - 1 / l` and `|s| ≤ 3 e^l`. Here `𝖿_χ` (`regularL χ`) is `L(s, χ)`, times
`(s - 1) / s` if `χ` is principal. -/
lemma norm_regularL_le_sq (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) (h_re : 1 - 1 / l ≤ s.re)
    (h_norm : ‖s‖ ≤ 3 * rexp l) : ‖regularL χ s‖ ≤ l ^ 2 := by
  -- Apply the three-lines theorem to `g(z) = 𝖿_χ(z) / (z - s + 2)` on the strip
  -- `a ≤ re z ≤ a + 1 / 3` whose right edge lies at `re s + 2 / l ≥ 1 + 1 / l`. The left edge,
  -- where `|g| ≤ e^(3 l)`, has the weight `6 / l` at `s`. The denominator makes `g` bounded; it
  -- has modulus at least `1` on the strip and is `2` at `s`.
  have inv_pos : 0 < 1 / l := by positivity
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have exp_ge : l + 1 ≤ rexp l := add_one_le_exp l
  set a : ℝ := s.re + 2 * (1 / l) - 1 / 3 with ha
  let g (z : ℂ) : ℂ := regularL χ z / (z - (s - 2))
  have denom_ge (z : ℂ) (hz : a ≤ z.re) : 1 ≤ ‖z - (s - 2)‖ :=
    le_trans (by simp; linarith) (re_le_norm _)
  have g_le_exp_cube (z : ℂ) (hz : a ≤ z.re) : ‖g z‖ ≤ rexp l ^ 3 := by
    have h_denom : 1 ≤ ‖z - (s - 2)‖ := denom_ge z hz
    have hz_norm : ‖z‖ ≤ 4 * rexp l * ‖z - (s - 2)‖ := by
      nlinarith [norm_le_norm_sub_add z (s - 2), norm_sub_le s 2, Complex.norm_two]
    rw [norm_div, div_le_iff₀ (by linarith)]
    calc
      ‖regularL χ z‖ ≤ 1 + 4 * N * ‖z‖ := norm_regularL_le_linear χ (by linarith)
      _ ≤ 1 * ‖z - (s - 2)‖ + 4 * rexp l * (4 * rexp l * ‖z - (s - 2)‖) := by
        gcongr
        linarith
      _ = (1 + 16 * rexp l ^ 2) * ‖z - (s - 2)‖ := by ring
      _ ≤ rexp l ^ 3 * ‖z - (s - 2)‖ := by
        gcongr
        nlinarith [sq_nonneg (rexp l), mul_le_mul exp_ge exp_ge]
  have right_edge (z : ℂ) (hz : z.re = a + 1 / 3) : ‖g z‖ ≤ 1 + l := by
    have hz_norm : 0 < ‖z‖ := by linarith [re_le_norm z]
    calc
      ‖g z‖ ≤ ‖regularL χ z‖ :=
        (norm_div _ _).trans_le (div_le_self (norm_nonneg _) (denom_ge z (by linarith)))
      _ ≤ ‖LSeries (χ ·) z‖ / ‖z‖ * ‖z‖ := by
        rw [regularL_eq χ (by linarith), norm_mul, norm_div]
        gcongr
        exact norm_sub_ite_le (by linarith)
      _ = ‖LSeries (χ ·) z‖ := div_mul_cancel₀ _ hz_norm.ne'
      _ ≤ 1 + l := by
        have h_re_right : 1 + 1 / l ≤ z.re := by linarith
        exact norm_LSeries_char_le χ (by linarith) h_re_right
  have g_diff : DiffContOnCl ℂ g (verticalStrip a (a + 1 / 3)) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [verticalStrip, closure_preimage_re, closure_Ioo (by linarith)] at hz
    obtain ⟨hz_left, -⟩ : a ≤ z.re ∧ z.re ≤ a + 1 / 3 := hz
    have hz_pos : 0 < z.re := by linarith
    have h_denom : z - (s - 2) ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (denom_ge z hz_left))
    exact ((differentiableAt_regularL χ hz_pos).fun_div (by fun_prop)
      h_denom).differentiableWithinAt
  have weight : (s.re - a) / (a + 1 / 3 - a) = 1 - 6 / l := by rw [ha]; ring
  have three_lines : ‖g s‖ ≤ (rexp l ^ 3) ^ (1 - (1 - 6 / l)) * (1 + l) ^ (1 - 6 / l) := by
    have hs_strip : s ∈ verticalClosedStrip a (a + 1 / 3) := ⟨by linarith, by linarith⟩
    have g_bdd : BddAbove ((norm ∘ g) '' verticalClosedStrip a (a + 1 / 3)) :=
      ⟨rexp l ^ 3, forall_mem_image.2 fun z ⟨hz, _⟩ ↦ g_le_exp_cube z hz⟩
    rw [← weight]
    exact norm_le_interp_of_mem_verticalClosedStrip' (by linarith) hs_strip g_diff g_bdd
      (fun z hz ↦ g_le_exp_cube z hz.ge) right_edge
  have left_factor : (rexp l ^ 3) ^ (1 - (1 - 6 / l)) ≤ 3 ^ 18 := by
    have h_exp : ((3 : ℕ) * l) * (1 - (1 - 6 / l)) = (18 : ℕ) * 1 := by field
    rw [← Real.exp_nat_mul, ← Real.exp_mul, h_exp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_nonneg 1) exp_one_lt_three.le 18
  have right_factor : (1 + l) ^ (1 - 6 / l) ≤ 1 + l :=
    rpow_le_self_of_one_le (by linarith) (sub_le_self 1 (by positivity))
  calc
    ‖regularL χ s‖ = 2 * ‖g s‖ := by simp [g, mul_div_cancel₀]
    _ ≤ 2 * (3 ^ 18 * (1 + l)) := by grw [three_lines, left_factor, right_factor]
    _ ≤ l ^ 2 := by nlinarith

/-- Cauchy's estimate: if `l ≥ 10¹⁰` and the modulus `N` is at most `e^l`, then `|𝖿_χ'(s)| ≤ 2 l³`
for `re s ≥ 1 - 1 / (2 l)` and `|s| ≤ 2 e^l`. Here `𝖿_χ` (`regularL χ`) is `L(s, χ)`, times
`(s - 1) / s` if `χ` is principal. -/
lemma norm_deriv_regularL_le (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) (h_re : 1 - 1 / l / 2 ≤ s.re)
    (h_norm : ‖s‖ ≤ 2 * rexp l) : ‖deriv (regularL χ) s‖ ≤ 2 * l ^ 3 := by
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have disc (z : ℂ) (hz : z ∈ closedBall s (1 / l / 2)) :
      1 - 1 / l ≤ z.re ∧ ‖z‖ ≤ 3 * rexp l := by
    rw [mem_closedBall_iff_norm] at hz
    exact ⟨by linarith [neg_le_of_abs_le (abs_re_le_norm (z - s)), sub_re z s],
      by linarith [norm_le_norm_sub_add z s, add_one_le_exp l]⟩
  have h_diff : DiffContOnCl ℂ (regularL χ) (ball s (1 / l / 2)) :=
    DifferentiableOn.diffContOnCl_ball (fun z hz ↦ (differentiableAt_regularL χ
      (by linarith [(disc z hz).1])).differentiableWithinAt) subset_rfl
  have h_sphere (z : ℂ) (hz : z ∈ sphere s (1 / l / 2)) : ‖regularL χ z‖ ≤ l ^ 2 := by
    obtain ⟨hz_re, hz_norm⟩ := disc z (sphere_subset_closedBall hz)
    exact norm_regularL_le_sq χ hl hN hz_re hz_norm
  calc
    _ ≤ l ^ 2 / (1 / l / 2) :=
      norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) h_diff h_sphere
    _ = 2 * l ^ 3 := by field

end Growth

section ZeroFree

open Complex Real Filter Topology Metric


variable {N : ℕ} [NeZero N]

/-- For all sufficiently small real `r`, the regularized L-function `regularL χ` (`L(s, χ)`, times
`(s - 1) / s` if `χ` is principal) has absolute value at least `r` within distance `r` of `1`. -/
lemma eventually_le_norm_regularL (χ : DirichletCharacter ℂ N) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ s : ℂ, ‖s - 1‖ ≤ r → r ≤ ‖regularL χ s‖ := by
  have h_pos : 0 < ‖regularL χ 1‖ := by simp [regularL, Rand.entireL_ne_zero_of_re χ (s := 1) le_rfl]
  have h_near : ∀ᶠ s : ℂ in 𝓝 1, ‖regularL χ 1‖ / 2 ≤ ‖regularL χ s‖ :=
    (differentiableAt_regularL χ one_pos).continuousAt.norm.eventually_const_le (half_lt_self h_pos)
  filter_upwards [eventually_le_nhds (half_pos h_pos), eventually_closedBall_subset h_near]
    with r hr h_ball s hs using hr.trans (h_ball (mem_closedBall_iff_norm.2 hs))

/-- A lower bound from the 3-4-1 inequality. Let `l ≥ 10¹⁰`, `N ≤ e^l` and `0 < η ≤ 1`, and write
`𝖿_χ` for `regularL χ`, that is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal. Then
`η³ ≤ 256 l⁷ |𝖿_χ(s)|⁴` for `re s ≥ 1 + η` and `|s| ≤ 3 e^l / 2`, if `χ²` is not principal or
`|s - 1| ≥ 1 / l`. -/
lemma pow_three_le_mul_norm_regularL_pow (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1)
    (h_far : χ ^ 2 = 1 → 1 / l ≤ ‖s - 1‖) (h_re : 1 + η ≤ s.re)
    (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    η ^ 3 ≤ 256 * l ^ 7 * ‖regularL χ s‖ ^ 4 := by
  have hl_one : 1 ≤ l := by linarith
  -- the three points are `re s`, `s` and `s₂ = re s + 2 i im s`
  let s₂ : ℂ := s + s.im * I
  have re_s₂ : s₂.re = s.re := by simp [s₂]
  have norm_s₂ : ‖s₂‖ ≤ 3 * rexp l := by
    have h_im : ‖s.im * I‖ ≤ ‖s‖ := by simpa using abs_im_le_norm s
    linarith [norm_add_le s (s.im * I)]
  have dist_s₂ : ‖s - 1‖ ≤ ‖s₂ - 1‖ := by
    have h_sq : ‖s₂ - 1‖ ^ 2 = ‖s - 1‖ ^ 2 + 3 * s.im ^ 2 := by
      have im_s₂ : s₂.im = 2 * s.im := by simp [s₂, two_mul]
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, re_s₂, im_s₂, one_im]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [sq_nonneg s.im])
  have product : 1 ≤ ‖LSeries ((1 : DirichletCharacter ℂ N) ·) s.re‖ ^ 3 * ‖LSeries (χ ·) s‖ ^ 4 *
      ‖LSeries ((χ ^ 2) ·) s₂‖ := by
    have at_re : (1 : ℂ) + (s.re - 1 : ℝ) = s.re := by simp
    have at_s : s.re + I * s.im = s := by rw [mul_comm, re_add_im]
    have at_s₂ : s.re + 2 * I * s.im = s₂ := by linear_combination at_s
    simpa only [at_re, at_s, at_s₂, norm_mul, norm_pow, ge_iff_le] using
      χ.norm_LSeries_product_ge_one (by linarith : 0 < s.re - 1) s.im
  have trivial_char_le : ‖LSeries ((1 : DirichletCharacter ℂ N) ·) s.re‖ ≤ 2 / η := calc
    _ ≤ 1 + 1 / η := norm_LSeries_char_le 1 (one_div_pos.2 hη) (by simpa using h_re)
    _ ≤ 1 / η + 1 / η := by linarith [one_le_one_div hη hη_le]
    _ = 2 / η := by ring
  have char_le : ‖LSeries (χ ·) s‖ ≤ 2 * l * ‖regularL χ s‖ :=
    norm_LSeries_le_mul_norm_regularL χ (by linarith) hl_one fun hχ ↦ h_far (by simp [hχ])
  have sq_char_le : ‖LSeries ((χ ^ 2) ·) s₂‖ ≤ 2 * l * l ^ 2 := by
    have h_far₂ : χ ^ 2 = 1 → 1 / l ≤ ‖s₂ - 1‖ := fun hχ ↦ (h_far hχ).trans dist_s₂
    have re_s₂_ge : 1 - 1 / l ≤ s₂.re := by linarith [one_div_pos.2 (one_pos.trans_le hl_one)]
    grw [norm_LSeries_le_mul_norm_regularL (χ ^ 2) (by linarith) hl_one h_far₂,
      norm_regularL_le_sq (χ ^ 2) hl hN re_s₂_ge norm_s₂]
  calc η ^ 3 ≤ η ^ 3 * ((2 / η) ^ 3 * (2 * l * ‖regularL χ s‖) ^ 4 * (2 * l * l ^ 2)) := by
        grw [← trivial_char_le, ← char_le, ← sq_char_le, ← product, mul_one]
    _ = 256 * l ^ 7 * ‖regularL χ s‖ ^ 4 := by field

/-- Let `l ≥ 10¹⁰` and `N ≤ e^l`; if `χ²` is principal, let `|𝖿_χ| ≥ 1 / l` within `1 / l` of `1`,
where `𝖿_χ = regularL χ` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal.
Then `|𝖿_χ(s)| ≥ 12 / l²²` for `re s ≥ 1 + l⁻²⁵` and `|s| ≤ 3 e^l / 2`. -/
lemma div_pow_le_norm_regularL (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 + 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    12 / l ^ 22 ≤ ‖regularL χ s‖ := by
  have hl_one : 1 ≤ l := by linarith
  by_cases! h_far : χ ^ 2 = 1 → 1 / l ≤ ‖s - 1‖
  · -- if `χ²` is not principal or `s` is not near `1`, the 3-4-1 bound with `η = l⁻²⁵` applies
    have hη_le : 1 / l ^ 25 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hl_one) (by positivity)
    have h_const : 256 * 12 ^ 4 ≤ l ^ 6 := by linarith [le_self_pow₀ hl_one (by norm_num : 6 ≠ 0)]
    have h_mul : 256 * l ^ 7 * (12 / l ^ 22) ^ 4 ≤ 256 * l ^ 7 * ‖regularL χ s‖ ^ 4 := calc
      _ = 256 * 12 ^ 4 / l ^ 81 := by field
      _ ≤ l ^ 6 / l ^ 81 := by gcongr
      _ = (1 / l ^ 25) ^ 3 := by field
      _ ≤ _ := pow_three_le_mul_norm_regularL_pow χ hl hN (by positivity) hη_le h_far h_re h_norm
    exact le_of_pow_le_pow_left₀ four_ne_zero (norm_nonneg _)
      (le_of_mul_le_mul_left h_mul (by positivity))
  · obtain ⟨hχ, h_close⟩ : χ ^ 2 = 1 ∧ ‖s - 1‖ < 1 / l := h_far
    calc 12 / l ^ 22 ≤ l / l ^ 2 := by gcongr <;> linarith
      _ = 1 / l := by field
      _ ≤ ‖regularL χ s‖ := h_near hχ s h_close.le

/-- Let `l ≥ 10¹⁰` and `N ≤ e^l`; if `χ²` is principal, let `|𝖿_χ| ≥ 1 / l` within `1 / l` of `1`,
where `𝖿_χ = regularL χ` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal.
Then `𝖿_χ(s) ≠ 0` and `|𝖿_χ'(s) / 𝖿_χ(s)| ≤ l²⁵` for `re s ≥ 1 - l⁻²⁵` and `|s| ≤ e^l`. -/
lemma norm_logDeriv_regularL_le (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    regularL χ s ≠ 0 ∧ ‖logDeriv (regularL χ) s‖ ≤ l ^ 25 := by
  -- Compare `s` with `v = s + 2 η`, `η = l⁻²⁵`: between them `𝖿_χ` changes by at most
  -- `2 l³ · 2 η = 4 / l²²`, and `|𝖿_χ(v)| ≥ 12 / l²²`.
  have hl_pos : 0 < l := by linarith
  have exp_ge : l + 1 ≤ rexp l := add_one_le_exp l
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let η : ℝ := 1 / l ^ 25
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / l / 6 := calc
    1 / l ^ 25 ≤ 1 / l ^ 2 := by gcongr <;> linarith
    _ = 1 / l * (1 / l) := by ring
    _ ≤ 1 / l / 6 := by grw [div_eq_mul_one_div (1 / l) 6, ← inv_le]
  have bounds (z : ℂ) (hz : z ∈ closedBall s (2 * η)) :
      1 - 1 / l / 2 ≤ z.re ∧ ‖z‖ ≤ 2 * rexp l := by
    rw [mem_closedBall_iff_norm] at hz
    have h_dist : |z.re - s.re| ≤ ‖z - s‖ := by simpa using abs_re_le_norm (z - s)
    exact ⟨by linarith [(abs_le.1 h_dist).1], by linarith [norm_le_norm_sub_add z s]⟩
  have deriv_le (z : ℂ) (hz : z ∈ closedBall s (2 * η)) : ‖deriv (regularL χ) z‖ ≤ 2 * l ^ 3 :=
    norm_deriv_regularL_le χ hl hN (bounds z hz).1 (bounds z hz).2
  have hs_mem : s ∈ closedBall s (2 * η) := mem_closedBall_self (by positivity)
  let v : ℂ := s + (2 * η : ℝ)
  have dist_v : ‖v - s‖ = 2 * η := by simp [v, hη_pos.le]
  have re_v : v.re = s.re + 2 * η := by simp [v]
  have change_le : ‖regularL χ v - regularL χ s‖ ≤ 4 / l ^ 22 := calc
    _ ≤ 2 * l ^ 3 * ‖v - s‖ :=
      (convex_closedBall s (2 * η)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ differentiableAt_regularL χ (by linarith [(bounds z hz).1])) deriv_le hs_mem
        (mem_closedBall_iff_norm.2 dist_v.le)
    _ = 4 / l ^ 22 := by
      rw [dist_v]
      field
  have large_v : 12 / l ^ 22 ≤ ‖regularL χ v‖ :=
    div_pow_le_norm_regularL χ hl hN h_near (by linarith) (by linarith [norm_le_norm_sub_add v s])
  have large_s : 8 / l ^ 22 ≤ ‖regularL χ s‖ := calc
    _ = 12 / l ^ 22 - 4 / l ^ 22 := by ring
    _ ≤ ‖regularL χ s‖ := by linarith [norm_sub_norm_le (regularL χ v) (regularL χ s)]
  refine ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) large_s), ?_⟩
  calc ‖logDeriv (regularL χ) s‖ ≤ 2 * l ^ 3 / (8 / l ^ 22) := by
        grw [logDeriv_apply, norm_div, deriv_le s hs_mem, ← large_s]
    _ = l ^ 25 / 4 := by field
    _ ≤ l ^ 25 := div_le_self (by positivity) (by norm_num)

/-- Let `χ` be a Dirichlet character mod `N ≥ 1`, `l ≥ 10¹⁰` and `N ≤ e^l`. If `χ²` is principal,
assume `|regularL χ z| ≥ 1 / l` whenever `|z - 1| ≤ 1 / l`, where `regularL χ` is `L(s, χ)` times
`(s - 1) / s` if `χ` is principal and `L(s, χ)` otherwise. Then for `re s ≥ 1 - l⁻²⁵` and
`|s| ≤ e^l`, the entire function `entireL χ` (equal to `L(s, χ)`, or to the continuation of
`(s - 1) L(s, χ)` if `χ` is principal) does not vanish at `s`, and its logarithmic derivative there
has norm at most `2 l²⁵`. -/
lemma norm_logDeriv_entireL_le (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 25 := by
  have two_le : 2 ≤ l ^ 25 := by
    linarith [le_self_pow₀ (by linarith : 1 ≤ l) (by norm_num : 25 ≠ 0)]
  obtain ⟨h_ne, h_bound⟩ := norm_logDeriv_regularL_le χ hl hN h_near h_re h_norm
  -- `regularL χ` is `entireL χ` divided by the factor `u`, which is `s` or `1`
  let u (z : ℂ) : ℂ := if χ = 1 then z else 1
  have h_eq : regularL χ = fun z : ℂ ↦ entireL χ z / u z := by
    ext z
    by_cases hχ : χ = 1 <;> simp [regularL, u, hχ]
  obtain ⟨h_entire, hu⟩ : entireL χ s ≠ 0 ∧ u s ≠ 0 := by rwa [h_eq, div_ne_zero_iff] at h_ne
  have u_diff : DifferentiableAt ℂ u s := by by_cases hχ : χ = 1 <;> simp [u, hχ]
  have h_split : logDeriv (entireL χ) s = logDeriv (regularL χ) s + logDeriv u s := by
    have h_div : logDeriv (fun z : ℂ ↦ entireL χ z / u z) s =
        logDeriv (entireL χ) s - logDeriv u s :=
      logDeriv_div s h_entire hu (Rand.entireL_analyticAt χ s).differentiableAt u_diff
    rw [h_eq, h_div, sub_add_cancel]
  have u_bound : ‖logDeriv u s‖ ≤ 2 := by
    have hs_norm : 1 / 2 ≤ ‖s‖ := by
      linarith [re_le_norm s, one_div_le_one_div_of_le two_pos two_le]
    by_cases hχ : χ = 1
    · simpa [u, hχ] using (one_div_le (by linarith) two_pos).2 hs_norm
    · simp [u, hχ]
  refine ⟨h_entire, ?_⟩
  rw [h_split]
  linarith [norm_add_le (logDeriv (regularL χ) s) (logDeriv u s)]

/-- **Zero-free region** for a fixed character: for all large `l`, on `re s ≥ 1 - l⁻²⁵`,
`|s| ≤ e^l` the function `entireL χ` (`L(s, χ)` with the pole removed) does not vanish and its
logarithmic derivative is at most `2 l²⁵`. -/
theorem eventually_norm_logDeriv_entireL_le (χ : DirichletCharacter ℂ N) :
    ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
      entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 25 := by
  have inv_tendsto : Tendsto (fun l : ℝ ↦ 1 / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (10 ^ 10), eventually_ge_atTop (N : ℝ),
    inv_tendsto.eventually (eventually_le_norm_regularL χ)] with l hl hN h_near s
  exact norm_logDeriv_entireL_le χ hl (by linarith [add_one_le_exp l]) fun _ ↦ h_near

end ZeroFree

section Remainder

open ArithmeticFunction.vonMangoldt Complex Filter Finset MeasureTheory Nat Real Topology


variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- `λ(n) ≤ 2 Λ(n)`, as `0 ≤ 1 - (n/d) ≤ 2`. -/
lemma lam_le_two_mul_vonMangoldt (n : ℕ) : lambdaKResidueClass d q n ≤ 2 * Λ n := by
  obtain ⟨h_chi_nonneg, h_chi_le⟩ := Rand.one_sub_chiK_mem (d := d) n
  rw [lambdaKResidueClass, mul_comm 2]
  exact mul_le_mul (ArithmeticFunction.vonMangoldt.residueClass_le 1 n) h_chi_le h_chi_nonneg
    ArithmeticFunction.vonMangoldt_nonneg

/-- Chebyshev's bound with a round constant: `∑_{n ≤ z} Λ(n) ≤ 6 z` for `z ≥ 0`. -/
lemma sum_Icc_vonMangoldt_le_six_mul {z : ℝ} (hz : 0 ≤ z) : ∑ n ∈ Icc 0 ⌊z⌋₊, Λ n ≤ 6 * z :=
  calc ∑ n ∈ Icc 0 ⌊z⌋₊, Λ n = Chebyshev.psi z := (Chebyshev.psi_eq_sum_Icc z).symm
    _ ≤ (Real.log 4 + 4) * z := Chebyshev.psi_le_const_mul_self hz
    _ ≤ 6 * z := by gcongr; linarith [log_four_eq, log_two_lt_d9]

variable (d q) in
/-- The error `𝓔_q(t) = ∑_{n ≤ t} λ(n) - t / φ(q)` in the count with the weights
`λ = lambdaKResidueClass d q`, that is `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q` and `λ(n) = 0`
otherwise. -/
noncomputable def countError (t : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n - t / φ q

/-- Let `d` be a prime and `q ≠ 0`, and let `λ(n) = lambdaKResidueClass d q n` be `Λ(n) (1 - (n/d))`
for `n ≡ 1` mod `q` and `0` otherwise. The error `𝓔_q(t) = countError d q t`, that is
`∑_{n ≤ t} λ(n) - t / φ(q)`, satisfies `|𝓔_q(t)| ≤ 13 t` for `t ≥ 0`, by Chebyshev's bound. -/
lemma abs_countError_le {t : ℝ} (ht : 0 ≤ t) : |countError d q t| ≤ 13 * t := by
  have h_sum : ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n ≤ 2 * (6 * t) := by
    grw [lam_le_two_mul_vonMangoldt, ← mul_sum, sum_Icc_vonMangoldt_le_six_mul ht]
  grw [countError, abs_sub, abs_of_nonneg (sum_nonneg fun n _ ↦ Rand.lam_nonneg (d := d) (q := q) n),
    abs_of_nonneg (by positivity), h_sum,
    div_le_self ht (mod_cast totient_pos.2 (NeZero.pos q) : (1 : ℝ) ≤ φ q)]
  linarith

omit [NeZero q] in
/-- Let `d` be a prime and let `λ(n) = lambdaKResidueClass d q n` be `Λ(n) (1 - (n/d))` for `n ≡ 1`
mod `q` and `0` otherwise. For the error `𝓔_q(t) = countError d q t`, that is
`∑_{n ≤ t} λ(n) - t / φ(q)`, the function `𝓔_q(t) t⁻²` is integrable on every interval `[y, z]` with
`1 ≤ y ≤ z`. -/
lemma intervalIntegrable_countError_div_sq {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    IntervalIntegrable (fun t : ℝ ↦ countError d q t / t ^ 2) volume y z := by
  have h_ne (t : ℝ) (ht : t ∈ Set.Icc y z) : t ^ 2 ≠ 0 := by positivity [hy.trans ht.1]
  have h_sum : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹ * ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n)
      (Set.Icc y z) := integrableOn_mul_sum_Icc _ (zero_le_one.trans hy)
    (ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption)))
  have h_main : IntegrableOn (fun t : ℝ ↦ t / φ q / t ^ 2) (Set.Icc y z) :=
    ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyz]
  exact (h_sum.sub h_main).congr (.of_forall fun t ↦ by simp [countError, field])

/-- For `y ≥ 1` the remainder `R_q = primeRemainder d q`, that is `R_q(y) = ∑_{n ≤ y} λ(n) (1/n -
1/y) - log y / φ(q) - c_q` with `c_q = re G_q(1)`, equals `∫₁^y 𝓔_q(t) t⁻² dt - c_q`, where
`𝓔_q(t) = countError d q t` is `∑_{n ≤ t} λ(n) - t / φ(q)`. -/
lemma primeRemainder_eq_integral_countError_sub {y : ℝ} (hy : 1 ≤ y) :
    primeRemainder d q y = (∫ t in 1..y, countError d q t / t ^ 2) - re (logDerivMean d q 1) := by
  have h_sq_ne (t : ℝ) (ht : t ∈ Set.Icc 1 y) : t ^ 2 ≠ 0 := by positivity [ht.1]
  have h_zero : lambdaKResidueClass d q 0 = 0 := by simp [lambdaKResidueClass, residueClass]
  have h_abel : ∑ n ∈ Icc 0 ⌊y⌋₊, lambdaKResidueClass d q n / n =
      (∑ n ∈ Icc 0 ⌊y⌋₊, lambdaKResidueClass d q n) / y +
        ∫ t in Set.Ioc 1 y, (∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n) / t ^ 2 := by
    have h_int : IntegrableOn (deriv fun t : ℝ ↦ t⁻¹) (Set.Icc 1 y) := by
      rw [deriv_inv']
      exact ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption))
    simpa only [deriv_inv', neg_mul, integral_neg, sub_neg_eq_add, ← div_eq_inv_mul] using
      sum_mul_eq_sub_integral_mul₀ (lambdaKResidueClass d q) h_zero y
        (fun t ht ↦ differentiableAt_inv (by positivity [ht.1])) h_int
  have h_log : ∫ t in 1..y, t / φ q / t ^ 2 = y.log / φ q := by
    rw [← div_one y, ← integral_one_div_of_pos one_pos (by linarith), div_one,
      ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun t _ ↦ by field
  have h_count : ∫ t in 1..y, countError d q t / t ^ 2 =
      (∫ t in 1..y, (∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n) / t ^ 2) - y.log / φ q := by
    rw [← h_log, eq_sub_iff_add_eq,
      ← intervalIntegral.integral_add (intervalIntegrable_countError_div_sq le_rfl hy)
        (ContinuousOn.intervalIntegrable_of_Icc hy (by fun_prop (disch := assumption)))]
    simp only [countError, sub_div, sub_add_cancel]
  have h_sum (r : ℕ) : lambdaKSum d q r y =
      (∑ n ∈ Icc 0 ⌊y⌋₊, lambdaKResidueClass d q n / n * n ^ r) / y ^ r := by
    simp [lambdaKSum, Icc_eq_cons_Ioc (Nat.zero_le _), ← Icc_add_one_left_eq_Ioc]
  have h_div_mul_cancel (n : ℕ) : lambdaKResidueClass d q n / n * n = lambdaKResidueClass d q n :=
    div_mul_cancel_of_imp (by simp +contextual [h_zero])
  rw [primeRemainder, h_count, intervalIntegral.integral_of_le hy, h_sum, h_sum]
  simp only [pow_zero, mul_one, div_one, pow_one, h_div_mul_cancel, h_abel]
  ring

/-- Let `d` be a prime and `q ≠ 0`, and let `λ(n) = lambdaKResidueClass d q n` be `Λ(n) (1 - (n/d))`
for `n ≡ 1` mod `q` and `0` otherwise. The remainder `R_q = primeRemainder d q`, that is
`R_q(y) = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q`, varies slowly:
`|R_q(z) - R_q(y)| ≤ 13 (z - y) / y` for `1 ≤ y ≤ z`. -/
lemma abs_primeRemainder_sub_le {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    |primeRemainder d q z - primeRemainder d q y| ≤ 13 * ((z - y) / y) := by
  -- The difference is the integral over `[y, z]` of `𝓔_q(t) t⁻²`, which is at most `13 / y` there.
  have h_bound (t : ℝ) (ht : t ∈ Set.uIoc y z) : ‖countError d q t / t ^ 2‖ ≤ 13 / y := by
    obtain ⟨hyt, -⟩ : y < t ∧ t ≤ z := by rwa [Set.uIoc_of_le hyz] at ht
    have ht_pos : 0 < t := by linarith
    calc ‖countError d q t / t ^ 2‖ ≤ 13 * t / t ^ 2 := by
          grw [norm_eq_abs, abs_div, abs_countError_le ht_pos.le, abs_of_pos (pow_pos ht_pos 2)]
      _ ≤ 13 / y := by grw [hyt]; simp [field]
  calc |primeRemainder d q z - primeRemainder d q y| = ‖∫ t in y..z, countError d q t / t ^ 2‖ := by
        rw [primeRemainder_eq_integral_countError_sub hy,
          primeRemainder_eq_integral_countError_sub (hy.trans hyz),
          sub_sub_sub_cancel_right, intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_countError_div_sq le_rfl (hy.trans hyz))
            (intervalIntegrable_countError_div_sq le_rfl hy), norm_eq_abs]
    _ ≤ 13 / y * |z - y| := intervalIntegral.norm_integral_le_of_norm_le_const h_bound
    _ = 13 * ((z - y) / y) := by rw [abs_of_nonneg (sub_nonneg.2 hyz)]; ring

/-- Let `d` be a prime and `q ≠ 0`. In the variable `v = log y` the remainder
`R_q = primeRemainder d q` is Lipschitz: `|R_q(e^v) - R_q(e^u)| ≤ 26 (v - u)` for
`0 ≤ u ≤ v ≤ u + 1`. -/
lemma abs_primeRemainder_exp_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvu : v ≤ u + 1) :
    |primeRemainder d q (rexp v) - primeRemainder d q (rexp u)| ≤ 26 * (v - u) := by
  have h_abs : |v - u| = v - u := abs_of_nonneg (sub_nonneg.2 huv)
  have h_exp : rexp (v - u) - 1 ≤ 2 * (v - u) := by
    linarith [abs_le.1 (abs_exp_sub_one_le (x := v - u) (by linarith))]
  calc |primeRemainder d q (rexp v) - primeRemainder d q (rexp u)| ≤ 13 *
         ((rexp v - rexp u) / rexp u) :=
        abs_primeRemainder_sub_le (one_le_exp hu) (exp_le_exp.2 huv)
    _ = 13 * (rexp (v - u) - 1) := by simp [Real.exp_sub, field]
    _ ≤ 26 * (v - u) := by linarith

/-- For a character `ψ` mod `q` let `L_ψ = entireL ψ` be `L(s, ψ)`, times `s - 1` if `ψ` is
principal, and let `ψ' = quadTwist ψ d` be `ψ (·/d)`. The function `logDerivMean d q`, that is
`(∑_ψ (logDeriv L_ψ' - logDeriv L_ψ) - 1) / φ(q)`, is analytic at every point where no `L_ψ` and no
`L_ψ'` vanishes. -/
lemma analyticAt_logDerivMean {s : ℂ} (h_char : ∀ ψ : DirichletCharacter ℂ q, entireL ψ s ≠ 0)
    (h_twist : ∀ ψ : DirichletCharacter ℂ q, entireL (quadTwist ψ d) s ≠ 0) :
    AnalyticAt ℂ (logDerivMean d q) s := by
  -- `fun_prop` is not used here: in `Bridge.lean` it would find the edition's `analyticAt_entireL`.
  have h_ld {N' : ℕ} [NeZero N'] (χ' : DirichletCharacter ℂ N') (h : entireL χ' s ≠ 0) :
      AnalyticAt ℂ (logDeriv (entireL χ')) s :=
    (Rand.entireL_analyticAt χ' s).deriv.div (Rand.entireL_analyticAt χ' s) h
  have h_sum : AnalyticAt ℂ (∑ ψ : DirichletCharacter ℂ q, fun z : ℂ ↦
      logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z) s :=
    Finset.sum_induction _ (fun g : ℂ → ℂ ↦ AnalyticAt ℂ g s) (fun _ _ ha hb ↦ ha.add hb)
      analyticAt_const fun ψ _ ↦ (h_ld _ (h_twist ψ)).sub (h_ld _ (h_char ψ))
  have h_eq : logDerivMean d q = fun z ↦ ((∑ ψ : DirichletCharacter ℂ q, fun z : ℂ ↦
      logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z) z - 1) / φ q := by
    funext z
    rw [Rand.logDerivMean_eq, Finset.sum_apply]
  rw [h_eq]
  exact (h_sum.sub analyticAt_const).div analyticAt_const Rand.totient_ne_zero'

/-- For a character `ψ` mod `q` let `L_ψ = entireL ψ` be `L(s, ψ)`, times `s - 1` if `ψ` is
principal, and let `ψ' = quadTwist ψ d` be `ψ (·/d)`. If all `logDeriv L_ψ` and `logDeriv L_ψ'` have
norm at most `C` at `s`, then `logDerivMean d q = (∑_ψ (logDeriv L_ψ' - logDeriv L_ψ) - 1) / φ(q)`
has norm at most `2 C N + 1` at `s`, where `N` is the number of characters mod `q`. -/
lemma norm_logDerivMean_le {s : ℂ} {C : ℝ}
    (h_char : ∀ ψ : DirichletCharacter ℂ q, ‖logDeriv (entireL ψ) s‖ ≤ C)
    (h_twist : ∀ ψ : DirichletCharacter ℂ q, ‖logDeriv (entireL (quadTwist ψ d)) s‖ ≤ C) :
    ‖logDerivMean d q s‖ ≤ Fintype.card (DirichletCharacter ℂ q) * (2 * C) + 1 := by
  have h_sum : ‖∑ ψ : DirichletCharacter ℂ q, (logDeriv (entireL (quadTwist ψ d)) s -
      logDeriv (entireL ψ) s)‖ ≤ Fintype.card (DirichletCharacter ℂ q) * (2 * C) :=
    (norm_sum_le_of_le univ fun ψ _ ↦ norm_sub_le_of_le (h_twist ψ) (h_char ψ)).trans_eq
      (by simp [← two_mul])
  rw [logDerivMean, norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (mod_cast totient_pos.2 (NeZero.pos q))).trans
    (norm_sub_le_of_le h_sum norm_one.le)

/-- Let `d` be a prime and `q ≠ 0`. Let `G_q = logDerivMean d q` be the mean over the characters `ψ`
mod `q` of the logarithmic derivatives of `L(s, ψ (·/d)) / L(s, ψ)`, less `1 / φ(q)`; here the
`L`-function of a principal character is multiplied by `s - 1`. For all large `l` the function
`G_q(s) / s` is holomorphic and of norm at most `l²⁶` on `re s ≥ 1 - l⁻²⁶`, `|s| ≤ e^l`. -/
lemma eventually_norm_logDerivMean_div_le : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ,
    1 - 1 / l ^ 26 ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ (fun z : ℂ ↦ logDerivMean d q z / z) s ∧
        ‖logDerivMean d q s / s‖ ≤ l ^ 26 := by
  -- The region lies in the zero-free regions `re s ≥ 1 - l⁻²⁵` of the finitely many `L`-functions;
  -- the exponent `26` in place of `25` absorbs the constants.
  set N : ℝ := (Fintype.card (DirichletCharacter ℂ q) : ℝ)
  have h_char : ∀ᶠ l : ℝ in atTop, ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ),
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
        entireL ψ s ≠ 0 ∧ ‖logDeriv (entireL ψ) s‖ ≤ 2 * l ^ 25 :=
    eventually_all.2 eventually_norm_logDeriv_entireL_le
  have h_twist : ∀ᶠ l : ℝ in atTop, ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ),
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
        entireL (quadTwist ψ d) s ≠ 0 ∧ ‖logDeriv (entireL (quadTwist ψ d)) s‖ ≤ 2 * l ^ 25 :=
    eventually_all.2 fun ψ ↦ eventually_norm_logDeriv_entireL_le (quadTwist ψ d)
  filter_upwards [h_char, h_twist, eventually_ge_atTop (8 * N + 2)]
    with l hl_char hl_twist hl s h_re h_norm
  have hl_two : 2 ≤ l := by linarith [show 0 ≤ N from Nat.cast_nonneg _]
  have hl_one : 1 ≤ l := one_le_two.trans hl_two
  have h_re' : 1 - 1 / l ^ 25 ≤ s.re := by
    linarith [one_div_pow_le_one_div_pow_of_le hl_one (show 25 ≤ 26 by norm_num)]
  have h_half : 1 / 2 ≤ s.re := by
    have h_pow : 2 ≤ l ^ 25 := hl_two.trans (le_self_pow₀ hl_one (by simp))
    linarith [one_div_le_one_div_of_le two_pos h_pow]
  obtain ⟨h_char_ne, h_char_le⟩ := forall_and.1 fun ψ ↦ hl_char ψ s h_re' h_norm
  obtain ⟨h_twist_ne, h_twist_le⟩ := forall_and.1 fun ψ ↦ hl_twist ψ s h_re' h_norm
  constructor
  · exact (analyticAt_logDerivMean h_char_ne h_twist_ne).differentiableAt.fun_div
      differentiableAt_id (ne_zero_of_re_pos (by linarith))
  · calc ‖logDerivMean d q s / s‖ ≤ (N * (2 * (2 * l ^ 25)) + 1) / (1 / 2) := by
          grw [norm_div, norm_logDerivMean_le h_char_le h_twist_le, ← re_le_norm s, ← h_half]
      _ ≤ (8 * N + 2) * l ^ 25 := by linarith [one_le_pow₀ hl_one (n := 25)]
      _ ≤ l ^ 26 := by grw [hl, pow_succ' l 25]

/-- **Prime number theorem** in the class `1` mod `q`, with weights `λ(n) = Λ(n) (1 - (n/d))`. Let
`d` be an odd prime and `q` prime to `d`. For every natural number `B` the remainder
`primeRemainder d q`, that is `R_q(y) = ∑_{n ≤ y, n ≡ 1} λ(n) (1/n - 1/y) - log y / φ(q) - c_q`,
satisfies `|R_q(y)| ≤ (log y) ^ (-B)` for all large `y`, by a Tauberian theorem applied to the
Laplace transform of `v ↦ R_q(e ^ v)`; it also follows from the Siegel–Walfisz theorem. -/
theorem eventually_abs_primeRemainder_le (hd : d ≠ 2) (h_cop : q.Coprime d) (B : ℕ) :
    ∀ᶠ y : ℝ in atTop, |primeRemainder d q y| ≤ 1 / y.log ^ B := by
  -- Apply the Tauberian theorem to `v ↦ R_q(e^v)` and `F(s) = logDerivMean d q s / s`.
  let F : ℂ → ℂ := fun s ↦ logDerivMean d q s / s
  have h_transform (s : ℂ) (hs : 2 < s.re) : (F s - F 1) / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, (primeRemainder d q (rexp v) : ℂ) * cexp ((1 - s) * v) := by
    simp [F, Rand.primeRemainder_laplace hd h_cop hs, Rand.logDerivMean_one_real hd h_cop]
  have h_bound : ∀ᶠ v : ℝ in atTop, |primeRemainder d q (rexp v)| ≤ 1 / v ^ B :=
    eventually_abs_le_inv_pow_of_transform (by fun_prop [primeRemainder, lambdaKSum])
      (fun u v ↦ abs_primeRemainder_exp_sub_le) h_transform eventually_norm_logDerivMean_div_le B
  filter_upwards [tendsto_log_atTop.eventually h_bound, eventually_gt_atTop 0] with y hy hy_pos
  rwa [Real.exp_log hy_pos] at hy

/-- For an odd prime `d` and `q` prime to `d` the remainder `primeRemainder d q` tends to `0` at
infinity. Thus the constant `c_q = re (logDerivMean d q 1)` subtracted in it is the limit of
`∑_{n ≤ y, n ≡ 1 mod q} Λ(n) (1 - (n/d)) (1/n - 1/y) - log y / φ(q)`. -/
theorem tendsto_primeRemainder (hd : d ≠ 2) (h_cop : q.Coprime d) :
    Tendsto (primeRemainder d q) atTop (𝓝 0) := by
  have h_le : ∀ᶠ y : ℝ in atTop, ‖primeRemainder d q y‖ ≤ 1 / y.log := by
    simpa only [pow_one, Real.norm_eq_abs] using eventually_abs_primeRemainder_le hd h_cop 1
  exact squeeze_zero_norm' h_le (tendsto_log_atTop.const_div_atTop 1)


/-- **The prime number theorem in the form used by `c:robust`.** For a prime `d ≡ 9239 mod 18480`
and `ε > 0`: for all large integers `x` and all `l ≥ x ^ (ε / 12)`, `|R_{18480}(e^l)| ≤ x ^ (-2)` and
`|R_1(e^l)| ≤ x ^ (-2)`. The statement is that of the edition's `eventually_abs_primeRemainder_exp_le`
for the parameters `q₀ = 18480`, `d`; the proof is the edition's, from
`eventually_abs_primeRemainder_le` above. -/
theorem eventually_abs_primeRemainder_exp_le {d : ℕ} [Fact d.Prime] (hmod : d ≡ 9239 [MOD 18480])
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ l : ℝ, (x : ℝ) ^ (ε / 12) ≤ l →
      |primeRemainder d 18480 (rexp l)| ≤ (x : ℝ) ^ (-2 : ℝ) ∧
      |primeRemainder d 1 (rexp l)| ≤ (x : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 24 / ε ≤ B := exists_nat_ge (24 / ε)
  have hd : d ≠ 2 := by
    unfold Nat.ModEq at hmod
    omega
  have h_cop : Nat.Coprime 18480 d := by
    rw [Nat.coprime_comm]
    show Nat.gcd d 18480 = 1
    rw [Nat.ModEq.gcd_eq hmod]
    norm_num
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ y ≥ Y,
      |primeRemainder d 18480 y| ≤ 1 / Real.log y ^ B ∧ |primeRemainder d 1 y| ≤ 1 / Real.log y ^ B :=
    eventually_atTop.1 ((eventually_abs_primeRemainder_le hd h_cop B).and
      (eventually_abs_primeRemainder_le hd (Nat.coprime_one_left d) B))
  have h_large : ∀ᶠ x : ℕ in atTop, Y ≤ (x : ℝ) ^ (ε / 12) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Y
  filter_upwards [h_large, eventually_ge_atTop 1] with x hY_le hx_one l hl
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  have h_exp : -(ε / 12 * B) ≤ -2 := by linarith [(div_le_iff₀ hε).1 hB]
  have h_small : 1 / Real.log (rexp l) ^ B ≤ (x : ℝ) ^ (-2 : ℝ) :=
    calc 1 / Real.log (rexp l) ^ B ≤ 1 / ((x : ℝ) ^ (ε / 12)) ^ B := by grw [Real.log_exp, ← hl]
      _ = (x : ℝ) ^ (-(ε / 12 * B)) := by
        rw [← rpow_mul_natCast hx_pos.le, rpow_neg hx_pos.le, one_div]
      _ ≤ (x : ℝ) ^ (-2 : ℝ) := rpow_le_rpow_of_exponent_le hx_ge h_exp
  exact (hY (rexp l) (by linarith [add_one_le_exp l])).imp h_small.trans' h_small.trans'

end Remainder

end New.ShortProof.Pnt

end

/-! ## Part 0d. Proposition `anyq` as a count, from Mathlib

Adapted from the edition's `Lib/Analytic/ZeroSymmetry.lean`, `Lib/Analytic/PolyaVinogradov.lean`,
`Lib/Analytic/DirichletTheta.lean` and `Lib/Analytic/QuadraticTwist.lean` (grh-lean, commit 72fead1),
copied into the namespace `New.ShortProof.Anyq`; every use of a lemma of the edition is replaced by
Part 0b or by the copied declarations. The route: theta series of real characters, the functional
equation of `θ_χ`, a mollifier and the three lines theorem force a large tail integral at a zero in
the box; the mean square of Jacobi symbol sums (Pólya–Vinogradov) bounds the sum of these integrals;
reciprocity passes from `(n/d)` to `(-d/n°)`. The credit for the Lean proof is the edition's. -/

namespace New.ShortProof.Anyq

section ZeroSymmetry

/-!
# Zeros of L(s, χ) and of L(1 − s, χ⁻¹)

`New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero` shows that a zero `s` of L(·, χ) with
`s.re ≠ 0` and `s ≠ 1` is either a pole of `χ.gammaFactor` or gives the zero `1 - s` of L(·, χ⁻¹),
extending the symmetry given by the functional equation from primitive to all Dirichlet characters.

## Relation to the literature

Known result: the symmetry of the zeros, a consequence of the functional equation for Dirichlet
L-functions. Source: Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Corollaries 10.3
and 10.8.
-/

open Complex DirichletCharacter CharZero Nat.Prime

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in
/-- For a Dirichlet character `χ` and `re s ≠ 0`, the product of the inverse Euler factors
`1 - χ(p) p ^ (-s)` over the primes `p` dividing `M` does not vanish. -/
lemma prod_euler_factor_ne_zero {M : ℕ} {s : ℂ} (h_re : s.re ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun p hp_mem h_factor ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  -- A vanishing factor means `χ p = p ^ s`. As `conj (χ p) = (χ p)⁻¹`, comparing norms gives
  -- `re s = -re s`.
  have hχp : χ p = (p : ℂ) ^ s := by
    rwa [sub_eq_zero, cpow_neg, eq_comm, mul_inv_eq_one₀ (by simp [hp.ne_zero])] at h_factor
  have h_conj : star (χ p) = (χ p)⁻¹ := by rw [χ.star_apply', χ.inv_apply_eq_inv']
  have h_norm : ‖χ p‖ = (p : ℝ) ^ s.re := by rw [hχp, norm_natCast_cpow_of_pos hp.pos]
  have h_rpow : (p : ℝ) ^ s.re = (p : ℝ) ^ (-s.re) := by
    rw [Real.rpow_neg p.cast_nonneg, ← h_norm, ← norm_inv, ← h_conj, norm_star]
  have h_neg : s.re = -s.re :=
    (Real.rpow_right_inj (mod_cast hp.pos) (mod_cast hp.ne_one)).1 h_rpow
  exact h_re (self_eq_neg.1 h_neg)

/-- Every complex Dirichlet character χ mod N, with N ≥ 1, is induced by a primitive character ψ
mod M for some divisor M ≥ 1 of N. -/
lemma exists_isPrimitive_changeLevel_eq :
    ∃ (M : ℕ) (hM : M ∣ N) (ψ : DirichletCharacter ℂ M),
      NeZero M ∧ IsPrimitive ψ ∧ changeLevel hM ψ = χ :=
  ⟨χ.conductor, χ.conductor_dvd_level, χ.primitiveCharacter, ⟨χ.conductor_ne_zero⟩,
    χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩

/-- A character induced by `ψ` has the parity of `ψ`, hence the same gamma factor. -/
lemma gammaFactor_changeLevel {M L : ℕ} (hM : M ∣ L) (ψ : DirichletCharacter ℂ M) (s : ℂ) :
    (changeLevel hM ψ).gammaFactor s = ψ.gammaFactor s := by
  have h_neg_one : changeLevel hM ψ (-1) = ψ (-1) := by
    simpa [hM] using ψ.changeLevel_eq_cast_of_dvd hM (-1)
  rw [gammaFactor, gammaFactor, DirichletCharacter.Even, DirichletCharacter.Even, h_neg_one]

/-- Symmetry of the zeros: if L(s, χ) = 0, re s ≠ 0 and s ≠ 1, then either s is a pole of the gamma
factor of χ (where Mathlib gives it the value 0), or L(1 − s, χ⁻¹) = 0. The character need not be
primitive, and multiplicities are not compared.

This is a consequence of the functional equation for the primitive character inducing χ; it keeps
only the reflection s ↦ 1 − s of zeros from χ to χ⁻¹, not the identity itself or the root number. -/
lemma gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero (s : ℂ) (h_re : s.re ≠ 0)
    (h_ne_one : s ≠ 1) (hs : χ.LFunction s = 0) :
    χ.gammaFactor s = 0 ∨ LFunction χ⁻¹ (1 - s) = 0 := by
  -- Pass to the primitive character `ψ` inducing `χ` and use its functional equation.
  obtain ⟨M, hM, ψ, _, hψ, rfl⟩ := exists_isPrimitive_changeLevel_eq χ
  -- `L(s, χ)` is `L(s, ψ)` times inverse Euler factors, which do not vanish at `s`.
  have hL : LFunction ψ s = 0 := by
    rw [LFunction_changeLevel hM ψ (.inr h_ne_one)] at hs
    exact (mul_eq_zero_iff_right (prod_euler_factor_ne_zero ψ h_re)).1 hs
  refine or_iff_not_imp_left.2 fun gamma_ne ↦ ?_
  rw [gammaFactor_changeLevel] at gamma_ne
  have hs_ne_zero : s ≠ 0 := fun h ↦ h_re (by simp [h])
  have hΛ : completedLFunction ψ s = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor ψ s (.inl hs_ne_zero)] at hL
    exact (div_eq_zero_iff.1 hL).resolve_right gamma_ne
  have hψ_inv : IsPrimitive ψ⁻¹ := by rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
  have hΛ_inv : completedLFunction ψ⁻¹ (1 - s) = 0 := by
    simp [hψ_inv.completedLFunction_one_sub, hΛ]
  have hL_inv : LFunction ψ⁻¹ (1 - s) = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s) (.inl (sub_ne_zero.2 h_ne_one.symm)),
      hΛ_inv, zero_div]
  rw [← map_inv, LFunction_changeLevel hM ψ⁻¹ (.inr (by simpa using hs_ne_zero)), hL_inv, zero_mul]

end ZeroSymmetry

section PolyaVinogradov

/-!
# Gauss sums of primitive characters and the Pólya–Vinogradov bound

The Gauss sum of a primitive Dirichlet character mod `q` has absolute value `√q`. For a
non-principal character mod `q`, every partial sum of its values is at most `2 √q (1 + log q)` in
absolute value.

* `New.norm_gaussSum_of_isPrimitive`: the modulus of the Gauss sum.
* `New.polya_vinogradov`: the Pólya–Vinogradov inequality.

## Relation to the literature

Known result: the Pólya–Vinogradov inequality for sums of a non-principal Dirichlet character. It is
proved here for initial intervals only, with the explicit bound `2 √q (1 + log q)`. The case of a
general character is reduced to the primitive character that induces it by a Möbius sieve. Source:
Pólya 1918, Vinogradov 1918; Davenport, Multiplicative Number Theory; Montgomery–Vaughan Thm 9.18.
-/

open Complex Finset DirichletCharacter Real ZMod ArithmeticFunction Moebius NeZero Nat


variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The Gauss sum of a primitive Dirichlet character mod `q`, taken with the standard additive
character `x ↦ exp (2 π i x / q)` of `ZMod q`, has absolute value `√q`. -/
lemma norm_gaussSum_of_isPrimitive (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ = √q := by
  -- Fourier inversion at `-1`: the Gauss sum times its complex conjugate is `q`.
  have h_dft : dft (χ : ZMod q → ℂ) = fun k : ZMod q ↦ χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar :=
    funext hχ.fourierTransform_eq_inv_mul_gaussSum
  have h_inversion : dft (dft (χ : ZMod q → ℂ)) (-1) = q := by simp [dft_dft]
  have h_conj : star (gaussSum χ ZMod.stdAddChar) * gaussSum χ ZMod.stdAddChar = q := by
    rw [← h_inversion, h_dft, dft_mul_const, dft_comp_neg, star_gaussSum_eq]
    simp [fourierTransform_eq_gaussSum_mulShift, ← AddChar.inv_mulShift]
  have h_sq : ‖gaussSum χ ZMod.stdAddChar‖ * ‖gaussSum χ ZMod.stdAddChar‖ = q := by
    simpa using congrArg norm h_conj
  rw [← h_sq, Real.sqrt_mul_self (norm_nonneg _)]

/-- The chord from `1` to the root of unity `ZMod.stdAddChar k = exp (2 π i x)`, where `x = k / q` lies
in `[0, 1]`, has length at least `4 x (1 - x)`. -/
lemma four_mul_le_norm_stdAddChar_sub_one {k : ZMod q} {x : ℝ} (hx : (k.val : ℝ) = q * x)
    (hx_nonneg : 0 ≤ x) (hx_le : x ≤ 1) : 4 * (x * (1 - x)) ≤ ‖ZMod.stdAddChar k - 1‖ := by
  -- With `y = π x / 2` the chord has length `2 sin (2 y) = 4 sin y cos y`, where `sin y ≥ x` and
  -- `cos y ≥ 1 - x` by concavity.
  have h_sin : x ≤ Real.sin (π / 2 * x) := le_sin_mul hx_nonneg hx_le
  have h_cos : 1 - x ≤ Real.cos (π / 2 * x) := by
    simpa [field] using
      one_sub_mul_le_cos (by positivity) (mul_le_of_le_one_right pi_div_two_pos.le hx_le)
  have h_angle : 2 * π * (q * x / q) / 2 = 2 * (π / 2 * x) := by field [NeZero.ne]
  calc 4 * (x * (1 - x))
      ≤ 4 * (Real.sin (π / 2 * x) * Real.cos (π / 2 * x)) := by nlinarith
    _ = 2 * Real.sin (2 * (π / 2 * x)) := by linear_combination -2 * Real.sin_two_mul (π / 2 * x)
    _ ≤ ‖ZMod.stdAddChar k - 1‖ := by
        rw [ZMod.stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ I, hx,
          norm_exp_I_mul_ofReal_sub_one, h_angle]
        exact le_norm_self _

/-- For `k ≠ 0` in `ZMod q`, the sum of the powers `1, …, X` of the root of unity
`ZMod.stdAddChar k = exp (2 π i k / q)` has absolute value at most `q / 2 · (1 / k + 1 / (q - k))`,
where `k` is read as its representative `k.val` in `[1, q - 1]`. -/
lemma norm_sum_stdAddChar_pow_le {k : ZMod q} (hk : k ≠ 0) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, ZMod.stdAddChar k ^ v‖ ≤
      q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
  have hq_pos : (0 : ℝ) < q := mod_cast NeZero.pos q
  let x : ℝ := k.val / q
  have hx : (k.val : ℝ) = q * x := (mul_div_cancel₀ _ hq_pos.ne').symm
  have hx_pos : 0 < x := div_pos (mod_cast val_pos.mpr hk) hq_pos
  have hx_lt : x < 1 := (div_lt_one hq_pos).mpr (mod_cast k.val_lt)
  have h_sub_pos : 0 < 1 - x := sub_pos.mpr hx_lt
  have h_ne : ZMod.stdAddChar k ≠ 1 := by simpa using ZMod.injective_stdAddChar.ne hk
  calc ‖∑ v ∈ Ioc 0 X, ZMod.stdAddChar k ^ v‖
      = ‖ZMod.stdAddChar k ^ (X + 1) - ZMod.stdAddChar k ^ 1‖ / ‖ZMod.stdAddChar k - 1‖ := by
        rw [← Ico_add_one_add_one_eq_Ioc, zero_add, geom_sum_Ico h_ne (Nat.le_add_left 1 X),
          norm_div]
    _ ≤ (1 + 1) / (4 * (x * (1 - x))) := by
        grw [norm_sub_le, ← four_mul_le_norm_stdAddChar_sub_one hx hx_pos.le hx_lt.le]
        simp [norm_pow, AddChar.norm_apply]
    _ = q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
        rw [Nat.cast_sub (val_le k), hx]
        field_simp
        ring

/-- The Pólya–Vinogradov inequality for a primitive Dirichlet character `χ` of modulus `q ≠ 1`:
`|∑_{1 ≤ v ≤ X} χ v| ≤ √q (1 + log q)` for all `X`. -/
lemma norm_sum_le_of_isPrimitive (hχ : χ.IsPrimitive) (hq : q ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ √q * (1 + Real.log q) := by
  -- Fourier inversion; the Fourier coefficients of `χ` are `χ⁻¹ (-k)` times the Gauss sum.
  have h_expand : ∑ v ∈ Ioc 0 X, χ v = (q : ℂ)⁻¹ * ∑ k : ZMod q,
      (∑ v ∈ Ioc 0 X, ZMod.stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar) := by
    conv_lhs => rw [← dft.symm_apply_apply χ]
    simp_rw [invDFT_apply, ← nsmul_eq_mul', AddChar.map_nsmul_eq_pow, ← smul_sum,
      sum_comm (s := Ioc 0 X), ← sum_smul, hχ.fourierTransform_eq_inv_mul_gaussSum, smul_eq_mul]
  -- The term `k = 0` vanishes, and the bounds `f k` of the others add up to twice a harmonic sum
  -- (the terms `0⁻¹ = 0` do no harm).
  let f (n : ℕ) : ℝ := √q * q / 2 * ((n : ℝ)⁻¹ + ((q - n : ℕ) : ℝ)⁻¹)
  have h_term (k : ZMod q) (hk : k ∈ univ.erase 0) :
      ‖(∑ v ∈ Ioc 0 X, ZMod.stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar)‖ ≤ f k.val := by
    grw [norm_mul, norm_mul, norm_le_one, norm_gaussSum_of_isPrimitive hχ,
      norm_sum_stdAddChar_pow_le (ne_of_mem_erase hk)]
    exact le_of_eq (by ring)
  have h_subset : ((univ : Finset (ZMod q)).erase 0).image ZMod.val ⊆ range (q + 1) :=
    image_subset_iff.mpr fun k _ ↦ mem_range.mpr (Nat.lt_succ_of_lt k.val_lt)
  have h_harmonic : ∑ n ∈ range (q + 1), (n : ℝ)⁻¹ = harmonic q := by
    simp [harmonic, sum_range_succ']
  calc ‖∑ v ∈ Ioc 0 X, χ v‖
      ≤ (q : ℝ)⁻¹ * ∑ k ∈ (univ : Finset (ZMod q)).erase 0, f k.val := by
        grw [h_expand, ← sum_erase _ (a := 0) (by simp [map_zero' χ⁻¹ hq]), norm_mul,
          norm_sum_le_of_le _ h_term]
        simp
    _ ≤ (q : ℝ)⁻¹ * ∑ n ∈ range (q + 1), f n := by
        rw [← sum_image (val_injective q).injOn]
        gcongr
    _ = √q * harmonic q := by
        rw [← mul_sum, sum_add_distrib, sum_flip fun n : ℕ ↦ (n : ℝ)⁻¹, h_harmonic]
        field [NeZero.ne]
    _ ≤ √q * (1 + Real.log q) := by grw [harmonic_le_one_add_log]

/-- A natural number `r` has at most `2 √r` divisors. -/
lemma card_divisors_le_two_mul_sqrt (r : ℕ) : (#r.divisors : ℝ) ≤ 2 * √r := by
  -- Of two complementary divisors one is at most `√r`.
  have h_sub : r.divisors ⊆ Ioc 0 r.sqrt ∪ (Ioc 0 r.sqrt).image fun d : ℕ ↦ r / d := by
    intro d hd
    obtain ⟨⟨e, rfl⟩, hr⟩ : d ∣ r ∧ r ≠ 0 := mem_divisors.mp hd
    obtain ⟨hd_pos, he_pos⟩ : 0 < d ∧ 0 < e := by simpa [Nat.pos_iff_ne_zero] using hr
    rcases le_sqrt_of_eq_mul (rfl : d * e = d * e) with hd_le | he_le
    · simp [hd_pos, hd_le]
    · exact mem_union_right _
        (mem_image.mpr ⟨e, mem_Ioc.mpr ⟨he_pos, he_le⟩, Nat.mul_div_cancel d he_pos⟩)
  grw [card_le_card h_sub, card_union_le, Finset.card_image_le, ← nat_sqrt_le_real_sqrt]
  simp [two_mul]

omit [NeZero q] in
/-- Möbius sieve: if `χ` mod `q = M * r` is induced by `ψ` mod `M`, then `χ v` is the sum of
`μ d • ψ v` over the common divisors `d` of `v` and `r`. -/
lemma apply_eq_sum_moebius_smul_of_changeLevel_eq {M r : ℕ} {ψ : DirichletCharacter ℂ M}
    (hr : q = M * r) (h_ind : changeLevel ⟨r, hr⟩ ψ = χ) (v : ℕ) :
    χ v = ∑ d ∈ (v.gcd r).divisors, μ d • ψ v := by
  -- The sum of `μ` over the divisors of `n` is `1` for `n = 1` and `0` otherwise.
  rw [← sum_smul, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  show χ v = (if v.gcd r = 1 then 1 else 0 : ℤ) • ψ v
  have h_coprime : IsCoprime (v : ℤ) q ↔ IsCoprime (v : ℤ) M ∧ v.gcd r = 1 := by
    simp only [isCoprime_iff_coprime, hr, coprime_mul_iff_right, ← coprime_iff_gcd_eq_one]
  by_cases hv : IsCoprime (v : ℤ) q
  · have h_eq : χ v = ψ v := by simpa [h_ind] using ψ.changeLevel_eq_cast_of_dvd' ⟨r, hr⟩ hv
    simp [h_eq, (h_coprime.mp hv).2]
  · have hχ_zero : χ v = 0 := by simpa using (χ.apply_eq_zero_iff v).mpr hv
    split_ifs with h_gcd
    · simpa [hχ_zero] using
        ((ψ.apply_eq_zero_iff v).mpr fun h ↦ hv (h_coprime.mpr ⟨h, h_gcd⟩)).symm
    · rw [hχ_zero, zero_smul]

/-- The multiples of `d > 0` in `[1, X]` are the numbers `d * e` with `1 ≤ e ≤ X / d`. -/
lemma filter_dvd_Ioc_eq_image_mul {d : ℕ} (hd : 0 < d) (X : ℕ) :
    {v ∈ Ioc 0 X | d ∣ v} = (Ioc 0 (X / d)).image fun e : ℕ ↦ d * e := by
  ext v
  simp only [mem_filter, mem_image, mem_Ioc, le_div_iff_mul_le hd, mul_comm _ d, dvd_def]
  aesop

/-- If `χ` mod `q = M * r` is induced by `ψ` mod `M`, then a partial sum of `χ` is a combination of
partial sums of `ψ`, indexed by the divisors `d` of `r`, with coefficients `μ d * ψ d`. -/
lemma sum_eq_sum_divisors_of_changeLevel_eq {M r : ℕ} {ψ : DirichletCharacter ℂ M}
    (hr : q = M * r) (h_ind : changeLevel ⟨r, hr⟩ ψ = χ) (X : ℕ) :
    ∑ v ∈ Ioc 0 X, χ v = ∑ d ∈ r.divisors, μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v := by
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr.symm.trans_ne (NeZero.ne q))
  -- Swap the sums and write `v = d * e` with `1 ≤ e ≤ X / d`.
  have h_gcd (v : ℕ) : (v.gcd r).divisors = {d ∈ r.divisors | d ∣ v} := by
    grind [Nat.dvd_gcd_iff]
  calc ∑ v ∈ Ioc 0 X, χ v
      = ∑ v ∈ Ioc 0 X, ∑ d ∈ r.divisors with d ∣ v, μ d • ψ v := by
        simp only [apply_eq_sum_moebius_smul_of_changeLevel_eq hr h_ind, h_gcd]
    _ = ∑ d ∈ r.divisors, ∑ v ∈ Ioc 0 X with d ∣ v, μ d • ψ v := by
        simp only [sum_filter, sum_comm (s := Ioc 0 X)]
    _ = ∑ d ∈ r.divisors, μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v := by
        refine sum_congr rfl fun d hd ↦ ?_
        rw [filter_dvd_Ioc_eq_image_mul (pos_of_mem_divisors hd)]
        simp [mul_sum, mul_assoc, (pos_of_mem_divisors hd).ne']

/-- The **Pólya–Vinogradov inequality** for initial intervals: for a non-principal Dirichlet
character `χ` mod `q` one has `|∑_{1 ≤ v ≤ X} χ v| ≤ 2 √q (1 + log q)` for all `X`. -/
theorem polya_vinogradov (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ 2 * √q * (1 + Real.log q) := by
  -- Apply the bound for the primitive `ψ` mod `M` that induces `χ`, once for each divisor of
  -- `r = q / M`.
  obtain ⟨M, hMq, ψ, _, hψ, h_ind⟩ := exists_isPrimitive_changeLevel_eq χ
  obtain ⟨r, hr⟩ := exists_eq_mul_right_of_dvd hMq
  have hM : M ≠ 1 := fun h ↦ hχ (by rw [← h_ind, ψ.level_one' h, map_one])
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hM_le : (M : ℝ) ≤ q := mod_cast le_of_dvd (NeZero.pos q) hMq
  have h_term (d : ℕ) : ‖μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v‖ ≤ √M * (1 + Real.log q) := by
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by simpa using mod_cast abs_moebius_le_one (n := d)
    grw [norm_mul, norm_mul, hμ, ψ.norm_le_one, norm_sum_le_of_isPrimitive hψ hM, one_mul,
      one_mul, Real.log_le_log hM_pos hM_le]
  calc ‖∑ v ∈ Ioc 0 X, χ v‖
      ≤ #r.divisors • (√M * (1 + Real.log q)) := by
        grw [sum_eq_sum_divisors_of_changeLevel_eq hr h_ind, norm_sum_le]
        exact sum_le_card_nsmul _ _ _ fun (d : ℕ) _ ↦ h_term d
    _ ≤ 2 * √r * (√M * (1 + Real.log q)) := by
        grw [nsmul_eq_mul, card_divisors_le_two_mul_sqrt]
    _ = 2 * √q * (1 + Real.log q) := by
        rw [hr, Nat.cast_mul, Real.sqrt_mul hM_pos.le]
        ring


end PolyaVinogradov

section DirichletTheta

/-!
# Theta series of Dirichlet characters, Poisson summation, and `L(s, χ)` as a Mellin transform

For a parity `j ∈ {0, 1}`, the weight `w(z) = z ^ j e^(-π z²)` and coefficients `c(n)`, this file
studies the theta series `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`. It bounds `θ` and expresses its
Mellin transform through the Dirichlet series of `c`. For a Dirichlet character `χ ≠ 1` of parity
`j`, Poisson summation bounds the series near `0` and so gives the formula for `L(s, χ)` in
`re s > 0` (`hasMellin_thetaSeries_char`); if `χ` is also primitive, it gives the transformation
formula of `|θ|` (`norm_thetaSeries_inv`).

## Relation to the literature

Known result: the transformation formula and the Mellin transform of the theta series of a Dirichlet
character. Sources: Davenport, Multiplicative Number Theory; Montgomery–Vaughan, Multiplicative
Number Theory I, ch. 10. Form here: the transformation is proved in absolute value only, so no root
number appears.
-/

noncomputable section

open Complex MeasureTheory Set Real ZMod HurwitzZeta Filter ArithmeticFunction Moebius


/-- The weight `w(z) = z ^ j e^(-π z²)` of parity `j ∈ {0, 1}`. -/
def gaussianMonomial (j : Fin 2) (z : ℝ) : ℝ := z ^ j.val * rexp (-π * z ^ 2)

/-- The series `∑_{n ≥ 1} c(n) w(n u)`. -/
def gaussianTheta (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑' n : ℕ+, c n * gaussianMonomial j (n * u)

/-- The theta series `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`. -/
def thetaSeries (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) : ℂ := √u * gaussianTheta j c u

/-- The Mellin transform `Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z` of the weight `w`. -/
def gaussianMellin (j : Fin 2) : ℂ → ℂ := mellin (gaussianMonomial j ·)

variable {j : Fin 2} {c : ℕ → ℂ} {q : ℕ} {t : ℝ} {s : ℂ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma measurable_gaussianTheta : Measurable (gaussianTheta j c) := by
  fun_prop [gaussianTheta, gaussianMonomial]

lemma measurable_thetaSeries : Measurable (thetaSeries j c) :=
  (measurable_ofReal.comp continuous_sqrt.measurable).mul measurable_gaussianTheta

/-- If a measurable function `f` satisfies `‖f(t)‖ ≤ D e^(-t)` for `t > 0`, then at every `s` with
`re s > 0` the Mellin integral of `f` converges absolutely and `mellin f` is differentiable at
`s`. -/
lemma mellinConvergent_and_differentiableAt {D : ℝ} {f : ℝ → ℂ}
    (h_bound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ D * rexp (-t)) (h_meas : Measurable f) (hs : 0 < s.re) :
    MellinConvergent f s ∧ DifferentiableAt ℂ (mellin f) s := by
  -- `f` decays exponentially at `∞` and is bounded on `(0, ∞)`.
  have h_bdd (x : ℝ) : ∀ᶠ t in nhdsWithin x (Ioi 0), ‖f t‖ ≤ |D| :=
    eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      grw [h_bound t ht, le_abs_self D, exp_le_one_iff.2 (neg_nonpos.2 ht.le), mul_one]
  have h_top : f =O[atTop] fun t ↦ rexp (-1 * t) :=
    .of_bound D ((eventually_gt_atTop 0).mono fun t ht ↦ by simpa using h_bound t ht)
  have h_zero : f =O[nhdsWithin 0 (Ioi 0)] fun t ↦ t ^ (-0 : ℝ) :=
    .of_bound |D| (by simpa using h_bdd 0)
  have h_loc : LocallyIntegrableOn f (Ioi 0) := fun x _ ↦ (volume.finiteAt_nhdsWithin x _)
    |>.integrableAtFilter h_meas.stronglyMeasurable.stronglyMeasurableAtFilter ⟨|D|, h_bdd x⟩
  exact ⟨mellinConvergent_of_isBigO_rpow_exp one_pos h_loc h_top h_zero hs,
    mellin_differentiableAt_of_isBigO_rpow_exp one_pos h_loc h_top h_zero hs⟩

/-- If a measurable function `f` satisfies `‖f(t)‖ ≤ D e^(-t)` for `t > 0`, then its Mellin
transform is holomorphic in `re s > 0` and bounded on `1/2 ≤ re s ≤ 2`. -/
lemma mellin_differentiableOn_and_bounded {D : ℝ} {f : ℝ → ℂ}
    (h_bound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ D * rexp (-t)) (h_meas : Measurable f) :
    DifferentiableOn ℂ (mellin f) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Icc 2⁻¹ 2 → ‖mellin f z‖ ≤ G := by
  -- In the strip the integrand is at most the sum of those at `z = 1/2` (which serves for
  -- `t ≤ 1`) and at `z = 2` (for `t ≥ 1`).
  obtain ⟨h_half, -⟩ := mellinConvergent_and_differentiableAt (s := 2⁻¹) h_bound h_meas (by simp)
  obtain ⟨h_two, -⟩ := mellinConvergent_and_differentiableAt (s := 2) h_bound h_meas (by simp)
  have h_integrand (z : ℂ) (hz : z.re ∈ Icc (2⁻¹ : ℝ) 2) (t : ℝ) (ht : 0 < t) :
      ‖(t : ℂ) ^ (z - 1) • f t‖ ≤
        ‖(t : ℂ) ^ ((2⁻¹ : ℂ) - 1) • f t‖ + ‖(t : ℂ) ^ ((2 : ℂ) - 1) • f t‖ := by
    have h_pow : t ^ (z.re - 1) ≤ t ^ ((2⁻¹ : ℝ) - 1) + t ^ ((2 : ℝ) - 1) := by
      obtain h | h := le_total t 1
      · exact le_add_of_le_of_nonneg
          (rpow_le_rpow_of_exponent_ge ht h (by linarith [hz.1])) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (rpow_le_rpow_of_exponent_le h (by linarith [hz.2]))
    simpa [norm_cpow_eq_rpow_re_of_pos ht, ← add_mul] using
      mul_le_mul_of_nonneg_right h_pow (norm_nonneg (f t))
  exact ⟨fun z hz ↦
      (mellinConvergent_and_differentiableAt h_bound h_meas hz).2.differentiableWithinAt,
    _, fun z hz ↦ norm_integral_le_of_norm_le (h_half.norm.add h_two.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioi (h_integrand z hz))⟩

/-- For `t ≥ 0` the weight `w(t) = t ^ j e^(-π t²)` satisfies `|w(t)| ≤ 3 e^(-2t)`. -/
lemma norm_gaussianMonomial_le (ht : 0 ≤ t) : ‖gaussianMonomial j t‖ ≤ 3 * rexp (-t) ^ 2 := by
  have h_pow : t ^ j.val ≤ rexp t :=
    calc t ^ j.val ≤ t + 1 := by fin_cases j <;> simp [ht]
      _ ≤ rexp t := add_one_le_exp t
  -- As `π > 3`, this follows from `3 t² - 3 t + 1 = 3 (t - 1/2)² + 1/4 ≥ 0`.
  have h_exp : t + -π * t ^ 2 ≤ 1 + (-t + -t) := by
    nlinarith [pi_gt_three, sq_nonneg (t - 2⁻¹), sq_nonneg t]
  calc ‖gaussianMonomial j t‖ = t ^ j.val * rexp (-π * t ^ 2) := by
        simp [gaussianMonomial, abs_of_nonneg ht]
    _ ≤ rexp t * rexp (-π * t ^ 2) := by gcongr
    _ ≤ rexp (1 + (-t + -t)) := by grw [← Real.exp_add, h_exp]
    _ = rexp 1 * rexp (-t) ^ 2 := by rw [Real.exp_add, Real.exp_add, sq]
    _ ≤ 3 * rexp (-t) ^ 2 := by grw [exp_one_lt_three]

/-- If `|c(n)| ≤ 1` and `t > 0`, the series `∑_{n ≥ 1} c(n) w(n t)`, with
`w(z) = z ^ j e^(-π z²)`, converges and is at most `3 e^(-t) / t` in absolute value. -/
lemma summable_and_norm_gaussianTheta_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (ht : 0 < t) :
    (Summable fun n : ℕ+ ↦ c n * gaussianMonomial j (n * t)) ∧
      ‖gaussianTheta j c t‖ ≤ 3 * rexp (-t) / t := by
  -- By `norm_gaussianMonomial_le` the terms are bounded by those of the geometric series
  -- `∑ 3 r ^ n`, `r = e^(-2t)`.
  let r : ℝ := rexp (-t) ^ 2
  have hr : |r| < 1 := by simpa [r] using ht
  have h_geom : HasSum (fun n : ℕ+ ↦ 3 * r ^ (n : ℕ)) (3 * (1 - r)⁻¹ - 3) :=
    (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ 3 * r ^ n)).2 <| by
      simpa using (hasSum_nat_add_iff' 1).2 ((hasSum_geometric_of_abs_lt_one hr).mul_left 3)
  have h_term (n : ℕ+) : ‖c n * gaussianMonomial j (n * t)‖ ≤ 3 * r ^ (n : ℕ) := by
    grw [norm_mul, hc, norm_real, norm_gaussianMonomial_le (by positivity)]
    simp [r, ← Real.exp_nat_mul, field]
  -- As `t + 1 ≤ e^t`, we have `(t + e^(-t)) e^(-t) ≤ 1`.
  have h_mul_exp_le : t * rexp (-t) ≤ 1 - r := by
    nlinarith [add_one_le_exp t, exp_pos (-t), exp_le_one_iff.2 (neg_nonpos.2 ht.le),
      show rexp t * rexp (-t) = 1 by simp [← Real.exp_add]]
  have h_sum : 3 * (1 - r)⁻¹ - 3 ≤ 3 * rexp (-t) / t := by
    have h_one_sub : 0 < 1 - r := (mul_pos ht (exp_pos _)).trans_le h_mul_exp_le
    calc 3 * (1 - r)⁻¹ - 3 = 3 * r / (1 - r) := by field
      _ ≤ 3 * r / (t * rexp (-t)) := by gcongr
      _ = 3 * rexp (-t) / t := by simp [r, field]
  exact ⟨h_geom.summable.of_norm_bounded h_term, (tsum_of_norm_bounded h_geom h_term).trans h_sum⟩

/-- The absolute value of `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)` is `u ^ (1/2)` times that of
the sum. -/
lemma norm_thetaSeries (u : ℝ) : ‖thetaSeries j c u‖ = √u * ‖gaussianTheta j c u‖ := by
  rw [thetaSeries, norm_mul, norm_real, norm_of_nonneg (sqrt_nonneg u)]

/-- The trivial bound: if `|c(n)| ≤ 1` and `t > 0`, then the theta series
`θ(t) = t ^ (1/2) ∑_{n ≥ 1} c(n) w(n t)` is at most `3 t ^ (-1/2) e^(-t)` in absolute value. -/
lemma norm_thetaSeries_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (ht : 0 < t) :
    ‖thetaSeries j c t‖ ≤ 3 * rexp (-t) / √t :=
  calc ‖thetaSeries j c t‖ ≤ √t * (3 * rexp (-t) / t) := by
        grw [norm_thetaSeries, (summable_and_norm_gaussianTheta_le hc ht).2]
    _ = 3 * rexp (-t) * (√t / t) := by ring
    _ = 3 * rexp (-t) / √t := by rw [sqrt_div_self', mul_one_div]

/-- For `|c(n)| ≤ 1` and `r > 0` the integral `∫_r^∞ |θ(u)| du / u` converges, by the trivial bound
on `θ`. -/
lemma integrableOn_norm_thetaSeries_div (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ ‖thetaSeries j c u‖ / u) (Ioi r) := by
  have h_majorant : IntegrableOn (fun u : ℝ ↦ 3 * rexp (-u) / √r / r) (Ioi r) :=
    (((integrableOn_exp_neg_Ioi r).const_mul 3).div_const √r).div_const r
  have h_le (u : ℝ) (hu : r < u) : ‖‖thetaSeries j c u‖ / u‖ ≤ 3 * rexp (-u) / √r / r := by
    have hu_pos : 0 < u := hr.trans hu
    grw [norm_of_nonneg (by positivity), norm_thetaSeries_le hc hu_pos]
    gcongr
  exact h_majorant.mono' (measurable_thetaSeries.norm.div measurable_id).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi h_le)

/-- For `t > 0` we have `t ^ (s - 1/2 - 1) θ(t) = t ^ (s - 1) ∑_{n ≥ 1} c(n) w(n t)`: the
integrands of the Mellin transforms of `θ` at `s - 1/2` and of the series at `s` agree. -/
lemma cpow_smul_thetaSeries (s : ℂ) (ht : 0 < t) :
    (t : ℂ) ^ (s - 2⁻¹ - 1) • thetaSeries j c t = (t : ℂ) ^ (s - 1) • gaussianTheta j c t := by
  have h_sqrt : (√t : ℂ) = t ^ (2⁻¹ : ℂ) := by simp [sqrt_eq_rpow, ofReal_cpow ht.le]
  rw [thetaSeries, h_sqrt, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← cpow_add _ _ (ofReal_ne_zero.2 ht.ne')]
  ring_nf

/-- The Mellin transform of `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)` at `s - 1/2` is that of the sum
at `s`. -/
lemma mellin_thetaSeries_sub_half (s : ℂ) :
    mellin (thetaSeries j c) (s - 2⁻¹) = mellin (gaussianTheta j c) s :=
  setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ cpow_smul_thetaSeries s ht

/-- By the substitution `u = t²`, the Mellin transform of `t ^ k F(t²)` at `s` is half that of
`F` at `(s + k) / 2`. -/
lemma mellin_pow_mul_comp_sq (F : ℝ → ℂ) (k : ℕ) (s : ℂ) :
    mellin (fun t : ℝ ↦ t ^ k * F (t ^ 2)) s = mellin F ((s + k) / 2) / 2 := by
  trans mellin (fun t : ℝ ↦ F (t ^ 2)) (s + k)
  · simpa using mellin_cpow_smul (fun t : ℝ ↦ F (t ^ 2)) s k
  · simpa [field] using mellin_comp_rpow F (s + k) 2

/-- For `re s > 0` the Mellin transform `Γ_j` of `w(z) = z ^ j e^(-π z²)` is
`Γ_j(s) = π ^ (-(s + j) / 2) Γ((s + j) / 2) / 2`. -/
lemma gaussianMellin_eq (hs : 0 < s.re) : gaussianMellin j s = Gammaℝ (s + j.val) / 2 := by
  -- `w(t) = t ^ j F(t²)` with `F(u) = e^(-π u)`, a series of Gaussians with a single term.
  let F (u : ℝ) : ℂ := rexp (-π * u)
  have h_re : 0 < (s + j.val).re := by simpa using hs.trans_le (by simp)
  have h_single : HasSum (fun _ : Unit ↦ Gammaℝ (s + j.val)) (mellin F ((s + j.val) / 2)) := by
    simpa using hasSum_mellin_pi_mul_sq (a := 1) (r := 1) (F := F) h_re (by simp [F]) .of_finite
  rw [(hasSum_unique _).unique h_single, ← mellin_pow_mul_comp_sq]
  simp [gaussianMellin, gaussianMonomial, F]

/-- Integration term by term: if `|c(n)| ≤ 1` and `re s > 1`, the Mellin transform of
`∑_{n ≥ 1} c(n) w(n u)` at `s` is `Γ_j(s) L(s, c)`, where `Γ_j` is the Mellin transform of the
weight `w(z) = z ^ j e^(-π z²)`. -/
lemma mellin_gaussianTheta (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hs : 1 < s.re) :
    mellin (gaussianTheta j c) s = gaussianMellin j s * LSeries c s := by
  -- `gaussianTheta j c t = t ^ j F(t²)` with `F(u) = ∑ a(n) e^(-π n² u)`, `a(n) = c(n) n ^ j`, and
  -- the Mellin transform of `F` may be taken term by term.
  let a (n : ℕ+) : ℂ := c n * n ^ j.val
  let F (u : ℝ) : ℂ := ∑' n : ℕ+, a n * rexp (-π * n ^ 2 * u)
  have h_theta : gaussianTheta j c = fun t : ℝ ↦ t ^ j.val * F (t ^ 2) := funext fun t ↦ by
    simp [gaussianTheta, gaussianMonomial, F, a, ← tsum_mul_left, mul_pow, mul_assoc, mul_left_comm]
  have h_series (u : ℝ) (hu : 0 < u) : Summable fun n : ℕ+ ↦ a n * rexp (-π * n ^ 2 * u) :=
    ((summable_and_norm_gaussianTheta_le (j := j) hc (sqrt_pos.2 hu)).1.div_const
      (√u ^ j.val)).congr fun n ↦ by
        have h_sqrt : (√u : ℂ) ≠ 0 := ofReal_ne_zero.2 (sqrt_pos.2 hu).ne'
        simp [a, gaussianMonomial, mul_pow, mul_assoc, hu.le, field]
  have h_coeff : Summable fun n : ℕ+ ↦ ‖a n‖ / |(n : ℝ)| ^ (s + j.val).re :=
    (summable_pnat_iff_summable_nat.2 (summable_nat_rpow_inv.2 hs)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ by simp [a, rpow_add, field, hc]
  have h_re : 0 < (s + j.val).re := by simpa using (one_pos.trans hs).trans_le (by simp)
  have h_mellin : HasSum (fun n : ℕ+ ↦ Gammaℝ (s + j.val) * a n / |(n : ℝ)| ^ (s + j.val))
      (mellin F ((s + j.val) / 2)) :=
    hasSum_mellin_pi_mul_sq h_re (fun u hu ↦ by simpa [F] using (h_series u hu).hasSum) h_coeff
  have h_term (n : ℕ+) : Gammaℝ (s + j.val) * a n / |(n : ℝ)| ^ (s + j.val) / 2 =
      gaussianMellin j s * LSeries.term c s n := by
    simp [gaussianMellin_eq (one_pos.trans hs), a, cpow_add, field]
  calc mellin (gaussianTheta j c) s = mellin F ((s + j.val) / 2) / 2 := by
        rw [h_theta, mellin_pow_mul_comp_sq]
    _ = ∑' n : ℕ+, gaussianMellin j s * LSeries.term c s n := by
        rw [← h_mellin.tsum_eq, ← tsum_div_const, tsum_congr h_term]
    _ = gaussianMellin j s * LSeries c s := by
        rw [tsum_mul_left, tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero c s), LSeries]

/-- Riemann's formula `∫_0^∞ θ(u) u ^ (s - 1/2) du / u = Γ_j(s) L(s, c)` for `re s > 1` and
`|c(n)| ≤ 1`, where `θ` is the theta series of `c` and `Γ_j` the Mellin transform of its weight
`w(z) = z ^ j e^(-π z²)`. -/
lemma mellin_thetaSeries (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hs : 1 < s.re) :
    mellin (thetaSeries j c) (s - 2⁻¹) = gaussianMellin j s * LSeries c s := by
  rw [mellin_thetaSeries_sub_half, mellin_gaussianTheta hc hs]

/-- If `|c(n)| ≤ 1` for all `n`, then also `|c(n) μ(n)| ≤ 1`, where `μ` is the Möbius function. -/
lemma norm_mul_moebius_le_one (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (n : ℕ) : ‖c n * μ n‖ ≤ 1 := by
  grw [norm_mul, hc, one_mul, Complex.norm_intCast, ← Int.cast_abs, abs_moebius_le_one,
    Int.cast_one]

/-- Riemann's formula for `1 / L`: if `re s > 1`, then the theta series `θ` with coefficients
`χ(n) μ(n)` satisfies `∫_0^∞ θ(u) u ^ (s - 1/2) du / u = Γ_j(s) / L(s, χ)`, where `Γ_j` is the
Mellin transform of the weight `w(z) = z ^ j e^(-π z²)`. -/
lemma mellin_thetaSeries_moebius (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    mellin (thetaSeries j fun n : ℕ ↦ χ n * μ n) (s - 2⁻¹) =
      gaussianMellin j s / χ.LFunction s := by
  have h_inv : χ.LFunction s * LSeries (fun n : ℕ ↦ χ n * μ n) s = 1 := by
    rw [χ.LFunction_eq_LSeries hs]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [mellin_thetaSeries (norm_mul_moebius_le_one fun n ↦ χ.norm_le_one n) hs,
    eq_inv_of_mul_eq_one_right h_inv, div_eq_mul_inv]

omit [NeZero q] in
/-- If `Φ : ZMod q → ℂ` has parity `j` and vanishes at `0`, then the sum of `Φ(n) w(n t)` over `ℤ`,
where `w(z) = z ^ j e^(-π z²)`, is twice the sum over `n ≥ 1` that defines `gaussianTheta`. -/
lemma two_mul_gaussianTheta (t : ℝ) {Φ : ZMod q → ℂ} {S : ℂ}
    (h_parity : ∀ x : ZMod q, Φ (-x) = (-1) ^ j.val * Φ x) (h_zero : Φ 0 = 0)
    (h_sum : HasSum (fun n : ℤ ↦ Φ n * gaussianMonomial j (n * t)) S) :
    2 * gaussianTheta j (fun n : ℕ ↦ Φ n) t = S := by
  -- The terms are even in `n` and the one at `n = 0` vanishes.
  have h_even : Function.Even fun n : ℤ ↦ Φ n * gaussianMonomial j (n * t) := by
    fin_cases j <;> simp [Function.Even, gaussianMonomial, h_parity]
  rw [← h_sum.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat h_even h_sum.summable]
  simp [gaussianTheta, h_zero]

/-- Poisson summation for `w(z) = z ^ j e^(-π z²)`: for `t > 0` and real `a`,
`∑_{n ∈ ℤ} e^(2πi a n) w(n / t) = i ^ j t ∑_{n ∈ ℤ} w((n + a) t)`, both series being convergent. -/
lemma poisson_summation_gaussianMonomial (a : ℝ) (ht : 0 < t) : ∃ S : ℝ,
    HasSum (fun n : ℤ ↦ gaussianMonomial j ((n + a) * t)) S ∧
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * a * n) * gaussianMonomial j (n * t⁻¹))
      (I ^ j.val * t * S) := by
  -- Up to a factor when `j = 1`, the two sums are the theta kernels of Mathlib at `t²` and
  -- `1 / t²`, and the functional equations of these kernels compare them.
  have h_sq : 0 < t ^ 2 := by positivity
  fin_cases j
  · have h_fe : (cosKernel a (t ^ 2)⁻¹ : ℂ) = t * evenKernel a (t ^ 2) := by
      simp [evenKernel_functional_equation, ← rpow_natCast_mul ht.le, ht.ne']
    refine ⟨evenKernel a (t ^ 2), (hasSum_int_evenKernel a h_sq).congr_fun fun n ↦ ?_, ?_⟩
    · simp [gaussianMonomial, mul_pow, mul_assoc]
    · simpa [gaussianMonomial, mul_pow, mul_assoc, h_fe] using
        hasSum_int_cosKernel a (inv_pos.2 h_sq)
  · have h_fe : I / t * sinKernel a (t ^ 2)⁻¹ = I * t * (t * oddKernel a (t ^ 2)) := by
      simp [oddKernel_functional_equation, ← rpow_natCast_mul ht.le, field, mul_div_cancel₀]
    refine ⟨t * oddKernel a (t ^ 2),
      ((hasSum_int_oddKernel a h_sq).mul_left t).congr_fun fun n ↦ ?_, ?_⟩
    · simp [gaussianMonomial, mul_pow, field]
    · -- Termwise `(I / t) (-I n) = n / t`, the factor in front of the Gaussian in `w(n / t)`.
      have h_dual := (hasSum_int_sinKernel a (inv_pos.2 h_sq)).mul_left (I / t)
      rw [h_fe] at h_dual
      simpa using h_dual.congr_fun fun n ↦ by simp [gaussianMonomial, mul_pow, mul_assoc, field]

/-- The Mellin transform `Γ_j` of the weight `w(z) = z ^ j e^(-π z²)` is holomorphic in
`re s > 0` and bounded on `1/2 ≤ re s ≤ 2`. -/
lemma gaussianMellin_differentiableOn_and_bdd :
    DifferentiableOn ℂ (gaussianMellin j) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Icc 2⁻¹ 2 → ‖gaussianMellin j z‖ ≤ G := by
  have h_bound (t : ℝ) (ht : 0 < t) : ‖(gaussianMonomial j t : ℂ)‖ ≤ 3 * rexp (-t) := by
    grw [norm_real, norm_gaussianMonomial_le ht.le,
      pow_le_of_le_one (exp_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 ht.le)) two_ne_zero]
  exact mellin_differentiableOn_and_bounded h_bound (by fun_prop [gaussianMonomial])

/-- On a compact subset `K` of the half plane `re s > 0` the Mellin transform `Γ_j` of
`w(z) = z ^ j e^(-π z²)` is bounded away from zero in absolute value. -/
lemma exists_pos_le_norm_gaussianMellin {K : Set ℂ} (hK : IsCompact K)
    (h_re : ∀ s ∈ K, 0 < s.re) : ∃ c > (0 : ℝ), ∀ s ∈ K, c ≤ ‖gaussianMellin j s‖ := by
  -- `Γ_j` is continuous, and has no zero as `Gammaℝ` has none.
  refine hK.exists_forall_le'
    (gaussianMellin_differentiableOn_and_bdd.1.continuousOn.mono h_re).norm fun s hs ↦ ?_
  have h_re_add : 0 < (s + j.val).re := by simpa using (h_re s hs).trans_le (by simp)
  simp [gaussianMellin_eq (h_re s hs), Gammaℝ_ne_zero_of_re_pos h_re_add]

/-- A sum over `ℤ` may be taken class by class modulo `q`: if `∑_m w((m + a / q) q t) = S a` for
every class `a`, where `w` is `gaussianMonomial j`, then `∑_n Φ(n) w(n t) = ∑_a Φ(a) S a`. -/
lemma hasSum_mul_gaussianMonomial_of_classes (Φ : ZMod q → ℂ) {S : ZMod q → ℝ}
    (h_class : ∀ a : ZMod q,
      HasSum (fun m : ℤ ↦ gaussianMonomial j ((m + a.val / q) * (q * t))) (S a)) :
    HasSum (fun n : ℤ ↦ Φ n * gaussianMonomial j (n * t)) (∑ a : ZMod q, Φ a * S a) := by
  have h_range (a : ZMod q) : HasSum
      (fun n : ℤ ↦ if n = a then Φ n * gaussianMonomial j (n * t) else 0) (Φ a * S a) := by
    -- The class of `a` is the range of `m ↦ a + q m`.
    have h_inj : (fun m : ℤ ↦ ZMod.cast a + q * m).Injective := fun _ _ ↦ by simp [NeZero.ne q]
    have h_outside (n : ℤ) (hn : n ∉ range fun m : ℤ ↦ ZMod.cast a + q * m) :
        (if n = a then Φ n * gaussianMonomial j (n * t) else 0 : ℂ) = 0 := by
      simp_all [intCast_eq_iff, ne_comm]
    refine (h_inj.hasSum_iff h_outside).1
      (((hasSum_ofReal.2 (h_class a)).mul_left (Φ a)).congr_fun fun m ↦ ?_)
    have h_mod : ((ZMod.cast a + q * m : ℤ) : ZMod q) = a := by simp [natCast_self]
    have h_arg : ((ZMod.cast a + q * m : ℤ) : ℝ) * t = (m + a.val / q) * (q * t) := by
      have hq : (q : ℝ) ≠ 0 := NeZero.ne _
      simp [field]; ring
    rw [Function.comp_apply, ite_eq_left h_mod, h_mod, h_arg]
  simpa using hasSum_sum fun (a : ZMod q) (_ : a ∈ Finset.univ) ↦ h_range a

/-- If `∑_n e^(2πi a n / q) w(n / (q t)) = i ^ j q t S a` for every class `a` modulo `q`, where `w`
is `gaussianMonomial j`, then `∑_n 𝓕⁻ Φ(n) w(n / (q t)) = i ^ j t ∑_a Φ(a) S a`, as
`𝓕⁻ Φ(n) = q⁻¹ ∑_a Φ(a) e^(2πi a n / q)`. Here `n` runs over `ℤ` and `a` over `ZMod q`. -/
lemma hasSum_invDFT_mul_gaussianMonomial (Φ : ZMod q → ℂ) {S : ZMod q → ℝ}
    (h_dual : ∀ a : ZMod q,
      HasSum (fun n : ℤ ↦
          cexp (2 * π * I * (a.val / q : ℝ) * n) * gaussianMonomial j (n * (q * t)⁻¹))
        (I ^ j.val * (q * t : ℝ) * S a)) :
    HasSum (fun n : ℤ ↦ 𝓕⁻ Φ n * gaussianMonomial j (n * (q * t)⁻¹))
      (I ^ j.val * t * ∑ a : ZMod q, Φ a * S a) := by
  have h_char (a : ZMod q) (n : ℤ) :
      ZMod.stdAddChar (a * (n : ZMod q)) = cexp (2 * π * I * (a.val / q : ℝ) * n) := by
    rw [← zsmul_eq_mul', AddChar.map_zsmul_eq_zpow, ZMod.stdAddChar_apply, toCircle_apply, ← exp_int_mul]
    push_cast
    ring_nf
  have h_value : (∑ a : ZMod q, Φ a * (I ^ j.val * (q * t : ℝ) * S a)) / q =
      I ^ j.val * t * ∑ a : ZMod q, Φ a * S a := by
    have hq : (q : ℂ) ≠ 0 := NeZero.ne _
    simp [mul_left_comm (Φ _), ← Finset.mul_sum, field]
  rw [← h_value]
  refine ((hasSum_sum fun a _ ↦ (h_dual a).mul_left (Φ a)).div_const q).congr_fun fun n ↦ ?_
  simp only [invDFT_apply, h_char, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- For a Dirichlet character `χ ≠ 1` modulo `q` of parity `j ∈ {0, 1}`, primitive or not, Poisson
summation in the classes modulo `q` gives `t |∑ χ(n) w(n t)| = |∑ 𝓕⁻ χ(n) w(n / (q t))|` for
`t > 0`, where `w(z) = z ^ j e^(-π z²)`, the sums are over `n ≥ 1` (`gaussianTheta`) and
`𝓕⁻ χ(n) = q⁻¹ ∑_a χ(a) e^(2πi a n / q)`. -/
lemma gaussianTheta_poisson_summation (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (ht : 0 < t) :
    t * ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ =
      ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹‖ := by
  -- Apply `poisson_summation_gaussianMonomial` to each class `a` mod `q`, with shift `a / q` and
  -- scale `q t`, multiply by `χ(a)` and add up over `a`. The first sums give
  -- `∑_{n ∈ ℤ} χ(n) w(n t)`, the second `q ∑_{n ∈ ℤ} 𝓕⁻ χ(n) w(n / (q t))`.
  have h_parity (x : ZMod q) : χ (-x) = (-1) ^ j.val * χ x := by
    rw [← hχ_parity, ← map_mul, neg_one_mul]
  have h_poisson (a : ZMod q) : ∃ S : ℝ,
      HasSum (fun n : ℤ ↦ gaussianMonomial j ((n + a.val / q) * (q * t))) S ∧
      HasSum (fun n : ℤ ↦
          cexp (2 * π * I * (a.val / q : ℝ) * n) * gaussianMonomial j (n * (q * t)⁻¹))
        (I ^ j.val * (q * t : ℝ) * S) :=
    poisson_summation_gaussianMonomial (a.val / q) (mul_pos (Nat.cast_pos.2 (NeZero.pos q)) ht)
  choose S h_class h_dual using h_poisson
  -- Both `χ` and `𝓕⁻ χ` have parity `j` and vanish at `0`.
  have h_parity_dual (n : ZMod q) : 𝓕⁻ χ (-n) = (-1) ^ j.val * 𝓕⁻ χ n := by
    simp_rw [invDFT_apply', ← congrFun (dft_comp_neg χ) (-n), h_parity, dft_const_mul]
    ring
  have h_zero_dual : 𝓕⁻ χ 0 = 0 := by simp [invDFT_apply, χ.sum_eq_zero_of_ne_one hχ_ne]
  have h_sum : 2 * gaussianTheta j (fun n : ℕ ↦ χ n) t = ∑ a : ZMod q, χ a * S a :=
    two_mul_gaussianTheta t h_parity (χ.map_zero' (hχ_ne ∘ χ.level_one'))
      (hasSum_mul_gaussianMonomial_of_classes χ h_class)
  have h_sum_dual : 2 * gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹ =
      I ^ j.val * t * ∑ a : ZMod q, χ a * S a :=
    two_mul_gaussianTheta _ h_parity_dual h_zero_dual
      (hasSum_invDFT_mul_gaussianMonomial χ h_dual)
  have h_eq : gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹ =
      I ^ j.val * t * gaussianTheta j (fun n : ℕ ↦ χ n) t := by
    linear_combination h_sum_dual / 2 - I ^ j.val * t / 2 * h_sum
  rw [h_eq]
  simp [abs_of_pos ht]

/-- **Symmetry.** For primitive `χ ≠ 1` of conductor `q` with `χ(-1) = (-1) ^ j` and `t > 0` we have
`|θ_χ(t)| = |θ_χ(1 / (q t))|`, where `θ_χ(u) = u ^ (1/2) ∑_{n ≥ 1} χ(n) (n u) ^ j e^(-π n² u²)` is
`thetaSeries`. This is the functional equation of the theta series of a primitive character, in
absolute value. -/
theorem norm_thetaSeries_inv (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hχ : χ.IsPrimitive) (ht : 0 < t) :
    ‖thetaSeries j (fun n : ℕ ↦ χ n) (q * t)⁻¹‖ = ‖thetaSeries j (fun n : ℕ ↦ χ n) t‖ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  -- `q 𝓕⁻ χ` is a Gauss sum, of modulus `√q`, times the conjugate of `χ`, and `w` is real.
  have h_dual (u : ℝ) : √q * ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) u‖ =
      ‖gaussianTheta j (fun n : ℕ ↦ χ n) u‖ := by
    have h_coeff (n : ZMod q) : 𝓕⁻ χ n = (q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar * star (χ n) := by
      rw [invDFT_apply', hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg, smul_eq_mul,
        χ.star_apply', mul_comm (χ⁻¹ n), mul_assoc]
    have h_theta : gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) u =
        (q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar * star (gaussianTheta j (fun n : ℕ ↦ χ n) u) := by
      simp [gaussianTheta, tsum_star, h_coeff, mul_assoc, ← tsum_mul_left]
    simp [h_theta, norm_gaussSum_of_isPrimitive hχ, field]
  rw [norm_thetaSeries, norm_thetaSeries, ← h_dual,
    ← gaussianTheta_poisson_summation hχ_ne hχ_parity ht, sqrt_inv, sqrt_mul hq.le]
  simp [field, sq_sqrt ht.le]

/-- For `χ ≠ 1` of parity `j ∈ {0, 1}` modulo `q` and `t > 0` the sum `∑_{n ≥ 1} χ(n) w(n t)`, with
`w(z) = z ^ j e^(-π z²)`, has absolute value at most `3 e q e^(-t)`: trivially for `t ≥ 1`, by
Poisson summation for `t ≤ 1`. The character need not be primitive. -/
lemma norm_gaussianTheta_char_le (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (ht : 0 < t) : ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ ≤ 3 * q * rexp 1 * rexp (-t) := by
  obtain h | h := le_total 1 t
  · calc ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ ≤ 3 * rexp (-t) / t :=
        (summable_and_norm_gaussianTheta_le (fun n ↦ χ.norm_le_one n) ht).2
      _ ≤ 3 * q * rexp 1 * rexp (-t) := by
        grw [div_le_self (by positivity) h, ← NeZero.one_le (n := q)]
        bound
  -- For `t ≤ 1` pass to `𝓕⁻ χ`, an average of numbers of modulus at most `1`.
  have h_dft (n : ℕ) : ‖𝓕⁻ χ n‖ ≤ 1 := by
    grw [invDFT_apply, norm_smul,
      norm_sum_le_of_le (n := fun _ ↦ (1 : ℝ)) _ fun a _ ↦ by simp [χ.norm_le_one]]
    simp [NeZero.ne q]
  have h_pos : 0 < (q * t)⁻¹ := inv_pos.2 (mul_pos (Nat.cast_pos.2 (NeZero.pos q)) ht)
  refine le_of_mul_le_mul_left ?_ ht
  calc t * ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖
    _ = ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹‖ :=
      gaussianTheta_poisson_summation hχ_ne hχ_parity ht
    _ ≤ 3 * rexp (-(q * t)⁻¹) / (q * t)⁻¹ := (summable_and_norm_gaussianTheta_le h_dft h_pos).2
    _ ≤ 3 * rexp (1 - t) / (q * t)⁻¹ := by gcongr; linarith
    _ = t * (3 * q * rexp 1 * rexp (-t)) := by simp [sub_eq_add_neg, Real.exp_add, field]

/-- For `χ ≠ 1` of parity `j` and `re s > 0`, the Mellin transform of `∑_{n ≥ 1} χ(n) w(n u)` at `s`
is `Γ_j(s) L(s, χ)`, where `Γ_j` is the Mellin transform of `w(z) = z ^ j e^(-π z²)`. This extends
`mellin_gaussianTheta` by analytic continuation. -/
lemma mellin_gaussianTheta_char (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hs : 0 < s.re) :
    mellin (gaussianTheta j fun n : ℕ ↦ χ n) s = gaussianMellin j s * χ.LFunction s := by
  -- Both sides are holomorphic for `re s > 0` and agree for `re s > 1` by `mellin_gaussianTheta`.
  let f : ℂ → ℂ := mellin (gaussianTheta j fun n : ℕ ↦ χ n)
  let g (z : ℂ) : ℂ := gaussianMellin j z * χ.LFunction z
  have hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re} :=
    (mellin_differentiableOn_and_bounded
      (fun _ ↦ norm_gaussianTheta_char_le hχ_ne hχ_parity) measurable_gaussianTheta).1
  have hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} :=
    gaussianMellin_differentiableOn_and_bdd.1.mul (by fun_prop)
  have h_near_two : f =ᶠ[nhds 2] g := .mono ((isOpen_re_gt 1).mem_nhds (by simp)) fun z hz ↦ by
    simp only [f, g, mellin_gaussianTheta (fun n ↦ χ.norm_le_one n) hz, χ.LFunction_eq_LSeries hz]
  exact (hf.analyticOnNhd (isOpen_re_gt 0)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (isOpen_re_gt 0)) (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) h_near_two hs

/-- **Riemann's formula.** For `χ ≠ 1` with `χ(-1) = (-1) ^ j` and `re s > 0` the
identity `∫_0^∞ θ_χ(u) u ^ (s - 1/2) du / u = Γ_j(s) L(s, χ)` holds with absolute convergence
(`HasMellin`), where `θ_χ` is `thetaSeries` and `Γ_j` the Mellin transform of
`z ^ j e^(-π z²)`. -/
theorem hasMellin_thetaSeries_char (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hs : 0 < s.re) :
    HasMellin (thetaSeries j fun n : ℕ ↦ χ n) (s - 2⁻¹)
      (gaussianMellin j s * χ.LFunction s) := by
  have h_conv : MellinConvergent (gaussianTheta j fun n : ℕ ↦ χ n) s :=
    (mellinConvergent_and_differentiableAt (fun _ ↦ norm_gaussianTheta_char_le hχ_ne hχ_parity)
      measurable_gaussianTheta hs).1
  refine ⟨h_conv.congr_fun (fun _ ht ↦ (cpow_smul_thetaSeries s ht).symm) measurableSet_Ioi, ?_⟩
  rw [mellin_thetaSeries_sub_half, mellin_gaussianTheta_char hχ_ne hχ_parity hs]

/-- For `b, r > 0` with `1 / (b r) = r`, the map `u ↦ 1 / (b u)` takes the interval `(0, r)` onto
`(r, ∞)`. -/
lemma image_inv_const_mul_Ioo {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (h_fix : (b * r)⁻¹ = r) :
    (fun u : ℝ ↦ (b * u)⁻¹) '' Ioo 0 r = Ioi r := by
  ext v
  refine ⟨?_, fun (hv : r < v) ↦ ?_⟩
  · rintro ⟨u, ⟨hu, hur⟩, rfl⟩
    exact h_fix.ge.trans_lt (inv_strictAnti₀ (by positivity) (by gcongr))
  have hv_pos : 0 < v := hr.trans hv
  exact ⟨(b * v)⁻¹, ⟨by positivity, (inv_strictAnti₀ (by positivity) (by gcongr)).trans_eq h_fix⟩,
    by field⟩

/-- The fold: for primitive `χ ≠ 1` of conductor `q` with `χ(-1) = (-1) ^ j`,
`∫_0^∞ |θ_χ(u)| du / u = 2 ∫_{q ^ (-1/2)}^∞ |θ_χ(u)| du / u`, where
`θ_χ(u) = u ^ (1/2) ∑_{n ≥ 1} χ(n) (n u) ^ j e^(-π n² u²)` is `thetaSeries`. -/
lemma integral_norm_thetaSeries_div (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hχ : χ.IsPrimitive) :
    ∫ u : ℝ in Ioi 0, ‖thetaSeries j (fun n : ℕ ↦ χ n) u‖ / u =
      2 * ∫ u : ℝ in Ioi (√q)⁻¹, ‖thetaSeries j (fun n : ℕ ↦ χ n) u‖ / u := by
  -- The map `u ↦ 1 / (q u)` has the fixed point `r = q ^ (-1/2)` and preserves `du / u` and
  -- `|θ_χ|`.
  let f (u : ℝ) : ℝ := ‖thetaSeries j (fun n : ℕ ↦ χ n) u‖ / u
  let r : ℝ := (√q)⁻¹
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hr : 0 < r := by positivity
  have h_fix : (q * r)⁻¹ = r := by rw [← div_eq_mul_inv, div_sqrt]
  have h_int : IntegrableOn f (Ioi 0) := by
    refine (hasMellin_thetaSeries_char hχ_ne hχ_parity (s := 2⁻¹) (by simp)).1.norm.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
    simp [f, cpow_neg_one, abs_of_pos hu, div_eq_inv_mul]
  have h_deriv (u : ℝ) (hu : u ∈ Ioo 0 r) :
      HasDerivWithinAt (fun u : ℝ ↦ (q * u)⁻¹) (-q / (q * u) ^ 2) (Ioo 0 r) u :=
    (hasDerivAt_const_mul _).hasDerivWithinAt.fun_inv (mul_pos hq hu.1).ne'
  have h_inj : InjOn (fun u : ℝ ↦ (q * u)⁻¹) (Ioo 0 r) := fun u _ v _ h ↦ by simp_all [hq.ne']
  have h_invariant (u : ℝ) (hu : u ∈ Ioo 0 r) : |-q / (q * u) ^ 2| • f (q * u)⁻¹ = f u := by
    have hu_pos : 0 < u := hu.1
    simp only [f, norm_thetaSeries_inv hχ_ne hχ_parity hχ hu_pos, neg_div, abs_neg, smul_eq_mul]
    rw [abs_of_pos (by positivity)]
    field
  have h_fold : ∫ u : ℝ in Ioi r, f u = ∫ u : ℝ in Ioc 0 r, f u := by
    rw [← image_inv_const_mul_Ioo hq hr h_fix,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo h_deriv h_inj,
      setIntegral_congr_fun measurableSet_Ioo h_invariant, integral_Ioc_eq_integral_Ioo]
  calc ∫ u : ℝ in Ioi 0, f u = (∫ u : ℝ in Ioc 0 r, f u) + ∫ u : ℝ in Ioi r, f u := by
        rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (h_int.mono_set Ioc_subset_Ioi_self) (h_int.mono_set (Ioi_subset_Ioi hr.le)),
          Ioc_union_Ioi_eq_Ioi hr.le]
    _ = 2 * ∫ u : ℝ in Ioi r, f u := by rw [← h_fold, two_mul]


end

end DirichletTheta

section QuadraticTwist

/-!
# A prime `d` in a class whose quadratic twists have no zero in a box

Fix a class modulo `N` whose primes are `≡ 7` modulo `8` and prime to `N`, and a box
`re s ≥ β = 1/2 + 9 δ`, `|im s| ≤ H`. A prime `d` of the class is bad (`IsBadPrime`) if some
`L(s, ξ (·/d))`, with `ξ` modulo `N`, has a zero in the box. The main estimate is the count
`zero_density_quadTwist`: there are `O(X ^ (1 - δ / 2))` bad primes up to `X`. Such a count also
follows from the large sieve inequality for real characters; the proof here needs only the
Pólya–Vinogradov inequality, because theta series keep all sums short.

1. For a primitive character `χ ≠ 1` of conductor `q ≤ T²` let `J(χ, T)` be the integral over
   `u ≥ 1 / T` of `|θ_χ(u)| + |θ_{μχ}(u)|` against `du / u` (`thetaTailIntegral`). If `χ` has parity
   `j`, the Mellin transform of `θ_χ` at `s - 1/2` is `Γ_j L`, and by the functional equation the
   integral of `|θ_χ(u)| du / u` over `u < q ^ (-1/2)` equals that over `u > q ^ (-1/2)`. The
   truncated transform `𝓜` of `θ_{μχ}` (`mollifier`) approximates `Γ_j / L` on `re s = 2`.
2. For large `T` a zero in the box forces `J(χ, T) > T ^ (2 δ)`
   (`eventually_rpow_lt_thetaTailIntegral`). Otherwise `Γ_j L 𝓜 - Γ_j²` is `≪ T ^ (4 δ)` on
   `re s = 1/2` and `≪ 1 / T` on `re s = 2`, so it is small at the zero by the three-lines theorem,
   while it equals `-Γ_j²` there.
3. In the mean over `v ≤ T²` the theta series with coefficients `αₙ (-v/n°)`, where `n°` is the odd
   part of `n`, are small (`sum_sq_thetaSeries_jacobiSym_le`): expand the square, bound the pairs
   with `(n n')°` a square trivially and the others by Pólya–Vinogradov. So the sum of the `J` is
   `≪ T ^ (2 + δ)`.
4. By reciprocity `(n/d) = (-d/n°)`, so 2 and 3 give the count, with `T² = N X`, after passing from
   `ξ` to the primitive character that induces it.
5. If all primes of an invertible class were bad, the sum of `log p / p` over the class would
   converge; it diverges, so some prime of the class is not bad
   (`exists_entireL_quadTwist_ne_zero`).

Notions from other files:
* `gaussianMonomial j` is the weight `w(z) = z ^ j e^(-π z²)` of parity `j`, and `gaussianMellin j`
  is its Mellin transform `Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z`.
* `thetaSeries j c u` is `θ_c(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`.
* `quadTwist χ d` is the character `χ (·/d)` modulo `N d`, for `χ` modulo `N` and a prime `d`.

## Relation to the literature

Known result: zero density for quadratic twists by mean values over real characters. Sources:
Jutila, On mean values of Dirichlet polynomials with real characters, Acta Arith. 27 (1975);
Heath-Brown, A mean value estimate for real character sums, Acta Arith. 72 (1995). Form here: a weak
density bound for the twists of the characters of a fixed modulus, by a smoothed mean square of
Jacobi symbol sums.
-/

open ArithmeticFunction DirichletCharacter Complex Moebius Finset Real ZMod vonMangoldt LSeries
  Filter jacobiSym legendreSym MeasureTheory Nat NumberTheorySymbols


variable {N : ℕ} [NeZero N] (j : Fin 2) {δ : ℝ}

section ThreeLines

open Set HadamardThreeLines

/-- The measure of cancellation `J(c, T) = ∫_{1/T}^∞ (|θ_c(u)| + |θ_{μc}(u)|) du / u` of a sequence
`c`, where `θ_c` is its theta series of parity `j`. -/
noncomputable def thetaTailIntegral (c : ℕ → ℂ) (T : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi T⁻¹, (‖thetaSeries j c u‖ + ‖thetaSeries j (fun n : ℕ ↦ c n * μ n) u‖) / u

/-- The mollifier `𝓜(s) = ∫_{1/T}^∞ θ_{μc}(u) u ^ (s - 1/2) du / u`, where `θ_{μc}` is the theta
series with the coefficients `c(n) μ(n)`. For a character `c = χ` it is the truncated integral for
`Γ_j / L`. -/
noncomputable def mollifier (c : ℕ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi T⁻¹, (u : ℂ) ^ (s - 2⁻¹ - 1) • thetaSeries j (fun n : ℕ ↦ c n * μ n) u

variable {j} {c : ℕ → ℂ} {T : ℝ} {z : ℂ}

/-- For `|c(n)| ≤ 1` and `T > 0` the tail integral `J(c, T)` (`thetaTailIntegral`) is the sum of
the tail integrals of `|θ_c(u)| / u` and `|θ_{μc}(u)| / u`. -/
lemma thetaTailIntegral_eq_add (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) :
    thetaTailIntegral j c T = (∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j c u‖ / u) +
      ∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ ↦ c n * μ n) u‖ / u := by
  simp_rw [thetaTailIntegral, add_div]
  exact integral_add (integrableOn_norm_thetaSeries_div hc (inv_pos.2 hT))
    (integrableOn_norm_thetaSeries_div (norm_mul_moebius_le_one hc) (inv_pos.2 hT))

lemma integral_norm_thetaSeries_div_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ∫ u : ℝ in Ioi r, ‖thetaSeries j c u‖ / u :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ div_nonneg (norm_nonneg _) (hr.trans hu.out.le)

/-- For `|c(n)| ≤ 1` and `T > 0` the mollifier `𝓜` of `c`, the transform of the theta series of
`c μ` cut to `u > 1 / T`, is holomorphic in `re s > 0` and bounded on `1/2 ≤ re s ≤ 2`. -/
lemma mollifier_differentiableOn_and_bounded (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) :
    DifferentiableOn ℂ (mollifier j c T) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 2⁻¹ 2 → ‖mollifier j c T z‖ ≤ G := by
  -- It is the Mellin transform of the series cut to `u > 1 / T`, which is `≪ e^(-u)`.
  let f : ℝ → ℂ := (Ioi T⁻¹).indicator (gaussianTheta j fun n : ℕ ↦ c n * μ n)
  have h_sub : Ioi T⁻¹ ⊆ Ioi 0 := Ioi_subset_Ioi (inv_pos.2 hT).le
  have h_mellin : mollifier j c T = mellin f := by
    ext s
    rw [mellin, ← indicator_smul, setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 h_sub]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ cpow_smul_thetaSeries s (h_sub hu)
  have hf (u : ℝ) (hu : 0 < u) : ‖f u‖ ≤ 3 * T * rexp (-u) := by
    by_cases h_cut : u ∈ Ioi T⁻¹
    · calc ‖f u‖ ≤ 3 * rexp (-u) / u := by
            simpa only [f, indicator_of_mem h_cut] using
              (summable_and_norm_gaussianTheta_le (norm_mul_moebius_le_one hc) hu).2
        _ ≤ 3 * rexp (-u) / T⁻¹ := by gcongr; exact h_cut.out.le
        _ = 3 * T * rexp (-u) := by field
    · simpa [f, h_cut] using by positivity
  simpa only [h_mellin] using mellin_differentiableOn_and_bounded hf
    (measurable_gaussianTheta.indicator measurableSet_Ioi)

/-- On `re z = 1/2` we have `|∫_r^∞ θ(u) u ^ (z - 1/2) du / u| ≤ ∫_r^∞ |θ(u)| du / u` for `r ≥ 0`,
as `u ^ (z - 1/2)` has modulus `1`; here `θ` is the theta series of `c`. -/
lemma norm_integral_cpow_smul_thetaSeries_le (hz : z.re = 2⁻¹) {r : ℝ} (hr : 0 ≤ r) :
    ‖∫ u : ℝ in Ioi r, (u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j c u‖ ≤
      ∫ u : ℝ in Ioi r, ‖thetaSeries j c u‖ / u := by
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun u (hu : r < u) ↦ ?_)
  simp [norm_cpow_eq_rpow_re_of_pos (hr.trans_lt hu), hz, rpow_neg_one, div_eq_inv_mul]

/-- For `|c(n)| ≤ 1` and `T > 0`, on `re z = 1/2` the mollifier `𝓜` is at most the tail integral
`J(c, T)` in absolute value. -/
lemma norm_mollifier_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) (hz : z.re = 2⁻¹) :
    ‖mollifier j c T z‖ ≤ thetaTailIntegral j c T := by
  rw [thetaTailIntegral_eq_add hc hT]
  exact le_add_of_nonneg_of_le (integral_norm_thetaSeries_div_nonneg (inv_pos.2 hT).le)
    (norm_integral_cpow_smul_thetaSeries_le hz (inv_pos.2 hT).le)

/-- For `|c(n)| ≤ 1`, `re z = 2` and `u > 0`, the trivial bound on the theta series `θ` of `c`
gives `|u ^ (z - 1/2) θ(u) / u| ≤ 3 e^(-u)`. -/
lemma norm_cpow_smul_thetaSeries_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hz : z.re = 2) {u : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j c u‖ ≤ 3 * rexp (-u) := by
  have h_pow : ‖(u : ℂ) ^ (z - 2⁻¹ - 1)‖ = √u := by
    norm_num [norm_cpow_eq_rpow_re_of_pos hu, sqrt_eq_rpow, hz]
  grw [norm_smul, h_pow, norm_thetaSeries_le hc hu, mul_div_cancel₀ _ (sqrt_pos.2 hu).ne']

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- For a Dirichlet character `χ`, `T > 0` and `re z = 2` we have
`|Γ_j(z) L(z, χ) 𝓜(z) - Γ_j(z)²| ≤ 9 / T`. Here `Γ_j(s) = ∫_0^∞ w(x) x ^ s dx / x` is
`gaussianMellin`, the Mellin transform of the weight `w` of index `j`.
`𝓜(s) = ∫_{1/T}^∞ θ(u) u ^ (s - 1/2) du / u` is `mollifier`, with
`θ(u) = u ^ (1/2) ∑_{n ≥ 1} χ(n) μ(n) w(n u)`; it is the truncation at `1/T` of an integral for
`Γ_j / L`. -/
lemma norm_mul_mollifier_sub_le (hT : 0 < T) (hz : z.re = 2) :
    ‖gaussianMellin j z * χ.LFunction z * mollifier j (χ ·) T z - gaussianMellin j z ^ 2‖ ≤
      9 / T := by
  -- The difference `Γ_j / L - 𝓜` is the integral over `u ≤ 1 / T`.
  have hz_one : 1 < z.re := by norm_num [hz]
  have hχ (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have h_exp : IntegrableOn (fun u : ℝ ↦ 3 * rexp (-u)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul 3
  let F (u : ℝ) : ℂ := (u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j (fun n : ℕ ↦ χ n * μ n) u
  have hF (u : ℝ) (hu : 0 < u) : ‖F u‖ ≤ 3 * rexp (-u) :=
    norm_cpow_smul_thetaSeries_le (norm_mul_moebius_le_one hχ) hz hu
  have hF_int : IntegrableOn F (Ioi 0) := h_exp.mono'
    ((measurable_ofReal.pow_const _).smul measurable_thetaSeries).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi hF)
  have h_head : gaussianMellin j z / χ.LFunction z - mollifier j (χ ·) T z =
      ∫ u : ℝ in Ioc 0 T⁻¹, F u := by
    rw [← mellin_thetaSeries_moebius χ hz_one, mellin, mollifier, ← Ioi_sdiff_Ioi,
      setIntegral_sdiff measurableSet_Ioi hF_int (Ioi_subset_Ioi (inv_pos.2 hT).le)]
  have h_head_le : ‖∫ u : ℝ in Ioc 0 T⁻¹, F u‖ ≤ 3 * T⁻¹ := by
    refine (norm_setIntegral_le_of_norm_le_const (C := 3) measure_Ioc_lt_top fun u hu ↦ ?_).trans_eq
      (by simp [hT.le])
    grw [hF u hu.1, exp_le_one_iff.2 (neg_nonpos.2 hu.1.le), mul_one]
  -- By Riemann's formula and the trivial bound, `|Γ_j L| ≤ ∫_0^∞ 3 e^(-u) du = 3`.
  have h_prod : ‖gaussianMellin j z * χ.LFunction z‖ ≤ 3 :=
    calc _ = ‖mellin (thetaSeries j (χ ·)) (z - 2⁻¹)‖ := by
          rw [χ.LFunction_eq_LSeries hz_one, mellin_thetaSeries hχ hz_one]
      _ ≤ ∫ u : ℝ in Ioi 0, 3 * rexp (-u) := norm_integral_le_of_norm_le h_exp
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_cpow_smul_thetaSeries_le hχ hz)
      _ = 3 := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hL : χ.LFunction z ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inr (ne_of_apply_ne re hz_one.ne')) hz_one.le
  calc _ = ‖gaussianMellin j z * χ.LFunction z *
        (mollifier j (χ ·) T z - gaussianMellin j z / χ.LFunction z)‖ := congrArg norm (by field)
    _ ≤ 3 * (3 * T⁻¹) := by grw [norm_mul, norm_sub_rev, h_head, h_prod, h_head_le]
    _ = 9 / T := by ring

/-- Let `χ ≠ 1` be primitive of parity `j` and conductor `q ≤ T²`. On `re z = 1/2` we have
`|Γ_j L| ≤ 2 J` for `T > 0`, where `Γ_j` is `gaussianMellin` and `J` is `thetaTailIntegral`: the
integral of `|θ_χ(u)| / u` over `u > 0` folds at `q ^ (-1/2) ≥ 1 / T`. -/
lemma norm_gaussianMellin_mul_LFunction_le (hχ : χ.IsPrimitive) (hχ_ne : χ ≠ 1)
    (h_parity : χ (-1) = (-1) ^ j.val) (hT : 0 < T) (hq : q ≤ T ^ 2) (hz : z.re = 2⁻¹) :
    ‖gaussianMellin j z * χ.LFunction z‖ ≤ 2 * thetaTailIntegral j (χ ·) T := by
  have hχ_le (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have h_fix : T⁻¹ ≤ (√q)⁻¹ := inv_anti₀ (by simp [NeZero.pos]) (sqrt_le_iff.2 ⟨hT.le, hq⟩)
  calc ‖gaussianMellin j z * χ.LFunction z‖ ≤ ∫ u : ℝ in Ioi 0, ‖thetaSeries j (χ ·) u‖ / u := by
        rw [← (hasMellin_thetaSeries_char hχ_ne h_parity (by norm_num [hz])).2]
        exact norm_integral_cpow_smul_thetaSeries_le hz le_rfl
    _ = 2 * ∫ u : ℝ in Ioi (√q)⁻¹, ‖thetaSeries j (χ ·) u‖ / u :=
      integral_norm_thetaSeries_div hχ_ne h_parity hχ
    _ ≤ 2 * ∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j (χ ·) u‖ / u := by
      gcongr
      exacts [ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ div_nonneg (norm_nonneg _)
        ((inv_pos.2 hT).trans hu).le, integrableOn_norm_thetaSeries_div hχ_le (inv_pos.2 hT)]
    _ ≤ 2 * thetaTailIntegral j (χ ·) T := by
      grw [thetaTailIntegral_eq_add hχ_le hT,
        ← le_add_of_nonneg_right (integral_norm_thetaSeries_div_nonneg (inv_pos.2 hT).le)]

variable (j) in
/-- For each parity `j` there is a constant `C` with the following property. Let `δ, T > 0`, and let
`χ ≠ 1` be a primitive character of conductor `q ≤ T²` with `χ(-1) = (-1)^j` and
`J(χ, T) ≤ T ^ (2 δ)`, where `J(χ, T) = ∫_{1/T}^∞ (|θ_χ(u)| + |θ_{μχ}(u)|) du / u`
(`thetaTailIntegral`) and `θ_c` is the parity-`j` theta series of `c`. Then every zero `s` of
`L(s, χ)` with `1/2 + 9 δ ≤ re s ≤ 1` satisfies `|Γ_j(s)|² ≤ C T ^ (-2 δ)`, where
`Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z` (`gaussianMellin`) is the Mellin transform of the parity-`j`
weight `w`. -/
theorem three_lines_bound_of_LFunction_eq_zero :
    ∃ C : ℝ, ∀ {δ T : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}, 0 < δ →
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ j.val → 0 < T → q ≤ T ^ 2 →
      thetaTailIntegral j (χ ·) T ≤ T ^ (2 * δ) →
      χ.LFunction s = 0 → 1 / 2 + 9 * δ ≤ s.re → s.re ≤ 1 →
      ‖gaussianMellin j s‖ ^ 2 ≤ C * T ^ (-(2 * δ)) := by
  -- Apply the three-lines theorem on `1/2 ≤ re z ≤ 2` to `Ψ = Γ_j L 𝓜 - Γ_j²`, which is `-Γ_j²`
  -- at the zero, `≪ T ^ (4 δ)` on the left line and `≪ 1 / T` on the right line.
  obtain ⟨hΓ_diff, G, hG⟩ : DifferentiableOn ℂ (gaussianMellin j) {z : ℂ | 0 < z.re} ∧
      ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 2⁻¹ 2 → ‖gaussianMellin j z‖ ≤ G :=
    gaussianMellin_differentiableOn_and_bdd
  set C : ℝ := 9 + G ^ 2
  refine ⟨C, fun {δ T q} _ {χ s} hδ hχ hχ_ne h_parity hT hq hJ h_zero h_re h_re_le ↦ ?_⟩
  have hT_one : 1 ≤ T := (one_le_sq_iff₀ hT.le).1 (hq.trans' (Nat.one_le_cast.2 NeZero.one_le))
  have hχ_le (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  let Ψ (z : ℂ) : ℂ :=
    gaussianMellin j z * χ.LFunction z * mollifier j (χ ·) T z - gaussianMellin j z ^ 2
  have h_left (z : ℂ) (hz : z.re = 2⁻¹) : ‖Ψ z‖ ≤ C * T ^ (4 * δ) := by
    have h_sq : T ^ (2 * δ) * T ^ (2 * δ) = T ^ (4 * δ) := by rw [← rpow_add hT]; ring_nf
    have h_prod : ‖gaussianMellin j z * χ.LFunction z‖ ≤ 2 * T ^ (2 * δ) := by
      grw [norm_gaussianMellin_mul_LFunction_le hχ hχ_ne h_parity hT hq hz, hJ]
    have h𝓜 : ‖mollifier j (χ ·) T z‖ ≤ T ^ (2 * δ) := (norm_mollifier_le hχ_le hT hz).trans hJ
    calc ‖Ψ z‖
      _ ≤ 2 * T ^ (2 * δ) * T ^ (2 * δ) + G ^ 2 := by
        grw [norm_sub_le, norm_mul, norm_pow, hG z (by norm_num [hz]), h_prod, h𝓜]
      _ ≤ C * T ^ (4 * δ) := by
        nlinarith [sq_nonneg G, one_le_rpow hT_one (by positivity : 0 ≤ 4 * δ)]
  have h_right (z : ℂ) (hz : z.re = 2) : ‖Ψ z‖ ≤ C * T ^ (-1 : ℝ) := by
    grw [norm_mul_mollifier_sub_le hT hz, rpow_neg_one, div_eq_mul_inv,
      show 9 ≤ C from le_add_of_nonneg_right (sq_nonneg G)]
  -- `Γ_j`, `Γ_j L` and `𝓜` are holomorphic and bounded in the strip.
  obtain ⟨h𝓜_diff, G₂, hG₂⟩ := mollifier_differentiableOn_and_bounded (j := j) hχ_le hT
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : ℝ, ∀ z : ℂ,
      z.re ∈ Set.Icc 2⁻¹ 2 → ‖mellin (gaussianTheta j (χ ·)) z‖ ≤ G₁ :=
    (mellin_differentiableOn_and_bounded (fun _ ↦ norm_gaussianTheta_char_le hχ_ne h_parity)
      measurable_gaussianTheta).2
  have h_pos {x : ℝ} (hx : x ∈ Set.Icc 2⁻¹ 2) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have h_diff : DifferentiableOn ℂ Ψ (closure (verticalStrip 2⁻¹ 2)) := by
    have hL_diff : Differentiable ℂ χ.LFunction := differentiable_LFunction hχ_ne
    have hΨ : DifferentiableOn ℂ Ψ {z : ℂ | 0 < z.re} := by fun_prop
    rw [verticalStrip, closure_preimage_re, closure_Ioo (by norm_num)]
    exact hΨ.mono fun z hz ↦ h_pos hz
  have h_bdd : BddAbove (norm ∘ Ψ '' verticalClosedStrip 2⁻¹ 2) := by
    refine ⟨G₁ * G₂ + G ^ 2, forall_mem_image.2 fun z hz ↦ ?_⟩
    change ‖Ψ z‖ ≤ G₁ * G₂ + G ^ 2
    have hG₁_nonneg : 0 ≤ G₁ := (norm_nonneg _).trans (hG₁ z hz)
    grw [norm_sub_le, norm_mul, norm_pow, ← mellin_gaussianTheta_char hχ_ne h_parity (h_pos hz),
      hG z hz, hG₁ z hz, hG₂ z hz]
  -- The line `re z = 2` has the weight `(re s - 1/2) / (3/2) ≥ 6 δ`.
  let weight : ℝ := (s.re - 2⁻¹) / (2 - 2⁻¹)
  have h_weight : 6 * δ ≤ weight := (le_div_iff₀ (by norm_num)).2 (by linarith)
  calc ‖gaussianMellin j s‖ ^ 2 = ‖Ψ s‖ := by simp [Ψ, h_zero]
    _ ≤ (C * T ^ (4 * δ)) ^ (1 - weight) * (C * T ^ (-1 : ℝ)) ^ weight :=
      norm_le_interp_of_mem_verticalClosedStrip' (by norm_num) ⟨by linarith, by linarith⟩
        h_diff.diffContOnCl h_bdd h_left h_right
    _ = C ^ (1 - weight + weight) * T ^ (4 * δ * (1 - weight) + -1 * weight) := by
      simp (disch := positivity) only [mul_rpow, rpow_add, rpow_mul]
      ring
    _ ≤ C * T ^ (-(2 * δ)) := by
      -- The exponent is `4 δ - weight (1 + 4 δ) ≤ 4 δ - 6 δ`.
      have h_exponent : 4 * δ * (1 - weight) + -1 * weight ≤ -(2 * δ) := by nlinarith [h_weight, hδ]
      rw [sub_add_cancel, rpow_one]
      gcongr

variable (j) in
/-- **Three lines.** Let `δ > 0`, let `T` be large in terms of `δ` and the height `H`, and let
`χ ≠ 1` be primitive of conductor `q ≤ T²`, with `χ(-1) = (-1) ^ j`. If `L(s, χ)` has a zero in the
box `re s ≥ 1/2 + 9 δ`, `|im s| ≤ H`, then the integral `J(χ, T)` of `(|θ_χ(u)| + |θ_{μχ}(u)|) / u`
over `u > 1 / T` (`thetaTailIntegral`) exceeds `T ^ (2 δ)`. -/
theorem eventually_rpow_lt_thetaTailIntegral (hδ : 0 < δ) (H : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ},
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ j.val → q ≤ T ^ 2 →
      1 / 2 + 9 * δ ≤ s.re → |s.im| ≤ H → χ.LFunction s = 0 →
      T ^ (2 * δ) < thetaTailIntegral j (χ ·) T := by
  obtain ⟨C, hC⟩ := three_lines_bound_of_LFunction_eq_zero j -- `|Γ_j(s)|² ≤ C T ^ (-2 δ)`
  -- `|Γ_j|` has a positive lower bound on the rectangle `1/2 ≤ re s ≤ 1`, `|im s| ≤ H`.
  obtain ⟨c, hc_pos, hc⟩ :
      ∃ c > 0, ∀ s ∈ Set.Icc 2⁻¹ 1 ×ℂ Set.Icc (-H) H, c ≤ ‖gaussianMellin j s‖ :=
    exists_pos_le_norm_gaussianMellin (isCompact_Icc.reProdIm isCompact_Icc)
      fun s hs ↦ lt_of_lt_of_le (by norm_num) (mem_reProdIm.1 hs).1.1
  have h_lim : Tendsto (fun T : ℝ ↦ C * T ^ (-(2 * δ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * δ)).const_mul C
  filter_upwards [h_lim.eventually_lt_const (pow_pos hc_pos 2), eventually_gt_atTop 0]
    with T h_small hT q _ χ s hχ hχ_ne h_parity hq h_re h_im h_zero
  have h_re_le : s.re ≤ 1 :=
    le_of_not_ge fun hs ↦ χ.LFunction_ne_zero_of_one_le_re (.inl hχ_ne) hs h_zero
  by_contra! hJ
  refine h_small.not_ge ?_
  calc c ^ 2
    _ ≤ ‖gaussianMellin j s‖ ^ 2 := by grw [hc s ⟨⟨by linarith, h_re_le⟩, abs_le.1 h_im⟩]
    _ ≤ C * T ^ (-(2 * δ)) := hC hδ hχ hχ_ne h_parity hT hq hJ h_zero h_re h_re_le

end ThreeLines

lemma norm_jacobiSym_le_one (v : ℤ) (m : ℕ) : ‖(J(v | m) : ℂ)‖ ≤ 1 := by
  obtain h | h | h := trichotomy v m <;> simp [h]

lemma norm_mul_jacobiSym_le_one {α : ℕ → ℂ} (hα : ∀ n : ℕ, ‖α n‖ ≤ 1) (v n : ℕ) :
    ‖α n * J(-v | ordCompl[2] n)‖ ≤ 1 := by
  grw [norm_mul, hα, norm_jacobiSym_le_one, mul_one]

/-- For `b ≠ 0` the Jacobi symbol `(·/b)` is a Dirichlet character modulo `b`: it is built by
twisting with one Legendre symbol at a time. -/
lemma exists_dirichletCharacter_eq_jacobiSym (b : ℕ) :
    ∃ ψ : DirichletCharacter ℂ b, b ≠ 0 → ∀ v : ℤ, ψ v = J(v | b) := by
  induction b using induction_on_primes with
  | zero => simp
  | one => exact ⟨1, fun _ v ↦ by simp [Subsingleton.elim (v : ZMod 1) 1]⟩
  | prime_mul p b hp ih =>
    obtain ⟨ψ, hψ⟩ := ih
    have : Fact p.Prime := ⟨hp⟩
    rw [mul_comm p]
    refine ⟨quadTwist ψ p, fun hbp v ↦ ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul hbp
    rw [Rand.twist_apply, hψ hb, to_jacobiSym, mul_right' _ hb hp.ne_zero, Int.cast_mul]

/-- If the odd number `m` is not a square, a character modulo `m` whose values are the Jacobi
symbols `(·/m)` is not principal. -/
lemma dirichletCharacter_jacobiSym_ne_one {m : ℕ} (h_odd : Odd m) (h_not_sq : ¬IsSquare m)
    {ψ : DirichletCharacter ℂ m} (hψ : ∀ v : ℤ, ψ v = J(v | m)) : ψ ≠ 1 := by
  have hm : m ≠ 0 := h_odd.pos.ne'
  have : NeZero m := ⟨hm⟩
  rintro rfl
  -- Write `m = c² a` with `a` squarefree. As `a ≠ 1`, it has a prime factor `p`, which is odd.
  obtain ⟨a, c, -, -, rfl, ha⟩ := Nat.sq_mul_squarefree_of_pos h_odd.pos
  have ha_ne : a ≠ 1 := fun h_eq ↦ h_not_sq ⟨c, by rw [h_eq, mul_one, sq]⟩
  obtain ⟨p, hp, b, rfl⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ a := exists_prime_and_dvd ha_ne
  have : Fact p.Prime := ⟨hp⟩
  have hp_two : p ≠ 2 := h_odd.of_mul_right.of_mul_left.ne_two_of_dvd_nat dvd_rfl
  have h_coprime : b.Coprime p := (coprime_of_squarefree_mul ha).symm
  obtain ⟨hc, -, hb⟩ : c ≠ 0 ∧ p ≠ 0 ∧ b ≠ 0 := by simpa using hm
  obtain ⟨ψb, hψb⟩ := exists_dirichletCharacter_eq_jacobiSym b
  -- On units mod `m` we have `(u/c)² = 1`, so the twist of `(·/b)` by `p` would be principal.
  have h_dvd : b * p ∣ c ^ 2 * (p * b) := by simp [mul_comm]
  refine Rand.twist_ne_one ψb p hp_two h_coprime ?_
  refine (changeLevel_eq_one_iff h_dvd).1 (MulChar.ext fun u ↦ ?_)
  let v : ℤ := u.1.cast
  have h_symbol : J(v | c) ^ 2 * (J(v | p) * J(v | b)) = 1 := by
    have h_unit : (J(v | c ^ 2 * (p * b)) : ℂ) = 1 := by simp [← hψ, v]
    rw [mul_right' _ (by simpa) (by simp [hb, hp.ne_zero]), mul_right' _ hp.ne_zero hb,
      jacobiSym.pow_right] at h_unit
    exact_mod_cast h_unit
  have h_sq : J(v | c) ^ 2 = 1 := by
    obtain h_c | h_c | h_c := trichotomy v c <;> simp [h_c] at h_symbol ⊢
  have h_twist : quadTwist ψb p v = 1 := by
    rw [h_sq, one_mul, mul_comm] at h_symbol
    rw [Rand.twist_apply, hψb hb, to_jacobiSym]
    exact_mod_cast h_symbol
  rwa [changeLevel_eq_cast_of_dvd, ← intCast_cast, MulChar.one_apply_coe]

/-- If the odd number `m` is not a square, the symbol `(·/m)` is a non-principal character, so the
Pólya–Vinogradov inequality gives `|∑_{v ≤ X} (-v/m)| ≤ 2 √m (1 + log m)`. -/
lemma norm_sum_jacobiSym_le {m : ℕ} (h_odd : Odd m) (h_not_sq : ¬IsSquare m) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, (J(-v | m) : ℂ)‖ ≤ 2 * √m * (1 + Real.log m) := by
  have hm : m ≠ 0 := h_odd.pos.ne'
  have : NeZero m := ⟨hm⟩
  obtain ⟨ψ, hψ⟩ := exists_dirichletCharacter_eq_jacobiSym m
  -- We have `(-v/m) = (-1/m) (v/m)`, so a sign comes out of the sum.
  have h_neg (v : ℕ) : (J(-v | m) : ℂ) = ψ (-1) * ψ v := by simp [← hψ hm, ← map_mul]
  calc _ = ‖ψ (-1)‖ * ‖∑ v ∈ Ioc 0 X, ψ v‖ := by simp_rw [h_neg, ← mul_sum, norm_mul]
    _ ≤ 2 * √m * (1 + Real.log m) := by
      grw [ψ.norm_le_one, one_mul,
        polya_vinogradov (dirichletCharacter_jacobiSym_ne_one h_odd h_not_sq (hψ hm)) X]

/-- If the odd part `n°` of `n ≠ 0` is not a square, then, for `δ > 0`, the sums of `(-v/n°)` over
`v ≤ X` are at most `2 (1 + 2 / δ) n ^ (1/2 + δ/2)` in absolute value. -/
lemma norm_sum_jacobiSym_ordCompl_le (hδ : 0 < δ) {n : ℕ} (hn : n ≠ 0)
    (h_not_sq : ¬IsSquare (ordCompl[2] n)) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, (J(-v | ordCompl[2] n) : ℂ)‖ ≤ 2 * (1 + 2 / δ) * (n : ℝ) ^ (1 / 2 + δ / 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h_odd : _root_.Odd (ordCompl[2] n) := coprime_two_left.1 (coprime_ordCompl prime_two hn)
  have h_log : 1 + Real.log n ≤ (1 + 2 / δ) * (n : ℝ) ^ (δ / 2) := by
    have h_one : 1 ≤ (n : ℝ) ^ (δ / 2) := one_le_rpow (mod_cast hn.bot_lt) (half_pos hδ).le
    have h_le : Real.log n ≤ (n : ℝ) ^ (δ / 2) / (δ / 2) := log_le_rpow_div hn_pos.le (half_pos hδ)
    exact (add_le_add h_one h_le).trans_eq (by field)
  have h_pos : 0 < ordCompl[2] n := h_odd.pos
  have h_le : ordCompl[2] n ≤ n := ordCompl_le n 2
  calc _ ≤ 2 * √n * (1 + Real.log n) := (norm_sum_jacobiSym_le h_odd h_not_sq X).trans (by gcongr)
    _ ≤ 2 * √n * ((1 + 2 / δ) * (n : ℝ) ^ (δ / 2)) := by grw [h_log]
    _ = _ := by rw [rpow_add hn_pos, sqrt_eq_rpow]; ring

/-- For every `A > 0` the weight `w(x) = x ^ j e^(-π x²)` (`gaussianMonomial`) is `≪_A x ^ (-A)`
for `x > 0`. -/
lemma exists_abs_gaussianMonomial_le_rpow {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), |gaussianMonomial j x| ≤ C * x ^ (-A) := by
  refine ⟨3 * A ^ A, by positivity, fun x hx ↦ (norm_gaussianMonomial_le hx.le).trans ?_⟩
  -- From `x / A ≤ e^(x / A)` we get `(x / A) ^ A ≤ e^x`.
  have h_pow : (x / A) ^ A ≤ rexp x := by
    grw [le_exp_of_log_le (log_le_self (div_pos hx hA).le), ← Real.exp_mul,
      div_mul_cancel₀ x hA.ne']
  calc 3 * rexp (-x) ^ 2 ≤ 3 * ((x / A) ^ A)⁻¹ := by
        grw [pow_le_of_le_one (exp_nonneg _) (by simp [hx.le]) two_ne_zero, Real.exp_neg, ← h_pow]
    _ = 3 * A ^ A * x ^ (-A) := by
      rw [div_rpow hx.le hA.le, inv_div, rpow_neg hx.le, div_eq_mul_inv, mul_assoc]

/-- For `A > 0`, `u > 0` and positive integers `n`, `m` we have
`u |w(n u)| |w(m u)| ≪_A u ^ (1 - 2 A) (n m) ^ (-A)`, with `w = gaussianMonomial j` the weight
`x ^ j e^(-π x²)`. -/
lemma exists_mul_abs_gaussianMonomial_mul_le {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ u > (0 : ℝ), ∀ n m : ℕ+,
      u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)| ≤
        C * u ^ (1 - 2 * A) * (n * m : ℝ) ^ (-A) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_gaussianMonomial_le_rpow j hA
  refine ⟨C ^ 2, by positivity, fun u hu n m ↦ ?_⟩
  calc u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)|
    _ ≤ u * (C * (n * u) ^ (-A)) * (C * (m * u) ^ (-A)) := by
      grw [hC _ (by positivity), hC _ (by positivity)]
    _ = C ^ 2 * u ^ (1 - 2 * A) * (n * m : ℝ) ^ (-A) := by
      simp (disch := positivity) only [show 1 - 2 * A = 1 + -A + -A by ring, rpow_add, rpow_one,
        mul_rpow]
      ring

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For `σ > 1/2` and a positive integer `k`, the terms `(k n m) ^ (-σ)` of the pairs `(n, m)` of
positive integers with `k n m` a square have a nonnegative summable majorant. -/
lemma exists_summable_ge_of_isSquare {σ : ℝ} (hσ : 1 / 2 < σ) (k : ℕ+) :
    ∃ W : ℕ+ × ℕ+ → ℝ, Summable W ∧ (∀ p : ℕ+ × ℕ+, 0 ≤ W p) ∧
      ∀ n m : ℕ+, IsSquare (k * (n * m) : ℕ) → (k * (n * m) : ℝ) ^ (-σ) ≤ W (n, m) := by
  -- Such a pair has `k n = a b²`, `m = a c²`, so `k n m = (a b c)²`. Let `W (n, m)` be the sum of
  -- `(a b c) ^ (-2 σ)` over the triples that give `(n, m)`.
  have h_zeta : Summable fun a : ℕ ↦ ‖(a : ℝ) ^ (2 * -σ)‖ :=
    (summable_nat_rpow.mpr (by linarith)).norm
  let f (x : ℕ × ℕ × ℕ) : ℝ := x.1 ^ (2 * -σ) * (x.2.1 ^ (2 * -σ) * x.2.2 ^ (2 * -σ))
  have hf : Summable f := summable_mul_of_summable_norm h_zeta (h_zeta.mul_norm h_zeta)
  have hf_nonneg (x : ℕ × ℕ × ℕ) : 0 ≤ f x := by positivity
  let pair (x : ℕ × ℕ × ℕ) : ℕ+ × ℕ+ := ((x.1 * x.2.1 ^ 2 / k).toPNat', (x.1 * x.2.2 ^ 2).toPNat')
  refine ⟨fun p ↦ ∑' x : pair ⁻¹' {p}, f x, (hf.hasSum.tsum_fiberwise pair).summable,
    fun p ↦ tsum_nonneg fun _ ↦ hf_nonneg _, fun n m ⟨r, hr⟩ ↦ ?_⟩
  obtain ⟨a, b, c, hn, hm⟩ : ∃ a b c : ℕ, k * n = a * b ^ 2 ∧ m = a * c ^ 2 := by
    -- With `g = gcd(k n, r)`, `k n = b g` and `r = c g` we get `b m = c² g`, so `b ∣ g`.
    obtain ⟨g, b, c, hg, h_cop, hn, rfl⟩ :
        ∃ g b c : ℕ, 0 < g ∧ b.Coprime c ∧ k * n = b * g ∧ r = c * g :=
      exists_coprime' (by simp : 0 < gcd (k * n) r)
    have h_bm : b * m = c ^ 2 * g := Nat.mul_left_cancel hg (by grind)
    obtain ⟨a, rfl⟩ : b ∣ g := (h_cop.pow_right 2).dvd_mul_left.mp ⟨m, h_bm.symm⟩
    exact ⟨a, b, c, by grind, Nat.mul_left_cancel (Nat.pos_of_mul_pos_right hg) (by grind)⟩
  have h_eq : (k * (n * m) : ℝ) ^ (-σ) = f (a, b, c) := by
    rify at hn hm
    have h_sq : (k * (n * m) : ℝ) = (a * (b * c)) ^ 2 := by grind
    simp (disch := positivity) only [f, h_sq, ← mul_rpow, ← rpow_two, ← rpow_mul]
  exact h_eq.trans_le
    ((hf.subtype _).le_tsum ⟨(a, b, c), by simp [pair, ← hn, ← hm]⟩ fun x _ ↦ hf_nonneg x)

/-- For `σ > 1/2`, the terms `(n m) ^ (-σ)` of the pairs `(n, m)` of positive integers for which
the odd part `ordCompl[2] (n m)` is a square, that is `n m = l²` or `2 l²`, have a nonnegative
summable majorant. -/
lemma exists_summable_ge_of_isSquare_ordCompl {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ W : ℕ+ × ℕ+ → ℝ, Summable W ∧ (∀ p : ℕ+ × ℕ+, 0 ≤ W p) ∧
      ∀ n m : ℕ+, IsSquare (ordCompl[2] (n * m : ℕ)) → (n * m : ℝ) ^ (-σ) ≤ W (n, m) := by
  choose W hW hW_nonneg hW_ge using exists_summable_ge_of_isSquare hσ
  refine ⟨fun p ↦ W 1 p + 2 ^ σ * W 2 p, (hW 1).add ((hW 2).mul_left _),
    fun p ↦ add_nonneg (hW_nonneg 1 p) (mul_nonneg (by positivity) (hW_nonneg 2 p)),
    fun n m ⟨l, hl⟩ ↦ ?_⟩
  have h_eq : 2 ^ (n * m : ℕ).factorization 2 * (l * l) = n * m := by
    simp only [← hl, ordProj_mul_ordCompl_eq_self]
  -- According to the parity of the exponent of `2`, `n m` or `2 n m` is a square.
  obtain ⟨e, he | he⟩ := ((n * m : ℕ).factorization 2).even_or_odd'
  · rw [he, pow_mul'] at h_eq
    have h_sq : IsSquare ((1 : ℕ+) * (n * m) : ℕ) :=
      ⟨2 ^ e * l, by simp [← h_eq, sq, mul_mul_mul_comm]⟩
    exact le_add_of_le_of_nonneg (by simpa using hW_ge 1 n m h_sq)
      (mul_nonneg (by positivity) (hW_nonneg 2 _))
  · rw [he, pow_succ, pow_mul'] at h_eq
    have h_sq : IsSquare ((2 : ℕ+) * (n * m) : ℕ) :=
      ⟨2 ^ (e + 1) * l, by simp [← h_eq, pow_succ, mul_assoc, mul_left_comm]⟩
    have h_two : (2 ^ (-σ) * (n * m : ℝ) ^ (-σ)) ≤ W 2 (n, m) := by
      simpa [mul_rpow] using hW_ge 2 n m h_sq
    rw [rpow_neg zero_le_two, inv_mul_le_iff₀ (by positivity)] at h_two
    exact le_add_of_nonneg_of_le (hW_nonneg 1 _) h_two

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `w = gaussianMonomial j` be the weight `z ^ j e^(-π z²)` and `n°` the odd part of `n`. For
`δ > 0` there is a summable `M`, depending only on `δ` and `j`, such that for `T > 0` and
`u ≥ 1 / T` we have `u |w(n u)| |w(m u)| |∑_{v ≤ T²} (-v/(n m)°)| ≤ M (n, m) T² u ^ (-2 δ)`. This
bounds the term of the pair `(n, m)` in the expanded mean square. -/
lemma exists_summable_mul_norm_sum_jacobiSym_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ+ × ℕ+ → ℝ, Summable M ∧ ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ n m : ℕ+,
      u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)| *
          ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ ≤
        M (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_mul_abs_gaussianMonomial_mul_le j (A := 1 / 2 + δ) (by positivity)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_mul_abs_gaussianMonomial_mul_le j (A := 3 / 2 + δ) (by positivity)
  obtain ⟨W, hW, hW_nonneg, hW_ge⟩ :=
    exists_summable_ge_of_isSquare_ordCompl (σ := 1 / 2 + δ) (by linarith)
  have h_zeta : Summable fun n : ℕ+ ↦ ‖(n : ℝ) ^ (-1 - δ / 2)‖ :=
    summable_pnat_iff_summable_nat.2 (summable_nat_rpow.2 (by linarith)).norm
  let C₃ : ℝ := C₂ * (2 * (1 + 2 / δ))
  refine ⟨fun p ↦ C₁ * W p + C₃ * ((p.1 : ℝ) ^ (-1 - δ / 2) * (p.2 : ℝ) ^ (-1 - δ / 2)),
    (hW.mul_left C₁).add ((summable_mul_of_summable_norm h_zeta h_zeta).mul_left C₃),
    fun T hT u hu n m ↦ ?_⟩
  have hu_pos : 0 < u := (inv_pos.2 hT).trans_le hu
  have hW_pair : 0 ≤ W (n, m) := hW_nonneg _
  by_cases h_sq : IsSquare (ordCompl[2] (n * m : ℕ))
  · -- The sum over `v` is at most `T²`.
    have h_triv : ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ ≤ T ^ 2 := by
      grw [norm_sum_le_of_le _ fun _ _ ↦ norm_jacobiSym_le_one _ _]
      simpa using floor_le (sq_nonneg T)
    calc _
      _ ≤ C₁ * u ^ (1 - 2 * (1 / 2 + δ)) * W (n, m) * T ^ 2 := by
        grw [hC₁ u hu_pos n m, hW_ge n m h_sq, h_triv]
      _ = C₁ * W (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · -- Pólya–Vinogradov bounds the sum over `v`, and the spare factor `u⁻²` is at most `T²`.
    have hu_sq : u ^ (-2 : ℝ) ≤ T ^ 2 := by
      grw [rpow_neg hu_pos.le, rpow_two, ← hu.le, inv_pow, inv_inv]
    calc _
      _ ≤ C₂ * u ^ (1 - 2 * (3 / 2 + δ)) * (n * m : ℝ) ^ (-(3 / 2 + δ)) *
          (2 * (1 + 2 / δ) * (n * m : ℝ) ^ (1 / 2 + δ / 2)) := by
        grw [hC₂ u hu_pos n m, norm_sum_jacobiSym_ordCompl_le hδ (by positivity) h_sq, Nat.cast_mul]
      _ = C₃ * ((n * m : ℝ) ^ (-(3 / 2 + δ)) * (n * m : ℝ) ^ (1 / 2 + δ / 2)) *
          (u ^ (-2 : ℝ) * u ^ (-2 * δ)) := by
        rw [← rpow_add hu_pos, show -2 + -2 * δ = 1 - 2 * (3 / 2 + δ) by ring]
        ring
      _ ≤ C₃ * ((n : ℝ) ^ (-1 - δ / 2) * (m : ℝ) ^ (-1 - δ / 2)) * (T ^ 2 * u ^ (-2 * δ)) := by
        grw [hu_sq, ← rpow_add (by positivity), show -(3 / 2 + δ) + (1 / 2 + δ / 2) = -1 - δ / 2
          by ring, mul_rpow (by positivity) (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- **Mean value.** Let `n°` be the odd part of `n`, `w(z) = z ^ j e^(-π z²)` and `δ > 0`. For
`T > 0`, `u ≥ 1 / T` and `|αₙ| ≤ 1`, the theta series `θ_v(u) = u ^ (1/2) ∑ₙ αₙ (-v/n°) w(n u)`
(`thetaSeries`) satisfy `∑_{1 ≤ v ≤ T²} |θ_v(u)|² ≪_δ T² u ^ (-2 δ)`. This is a form of an estimate
of Elliott.

It replaces Heath-Brown's quadratic large sieve: here the coefficients are bounded by `1`, the
weight is fixed, and the effective length `1 / u` of the sums is at most `T`, the square root of the
range of `v`. -/
theorem sum_sq_thetaSeries_jacobiSym_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ ^ 2 ≤
        C * (T ^ 2 * u ^ (-2 * δ)) := by
  -- Expand the square into a sum over pairs `(n, m)` with the inner sum `∑_v (-v / (n m)°)`.
  obtain ⟨M, hM, hM_ge⟩ := exists_summable_mul_norm_sum_jacobiSym_le j hδ
  refine ⟨∑' p, M p, fun T hT u hu α hα ↦ ?_⟩
  have hu_pos : 0 < u := (inv_pos.2 hT).trans_le hu
  let a (v : ℕ) (n : ℕ+) : ℂ := √u * (α n * J(-v | ordCompl[2] n) * gaussianMonomial j (n * u))
  let θ (v : ℕ) : ℂ := thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u
  have ha (v : ℕ) : HasSum (a v) (θ v) := (summable_and_norm_gaussianTheta_le (j := j)
    (norm_mul_jacobiSym_le_one hα v) hu_pos).1.hasSum.mul_left (√u : ℂ)
  have h_expand : HasSum (fun p : ℕ+ × ℕ+ ↦ ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, a v p.1 * star (a v p.2))
      (∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, θ v * star (θ v)) :=
    hasSum_sum fun v _ ↦ (ha v).mul (g := star (a v)) (ha v).star
      (summable_mul_of_summable_norm (ha v).summable.norm (ha v).summable.star.norm)
  have h_pair (n m : ℕ+) (v : ℕ) : a v n * star (a v m) =
      α n * star (α m) * (u * gaussianMonomial j (n * u) * gaussianMonomial j (m * u) : ℝ) *
        J(-v | ordCompl[2] (n * m : ℕ)) := by
    have h_sqrt : (√u : ℂ) * √u = u := mod_cast mul_self_sqrt hu_pos.le
    rw [ordCompl_mul, mul_right' _ (ordCompl_pos 2 n.ne_zero).ne' (ordCompl_pos 2 m.ne_zero).ne']
    simp only [a, star_mul', star_intCast, star_def, conj_ofReal, ofReal_mul, Int.cast_mul]
    linear_combination α n * (starRingEnd ℂ) (α m) * gaussianMonomial j (n * u) *
      gaussianMonomial j (m * u) * J(-v | ordCompl[2] n) * J(-v | ordCompl[2] m) * h_sqrt
  calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v‖ ^ 2
    _ ≤ ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, θ v * star (θ v)‖ := by
      simp_rw [star_def, mul_conj']
      exact mod_cast le_norm_self _
    _ ≤ _ := h_expand.norm_le_of_bounded (hM.hasSum.mul_right _) fun (n, m) ↦ by
      calc ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, a v n * star (a v m)‖
        _ = ‖α n‖ * ‖α m‖ * (u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)|) *
            ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ := by
          rw [sum_congr rfl fun v _ ↦ h_pair n m v, ← mul_sum]
          simp [abs_of_pos hu_pos]
        _ ≤ M (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by
          grw [hα, hα, one_mul, one_mul, hM_ge T hT u hu n m]

/-- For `|αₙ| ≤ 1` let `θ_v(u) = u ^ (1/2) ∑_{n ≥ 1} αₙ (-v/n°) w(n u)` be the `thetaSeries` with
the weight `w` of index `j`. Here `(-v/n°)` is the Jacobi symbol and `n°` is the odd part of `n`.
For `δ > 0` there is a `C` such that for all `T > 0` and all such `α` we have `∑_{0 < v ≤ T²}
∫_{1/T}^∞ |θ_v(u)| du / u ≤ C T ^ (2 + δ)`, the sum being over all `v`, prime or not: by
Cauchy–Schwarz and the mean value estimate, `∑_{v ≤ T²} |θ_v(u)| ≪ T² u ^ (-δ)` for `u ≥ 1 / T`. -/
lemma sum_integral_norm_thetaSeries_div_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
          ∫ u : ℝ in Set.Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ / u ≤
        C * T ^ (2 + δ) := by
  obtain ⟨C, hC⟩ := sum_sq_thetaSeries_jacobiSym_le j hδ
  refine ⟨√C / δ, fun T hT α hα ↦ ?_⟩
  let θ (v : ℕ) : ℝ → ℂ := thetaSeries j fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)
  have h_int (v : ℕ) : IntegrableOn (fun u ↦ ‖θ v u‖ / u) (Set.Ioi T⁻¹) :=
    integrableOn_norm_thetaSeries_div (norm_mul_jacobiSym_le_one hα v) (inv_pos.2 hT)
  have h_mean (u : ℝ) (hu : T⁻¹ < u) :
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖ ≤ √C * T ^ 2 * u ^ (-δ) := by
    have hu_pos : 0 < u := (inv_pos.2 hT).trans hu
    calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖
      _ ≤ √(T ^ 2 * (C * (T ^ 2 * u ^ (-2 * δ)))) := by
        grw [le_sqrt_of_sq_le sq_sum_le_card_mul_sum_sq, Nat.card_Ioc, Nat.sub_zero,
          floor_le (sq_nonneg T), hC T hT u hu.le α hα]
      _ = √C * T ^ 2 * u ^ (-δ) := by
        rw [mul_left_comm, sqrt_mul' _ (by positivity), mul_assoc]
        rw [show T ^ 2 * (T ^ 2 * u ^ (-2 * δ)) = (T ^ 2 * u ^ (-δ)) ^ 2 by
          simp [field, mul_pow, ← rpow_mul_natCast hu_pos.le, mul_comm δ], sqrt_sq (by positivity)]
  calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ∫ u : ℝ in Set.Ioi T⁻¹, ‖θ v u‖ / u
    _ = ∫ u : ℝ in Set.Ioi T⁻¹, ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖ / u :=
      (integral_finsetSum _ fun v _ ↦ h_int v).symm
    _ ≤ ∫ u : ℝ in Set.Ioi T⁻¹, √C * T ^ 2 * u ^ (-δ - 1) := by
      refine setIntegral_mono_on (integrable_finsetSum _ fun v _ ↦ h_int v)
        ((integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT)).const_mul _) measurableSet_Ioi
        fun u (hu : T⁻¹ < u) ↦ ?_
      have hu_pos : 0 < u := (inv_pos.2 hT).trans hu
      grw [← sum_div, h_mean u hu, rpow_sub_one hu_pos.ne', mul_div_assoc]
    _ = √C / δ * T ^ (2 + δ) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT)]
      simp [field, inv_rpow hT.le, rpow_neg hT.le, rpow_add hT]

/-- For `δ, T > 0` and `|αₙ| ≤ 1`, the sum over `v ≤ T²` of `thetaTailIntegral` (the integral over
`u > 1 / T` of `|θ_c(u)| + |θ_{μc}(u)|` against `du / u`) for the coefficients `cₙ = αₙ (-v/n°)` is
`≪_δ T ^ (2 + δ)`, where `n°` is the odd part of `n`. -/
lemma sum_thetaTailIntegral_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, thetaTailIntegral j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) T ≤
        C * T ^ (2 + δ) := by
  obtain ⟨C, hC⟩ := sum_integral_norm_thetaSeries_div_le j hδ
  refine ⟨C + C, fun T hT α hα ↦ ?_⟩
  -- The coefficients of `θ_{μc}` are those of `θ_c` with `α` replaced by `α μ`.
  simp_rw [thetaTailIntegral_eq_add (norm_mul_jacobiSym_le_one hα _) hT, mul_right_comm (α _),
    sum_add_distrib, add_mul]
  exact add_le_add (hC T hT α hα) (hC T hT _ (norm_mul_moebius_le_one hα))

/-- For a prime `d ≡ 7 mod 8` and `n ≠ 0`, `(2/d) = 1` and reciprocity give `(n/d) = (-d/n°)`, with
`n°` the odd part of `n`. -/
lemma legendreSym_eq_jacobiSym_ordCompl {d : ℕ} [Fact d.Prime] (h8 : d % 8 = 7) {n : ℕ}
    (hn : n ≠ 0) : legendreSym d n = J(-d | ordCompl[2] n) := by
  obtain ⟨k, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hn
  have hd : Odd d := odd_iff.2 (by omega)
  have h_two : J(2 | d) = 1 := by
    rw [jacobiSym.at_two hd, χ₈_nat_mod_eight, h8]
    rfl
  calc legendreSym d (2 ^ k * m : ℕ)
    _ = J(m | d) := by simp [to_jacobiSym, mul_left, pow_left, h_two]
    _ = J(-1 | m) * J(d | m) := by
      rw [quadratic_reciprocity' hm hd, qrSign, χ₄_nat_three_mod_four (by omega)]
    _ = J(-d | ordCompl[2] (2 ^ k * m)) := by
      rw [ordCompl_pow_mul_of_not_dvd k prime_two hm.not_two_dvd_nat, ← mul_left, neg_one_mul]

/-- The twist `quadTwist ψ d` of a primitive character `ψ` mod `M` by the Legendre symbol of an odd
prime `d` that does not divide `M` is primitive. -/
lemma isPrimitive_quadTwist {M d : ℕ} [NeZero M] [Fact d.Prime] {ψ : DirichletCharacter ℂ M}
    (hψ : ψ.IsPrimitive) (h2 : d ≠ 2) (hM : M.Coprime d) : (quadTwist ψ d).IsPrimitive := by
  -- Dividing the twist by one factor leaves the other, so `M` divides `n d` and `d` divides `n M`,
  -- where `n` is the conductor of the twist.
  let ε : DirichletCharacter ℂ d := (chiK d).ringHomComp (algebraMap ℤ ℂ)
  have h_twist (χ : DirichletCharacter ℂ M) :
      quadTwist χ d = χ.changeLevel ⟨d, rfl⟩ * ε.changeLevel (by simp) := rfl
  have hε_ne : ε ≠ 1 := fun h ↦ Rand.twist_ne_one 1 d h2 hM (by simp [h_twist, h])
  have hε : ε.conductor = d := ((dvd_prime Fact.out).1 ε.conductor_dvd_level).resolve_left
    (mt eq_one_iff_conductor_eq_one.2 hε_ne)
  have h_dvd (χ : DirichletCharacter ℂ (M * d)) :
      (quadTwist ψ d * χ⁻¹).conductor ∣ (quadTwist ψ d).conductor * χ.conductor := by
    grw [conductor_mul_dvd_lcm_conductor, Nat.lcm_dvd_mul, conductor_inv]
  have hψ_cond : ψ.conductor = M := hψ
  have hMn : M ∣ (quadTwist ψ d).conductor * d := by
    simpa [h_twist, conductor_changeLevel, hε, hψ_cond] using h_dvd (ε.changeLevel (by simp))
  have hdn : d ∣ (quadTwist ψ d).conductor * M := by
    simpa [h_twist, conductor_changeLevel, mul_comm, hε, hψ_cond]
      using h_dvd (ψ.changeLevel ⟨d, rfl⟩)
  exact (quadTwist ψ d).conductor_dvd_level.antisymm
    (hM.mul_dvd_of_dvd_of_dvd (hM.dvd_mul_right.mp hMn) (hM.symm.dvd_mul_right.mp hdn))

/-- The number `d` is a prime, and the `L`-function of the twist `ψ (·/d)` (`quadTwist ψ d`) has a
zero in the box `re s ≥ β`, `|im s| ≤ H`. -/
structure IsPrimeWithTwistZero (ψ : DirichletCharacter ℂ N) (β H : ℝ) (d : ℕ) : Prop where
  /-- The number `d` is prime. -/
  [prime : Fact d.Prime]
  /-- The function `L(s, ψ (·/d))` vanishes at a point of the box. -/
  exists_zero : ∃ s : ℂ, β ≤ s.re ∧ |s.im| ≤ H ∧ (quadTwist ψ d).LFunction s = 0

open scoped Classical in
/-- Let `ψ` be primitive modulo `M`, `δ > 0` and `H` real. Then only `O(T ^ (2 - δ))` primes
`d ≡ 7 mod 8` with `M d ≤ T²` and prime to `M` have a twist `ψ (·/d)` whose `L`-function has a zero
in the box `re s ≥ 1/2 + 9 δ`, `|im s| ≤ H` (`IsPrimeWithTwistZero`): each has
`thetaTailIntegral > T ^ (2 δ)`, and the sum of these integrals is `≪ T ^ (2 + δ)`. -/
lemma exists_card_zero_quadTwist_le {δ : ℝ} (hδ : 0 < δ) (H : ℝ) {M : ℕ} [NeZero M]
    {ψ : DirichletCharacter ℂ M} (hψ : ψ.IsPrimitive) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      #{d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ M.Coprime d ∧ M * d ≤ T ^ 2 ∧
        IsPrimeWithTwistZero ψ (1 / 2 + 9 * δ) H d} ≤ C * T ^ (2 - δ) := by
  -- The parity `j` of the twists does not depend on `d`: it is opposite to that of `ψ`.
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, ψ (-1) = -(-1) ^ j.val := ψ.even_or_odd.elim
    (fun h ↦ ⟨1, h.trans (by norm_num)⟩) fun h ↦ ⟨0, h.trans (by norm_num)⟩
  obtain ⟨C, hC⟩ := sum_thetaTailIntegral_le j hδ
  refine ⟨C, ?_⟩
  filter_upwards [eventually_rpow_lt_thetaTailIntegral j hδ H, eventually_gt_atTop 0]
    with T h_lines hT
  let F (v : ℕ) : ℝ := thetaTailIntegral j (fun n : ℕ ↦ ψ n * J(-v | ordCompl[2] n)) T
  have h_large (d : ℕ) (h8 : d % 8 = 7) (hM : M.Coprime d) (hd : M * d ≤ T ^ 2)
      (h_twist : IsPrimeWithTwistZero ψ (1 / 2 + 9 * δ) H d) : T ^ (2 * δ) < F d := by
    have : Fact d.Prime := h_twist.prime
    obtain ⟨s, h_re, h_im, h_zero⟩ := h_twist.exists_zero
    have h_par : quadTwist ψ d (-1) = (-1) ^ j.val := by
      simpa [hj, legendreSym.at_neg_one (show d ≠ 2 by omega),
        χ₄_nat_three_mod_four (show d % 4 = 3 by omega)] using Rand.twist_apply ψ d (-1)
    have h_coeff (n : ℕ+) : quadTwist ψ d n = ψ n * J(-d | ordCompl[2] (n : ℕ)) := by
      simpa [legendreSym_eq_jacobiSym_ordCompl h8 n.ne_zero] using Rand.twist_apply ψ d (n : ℕ)
    simpa only [F, thetaTailIntegral, thetaSeries, gaussianTheta, h_coeff] using
      h_lines (isPrimitive_quadTwist hψ (by omega) hM) (Rand.twist_ne_one ψ d (by omega) hM)
        h_par (mod_cast hd) h_re h_im h_zero
  have hF (v : ℕ) : 0 ≤ F v := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    div_nonneg (by positivity) ((inv_pos.2 hT).trans hu).le
  -- The number of these primes times `T ^ (2 δ)` is at most `∑ F v`.
  refine le_of_mul_le_mul_right ?_ (rpow_pos_of_pos hT (2 * δ))
  let S : Finset ℕ := {d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ M.Coprime d ∧ M * d ≤ T ^ 2 ∧
    IsPrimeWithTwistZero ψ (1 / 2 + 9 * δ) H d}
  calc #S * T ^ (2 * δ)
    _ ≤ ∑ d ∈ S, F d := by
      simpa using card_nsmul_le_sum S F _ fun d hd_mem ↦
        have ⟨_, h8, hM, hd, h_twist⟩ := mem_filter.1 hd_mem
        (h_large d h8 hM hd h_twist).le
    _ ≤ ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, F v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ ↦ hF v
    _ ≤ C * T ^ (2 + δ) := hC T hT _ fun n ↦ ψ.norm_le_one n
    _ = C * T ^ (2 - δ) * T ^ (2 * δ) := by
      rw [mul_assoc, ← rpow_add hT]
      ring_nf

/-- A prime `d` of the class `a` modulo `N` is bad if some `L(s, ξ (·/d))`, with `ξ` modulo `N`, has
a zero in the box `re s ≥ β`, `|im s| ≤ H`. -/
def IsBadPrime (a : ZMod N) (β H : ℝ) (d : ℕ) : Prop :=
  (d : ZMod N) = a ∧ ∃ ξ : DirichletCharacter ℂ N, IsPrimeWithTwistZero ξ β H d

open scoped Classical in
/-- **Bad primes are rare.** Let `β = 1/2 + 9 δ` with `δ > 0`, and let `a` be a class modulo `N` all
of whose primes are `≡ 7 mod 8` and prime to `N` (this holds if `8 ∣ N` and `a ≡ 7 mod 8` is prime
to `N`). The number of primes `d ≤ X` of the class that are bad (`IsBadPrime`: some `L(s, ξ (·/d))`
with `ξ` modulo `N` has a zero with `re s ≥ β`, `|im s| ≤ H`) is `O(X ^ (1 - δ / 2))`. -/
lemma zero_density_quadTwist {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ) (H : ℝ) {a : ZMod N}
    (h_class : ∀ d : ℕ, d.Prime → (d : ZMod N) = a → d % 8 = 7 ∧ N.Coprime d) :
    (fun X : ℕ ↦ (#{d ∈ Ioc 0 X | IsBadPrime a (1 / 2 + 9 * δ) H d} : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ (1 - δ / 2) := by
  -- Take `T² = N X`, pass from each `ξ` to the primitive character that induces it, and sum.
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h_exists (ξ : DirichletCharacter ℂ N) :
      ∃ (M : ℕ) (hMN : M ∣ N) (ψ : DirichletCharacter ℂ M),
        NeZero M ∧ ψ.IsPrimitive ∧ changeLevel hMN ψ = ξ :=
    exists_isPrimitive_changeLevel_eq ξ
  choose M hMN ψ hM hψ h_induced using h_exists
  let S (ξ : DirichletCharacter ℂ N) (T : ℝ) : Finset ℕ :=
    {d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ (M ξ).Coprime d ∧ M ξ * d ≤ T ^ 2 ∧
      IsPrimeWithTwistZero (ψ ξ) (1 / 2 + 9 * δ) H d}
  have h_card (ξ : DirichletCharacter ℂ N) :
      ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, #(S ξ T) ≤ C * T ^ (2 - δ) :=
    exists_card_zero_quadTwist_le hδ H (hψ ξ)
  choose C hC using h_card
  have h_tendsto : Tendsto (fun X : ℕ ↦ √(N * X)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hN)
  refine .of_bound ((∑ ξ, C ξ) * N ^ (1 - δ / 2)) ?_
  -- The bounds for all `ξ` hold at `T = √(N X)` once `X` is large.
  filter_upwards [h_tendsto.eventually (eventually_all.2 hC)] with X hX
  set T : ℝ := √(N * X)
  have hT : T ^ 2 = N * X := sq_sqrt (by positivity)
  have h_pow : T ^ (2 - δ) = N ^ (1 - δ / 2) * X ^ (1 - δ / 2) := by
    rw [← mul_rpow hN.le X.cast_nonneg, ← hT, ← rpow_natCast_mul (sqrt_nonneg _), Nat.cast_ofNat,
      mul_one_sub, mul_div_cancel₀ δ two_ne_zero]
  suffices h_subset : {d ∈ Ioc 0 X | IsBadPrime a (1 / 2 + 9 * δ) H d} ⊆ univ.biUnion (S · T) by
    rw [Real.norm_natCast, norm_of_nonneg (by positivity), mul_assoc, ← h_pow, sum_mul]
    calc (#{d ∈ Ioc 0 X | IsBadPrime a (1 / 2 + 9 * δ) H d} : ℝ)
      _ ≤ ∑ ξ, (#(S ξ T) : ℝ) := mod_cast (card_le_card h_subset).trans card_biUnion_le
      _ ≤ ∑ ξ, C ξ * T ^ (2 - δ) := sum_le_sum fun ξ _ ↦ hX ξ
  intro d hd
  obtain ⟨hd_mem, hd_class, ξ, h_twist⟩ := mem_filter.1 hd
  have hd_prime : Fact d.Prime := h_twist.prime
  obtain ⟨s, h_re, h_im, h_zero⟩ := h_twist.exists_zero
  obtain ⟨hd_pos, hd_le⟩ := mem_Ioc.1 hd_mem
  obtain ⟨h8, h_coprime⟩ := h_class d hd_prime.out hd_class
  have h_coprime' : (M ξ).Coprime d := h_coprime.of_dvd_left (hMN ξ)
  have h_cond : M ξ * d ≤ N * X := Nat.mul_le_mul (le_of_dvd (NeZero.pos N) (hMN ξ)) hd_le
  -- The `L`-functions of the two twists differ by Euler factors, which do not vanish at `s`.
  have h_level : quadTwist ξ d =
      (quadTwist (ψ ξ) d).changeLevel (Nat.mul_dvd_mul_right (hMN ξ) d) := by
    conv_lhs => rw [← h_induced ξ]
    simp [quadTwist, ← changeLevel_trans]
  have h_zero' : (quadTwist (ψ ξ) d).LFunction s = 0 := by
    rw [h_level, LFunction_changeLevel _ _ (.inl (Rand.twist_ne_one _ d (by omega) h_coprime'))]
      at h_zero
    exact (mul_eq_zero.1 h_zero).resolve_right (prod_euler_factor_ne_zero _ (by linarith))
  have h_cond' : (M ξ : ℝ) * d ≤ T ^ 2 :=
    (mod_cast h_cond : (M ξ : ℝ) * d ≤ N * X).trans hT.ge
  refine mem_biUnion.2 ⟨ξ, mem_univ ξ, mem_filter.2 ⟨mem_Ioc.2 ⟨hd_pos, ?_⟩,
    h8, h_coprime', h_cond', ⟨s, h_re, h_im, h_zero'⟩⟩⟩
  rw [hT, ← Nat.cast_mul, floor_natCast]
  exact (Nat.le_mul_of_pos_left d (NeZero.pos _)).trans h_cond

/-- **Choice of the prime.** Let `β > 1/2`, `H` real and `a` an invertible class mod `N` all of
whose primes are `≡ 7 mod 8` and prime to `N`. For some prime `d` of the class no `L(s, ξ (·/d))`,
`ξ` mod `N`, vanishes in `β ≤ re s`, `|im s| ≤ H`. Here `quadTwist ξ d` is `ξ (·/d)`, and
`entireL` is `L`, as the twists are not principal.

The bound on bad primes is played against the divergence of `∑ log p / p` over the class
(Dirichlet), so the prime number theorem for progressions is not needed. -/
lemma exists_entireL_quadTwist_ne_zero {N : ℕ} [NeZero N] {β : ℝ} (H : ℝ) {a : ZMod N}
    (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h_class : ∀ d : Primes, ((d : ℕ) : ZMod N) = a → (d : ℕ) % 8 = 7 ∧ N.Coprime d) :
    ∃ d : Primes, ((d : ℕ) : ZMod N) = a ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
      β ≤ s.re → |s.im| ≤ H → entireL (quadTwist ξ d) s ≠ 0 := by
  classical
  -- We may assume `β < 1`, as a smaller `β` gives a larger box.
  wlog hβ_lt : β < 1 generalizing β with h_lt_one
  · obtain ⟨d, hd, h_ne⟩ := h_lt_one (β := 3 / 4) (by norm_num) (by norm_num)
    exact ⟨d, hd, fun ξ s h_re ↦ h_ne ξ s (by linarith)⟩
  obtain ⟨δ, rfl⟩ : ∃ δ, β = 1 / 2 + 9 * δ := ⟨(β - 1 / 2) / 9, by ring⟩
  have hδ : 0 < δ := by linarith
  -- If every prime of the class were bad, only `O(X ^ (1 - δ / 2))` of them would be at most `X`,
  -- so `∑ log d / d` over the class would converge.
  by_contra! h_all
  have h_bad (d : Primes) (hd_class : ((d : ℕ) : ZMod N) = a) :
      IsBadPrime a (1 / 2 + 9 * δ) H d := by
    obtain ⟨ξ, s, h_re, h_im, h_zero⟩ := h_all d hd_class
    obtain ⟨h8, h_coprime⟩ := h_class d hd_class
    rw [entireL, ite_eq_right (Rand.twist_ne_one ξ _ (by omega) h_coprime)] at h_zero
    exact ⟨hd_class, ξ, ⟨s, h_re, h_im, h_zero⟩⟩
  let f (n : ℕ) : ℂ := if n.Prime ∧ n = a then 1 else 0
  have h_count : (fun X ↦ ∑ n ∈ Icc 1 X, ‖f n‖) =O[atTop] fun X : ℕ ↦ (X : ℝ) ^ (1 - δ / 2) := by
    refine .trans (.of_norm_le fun X ↦ ?_)
      (zero_density_quadTwist hδ H fun d hd ↦ h_class ⟨d, hd⟩)
    simp only [f, apply_ite norm, norm_one, norm_zero, sum_boole, Real.norm_natCast, Nat.cast_le]
    -- Every prime of the class is bad, so it is counted by `zero_density_quadTwist`.
    refine card_le_card fun d hd ↦ ?_
    obtain ⟨hd_mem, hd_prime, hd_class⟩ := mem_filter.1 hd
    exact mem_filter.2 ⟨by simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hd_mem,
      h_bad ⟨d, hd_prime⟩ hd_class⟩
  have h_conv : LSeriesSummable f (1 - δ / 2 / 2) :=
    LSeriesSummable_of_sum_norm_bigO h_count (by linarith) (by simpa)
  have h_log : LSeriesSummable (logMul f) 1 := LSeriesSummable_logMul_of_lt_re
    (h_conv.abscissaOfAbsConv_le.trans_lt (mod_cast by simpa))
  -- The terms `Λ(p) / p` of the divergent series are those of this one, as `Λ(p) = log p`.
  refine not_summable_residueClass_prime_div ha (h_log.norm.of_norm_bounded fun n ↦ ?_)
  show ‖(if n.Prime then residueClass a n else 0) / n‖ ≤ ‖term (logMul f) 1 n‖
  simp +contextual [f, Set.indicator, term, apply_ite, ite_and, ← natCast_log,
    vonMangoldt_apply_prime]


end QuadraticTwist


end New.ShortProof.Anyq


/-! ## Part 1. Repeated from `ShortProof.lean` -/

open Filter Finset Real

namespace New.ShortProof.Bridge

/-! ### The parameters for `q₀ = 18480` and a prime `d ≡ 9239 mod 18480` -/

/-- The edition's `Parameters` state the congruence `d ≡ 9239 = 18480 / 2 - 1` modulo `18480` as
`18480 ∣ 2 (d + 1)` and `18480 ∤ d + 1`. This is the conversion, proved here (by `omega`) in place
of the edition's `dvd_two_mul_succ_and_not_dvd_succ`. -/
lemma q0_dvd_and_not_dvd {d : ℕ} (hmod : d ≡ 9239 [MOD 18480]) :
    18480 ∣ 2 * (d + 1) ∧ ¬18480 ∣ d + 1 := by
  unfold Nat.ModEq at hmod
  constructor <;> omega

/-- The edition's `Parameters` for `q₀ = 18480` and a prime `d ≡ 9239 mod 18480`. -/
def params (d : ℕ) (hd : d.Prime) (hmod : d ≡ 9239 [MOD 18480]) : Parameters where
  q₀ := 18480
  d := d
  dvd_q₀ := dvd_rfl
  d_prime := hd
  q₀_dvd_and_not_dvd := q0_dvd_and_not_dvd hmod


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
uses the prime number theorem of Part 0c (`Pnt.eventually_abs_primeRemainder_exp_le`) at `x₁`; the
primality and the congruence of `d` enter only there. -/
lemma eventually_primeRemainder_natCast_le_of_flatNumbers {d : ℕ} [hd : Fact d.Prime]
    (hmod : d ≡ 9239 [MOD 18480]) {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (h : MFlatNumbersAt d ε C) :
    ∀ᶠ x : ℕ in atTop, primeRemainder d 18480 x ≤
      (((18480 : ℕ).totient : ℝ) + 2) * (x : ℝ) ^ (-1 / 2 + 3 * (C * C * ε)) := by
  have hε' : 0 < 12 * ε / C := by positivity
  filter_upwards [h, Pnt.eventually_abs_primeRemainder_exp_le hmod hε',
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
edition does. The paper's definition takes no real part; for odd `d` prime to `q` the number is real
(`cd_real`, from `Rand.logDerivMean_one_real`), so the two agree. -/
noncomputable def cd : ℝ := ((Dd q d 1 - 1) / (Nat.totient q : ℂ)).re

/-- The paper's remainder `R_d(x) = ∑_{n ≤ x} λ_d(n) (1/n - 1/x) - log x / φ(q) - c_d`. -/
noncomputable def Rd (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, lamd q d n * (1 / (n : ℝ) - 1 / x) - Real.log x / (Nat.totient q : ℝ) - cd q d

omit [NeZero q] in
/-- The paper's weight is the edition's `lambdaKResidueClass`. -/
lemma lamd_eq_lambdaKResidueClass (n : ℕ) : lamd q d n = lambdaKResidueClass d q n := by
  rw [lamd, lambdaKResidueClass, Rand.chiK_eq_legendre]
  by_cases h : (n : ZMod q) = 1
  · simp [ArithmeticFunction.vonMangoldt.residueClass, h]
  · simp [ArithmeticFunction.vonMangoldt.residueClass, h]

omit [NeZero q] in
lemma lamd_nonneg (n : ℕ) : 0 ≤ lamd q d n := by
  rw [lamd_eq_lambdaKResidueClass]
  exact Rand.lam_nonneg n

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
  rw [entireL, ite_eq_right (Rand.twist_ne_one χ d hd2 hcop)]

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
    (fun χ ↦ Rand.entireL_analyticAt χ ρ) (fun χ ↦ Rand.entireL_analyticOrderAt_ne_top χ ρ)
  rw [mZ, analyticOrderNatAt,
    show Z q = fun z ↦ ∏ χ : DirichletCharacter ℂ q, entireL χ z from rfl, h, ENat.toNat_natCast]

/-- `m_d(ρ)` is the sum over the characters `χ` modulo `q` of the orders of `L(s, χ ψ_d)` at `ρ`. -/
lemma mZd_eq_sum (ρ : ℂ) :
    mZd q d ρ = ∑ χ : DirichletCharacter ℂ q, analyticOrderNatAt (entireL (quadTwist χ d)) ρ := by
  have h := analyticOrderAt_finset_prod (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ ↦ Rand.entireL_analyticAt (quadTwist χ d) ρ)
    (fun χ ↦ Rand.entireL_analyticOrderAt_ne_top (quadTwist χ d) ρ)
  rw [mZd, analyticOrderNatAt,
    show Zd q d = fun z ↦ ∏ χ : DirichletCharacter ℂ q, entireL (quadTwist χ d) z from rfl, h,
    ENat.toNat_natCast]

lemma logDeriv_Z_one :
    logDeriv (Z q) 1 = ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) 1 := by
  rw [Z_eq_prod]
  exact logDeriv_prod (fun χ _ ↦ Rand.entireL_ne_zero_of_re χ (by simp))
    (fun χ _ ↦ (Rand.entireL_analyticAt χ 1).differentiableAt)

lemma logDeriv_Zd_one :
    logDeriv (Zd q d) 1 = ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL (quadTwist χ d)) 1 := by
  rw [Zd_eq_prod]
  exact logDeriv_prod (fun χ _ ↦ Rand.entireL_ne_zero_of_re (quadTwist χ d) (by simp))
    (fun χ _ ↦ (Rand.entireL_analyticAt (quadTwist χ d) 1).differentiableAt)

/-- The paper's constant `c_d` is the edition's constant `re G_q(1)` of `primeRemainder`. -/
lemma cd_eq_re_logDerivMean : cd q d = (logDerivMean d q 1).re := by
  rw [cd, Dd, logDeriv_Zd_one, logDeriv_Z_one, logDerivMean, Finset.sum_sub_distrib]

/-- **`c_d` is the paper's number**: for odd `d` prime to `q`, `(D_d(1) - 1) / φ(q)` is real, so it
equals `c_d` (the paper's definition, which takes no real part). -/
lemma cd_real (hd : d ≠ 2) (hcop : q.Coprime d) :
    (Dd q d 1 - 1) / (Nat.totient q : ℂ) = (cd q d : ℂ) := by
  have h : (Dd q d 1 - 1) / (Nat.totient q : ℂ) = logDerivMean d q 1 := by
    rw [Dd, logDeriv_Zd_one, logDeriv_Z_one, logDerivMean, Finset.sum_sub_distrib]
  rw [h, cd_eq_re_logDerivMean]
  exact (Rand.logDerivMean_one_real hd hcop).symm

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
edition's statement `isPolar_primeRemainder`, proved here from Mathlib in Part 0b as
`Rand.isPolar_primeRemainder`), the residues at real points right of `β` are `≥ 0`, and Landau's
lemma (`Landau.landau`, Part 0, proved here from Mathlib) leaves no pole right of `β`. -/
theorem means_i (hd : d % 8 = 7) (hcop : q.Coprime d) {β C : ℝ} (hβ : 0 < β)
    (hR : ∀ᶠ x : ℝ in atTop, Rd q d x ≤ C * x ^ (β - 1))
    (hb : ∀ σ : ℝ, β < σ → σ < 1 → mZd q d σ ≤ mZ q σ) {ρ : ℂ} (hρ : β < ρ.re) :
    mZ q ρ = mZd q d ρ := by
  -- At `re s ≥ 1` neither `Z` nor `Z_d` vanishes.
  have h_one (s : ℂ) (hs : 1 ≤ s.re) : mZ q s = 0 ∧ mZd q d s = 0 := by
    refine ⟨?_, ?_⟩
    · rw [mZ_eq_sum]
      exact Finset.sum_eq_zero fun χ _ ↦
        (Rand.entireL_orderNat_eq_zero_iff χ s).2 (Rand.entireL_ne_zero_of_re χ hs)
    · rw [mZd_eq_sum]
      exact Finset.sum_eq_zero fun χ _ ↦
        (Rand.entireL_orderNat_eq_zero_iff (quadTwist χ d) s).2
          (Rand.entireL_ne_zero_of_re (quadTwist χ d) hs)
  rcases le_or_gt 1 ρ.re with hρ1 | hρ1
  · rw [(h_one ρ hρ1).1, (h_one ρ hρ1).2]
  -- An exponent `β'` between `β` and `re ρ` absorbs the constant `C`.
  obtain ⟨β', hβ', hβ'ρ⟩ : ∃ β' : ℝ, β < β' ∧ β' < ρ.re := exists_between hρ
  -- Lemma `rand` (iii), (iv): the transform of `R_d` and its residues (Part 0b, from Mathlib).
  obtain ⟨r, h_polar, hr⟩ : ∃ r : ℂ → ℂ,
      IsPolar (fun v : ℝ ↦ primeRemainder d q (Real.exp v)) r ∧
      ∀ s : ℂ, r s = ((mZ q s : ℂ) - (mZd q d s : ℂ)) / (Nat.totient q : ℂ) / (s * (1 - s)) := by
    refine ⟨_, New.ShortProof.Rand.isPolar_primeRemainder hd hcop, fun s ↦ ?_⟩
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
  have h_landau : r ρ = 0 := New.ShortProof.Landau.landau h_polar (by linarith) h_nonneg h_exp hβ'ρ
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

/-! ### Proposition `anyq` as a count, and the choice of the prime from Dirichlet's theorem -/

/-- A prime `d` of the class `d₀ mod q₀` is **exceptional** for the box `re s ≥ β`, `|im s| ≤ H` if
`Z_d` has a zero there: these are the primes counted by Proposition `anyq`. -/
def IsExceptional (q₀ d₀ : ℕ) [NeZero q₀] (β H : ℝ) (d : ℕ) : Prop :=
  d ≡ d₀ [MOD q₀] ∧ ∃ _ : Fact d.Prime, ∃ s : ℂ, β ≤ s.re ∧ |s.im| ≤ H ∧ Zd q₀ d s = 0

open scoped Classical in
/-- **Proposition `anyq`, in the form the proof of `liuform` uses**: for every `β > 1/2` and `H`, the
exceptional primes `d ≤ X` of the class number `O(X ^ θ)` for some `θ < 1`. (The paper's exponent is
`θ = 1 - (β - 1/2)² / 32 + ε`; any `θ < 1` suffices for the proof of `liuform`. `anyQ_proved` gives
`θ = 1 - (min β (3/4) - 1/2) / 18`, which is smaller than the paper's for every `β ∈ (1/2, 1]`.) -/
def AnyQ (q₀ d₀ : ℕ) [NeZero q₀] : Prop :=
  ∀ β H : ℝ, 1 / 2 < β → ∃ θ : ℝ, θ < 1 ∧
    (fun X : ℕ ↦ (#{d ∈ Ioc 0 X | IsExceptional q₀ d₀ β H d} : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ θ

section GoodPrime

open ArithmeticFunction DirichletCharacter ZMod vonMangoldt LSeries

open scoped Classical in
/-- **The count against the class** (the first sentence of the proof of `liuform`): if the
exceptional primes up to `X` number `O(X ^ θ)` with `θ < 1`, some prime of the class is not
exceptional. Otherwise `∑ log p / p` over the primes of the class would converge, against Dirichlet's
theorem in Mathlib's form (`not_summable_residueClass_prime_div`); so the count of the primes of the
class, the prime number theorem for progressions, is not needed. Only Mathlib is used. -/
theorem exists_good_prime {q₀ : ℕ} [NeZero q₀] {d₀ : ℕ} (hd₀ : d₀.Coprime q₀) {β H θ : ℝ}
    (hθ : θ < 1)
    (hcount : (fun X : ℕ ↦ (#{d ∈ Ioc 0 X | IsExceptional q₀ d₀ β H d} : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ θ) :
    ∃ d : Nat.Primes, (d : ℕ) ≡ d₀ [MOD q₀] ∧ ¬ IsExceptional q₀ d₀ β H d := by
  by_contra! h_all
  -- A nonnegative exponent `θ' < 1` serves as well.
  set θ' : ℝ := max θ 0 with hθ'_def
  have hθ'1 : θ' < 1 := max_lt hθ (by norm_num)
  have hθ'0 : 0 ≤ θ' := le_max_right _ _
  have h_pow : (fun X : ℕ ↦ (X : ℝ) ^ θ) =O[atTop] fun X : ℕ ↦ (X : ℝ) ^ θ' := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)
  have ha : IsUnit (d₀ : ZMod q₀) := (ZMod.isUnit_iff_coprime d₀ q₀).2 hd₀
  let f (n : ℕ) : ℂ := if n.Prime ∧ (n : ZMod q₀) = d₀ then 1 else 0
  -- Every prime of the class is exceptional, so the primes of the class are `O(X ^ θ')`.
  have h_count : (fun X ↦ ∑ n ∈ Icc 1 X, ‖f n‖) =O[atTop] fun X : ℕ ↦ (X : ℝ) ^ θ' := by
    refine .trans (.of_norm_le fun X ↦ ?_) (hcount.trans h_pow)
    simp only [f, apply_ite norm, norm_one, norm_zero, sum_boole, Real.norm_natCast, Nat.cast_le]
    refine card_le_card fun d hd ↦ ?_
    obtain ⟨hd_mem, hd_prime, hd_class⟩ := mem_filter.1 hd
    exact mem_filter.2 ⟨by simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hd_mem,
      h_all ⟨d, hd_prime⟩ ((ZMod.natCast_eq_natCast_iff d d₀ q₀).1 hd_class)⟩
  have hs1 : (θ' + 1) / 2 < 1 := by linarith
  have h_conv : LSeriesSummable f ((θ' + 1) / 2 : ℝ) :=
    LSeriesSummable_of_sum_norm_bigO h_count hθ'0 (by simp only [Complex.ofReal_re]; linarith)
  have h_log : LSeriesSummable (logMul f) 1 := LSeriesSummable_logMul_of_lt_re
    (h_conv.abscissaOfAbsConv_le.trans_lt
      (by simp only [Complex.ofReal_re, Complex.one_re]; exact_mod_cast hs1))
  -- The terms `Λ(p) / p` of Dirichlet's divergent series are those of this one.
  refine not_summable_residueClass_prime_div ha (h_log.norm.of_norm_bounded fun n ↦ ?_)
  show ‖(if n.Prime then residueClass (d₀ : ZMod q₀) n else 0) / n‖ ≤ ‖term (logMul f) 1 n‖
  simp +contextual [f, Set.indicator, term, apply_ite, ite_and, ← Complex.natCast_log,
    vonMangoldt_apply_prime]

open scoped Classical in
/-- **Proposition `anyq`**: `AnyQ` for a modulus `q₀` divisible by `8` and a class `d₀ ≡ 7 mod 8`
prime to `q₀`, from the count of bad primes `Anyq.zero_density_quadTwist` of Part 0d
(`O(X ^ (1 - δ / 2))` for the box `re s ≥ 1/2 + 9 δ`), proved in this file from Mathlib with theta
series and the inequality of Pólya and Vinogradov (adapted from the edition), where the paper uses
Heath Brown's large sieve. Before v103 this used the edition's lemma `zero_density_quadTwist`. -/
theorem anyQ_proved {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ} (hd₀_mod : d₀ % 8 = 7)
    (hd₀_cop : d₀.Coprime q₀) : AnyQ q₀ d₀ := by
  intro β H hβ
  have h_class (d : ℕ) (hd : d ≡ d₀ [MOD q₀]) : d % 8 = 7 ∧ q₀.Coprime d :=
    ⟨Eq.trans (hd.of_dvd hq₀ : d % 8 = d₀ % 8) hd₀_mod, Nat.Coprime.symm (hd.gcd_eq.trans hd₀_cop)⟩
  -- Pass to `β' = min β (3/4) = 1/2 + 9 δ`: a zero in the box of `β` is in the box of `β'`.
  set β' : ℝ := min β (3 / 4) with hβ'_def
  have hβ'β : β' ≤ β := min_le_left _ _
  have hβ' : 1 / 2 < β' := lt_min hβ (by norm_num)
  have hβ'1 : β' ≤ 3 / 4 := min_le_right _ _
  set δ : ℝ := (β' - 1 / 2) / 9 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hβδ : 1 / 2 + 9 * δ = β' := by rw [hδ_def]; ring
  refine ⟨1 - δ / 2, by linarith, ?_⟩
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_norm_le fun X ↦ ?_)
    (Anyq.zero_density_quadTwist hδ H (a := (d₀ : ZMod q₀))
      fun d _ hd ↦ h_class d ((ZMod.natCast_eq_natCast_iff d d₀ q₀).1 hd))
  rw [Real.norm_natCast, Nat.cast_le]
  refine card_le_card fun d hd ↦ ?_
  obtain ⟨hd_mem, hE⟩ := mem_filter.1 hd
  unfold IsExceptional at hE
  obtain ⟨hd_mod, hd_prime, s, hs, hs_im, hs0⟩ := hE
  have h8 := (h_class d hd_mod).1
  have hcop := (h_class d hd_mod).2
  unfold Zd at hs0
  obtain ⟨χ, -, hχ⟩ := Finset.prod_eq_zero_iff.1 hs0
  rw [entireL, ite_eq_right (Rand.twist_ne_one χ d (by omega) hcop)] at hχ
  exact mem_filter.2 ⟨hd_mem, (ZMod.natCast_eq_natCast_iff d d₀ q₀).2 hd_mod, χ,
    ⟨s, by rw [hβδ]; linarith, hs_im, hχ⟩⟩

end GoodPrime

/-- **Corollary `liuform` of `a_short_proof.tex`, for `Θ = 1/2`, in case (P) with `k = 0`, relative to
Proposition `anyq`** (as the hypothesis `AnyQ`), for a modulus `q₀` divisible by `8` and the class of
`d₀ ≡ 7 mod 8` (the paper: `q₀ = 18480`, `d₀ = 9239`): if `(E_{1/2})` holds for every prime
`d ≡ d₀ mod q₀`, then `Z` has no zero in `re s > 1/2`. The proof is that of the Main Theorem: for a
zero `ρ` choose `β ∈ (1/2, re ρ)`; the count `AnyQ` against Dirichlet's theorem (`exists_good_prime`)
gives a prime `d` of the class with `Z_d` free of zeros in `re s ≥ β`, `|im s| ≤ |im ρ|`;
`(E_{1/2})` with `ε = β - 1/2` and Lemma `lip` give `R_d(y) ≤ 2 y ^ (β - 1)` for all large `y`, and
Proposition `means` (i) gives `m(ρ) = m_d(ρ) = 0`. -/
theorem liuform_half_of_anyq {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ} (hd₀_mod : d₀ % 8 = 7)
    (hd₀_cop : d₀.Coprime q₀) (hA : AnyQ q₀ d₀)
    (hE : ∀ d : Nat.Primes, (d : ℕ) ≡ d₀ [MOD q₀] → EHalfP q₀ d)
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
  -- A prime `d` of the class whose `Z_d` has no zero in the box: Proposition `anyq` and Dirichlet.
  obtain ⟨θ, hθ, hcount⟩ := hA β |ρ.im| hβ
  obtain ⟨d, hd_modeq, hd_good⟩ := exists_good_prime hd₀_cop hθ hcount
  have hd : ((d : ℕ) : ZMod q₀) = d₀ := (ZMod.natCast_eq_natCast_iff _ _ _).2 hd_modeq
  have h_twist : ∀ (χ : DirichletCharacter ℂ q₀) (s : ℂ),
      β ≤ s.re → |s.im| ≤ |ρ.im| → entireL (quadTwist χ d) s ≠ 0 := by
    intro χ s hs hs_im h0
    refine hd_good ⟨hd_modeq, inferInstance, s, hs, hs_im, ?_⟩
    show (∏ χ : DirichletCharacter ℂ q₀, entireL (quadTwist χ d) s) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ χ) h0
  obtain ⟨hd_mod, hd_cop⟩ := h_class d hd
  have h_md (s : ℂ) (hs : β ≤ s.re) (hs_im : |s.im| ≤ |ρ.im|) : mZd q₀ d s = 0 := by
    rw [mZd_eq_sum]
    exact Finset.sum_eq_zero fun χ _ ↦
      (Rand.entireL_orderNat_eq_zero_iff (quadTwist χ d) s).2 (h_twist χ s hs hs_im)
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
  exact fun χ _ ↦ (Rand.entireL_orderNat_eq_zero_iff χ ρ).1 (h_m χ (Finset.mem_univ χ))

/-- **Corollary `liuform` for `Θ = 1/2`, case (P), `k = 0`**, with Proposition `anyq` in the form
`AnyQ` from the count of bad primes of Part 0d (`anyQ_proved`). -/
theorem liuform_half {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ} (hd₀_mod : d₀ % 8 = 7)
    (hd₀_cop : d₀.Coprime q₀) (hE : ∀ d : Nat.Primes, (d : ℕ) ≡ d₀ [MOD q₀] → EHalfP q₀ d)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) : Z q₀ ρ ≠ 0 :=
  liuform_half_of_anyq hq₀ hd₀_mod hd₀_cop (anyQ_proved hq₀ hd₀_mod hd₀_cop) hE hρ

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
#print axioms New.ShortProof.Bridge.cd_real
#print axioms New.ShortProof.Bridge.Rd_eq_primeRemainder
#print axioms New.ShortProof.Bridge.Rd_le_Rd_add_log
#print axioms New.ShortProof.Bridge.means_i
#print axioms New.ShortProof.Bridge.exists_good_prime
#print axioms New.ShortProof.Bridge.anyQ_proved
#print axioms New.ShortProof.Anyq.zero_density_quadTwist
#print axioms New.ShortProof.Bridge.liuform_half_of_anyq
#print axioms New.ShortProof.Bridge.liuform_half
#print axioms New.ShortProof.Bridge.LFunction_ne_zero_of_EHalfP
#print axioms New.ShortProof.Bridge.eHalfP_of_mflatNumbers
#print axioms New.ShortProof.Bridge.riemannHypothesis_of_mflatNumbers_via_means
#print axioms New.ShortProof.Bridge.riemannHypothesis_of_mflat_via_means
#print axioms New.ShortProof.Bridge.riemannHypothesis_short_proof_via_means
#print axioms New.ShortProof.Bridge.LFunction_ne_zero_of_mflatNumbers_via_means
#print axioms New.ShortProof.Bridge.LFunction_ne_zero_of_mflat_via_means
#print axioms New.ShortProof.Bridge.LFunction_ne_zero_short_proof_via_means
#print axioms New.ShortProof.Landau.landau
#print axioms New.ShortProof.Rand.isPolar_primeRemainder
#print axioms New.ShortProof.Rand.entireL_orderNat_eq_zero_iff
#print axioms New.ShortProof.Rand.entireL_ne_zero_of_re
#print axioms New.ShortProof.Pnt.eventually_abs_primeRemainder_le
#print axioms New.ShortProof.Pnt.eventually_abs_primeRemainder_exp_le
#print axioms New.ShortProof.Bridge.q0_dvd_and_not_dvd

/-- Part 0b states Lemma `rand` (iii), (iv) exactly as the edition's `isPolar_primeRemainder`
(checked by elaboration; this `example` is not a declaration, so it adds no dependence). -/
example : type_of% @New.ShortProof.Rand.isPolar_primeRemainder =
    type_of% @New.isPolar_primeRemainder := rfl

/-- Part 0c states the prime number theorem for `R_q` exactly as the edition's
`eventually_abs_primeRemainder_le` (checked by elaboration). -/
example : type_of% @New.ShortProof.Pnt.eventually_abs_primeRemainder_le =
    type_of% @New.eventually_abs_primeRemainder_le := rfl

/-- Part 0 states Landau's theorem exactly as the edition's `IsPolar.landau` (checked by
elaboration). -/
example : type_of% @New.ShortProof.Landau.landau = type_of% @New.IsPolar.landau := rfl

/-! ## Part 6. Mechanical checks of the dependence on the edition

`depClosure` collects every constant in the type or value of a declaration, transitively.
`#assert_avoids D : n₁ … nₖ` fails unless no `nᵢ` lies in the closure of `D`; it is applied to the
seven declarations of the edition's `Lib/Analytic/Landau.lean`. `#edition_inputs D` lists the
declarations of the edition (root namespace `New`, outside `New.ShortProof`) that the declarations of
this file in the closure of `D` use directly, and counts the edition's constants in the closure. -/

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

/-- `#lib_inputs D`: the *theorems* (not definitions) declared in a module of the edition (a module
whose name starts with `Lib` or `New`), whatever their namespace, used directly by our declarations
(`New.ShortProof.*`) on the way to `D`. -/
elab "#lib_inputs " d:ident : command => do
  let env ← getEnv
  let dn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
  let cl := depClosure env dn
  let ours (n : Name) : Bool := (`New.ShortProof).isPrefixOf n
  let fromEdition (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => match env.allImportedModuleNames[i]? with
      | some m => m.getRoot == `Lib || m.getRoot == `New
      | none => false
    | none => false
  let isThm (n : Name) : Bool := match env.find? n with
    | some (.thmInfo _) => true
    | _ => false
  let mut inputs : NameSet := {}
  let mut arr : Array Name := #[]
  for n in cl do
    if ours n then
      if let some ci := env.find? n then
        for m in usedConsts ci do
          if fromEdition m && isThm m && !inputs.contains m then
            inputs := inputs.insert m
            arr := arr.push m
  let sorted := arr.qsort (fun a b => a.toString < b.toString)
  logInfo m!"{dn}: theorems of edition modules used directly by this file ({sorted.size}): \
    {sorted.toList}"

end New.ShortProof.Check

#assert_avoids New.ShortProof.Bridge.means_i : New.IsPolar.landau
  New.exists_Ioi_subset_integrableExpSet New.exists_Ioi_subset_integrableExpSet_of_analyticAt
  New.mem_integrableExpSet_of_summable_taylor New.exists_mul_exp_le New.exists_measure_laplace_eq
  New.eventuallyEq_of_eq_far_right

#report_uses New.ShortProof.Bridge.riemannHypothesis_short_proof_via_means : New.IsPolar.landau
  New.exists_Ioi_subset_integrableExpSet New.exists_Ioi_subset_integrableExpSet_of_analyticAt
  New.mem_integrableExpSet_of_summable_taylor New.exists_mul_exp_le New.exists_measure_laplace_eq
  New.eventuallyEq_of_eq_far_right New.LFunction_ne_zero_of_primeRemainder_le

#assert_avoids New.ShortProof.Landau.landau : New.isPolar_primeRemainder
  New.exists_entireL_quadTwist_ne_zero New.tendsto_sub_mul_of_continuousAt
  New.integrableOn_laplace_of_abs_le

#assert_avoids New.ShortProof.Bridge.liuform_half_of_anyq : New.exists_entireL_quadTwist_ne_zero
  New.zero_density_quadTwist New.IsPolar.landau

#report_uses New.ShortProof.Bridge.riemannHypothesis_short_proof_via_means :
  New.exists_entireL_quadTwist_ne_zero New.zero_density_quadTwist New.isPolar_primeRemainder

#assert_avoids New.ShortProof.Rand.isPolar_primeRemainder : New.isPolar_primeRemainder
  New.integral_primeRemainder New.abs_primeRemainder_exp_le New.analyticAt_entireL
  New.entireL_ne_zero New.LSeriesHasSum_mul_vonMangoldt
  New.tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt New.quadTwist_ne_one New.quadTwist_apply
  New.analyticOrderNatAt_entireL_eq_zero_iff New.ofReal_re_logDerivMean_one
  New.tendsto_logDerivMean_residue New.LSeries_lambdaKResidueClass_eq_add_logDerivMean

#assert_avoids New.ShortProof.Bridge.means_i : New.isPolar_primeRemainder
  New.analyticOrderNatAt_entireL_eq_zero_iff New.entireL_ne_zero New.analyticAt_entireL
  New.analyticOrderAt_entireL_ne_top New.chiK_eq_legendreSym New.integral_primeRemainder

#assert_avoids New.ShortProof.Bridge.riemannHypothesis_short_proof_via_means :
  New.isPolar_primeRemainder New.tendsto_logDerivMean_residue

#assert_avoids New.ShortProof.Bridge.exists_good_prime : New.zero_density_quadTwist
  New.exists_entireL_quadTwist_ne_zero

#edition_inputs New.ShortProof.Landau.landau
#edition_inputs New.ShortProof.Rand.isPolar_primeRemainder
#edition_inputs New.ShortProof.Bridge.exists_good_prime
#edition_inputs New.ShortProof.Bridge.anyQ_proved
#edition_inputs New.ShortProof.Bridge.means_i
#edition_inputs New.ShortProof.Bridge.liuform_half
#edition_inputs New.ShortProof.Bridge.riemannHypothesis_of_mflatNumbers_via_means
#edition_inputs New.ShortProof.Bridge.riemannHypothesis_short_proof_via_means

#assert_avoids New.ShortProof.Pnt.eventually_abs_primeRemainder_exp_le :
  New.eventually_abs_primeRemainder_exp_le New.eventually_abs_primeRemainder_le
  New.eventually_abs_le_inv_pow_of_transform New.eventually_norm_logDeriv_entireL_le
  New.eventually_norm_logDerivMean_div_le New.norm_regularL_le_sq New.norm_logDeriv_entireL_le
  New.analyticAt_logDerivMean New.integral_primeRemainder New.ofReal_re_logDerivMean_one
  New.analyticAt_entireL New.entireL_ne_zero New.laplace_pow New.integrableOn_laplace_of_abs_le
  New.lambdaKResidueClass_le_two_mul_vonMangoldt New.lambdaKResidueClass_nonneg
  New.abs_primeRemainder_exp_sub_le New.tendsto_primeRemainder

#report_uses New.ShortProof.Bridge.riemannHypothesis_short_proof_via_means :
  New.eventually_abs_primeRemainder_exp_le New.eventually_abs_primeRemainder_le
  New.dvd_two_mul_succ_and_not_dvd_succ New.eventually_norm_logDeriv_entireL_le
  New.integral_primeRemainder New.entireL_ne_zero New.analyticAt_entireL

#assert_avoids New.ShortProof.Bridge.robust_paper_form : New.eventually_abs_primeRemainder_exp_le
  New.eventually_abs_primeRemainder_le New.dvd_two_mul_succ_and_not_dvd_succ

#edition_inputs New.ShortProof.Pnt.eventually_abs_primeRemainder_exp_le
#edition_inputs New.ShortProof.Bridge.robust_paper_form

open scoped Classical in
/-- Part 0d states the count of exceptional primes as the edition's `zero_density_quadTwist`, up to
the copies `Anyq.IsBadPrime`, `Anyq.IsPrimeWithTwistZero` of the edition's definitions (a structure
is not definitionally equal to its copy, so `rfl` does not apply): the edition's statement follows
from ours field by field (this `example` is not a declaration, so it adds no dependence). -/
example : type_of% @New.zero_density_quadTwist := by
  intro N _ δ hδ H a h
  refine (Asymptotics.IsBigO.of_norm_le fun X ↦ ?_).trans
    (New.ShortProof.Anyq.zero_density_quadTwist hδ H h)
  rw [Real.norm_natCast, Nat.cast_le]
  refine Finset.card_le_card fun d hd ↦ ?_
  obtain ⟨hd1, h1, ξ, hz⟩ := Finset.mem_filter.1 hd
  exact Finset.mem_filter.2 ⟨hd1, h1, ξ, { prime := hz.prime, exists_zero := hz.exists_zero }⟩

#assert_avoids New.ShortProof.Anyq.zero_density_quadTwist : New.zero_density_quadTwist
  New.exists_entireL_quadTwist_ne_zero New.exists_card_zero_quadTwist_le
  New.sum_sq_thetaSeries_jacobiSym_le New.eventually_rpow_lt_thetaTailIntegral
  New.three_lines_bound_of_LFunction_eq_zero New.polya_vinogradov New.norm_gaussSum_of_isPrimitive
  New.hasMellin_thetaSeries_char New.norm_thetaSeries_inv New.gaussianTheta_poisson_summation
  New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero New.quadTwist_apply New.quadTwist_ne_one

#assert_avoids New.ShortProof.Bridge.riemannHypothesis_short_proof_via_means :
  New.zero_density_quadTwist New.exists_entireL_quadTwist_ne_zero New.exists_card_zero_quadTwist_le
  New.sum_sq_thetaSeries_jacobiSym_le New.eventually_rpow_lt_thetaTailIntegral New.polya_vinogradov
  New.hasMellin_thetaSeries_char New.isPolar_primeRemainder New.eventually_abs_primeRemainder_le

#lib_inputs New.ShortProof.Anyq.zero_density_quadTwist
#edition_inputs New.ShortProof.Anyq.zero_density_quadTwist
#lib_inputs New.ShortProof.Bridge.riemannHypothesis_short_proof_via_means
