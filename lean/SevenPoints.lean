import Mathlib

/-!
# Finite arithmetic facts behind Corollary `cm:seven` (Section 8, `cm_chain.tex`)

Faithful formalisation of the finite checks used in the proof of Corollary `cm:seven`
(seven CM points, elliptic discs) of the short proof paper, together with the
rational invariants `B` listed just before it.

The seven points are `d` in {7, 8, 11, 19, 43, 67, 163}, with `m = d` for `d` odd
(field `Q(sqrt(-d))`, discriminant `-d`) and `m = 2` for `d = 8` (`tau = sqrt(-2)`),
the class number one `j` invariants `j_0` and the values of `B` as in the paper.

* `Inert m p` : `p` is inert in `Q(sqrt(-m))`, stated as `-m` not a square in `ZMod p`
  (for `p` odd and not dividing `m` this is the usual criterion; for the listed pairs it is the
  condition used in the paper).
* `ExactPow p a n` : `p^a ∣ n` and `¬ p^(a+1) ∣ n`, that is `v_p(n) = a` exactly.
* `Pair m p j B a1 a2 b1 b2` bundles, for one pair `(d; p)`:
    (1) `Inert m p`;
    (2) `v_p(j_0) = a1`, `v_p(j_0 - 1728) = a2`, `v_p(numerator of B) = b1`,
        `v_p(denominator of B) = b2` (numerator and denominator of `B` in lowest terms,
        `Rat.num`, `Rat.den`);
    (3) the identity `6 v_p(B) + 4 v_p(j_0) - 3 v_p(j_0 - 1728) = 0`, with `padicValRat`
        (this is `6 v_p(X_0) = 0` where `v_p(X_0) = v_p(B) + (2/3) v_p(j_0) - (1/2) v_p(j_0 - 1728)`).
* `pair_5_7`, ..., `pair_163_127` : the 17 listed pairs of Corollary `cm:seven`
  `(7;5), (8;5,7), (11;7), (43;5,7), (67;5,7,11,31), (163;5,7,11,19,23,29,127)`.
  `all_pairs` is their conjunction.
* `cover_all` : for each of the seven points and each `p` in {5, 7, 11}: if `p` is inert then
  `p ∣ j_0` or `p ∣ j_0 - 1728` (the statement "this covers every inert `p` in {5, 7, 11}",
  for the particular values of `j_0`; the paper's reason, that all supersingular `j` invariants
  modulo 5, 7, 11 are 0 or 1728, is not formalised).
* `fact_*` : the complete factorisations of `j_0`, `j_0 - 1728` and of numerator and
  denominator of `B` used to find the exponents.

Difference of form: `v_p(X_0)` itself is not defined (it depends on the scaling by the
Neron differential); only the arithmetic identity multiplied by 6 is proved.
Not formalised: the identification of `B` with `E_2^* E_6 / E_4^2 (tau_0)`, the values of
`j(tau_0)` (both are given in the paper), and Theorem `cm:ell`.
-/

namespace SevenPoints

def Inert (m p : ℕ) : Prop := ¬ ∃ x : ZMod p, x ^ 2 = -(m : ZMod p)

def ExactPow (p a : ℕ) (n : ℤ) : Prop := (p : ℤ) ^ a ∣ n ∧ ¬ (p : ℤ) ^ (a + 1) ∣ n

def Pair (m p : ℕ) (j : ℤ) (B : ℚ) (a1 a2 b1 b2 : ℕ) : Prop :=
  Inert m p ∧ ExactPow p a1 j ∧ ExactPow p a2 (j - 1728) ∧ ExactPow p b1 B.num ∧
    ExactPow p b2 (B.den : ℤ) ∧
    6 * padicValRat p B + 4 * padicValRat p (j : ℚ) - 3 * padicValRat p ((j : ℚ) - 1728) = 0

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 127) := ⟨by norm_num⟩

lemma ExactPow.ne_zero {p a : ℕ} {n : ℤ} (h : ExactPow p a n) : n ≠ 0 := by
  rintro rfl
  exact h.2 (dvd_zero _)

lemma ExactPow.val {p a : ℕ} [Fact p.Prime] {n : ℤ} (h : ExactPow p a n) :
    padicValInt p n = a := by
  have hn := h.ne_zero
  have e1 := (padicValInt_dvd_iff (p := p) a n).1 h.1
  have e2 : ¬ (n = 0 ∨ a + 1 ≤ padicValInt p n) :=
    fun h' => h.2 ((padicValInt_dvd_iff (p := p) (a + 1) n).2 h')
  push Not at e2
  rcases e1 with h0 | h0
  · exact absurd h0 hn
  · omega

lemma valRat_B {p : ℕ} [Fact p.Prime] {B : ℚ} {b1 b2 : ℕ} (h3 : ExactPow p b1 B.num)
    (h4 : ExactPow p b2 (B.den : ℤ)) : padicValRat p B = (b1 : ℤ) - b2 := by
  have e1 := h3.val
  have e2 := h4.val
  rw [padicValInt.of_nat] at e2
  rw [padicValRat, e1, e2]

lemma valRat_int {p : ℕ} [Fact p.Prime] {n : ℤ} {a : ℕ} (h : ExactPow p a n) :
    padicValRat p (n : ℚ) = a := by
  rw [padicValRat.of_int, h.val]

theorem pair_of {m p : ℕ} [Fact p.Prime] {j : ℤ} {B : ℚ} {a1 a2 b1 b2 : ℕ} {bn : ℤ} {bd : ℕ}
    (hn : B.num = bn) (hd : B.den = bd)
    (hI : Inert m p) (h1 : ExactPow p a1 j) (h2 : ExactPow p a2 (j - 1728))
    (h3 : ExactPow p b1 bn) (h4 : ExactPow p b2 (bd : ℤ))
    (hs : 6 * ((b1 : ℤ) - b2) + 4 * a1 - 3 * a2 = 0) : Pair m p j B a1 a2 b1 b2 := by
  rw [← hn] at h3
  rw [← hd] at h4
  refine ⟨hI, h1, h2, h3, h4, ?_⟩
  have e : ((j : ℚ) - 1728) = ((j - 1728 : ℤ) : ℚ) := by push_cast; ring
  rw [valRat_B h3 h4, e, valRat_int h2, valRat_int h1]
  linarith

macro "ep" : tactic => `(tactic| (unfold ExactPow; constructor <;> norm_num))
macro "inert" : tactic => `(tactic| (unfold Inert; first | decide | decide +kernel))
macro "rr" : tactic => `(tactic| first | rfl | decide | norm_num)

/-! ### The 17 listed pairs -/

theorem pair_7_5 : Pair 7 5 (-3375) (9 / 25) 3 0 0 2 :=
  pair_of (bn := 9) (bd := 25) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_8_5 : Pair 2 5 8000 (7 / 25) 3 0 0 2 :=
  pair_of (bn := 7) (bd := 25) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_8_7 : Pair 2 7 8000 (7 / 25) 0 2 1 0 :=
  pair_of (bn := 7) (bd := 25) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_11_7 : Pair 11 7 (-32768) (7 / 16) 0 2 1 0 :=
  pair_of (bn := 7) (bd := 16) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_43_5 : Pair 43 5 (-884736000) (567 / 800) 3 0 0 2 :=
  pair_of (bn := 567) (bd := 800) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_43_7 : Pair 43 7 (-884736000) (567 / 800) 0 2 1 0 :=
  pair_of (bn := 567) (bd := 800) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_67_5 : Pair 67 5 (-147197952000) (37107 / 48400) 3 0 0 2 :=
  pair_of (bn := 37107) (bd := 48400) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_67_7 : Pair 67 7 (-147197952000) (37107 / 48400) 0 2 1 0 :=
  pair_of (bn := 37107) (bd := 48400) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_67_11 : Pair 67 11 (-147197952000) (37107 / 48400) 3 0 0 2 :=
  pair_of (bn := 37107) (bd := 48400) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_67_31 : Pair 67 31 (-147197952000) (37107 / 48400) 0 2 1 0 :=
  pair_of (bn := 37107) (bd := 48400) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_163_5 : Pair 163 5 (-262537412640768000) (302669829 / 355911200) 3 0 0 2 :=
  pair_of (bn := 302669829) (bd := 355911200) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_163_7 : Pair 163 7 (-262537412640768000) (302669829 / 355911200) 0 2 1 0 :=
  pair_of (bn := 302669829) (bd := 355911200) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_163_11 : Pair 163 11 (-262537412640768000) (302669829 / 355911200) 0 2 1 0 :=
  pair_of (bn := 302669829) (bd := 355911200) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_163_19 : Pair 163 19 (-262537412640768000) (302669829 / 355911200) 0 2 1 0 :=
  pair_of (bn := 302669829) (bd := 355911200) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_163_23 : Pair 163 23 (-262537412640768000) (302669829 / 355911200) 3 0 0 2 :=
  pair_of (bn := 302669829) (bd := 355911200) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_163_29 : Pair 163 29 (-262537412640768000) (302669829 / 355911200) 3 0 0 2 :=
  pair_of (bn := 302669829) (bd := 355911200) (by rr) (by rr) (by inert) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem pair_163_127 : Pair 163 127 (-262537412640768000) (302669829 / 355911200) 0 2 1 0 :=
  pair_of (bn := 302669829) (bd := 355911200) (by rr) (by rr) (by unfold Inert; decide +kernel) (by ep) (by ep) (by ep) (by ep) (by norm_num)

theorem all_pairs :
    Pair 7 5 (-3375) (9 / 25) 3 0 0 2 ∧
    Pair 2 5 8000 (7 / 25) 3 0 0 2 ∧ Pair 2 7 8000 (7 / 25) 0 2 1 0 ∧
    Pair 11 7 (-32768) (7 / 16) 0 2 1 0 ∧
    Pair 43 5 (-884736000) (567 / 800) 3 0 0 2 ∧ Pair 43 7 (-884736000) (567 / 800) 0 2 1 0 ∧
    Pair 67 5 (-147197952000) (37107 / 48400) 3 0 0 2 ∧
    Pair 67 7 (-147197952000) (37107 / 48400) 0 2 1 0 ∧
    Pair 67 11 (-147197952000) (37107 / 48400) 3 0 0 2 ∧
    Pair 67 31 (-147197952000) (37107 / 48400) 0 2 1 0 ∧
    Pair 163 5 (-262537412640768000) (302669829 / 355911200) 3 0 0 2 ∧
    Pair 163 7 (-262537412640768000) (302669829 / 355911200) 0 2 1 0 ∧
    Pair 163 11 (-262537412640768000) (302669829 / 355911200) 0 2 1 0 ∧
    Pair 163 19 (-262537412640768000) (302669829 / 355911200) 0 2 1 0 ∧
    Pair 163 23 (-262537412640768000) (302669829 / 355911200) 3 0 0 2 ∧
    Pair 163 29 (-262537412640768000) (302669829 / 355911200) 3 0 0 2 ∧
    Pair 163 127 (-262537412640768000) (302669829 / 355911200) 0 2 1 0 :=
  ⟨pair_7_5, pair_8_5, pair_8_7, pair_11_7, pair_43_5, pair_43_7, pair_67_5, pair_67_7,
    pair_67_11, pair_67_31, pair_163_5, pair_163_7, pair_163_11, pair_163_19, pair_163_23,
    pair_163_29, pair_163_127⟩

/-! ### Every inert `p` in {5, 7, 11} has `p ∣ j_0` or `p ∣ j_0 - 1728` -/

def Cover (m : ℕ) (j : ℤ) (p : ℕ) : Prop :=
  Inert m p → ((p : ℤ) ∣ j ∨ (p : ℤ) ∣ j - 1728)

macro "cov" : tactic => `(tactic| (unfold Cover Inert; first | decide | decide +kernel))

theorem cover_all :
    (Cover 7 (-3375) 5 ∧ Cover 7 (-3375) 7 ∧ Cover 7 (-3375) 11) ∧
    (Cover 2 8000 5 ∧ Cover 2 8000 7 ∧ Cover 2 8000 11) ∧
    (Cover 11 (-32768) 5 ∧ Cover 11 (-32768) 7 ∧ Cover 11 (-32768) 11) ∧
    (Cover 19 (-884736) 5 ∧ Cover 19 (-884736) 7 ∧ Cover 19 (-884736) 11) ∧
    (Cover 43 (-884736000) 5 ∧ Cover 43 (-884736000) 7 ∧ Cover 43 (-884736000) 11) ∧
    (Cover 67 (-147197952000) 5 ∧ Cover 67 (-147197952000) 7 ∧ Cover 67 (-147197952000) 11) ∧
    (Cover 163 (-262537412640768000) 5 ∧ Cover 163 (-262537412640768000) 7 ∧
      Cover 163 (-262537412640768000) 11) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> cov

/-! ### The factorisations behind the exponents -/

theorem fact_7 : (-3375 : ℤ) = -(3 ^ 3 * 5 ^ 3) ∧ (-3375 : ℤ) - 1728 = -(3 ^ 6 * 7) ∧
    (9 : ℕ) = 3 ^ 2 ∧ (25 : ℕ) = 5 ^ 2 := by norm_num

theorem fact_8 : (8000 : ℤ) = 2 ^ 6 * 5 ^ 3 ∧ (8000 : ℤ) - 1728 = 2 ^ 7 * 7 ^ 2 ∧
    (25 : ℕ) = 5 ^ 2 := by norm_num

theorem fact_11 : (-32768 : ℤ) = -(2 ^ 15) ∧ (-32768 : ℤ) - 1728 = -(2 ^ 6 * 7 ^ 2 * 11) ∧
    (16 : ℕ) = 2 ^ 4 := by norm_num

theorem fact_19 : (-884736 : ℤ) = -(2 ^ 15 * 3 ^ 3) ∧ (-884736 : ℤ) - 1728 = -(2 ^ 6 * 3 ^ 6 * 19) ∧
    (9 : ℕ) = 3 ^ 2 ∧ (16 : ℕ) = 2 ^ 4 := by norm_num

theorem fact_43 : (-884736000 : ℤ) = -(2 ^ 18 * 3 ^ 3 * 5 ^ 3) ∧
    (-884736000 : ℤ) - 1728 = -(2 ^ 6 * 3 ^ 8 * 7 ^ 2 * 43) ∧
    (567 : ℕ) = 3 ^ 4 * 7 ∧ (800 : ℕ) = 2 ^ 5 * 5 ^ 2 := by norm_num

theorem fact_67 : (-147197952000 : ℤ) = -(2 ^ 15 * 3 ^ 3 * 5 ^ 3 * 11 ^ 3) ∧
    (-147197952000 : ℤ) - 1728 = -(2 ^ 6 * 3 ^ 6 * 7 ^ 2 * 31 ^ 2 * 67) ∧
    (37107 : ℕ) = 3 ^ 2 * 7 * 19 * 31 ∧ (48400 : ℕ) = 2 ^ 4 * 5 ^ 2 * 11 ^ 2 := by norm_num

theorem fact_163 : (-262537412640768000 : ℤ) = -(2 ^ 18 * 3 ^ 3 * 5 ^ 3 * 23 ^ 3 * 29 ^ 3) ∧
    (-262537412640768000 : ℤ) - 1728 =
      -(2 ^ 6 * 3 ^ 6 * 7 ^ 2 * 11 ^ 2 * 19 ^ 2 * 127 ^ 2 * 163) ∧
    (302669829 : ℕ) = 3 ^ 2 * 7 * 11 * 19 * 127 * 181 ∧
    (355911200 : ℕ) = 2 ^ 5 * 5 ^ 2 * 23 ^ 2 * 29 ^ 2 := by norm_num

end SevenPoints

#print axioms SevenPoints.all_pairs
#print axioms SevenPoints.cover_all
#print axioms SevenPoints.fact_7
#print axioms SevenPoints.fact_8
#print axioms SevenPoints.fact_11
#print axioms SevenPoints.fact_19
#print axioms SevenPoints.fact_43
#print axioms SevenPoints.fact_67
#print axioms SevenPoints.fact_163
