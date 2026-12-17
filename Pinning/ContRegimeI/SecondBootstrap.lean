module

public import ContRegimeI.PolynomialConvolutions
public import ContRegimeI.Decay

/-! Lemma 3.5. A polynomial majorant replaces the flat/large case split.
The resulting bounds imply the paper's displayed F₂ with its original constants. -/
@[expose] public section
namespace ContRegimeI
open Finset

lemma positive_sum_eq_full {a b : ℕ → ℝ} (ha : a 0 = 0) (hb : b 0 = 0) (k : ℕ) :
    (∑ j ∈ range (k - 1), a (j + 1) * b (k - 1 - j)) =
      ∑ j ∈ range (k + 1), a j * b (k - j) := by
  cases k with
  | zero => simp [ha]
  | succ n =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel_right]
    rw [sum_range_succ', sum_range_succ]
    simp [ha, hb]

lemma pair_polynomial_comparison {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ) :
    pair (weighted a δ) k ≤ (29 / 10)^2 * pairPoly δ k := by
  have hz : weighted a δ 0 = 0 := by simp [weighted, ha.zero]
  rw [pair, positive_sum_eq_full hz hz]
  calc
    _ ≤ ∑ j ∈ range (k + 1), (29 / 10)^2 *
        ((δ * j + 1)^2 * (δ * ((k : ℝ) - j) + 1)^2) := by
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ k := by have := mem_range.mp hj; omega
      have hm := mul_le_mul (weighted_polynomial_bound hδ hδ' ha j)
        (weighted_polynomial_bound hδ hδ' ha (k - j))
        (show 0 ≤ weighted a δ (k - j) from
          mul_nonneg (Real.exp_pos _).le (sequence_bounds hδ ha _).1) (by positivity)
      simp only [weighted, Nat.cast_sub hj'] at hm ⊢
      convert hm using 1 <;> ring
    _ = _ := by rw [← mul_sum, pairPoly_sum]

lemma triple_polynomial_comparison {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ) :
    triple (weighted a δ) k ≤ (29 / 10)^3 * triplePoly δ k := by
  have hz : weighted a δ 0 = 0 := by simp [weighted, ha.zero]
  have hpz : pair (weighted a δ) 0 = 0 := by simp [pair]
  rw [triple, positive_sum_eq_full hz hpz]
  calc
    _ ≤ ∑ j ∈ range (k + 1), (29 / 10)^3 *
        ((δ * j + 1)^2 * pairPoly δ ((k : ℝ) - j)) := by
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ k := by have := mem_range.mp hj; omega
      have hm := mul_le_mul (weighted_polynomial_bound hδ hδ' ha j)
        (pair_polynomial_comparison hδ hδ' ha (k - j))
        (pair_nonneg (fun i _ =>
          mul_nonneg (Real.exp_pos _).le (sequence_bounds hδ ha i).1)) (by positivity)
      simp only [weighted, Nat.cast_sub hj'] at hm ⊢
      convert hm using 1 <;> ring
    _ = _ := by rw [← mul_sum, triplePoly_sum]

lemma pair_polynomial_rounding {x : ℝ} (hx : 12 ≤ x) :
    (29 / 10)^2 * pairPolyUpper x ≤ 815 * x^2 + (53 / 100) * x^5 := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h4 : x^4 ≤ x^5 / 12 := by
    nlinarith only [mul_nonneg (pow_nonneg hx0 4) (sub_nonneg.mpr hx)]
  have h2 : x^2 ≤ x^3 / 12 := by
    nlinarith only [mul_nonneg (pow_nonneg hx0 2) (sub_nonneg.mpr hx)]
  have hlinear : x ≤ x^3 / 720 + 15 := by
    nlinarith only [h2, sq_nonneg (x - 30)]
  have h3 : x^3 ≤ x^5 / 720 + 15 * x^2 := by
    convert mul_le_mul_of_nonneg_right hlinear (sq_nonneg x) using 1 <;> ring
  have h1 : x ≤ x^2 := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 2 by decide)
  have h0 : 1 ≤ x^2 := by simpa using pow_le_pow_right₀ hx1 (show 0 ≤ 2 by decide)
  have h5 : 0 ≤ x^5 := pow_nonneg hx0 _
  unfold pairPolyUpper
  linarith only [h4, h3, h1, h0, h5, sq_nonneg x]

lemma triple_polynomial_rounding {x : ℝ} (hx : 12 ≤ x) :
    (29 / 10)^3 * triplePolyUpper x ≤ 222 * x^5 + (168 / 10000) * x^8 := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h7 : x^7 ≤ x^8 / 12 := by
    nlinarith only [mul_nonneg (pow_nonneg hx0 7) (sub_nonneg.mpr hx)]
  have h2 : x^2 ≤ x^3 / 12 := by
    nlinarith only [mul_nonneg (pow_nonneg hx0 2) (sub_nonneg.mpr hx)]
  have hlinear : x ≤ x^3 / 600 + 25 / 2 := by
    nlinarith only [h2, sq_nonneg (x - 25)]
  have h6 : x^6 ≤ x^8 / 600 + (25 / 2) * x^5 := by
    convert mul_le_mul_of_nonneg_right hlinear (pow_nonneg hx0 5) using 1 <;> ring
  have hp (m : ℕ) (hm : m ≤ 5) : x^m ≤ x^5 := pow_le_pow_right₀ hx1 hm
  have h5 : 0 ≤ x^5 := pow_nonneg hx0 _
  have h8 : 0 ≤ x^8 := pow_nonneg hx0 _
  unfold triplePolyUpper
  linarith only [h7, h6, hp 0 (by decide), hp 1 (by decide), hp 2 (by decide),
    hp 3 (by decide), hp 4 (by decide), h5, h8]

noncomputable def secondBracket (δ x : ℝ) : ℝ :=
  172000 * x^2 + 222 * x^5 + (168 / 10000) * x^8 +
    δ * (1223 * x^2 + (80 / 100) * x^5)

noncomputable def secondEnvelope (δ x : ℝ) : ℝ :=
  Real.cosh δ / (Real.exp x / 2 - Real.cosh δ) * Real.exp (-x) * secondBracket δ x

lemma second_convolution_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ) (hk : 12 ≤ δ * k) :
    δ^2 * Real.exp (δ * k) * (triple a k + 3 / 2 * pair a k) ≤
      secondBracket δ (δ * k) := by
  have hp := mul_le_mul_of_nonneg_left (pair_polynomial_comparison hδ hδ' ha k) hδ.le
  have ht := mul_le_mul_of_nonneg_left (triple_polynomial_comparison hδ hδ' ha k)
    (sq_nonneg δ)
  have hpu := mul_le_mul_of_nonneg_left
    (pairPoly_upper hδ.le hδ' (Nat.cast_nonneg k)) (show 0 ≤ (29 / 10 : ℝ)^2 by positivity)
  have htu := mul_le_mul_of_nonneg_left
    (triplePoly_upper hδ.le hδ' (Nat.cast_nonneg k)) (show 0 ≤ (29 / 10 : ℝ)^3 by positivity)
  have hpr := pair_polynomial_rounding hk
  have htr := triple_polynomial_rounding hk
  rw [pair_weighted] at hp
  rw [triple_weighted] at ht
  have hpair : δ * Real.exp (δ * k) * pair a k ≤
      815 * (δ * k)^2 + (53 / 100) * (δ * k)^5 := by
    calc
      _ ≤ (29 / 10)^2 * (δ * pairPoly δ k) := by convert hp using 1 <;> ring
      _ ≤ _ := (by simpa using hpu : _ ≤ (29 / 10)^2 * pairPolyUpper (δ * k)) |>.trans hpr
  have htriple : δ^2 * Real.exp (δ * k) * triple a k ≤
      222 * (δ * k)^5 + (168 / 10000) * (δ * k)^8 := by
    calc
      _ ≤ (29 / 10)^3 * (δ^2 * triplePoly δ k) := by convert ht using 1 <;> ring
      _ ≤ _ := htu.trans htr
  have hpairδ := mul_le_mul_of_nonneg_left hpair hδ.le
  unfold secondBracket
  nlinarith only [hpairδ, htriple, sq_nonneg (δ * k),
    mul_nonneg hδ.le (pow_nonneg (show 0 ≤ δ * k by positivity) 5),
    mul_nonneg hδ.le (sq_nonneg (δ * k))]

/-- Lemma 3.5 (`lem:B3`), the displayed F₂ bound. -/
theorem second_bootstrap {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ) (hk : 12 ≤ δ * k) :
    a k ≤ secondEnvelope δ (δ * k) := by
  have hc := cosh_le_113 hδ.le hδ'
  have he := exp_ge_738 (show 2 ≤ δ * k by linarith)
  have hlog : Real.log (2 * Real.cosh δ) < δ * k :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr (by linarith)
  have hk2 : 2 ≤ k := by
    by_contra hh
    have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    nlinarith only [hk, hk1, hδ', hδ]
  have hlo := multiplier_exp_lower δ hδ k hlog
  have hn := (sequence_bounds hδ ha k).1
  have hr := ha.recurrence k hk2
  have hconv := second_convolution_bound hδ hδ' ha k hk
  have hb := mul_le_mul_of_nonneg_right hlo.1 hn
  have hm := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ δ^2 * Real.exp (δ * k) by positivity)
  rw [hr] at hm
  have hid : δ^2 * Real.exp (δ * k) *
      ((Real.exp (δ * k) / 2 - Real.cosh δ) / (δ^2 * Real.cosh δ) * a k) =
      Real.exp (δ * k) * (Real.exp (δ * k) / 2 - Real.cosh δ) * a k /
        Real.cosh δ := by field_simp
  rw [hid] at hm
  have hmain := hm.trans hconv
  unfold secondEnvelope
  rw [Real.exp_neg]
  have hdpos : 0 < Real.exp (δ * k) / 2 - Real.cosh δ := by linarith
  have hm' := (div_le_iff₀ (Real.cosh_pos δ)).mp hmain
  calc
    a k ≤ Real.cosh δ * secondBracket δ (δ * k) /
        (Real.exp (δ * k) * (Real.exp (δ * k) / 2 - Real.cosh δ)) := by
      apply (le_div_iff₀ (mul_pos (Real.exp_pos _) hdpos)).mpr
      convert hm' using 1 <;> ring
    _ = _ := by field_simp

lemma second_bracket_simplified {δ x : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hx : 15 ≤ x) : secondBracket δ x ≤ x^8 / 10 := by
  have hx0 : 0 ≤ x := by linarith
  have hδterm := mul_le_mul_of_nonneg_right hδ'
    (show 0 ≤ 1223 * x^2 + (80 / 100) * x^5 by positivity)
  have h2 : 15^6 * x^2 ≤ x^8 := by
    convert mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show (0 : ℝ) ≤ 15 by norm_num) hx 6) (sq_nonneg x) using 1 <;> ring
  have h5 : 15^3 * x^5 ≤ x^8 := by
    convert mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show (0 : ℝ) ≤ 15 by norm_num) hx 3)
      (pow_nonneg hx0 5) using 1 <;> ring
  unfold secondBracket
  nlinarith only [hδterm, h2, h5, sq_nonneg x, pow_nonneg hx0 5, pow_nonneg hx0 8]

lemma second_prefactor_simplified {δ x : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hx : 15 ≤ x) :
    Real.cosh δ / (Real.exp x / 2 - Real.cosh δ) ≤ (23 / 10) * Real.exp (-x) := by
  have hc := cosh_le_113 hδ hδ'
  have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ x by linarith) 4
  norm_num [sum_range_succ, Nat.factorial] at hs
  have h3 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 15 by norm_num) hx 3
  have he : 256 ≤ Real.exp x := by nlinarith only [hs, h3, hx, sq_nonneg x]
  have hd : (99 / 200) * Real.exp x ≤ Real.exp x / 2 - Real.cosh δ := by linarith
  have hdpos : 0 < Real.exp x / 2 - Real.cosh δ := by linarith [Real.exp_pos x]
  have hh : Real.cosh δ * Real.exp x ≤ (23 / 10) * (Real.exp x / 2 - Real.cosh δ) := by
    have hcE := mul_le_mul_of_nonneg_right hc (Real.exp_pos x).le
    linarith only [hcE, hd, Real.exp_pos x]
  rw [Real.exp_neg]
  apply (div_le_iff₀ hdpos).mpr
  apply (mul_le_mul_iff_left₀ (Real.exp_pos x)).mp
  calc
    _ ≤ (23 / 10) * (Real.exp x / 2 - Real.cosh δ) := hh
    _ = _ := by field_simp

theorem second_envelope_simplified {δ x : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hx : 15 ≤ x) : secondEnvelope δ x ≤ (23 / 100) * x^8 * Real.exp (-2 * x) := by
  have hb := second_bracket_simplified hδ hδ' hx
  have hp := second_prefactor_simplified hδ hδ' hx
  have hn : 0 ≤ secondBracket δ x := by
    unfold secondBracket
    positivity
  have hprod := mul_le_mul
    (mul_le_mul_of_nonneg_right hp (Real.exp_pos (-x)).le) hb hn (by positivity)
  unfold secondEnvelope
  convert hprod using 1
  rw [show -2 * x = -x + -x by ring, Real.exp_add]
  ring

/-- The final explicit uniform tail estimate in Section 3. -/
theorem second_bootstrap_simplified {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ) (hk : 15 ≤ δ * k) :
    a k ≤ (23 / 100) * (δ * k)^8 * Real.exp (-2 * (δ * k)) :=
  (second_bootstrap hδ hδ' ha k (by linarith)).trans
    (second_envelope_simplified hδ.le hδ' hk)

end ContRegimeI
