module

public import Pinning.Sequence

/-! Explicit first bootstrap, with exact rational decimal constants. -/
@[expose] public section
namespace Pinning.Series

noncomputable def firstEnvelope (δ x : ℝ) : ℝ :=
  Real.cosh δ * (x^2 + 3 * δ * x) / (Real.exp x - 2 * Real.cosh δ)

/-- Lemma 3.4 (`lem:B2`), the unrounded first-bootstrap bound. -/
theorem first_bootstrap {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ} (ha : IsSequence δ a)
    (k : ℕ) (hk : Real.log (2 * Real.cosh δ) < δ * k) :
    a k ≤ firstEnvelope δ (δ * k) := by
  have he : 2 * Real.cosh δ < Real.exp (δ * k) :=
    (Real.log_lt_iff_lt_exp (by positivity)).mp hk
  have hk2 : 2 ≤ k := by
    by_contra hh
    have hkle : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    have hle : Real.exp (δ * k) ≤ Real.exp δ :=
      Real.exp_le_exp.mpr (by nlinarith only [hkle, hδ])
    rw [Real.cosh_eq] at he
    linarith [Real.exp_pos (-δ)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk2
  have hp := pair_le (k := 2 + n) (fun j _ => sequence_bounds hδ ha j)
  have ht := triple_le (n := n) (fun j _ => sequence_bounds hδ ha j)
  have hr := ha.recurrence (2 + n) (by omega)
  have hlo := multiplier_exp_lower δ hδ (2 + n) hk
  have han := (sequence_bounds hδ ha (2 + n)).1
  have hnum : multiplier δ (2 + n) * a (2 + n) ≤
      ((2 + n : ℝ)^2 + 3 * (2 + n : ℝ)) / 2 := by
    rw [show 2 + n - 1 = n + 1 by omega, Nat.cast_add_one] at hp
    have ht' : triple a (2 + n) ≤ (n : ℝ) * (n + 1) / 2 := by
      simpa [Nat.add_comm] using ht
    nlinarith only [hp, ht', hr, show 0 ≤ (n : ℝ) by positivity]
  have hnum' :
      (Real.exp (δ * (2 + n)) / 2 - Real.cosh δ) / (δ^2 * Real.cosh δ) *
        a (2 + n) ≤ ((2 + n : ℝ)^2 + 3 * (2 + n : ℝ)) / 2 :=
    by simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (mul_le_mul_of_nonneg_right hlo.1 han).trans hnum
  have hb := (le_div_iff₀ hlo.2).mpr (by simpa [mul_comm] using hnum')
  convert hb using 1
  unfold firstEnvelope
  push_cast
  field_simp

lemma cosh_le_113 {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    Real.cosh δ ≤ 113 / 100 := by
  have hc : Real.cosh δ ≤ Real.cosh (1 / 2) :=
    Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg hδ] using hδ')
  have htwo := Real.cosh_two_mul (x := (1 / 2 : ℝ))
  have hsq := Real.cosh_sq_sub_sinh_sq (1 / 2 : ℝ)
  have he := Real.exp_one_lt_d9
  have hen := Real.exp_neg_one_lt_d9
  have hc1 : Real.cosh 1 < 1544 / 1000 := by
    rw [Real.cosh_eq]
    linarith
  norm_num at htwo
  nlinarith only [hc, htwo, hsq, hc1, Real.cosh_pos (1 / 2)]

lemma exp_ge_738 {x : ℝ} (hx : 2 ≤ x) : 738 / 100 ≤ Real.exp x := by
  have he := Real.exp_one_gt_d9
  have he2 : Real.exp 2 = (Real.exp 1)^2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, pow_two]
  have hem := Real.exp_le_exp.mpr hx
  rw [he2] at hem
  nlinarith only [he, hem]

theorem first_envelope_simplified {δ x : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hx : 2 ≤ x) : firstEnvelope δ x ≤ (29 / 10) * x^2 * Real.exp (-x) := by
  have hc := cosh_le_113 hδ hδ'
  have he := exp_ge_738 hx
  have hden : (69 / 100) * Real.exp x ≤ Real.exp x - 2 * Real.cosh δ := by
    linarith
  have hpoly : x^2 + 3 * δ * x ≤ (7 / 4) * x^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hδ'),
      mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 2 by linarith)]
  have hnum : Real.cosh δ * (x^2 + 3 * δ * x) ≤ (113 / 100) * ((7 / 4) * x^2) :=
    mul_le_mul hc hpoly (by positivity) (by norm_num)
  have hdpos : 0 < Real.exp x - 2 * Real.cosh δ := by linarith [Real.exp_pos x]
  unfold firstEnvelope
  rw [Real.exp_neg]
  apply (div_le_iff₀ hdpos).mpr
  have hmul := mul_le_mul_of_nonneg_left hden (show 0 ≤ (29 / 10) * x^2 by positivity)
  have hround : (113 / 100) * ((7 / 4) * x^2) ≤ (29 / 10) * x^2 * (69 / 100) := by
    nlinarith only [sq_nonneg x]
  have hh : Real.cosh δ * (x^2 + 3 * δ * x) * Real.exp x ≤
      (29 / 10) * x^2 * (Real.exp x - 2 * Real.cosh δ) := by
    calc
      _ ≤ ((29 / 10) * x^2 * (69 / 100)) * Real.exp x :=
        mul_le_mul_of_nonneg_right (hnum.trans hround) (Real.exp_pos x).le
      _ ≤ _ := by convert hmul using 1; ring
  have hepos := Real.exp_pos x
  apply (mul_le_mul_iff_left₀ hepos).mp
  calc
    _ ≤ (29 / 10) * x^2 * (Real.exp x - 2 * Real.cosh δ) := hh
    _ = _ := by field_simp

theorem first_bootstrap_simplified {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ) (hk : 2 ≤ δ * k) :
    a k ≤ (29 / 10) * (δ * k)^2 * Real.exp (-(δ * k)) := by
  have hc := cosh_le_113 hδ.le hδ'
  have he := exp_ge_738 hk
  have hlog : Real.log (2 * Real.cosh δ) < δ * k :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr (by linarith)
  exact (first_bootstrap hδ ha k hlog).trans (first_envelope_simplified hδ.le hδ' hk)

lemma exp_le_sq_add_one {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    Real.exp x ≤ (x + 1)^2 := by
  have he := Real.exp_bound' (show 0 ≤ x / 2 by positivity)
    (show x / 2 ≤ 1 by linarith) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have he' : Real.exp (x / 2) ≤ x + 1 := by
    nlinarith only [he, mul_nonneg hx (show 0 ≤ 2 - x by linarith),
      mul_nonneg (sq_nonneg x) (show 0 ≤ 2 - x by linarith)]
  have hid : Real.exp x = (Real.exp (x / 2))^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hid]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he' 2

/-- A polynomial majorant for the exponentially weighted sequence. -/
theorem weighted_polynomial_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ) :
    Real.exp (δ * k) * a k ≤ (29 / 10) * (δ * k + 1)^2 := by
  by_cases hk : 2 ≤ δ * k
  · have hb := mul_le_mul_of_nonneg_left
      (first_bootstrap_simplified hδ hδ' ha k hk) (Real.exp_pos (δ * k)).le
    have hid : Real.exp (δ * k) *
        ((29 / 10) * (δ * k)^2 * Real.exp (-(δ * k))) = (29 / 10) * (δ * k)^2 := by
      rw [Real.exp_neg]
      field_simp
    rw [hid] at hb
    nlinarith only [hb, show 0 ≤ δ * k by positivity]
  · have he := exp_le_sq_add_one (show 0 ≤ δ * k by positivity) (by linarith)
    have hb := mul_le_mul_of_nonneg_left (sequence_bounds hδ ha k).2
      (Real.exp_pos (δ * k)).le
    nlinarith only [he, hb, sq_nonneg (δ * k + 1)]

end Pinning.Series
