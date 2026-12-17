module

public import Pinning.SecondBootstrap

/-! The revised Section 3 envelope, checked directly from the exact polynomial
convolution bounds. The original envelope remains available in SecondBootstrap.
-/
@[expose] public section
namespace Pinning.Series

noncomputable def sharpMultiplierConstant (δ : ℝ) : ℝ :=
  2 * Real.exp (2 * δ) / (2 * Real.cosh δ + 1)

/-- The explicit constant in the revised equation `eq:Deltaglobal`. -/
theorem multiplier_exp_bound_sharp {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (hk : 2 ≤ k) :
    Real.exp (δ * k) ≤ sharpMultiplierConstant δ * multiplier δ k := by
  let φ : ℝ → ℝ := fun x => (Real.cosh x - Real.cosh δ) * Real.exp (-x)
  have hm : MonotoneOn φ (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => ((Real.continuous_cosh.sub continuous_const).mul
        (Real.continuous_exp.comp continuous_neg)).continuousWithinAt)
    · intro x hx
      exact (((Real.hasDerivAt_cosh x).sub_const (Real.cosh δ)).mul
        ((hasDerivAt_id x).neg.exp)).hasDerivWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
      have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hh := Real.cosh_sub_sinh x
      have hp := mul_nonneg (Real.exp_pos (-x)).le
        (show 0 ≤ Real.cosh δ - Real.exp (-x) by linarith [Real.one_le_cosh δ])
      dsimp
      have hhE := congrArg (fun y : ℝ => y * Real.exp (-x)) hh
      nlinarith only [hp, hhE]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hφ := hm (show 0 ≤ 2 * δ by positivity)
    (show 0 ≤ δ * k by positivity) (by nlinarith only [hk', hδ])
  dsimp [φ] at hφ
  rw [Real.exp_neg, Real.exp_neg] at hφ
  have hc : 0 < Real.cosh δ - 1 :=
    sub_pos.mpr (Real.one_lt_cosh.mpr (ne_of_gt hδ))
  have heq : Real.cosh (2 * δ) - Real.cosh δ =
      (2 * Real.cosh δ + 1) * (Real.cosh δ - 1) := by
    nlinarith only [Real.cosh_two_mul (x := δ), Real.cosh_sq_sub_sinh_sq δ]
  have hcross := (div_le_div_iff₀ (Real.exp_pos (2 * δ))
    (Real.exp_pos (δ * k))).mp hφ
  rw [heq] at hcross
  have hid : sharpMultiplierConstant δ * multiplier δ k =
      Real.exp (2 * δ) * (Real.cosh (δ * k) - Real.cosh δ) /
        ((2 * Real.cosh δ + 1) * (Real.cosh δ - 1)) := by
    unfold sharpMultiplierConstant multiplier
    field_simp
    <;> ring
  rw [hid, le_div_iff₀ (by positivity)]
  nlinarith only [hcross]

/-- The global majorant now displayed in Lemma `lem:B2`. -/
theorem global_majorant {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ) :
    a k ≤ (29 / 10) * (1 + δ * k)^2 * Real.exp (-(δ * k)) := by
  have h := weighted_polynomial_bound hδ hδ' ha k
  rw [Real.exp_neg]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  convert h using 1 <;> ring

lemma pair_polynomial_shift_bound {x : ℝ} (hx : 0 ≤ x) :
    pairPolyUpper x ≤ (x + 3)^5 / 30 := by
  apply sub_nonneg.mp
  unfold pairPolyUpper
  ring_nf
  positivity

lemma triple_polynomial_shift_bound {x : ℝ} (hx : 0 ≤ x) :
    triplePolyUpper x ≤ (x + 4)^8 / 5040 := by
  apply sub_nonneg.mp
  unfold triplePolyUpper
  ring_nf
  positivity

noncomputable def revisedSecondBracket (δ x : ℝ) : ℝ :=
  (29 / 10)^3 / 5040 * (x + 4)^8 + (29 / 10)^2 / 20 * δ * (x + 3)^5

noncomputable def revisedSecondEnvelope (δ x : ℝ) : ℝ :=
  Real.cosh δ / (Real.exp x / 2 - Real.cosh δ) * Real.exp (-x) *
    revisedSecondBracket δ x

lemma revised_second_convolution_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ) :
    δ^2 * Real.exp (δ * k) * (triple a k + 3 / 2 * pair a k) ≤
      revisedSecondBracket δ (δ * k) := by
  have hp := mul_le_mul_of_nonneg_left (pair_polynomial_comparison hδ hδ' ha k) hδ.le
  have ht := mul_le_mul_of_nonneg_left (triple_polynomial_comparison hδ hδ' ha k)
    (sq_nonneg δ)
  rw [pair_weighted] at hp
  rw [triple_weighted] at ht
  have hpu := (pairPoly_upper hδ.le hδ' (Nat.cast_nonneg k)).trans
    (pair_polynomial_shift_bound (by positivity : 0 ≤ δ * k))
  have htu := (triplePoly_upper hδ.le hδ' (Nat.cast_nonneg k)).trans
    (triple_polynomial_shift_bound (by positivity : 0 ≤ δ * k))
  have hpair : δ * Real.exp (δ * k) * pair a k ≤
      (29 / 10)^2 * ((δ * k + 3)^5 / 30) := by
    calc
      _ ≤ (29 / 10)^2 * (δ * pairPoly δ k) := by convert hp using 1 <;> ring
      _ ≤ _ := by
        simpa only [pow_one] using
          (mul_le_mul_of_nonneg_left hpu (by norm_num : (0 : ℝ) ≤ (29 / 10)^2))
  have htriple : δ^2 * Real.exp (δ * k) * triple a k ≤
      (29 / 10)^3 * ((δ * k + 4)^8 / 5040) := by
    calc
      _ ≤ (29 / 10)^3 * (δ^2 * triplePoly δ k) := by convert ht using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htu (by norm_num)
  have hpδ := mul_le_mul_of_nonneg_left hpair hδ.le
  unfold revisedSecondBracket
  nlinarith only [hpδ, htriple]

/-- The NEW displayed F₂, on its full revised range, not just κ ≥ 12. -/
theorem revised_second_bootstrap {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ)
    (hk : Real.log (2 * Real.cosh δ) < δ * k) :
    a k ≤ revisedSecondEnvelope δ (δ * k) := by
  have hk2 : 2 ≤ k := by
    by_contra hh
    have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    have hexp : Real.exp (δ * k) ≤ Real.exp δ :=
      Real.exp_le_exp.mpr (by nlinarith only [hk1, hδ])
    have hlog := (Real.log_lt_iff_lt_exp (by positivity : 0 < 2 * Real.cosh δ)).mp hk
    have hc := Real.cosh_eq δ
    linarith [Real.exp_pos (-δ)]
  have hlo := multiplier_exp_lower δ hδ k hk
  have hn := (sequence_bounds hδ ha k).1
  have hr := ha.recurrence k hk2
  have hb := mul_le_mul_of_nonneg_right hlo.1 hn
  have hm := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ δ^2 * Real.exp (δ * k) by positivity)
  rw [hr] at hm
  have hid : δ^2 * Real.exp (δ * k) *
      ((Real.exp (δ * k) / 2 - Real.cosh δ) / (δ^2 * Real.cosh δ) * a k) =
      Real.exp (δ * k) * (Real.exp (δ * k) / 2 - Real.cosh δ) * a k /
        Real.cosh δ := by field_simp
  rw [hid] at hm
  have hmain := hm.trans (revised_second_convolution_bound hδ hδ' ha k)
  have hm' := (div_le_iff₀ (Real.cosh_pos δ)).mp hmain
  have hdpos : 0 < Real.exp (δ * k) / 2 - Real.cosh δ := by
    have he := (Real.log_lt_iff_lt_exp (by positivity : 0 < 2 * Real.cosh δ)).mp hk
    linarith
  unfold revisedSecondEnvelope
  rw [Real.exp_neg]
  calc
    a k ≤ Real.cosh δ * revisedSecondBracket δ (δ * k) /
        (Real.exp (δ * k) * (Real.exp (δ * k) / 2 - Real.cosh δ)) := by
      apply (le_div_iff₀ (mul_pos (Real.exp_pos _) hdpos)).mpr
      convert hm' using 1 <;> ring
    _ = _ := by field_simp

lemma revised_second_bracket_simplified {δ x : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hx : 15 ≤ x) : revisedSecondBracket δ x ≤ (33 / 1000) * x^8 := by
  have hx0 : 0 ≤ x := by linarith
  have ht : (x + 4)^8 ≤ (663 / 100) * x^8 := by
    calc
      _ ≤ ((19 / 15) * x)^8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      _ = (19 / 15 : ℝ)^8 * x^8 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hx0 _)
  have hp : (x + 3)^5 ≤ (249 / 100) * x^5 := by
    calc
      _ ≤ ((18 / 15) * x)^5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
      _ = (18 / 15 : ℝ)^5 * x^5 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hx0 _)
  have h5 : 15^3 * x^5 ≤ x^8 := by
    convert mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show (0 : ℝ) ≤ 15 by norm_num) hx 3)
      (pow_nonneg hx0 5) using 1 <;> ring
  have hpair := mul_le_mul hδ' hp (by positivity : 0 ≤ (x + 3)^5) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have htriple := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ (29 / 10)^3 / 5040)
  have hpair' := mul_le_mul_of_nonneg_left hpair (by norm_num : (0 : ℝ) ≤ (29 / 10)^2 / 20)
  unfold revisedSecondBracket
  nlinarith only [hpair', htriple, h5, pow_nonneg hx0 8]

/-- The proof's stronger 0.076 rounded consequence is also checked. -/
theorem revised_second_envelope_simplified {δ x : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hx : 15 ≤ x) :
    revisedSecondEnvelope δ x ≤ (76 / 1000) * x^8 * Real.exp (-2 * x) := by
  have hb := revised_second_bracket_simplified hδ hδ' hx
  have hp := second_prefactor_simplified hδ hδ' hx
  have hn : 0 ≤ revisedSecondBracket δ x := by unfold revisedSecondBracket; positivity
  have hprod := mul_le_mul
    (mul_le_mul_of_nonneg_right hp (Real.exp_pos (-x)).le) hb hn (by positivity)
  have he : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold revisedSecondEnvelope
  rw [he]
  nlinarith only [hprod, mul_nonneg (pow_nonneg (by linarith : 0 ≤ x) 8)
    (mul_nonneg (Real.exp_pos (-x)).le (Real.exp_pos (-x)).le)]

theorem revised_second_bootstrap_sharp {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ) (hk : 15 ≤ δ * k) :
    a k ≤ (76 / 1000) * (δ * k)^8 * Real.exp (-2 * (δ * k)) := by
  have hc := cosh_le_113 hδ.le hδ'
  have he := exp_ge_738 (show 2 ≤ δ * k by linarith)
  have hlog : Real.log (2 * Real.cosh δ) < δ * k :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr (by linarith)
  exact (revised_second_bootstrap hδ hδ' ha k hlog).trans
    (revised_second_envelope_simplified hδ.le hδ' hk)

theorem revised_second_bootstrap_rounded {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℕ → ℝ} (ha : IsSequence δ a) (k : ℕ) (hk : 15 ≤ δ * k) :
    a k ≤ (23 / 100) * (δ * k)^8 * Real.exp (-2 * (δ * k)) := by
  have h := revised_second_bootstrap_sharp hδ hδ' ha k hk
  have hn : 0 ≤ (δ * k)^8 * Real.exp (-2 * (δ * k)) := by positivity
  nlinarith only [h, hn]

end Pinning.Series
