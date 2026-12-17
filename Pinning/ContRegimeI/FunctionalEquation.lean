module

public import ContRegimeI.Entire
public import ContRegimeI.SecondBootstrap
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Cauchy products connect the positive recursion to the Nagumo equation. -/
@[expose] public section
namespace ContRegimeI
open Finset

noncomputable def positiveGenerating (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (a k : ℂ) * z^k

lemma positive_terms_summable_norm {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (z : ℂ) : Summable (fun k : ℕ => ‖(a k : ℂ) * z^k‖) := by
  simpa [norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (sequence_bounds hδ ha _).1] using
      summable_coeff_mul_pow hδ ha (norm_nonneg z)

noncomputable def convolution (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k - 1), a (j + 1) * b (k - 1 - j)

lemma convolution_term {a b : ℕ → ℝ} (ha : a 0 = 0) (hb : b 0 = 0)
    (z : ℂ) (k : ℕ) :
    (convolution a b k : ℂ) * z^k =
      ∑ j ∈ range (k + 1), ((a j : ℂ) * z^j) * ((b (k - j) : ℂ) * z^(k - j)) := by
  rw [convolution, positive_sum_eq_full ha hb]
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ k := by have := mem_range.mp hj; omega
  have hzpow : z^k = z^j * z^(k - j) := by rw [← pow_add, Nat.add_sub_of_le hj']
  rw [hzpow]
  ring

lemma convolution_hasSum {a b : ℕ → ℝ} (ha : a 0 = 0) (hb : b 0 = 0) (z : ℂ)
    (haS : Summable (fun k : ℕ => ‖(a k : ℂ) * z^k‖))
    (hbS : Summable (fun k : ℕ => ‖(b k : ℂ) * z^k‖)) :
    HasSum (fun k : ℕ => (convolution a b k : ℂ) * z^k)
      (positiveGenerating a z * positiveGenerating b z) := by
  simpa only [positiveGenerating, ← convolution_term ha hb z] using
    hasSum_sum_range_mul_of_summable_norm haS hbS

lemma convolution_summable_norm {a b : ℕ → ℝ} (ha : a 0 = 0) (hb : b 0 = 0) (z : ℂ)
    (haS : Summable (fun k : ℕ => ‖(a k : ℂ) * z^k‖))
    (hbS : Summable (fun k : ℕ => ‖(b k : ℂ) * z^k‖)) :
    Summable (fun k : ℕ => ‖(convolution a b k : ℂ) * z^k‖) := by
  simpa only [← convolution_term ha hb z] using
    summable_norm_sum_mul_range_of_summable_norm haS hbS

lemma positive_pair_hasSum {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (z : ℂ) :
    HasSum (fun k : ℕ => (pair a k : ℂ) * z^k) ((positiveGenerating a z)^2) := by
  simpa only [pow_two, convolution, pair] using convolution_hasSum ha.zero ha.zero z
    (positive_terms_summable_norm hδ ha z) (positive_terms_summable_norm hδ ha z)

lemma positive_triple_hasSum {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (z : ℂ) :
    HasSum (fun k : ℕ => (triple a k : ℂ) * z^k) ((positiveGenerating a z)^3) := by
  have hs := positive_terms_summable_norm hδ ha z
  have hp0 : pair a 0 = 0 := by simp [pair]
  have hpS := convolution_summable_norm ha.zero ha.zero z hs hs
  change Summable (fun k : ℕ => ‖(pair a k : ℂ) * z^k‖) at hpS
  have ht := convolution_hasSum ha.zero hp0 z hs hpS
  have hpeq : positiveGenerating (pair a) z = (positiveGenerating a z)^2 :=
    (positive_pair_hasSum hδ ha z).tsum_eq
  rw [hpeq] at ht
  change HasSum (fun k : ℕ => (triple a k : ℂ) * z^k) _ at ht
  convert ht using 1 <;> ring

lemma recurrence_characteristic {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (k : ℕ) :
    ((Real.exp δ)^k + (Real.exp (-δ))^k - 2) * a k =
      4 * (Real.cosh δ - 1) * (triple a k + 3 / 2 * pair a k + 1 / 2 * a k) := by
  have he (x : ℝ) : (Real.exp x)^k = Real.exp (x * k) := by
    rw [mul_comm x (k : ℝ), Real.exp_nat_mul]
  rw [he δ, he (-δ)]
  have hcosh : Real.exp (δ * k) + Real.exp (-δ * k) = 2 * Real.cosh (δ * k) := by
    rw [Real.cosh_eq]
    rw [show -δ * (k : ℝ) = -(δ * k) by ring]
    ring
  rw [hcosh]
  rcases k with _ | _ | n
  · simp [ha.zero, pair, triple]
  · simp [ha.one, pair, triple]
    <;> ring
  · have hr := ha.recurrence (n + 2) (by omega)
    unfold multiplier at hr
    have hc : Real.cosh δ - 1 ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.one_lt_cosh.mpr (ne_of_gt hδ)))
    field_simp at hr
    linear_combination 2 * hr

lemma generating_eq_neg_positive {δ : ℝ} {a : ℕ → ℝ} (ha : IsSequence δ a) (z : ℂ) :
    generating a z = -positiveGenerating a (-z) := by
  unfold generating positiveGenerating
  rw [← tsum_neg]
  apply tsum_congr
  intro k
  cases k with
  | zero => simp [ha.zero]
  | succ n =>
    rw [neg_pow]
    simp only [Nat.add_sub_cancel_right, pow_succ]
    ring

theorem positive_functional_equation {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (z : ℂ) :
    positiveGenerating a (z * Real.exp δ) + positiveGenerating a (z * Real.exp (-δ)) -
      2 * positiveGenerating a z =
      4 * (Real.cosh δ - 1) * ((positiveGenerating a z)^3 +
        3 / 2 * (positiveGenerating a z)^2 + 1 / 2 * positiveGenerating a z) := by
  have hS (w : ℂ) := (positive_terms_summable_norm hδ ha w).of_norm.hasSum
  have hl := ((hS (z * Real.exp δ)).add (hS (z * Real.exp (-δ)))).sub
    ((hS z).mul_left 2)
  have hr := ((positive_triple_hasSum hδ ha z).add
    ((positive_pair_hasSum hδ ha z).mul_left (3 / 2))).add ((hS z).mul_left (1 / 2))
  have hr' := hr.mul_left (4 * ((Real.cosh δ : ℂ) - 1))
  apply HasSum.unique hl
  apply hr'.congr_fun
  intro k
  have hk := recurrence_characteristic hδ ha k
  have hkC : (((Real.exp δ : ℂ)^k + (Real.exp (-δ) : ℂ)^k - 2) * (a k : ℂ)) =
      4 * ((Real.cosh δ : ℂ) - 1) *
        ((triple a k : ℂ) + 3 / 2 * (pair a k : ℂ) + 1 / 2 * (a k : ℂ)) := by
    have hkc := congrArg Complex.ofReal hk
    push_cast at hkc
    simpa only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_cosh] using hkc
  simp only [mul_pow]
  linear_combination z^k * hkC

noncomputable def nagumo (w : ℂ) : ℂ := w * (1 - w) * (w - 1 / 2)

theorem generating_nagumo {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (z : ℂ) :
    generating a (z * Real.exp δ) + generating a (z * Real.exp (-δ)) -
      2 * generating a z + 4 * (Real.cosh δ - 1) * nagumo (generating a z) = 0 := by
  simp only [generating_eq_neg_positive ha]
  have h := positive_functional_equation hδ ha (-z)
  simp only [neg_mul] at h
  unfold nagumo
  linear_combination -h

theorem front_nagumo {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ} (ha : IsSequence δ a)
    {lam h : ℝ} (hparam : lam * h = δ) (hstep : h ^ 2 = 4 * (Real.cosh δ - 1)) (z : ℂ) :
    front a lam (z + h) + front a lam (z - h) - 2 * front a lam z +
      (h : ℂ)^2 * nagumo (front a lam z) = 0 := by
  have heplus : Complex.exp (-(lam : ℂ) * (z + h)) =
      Complex.exp (-(lam : ℂ) * z) * (Real.exp (-δ) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hp : (lam : ℂ) * h = δ := by exact_mod_cast hparam
    push_cast
    linear_combination -hp
  have heminus : Complex.exp (-(lam : ℂ) * (z - h)) =
      Complex.exp (-(lam : ℂ) * z) * (Real.exp δ : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hp : (lam : ℂ) * h = δ := by exact_mod_cast hparam
    linear_combination hp
  have hstepC : (h : ℂ)^2 = 4 * ((Real.cosh δ : ℂ) - 1) := by exact_mod_cast hstep
  simp only [front, heplus, heminus, hstepC]
  convert generating_nagumo hδ ha (Complex.exp (-(lam : ℂ) * z)) using 1 <;> ring

theorem front_real (a : ℕ → ℝ) (lam x : ℝ) :
    front a lam (x : ℂ) =
      ((∑' k : ℕ, (-1 : ℝ)^(k - 1) * a k * (Real.exp (-lam * x))^k) : ℂ) := by
  have he : Complex.exp (-(lam : ℂ) * (x : ℂ)) = (Real.exp (-lam * x) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  unfold front generating
  rw [he]
  apply tsum_congr
  intro k
  push_cast
  rfl

end ContRegimeI
