module

public import Pinning.Entire

/-! The elementary real-axis estimates used in Proposition 2.3(ii). -/
@[expose] public section
namespace Pinning.Series
open Finset

noncomputable def realGenerating (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ)^(k - 1) * a k * r^k

lemma realGenerating_hasSum {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) (r : ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ)^(k - 1) * a k * r^k) (realGenerating a r) := by
  have hs := Complex.hasSum_re (generating_hasSum hδ ha (r : ℂ))
  have heq (k : ℕ) : ((-1 : ℂ)^(k - 1) * (a k : ℂ) * (r : ℂ)^k).re =
      (-1 : ℝ)^(k - 1) * a k * r^k := by
    norm_cast
  have hS : Summable (fun k : ℕ => (-1 : ℝ)^(k - 1) * a k * r^k) := by
    simpa only [heq] using hs.summable
  exact hS.hasSum

theorem realGenerating_remainder {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    |realGenerating a r - r| ≤ r^2 / (1 - r) := by
  have hs := (realGenerating_hasSum hδ ha r).summable
  have ht := (summable_nat_add_iff 2).mpr hs
  have hsplit := hs.sum_add_tsum_nat_add 2
  norm_num [sum_range_succ, ha.zero, ha.one] at hsplit
  have hg : Summable (fun k : ℕ => r^(k + 2)) := by
    simpa [pow_add, mul_comm] using (summable_geometric_of_lt_one hr hr1).mul_left (r^2)
  have hb (k : ℕ) : |(-1 : ℝ)^(k + 2 - 1) * a (k + 2) * r^(k + 2)| ≤ r^(k + 2) := by
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sequence_bounds hδ ha (k + 2)).1, abs_of_nonneg hr]
    exact mul_le_of_le_one_left (pow_nonneg hr _) (sequence_bounds hδ ha _).2
  have htail : |∑' k : ℕ, (-1 : ℝ)^(k + 2 - 1) * a (k + 2) * r^(k + 2)| ≤
      ∑' k : ℕ, r^(k + 2) := by
    apply abs_le.mpr
    constructor
    · exact hasSum_le (fun k => (abs_le.mp (hb k)).1) hg.hasSum.neg ht.hasSum
    · exact hasSum_le (fun k => (abs_le.mp (hb k)).2) ht.hasSum hg.hasSum
  have hgeom : (∑' k : ℕ, r^(k + 2)) = r^2 / (1 - r) := by
    simp only [pow_add, tsum_mul_right]
    rw [tsum_geometric_of_lt_one hr hr1]
    ring
  rw [hgeom] at htail
  have heq : realGenerating a r - r =
      ∑' k : ℕ, (-1 : ℝ)^(k + 2 - 1) * a (k + 2) * r^(k + 2) := by
    unfold realGenerating
    simp only [show ∀ k : ℕ, k + 2 - 1 = k + 1 by intro k; omega]
    linear_combination -hsplit
  simpa only [heq] using htail

theorem realGenerating_bounds {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : IsSequence δ a) {r : ℝ} (hr : 0 < r) (hr3 : r < 1 / 3) :
    0 < realGenerating a r ∧ realGenerating a r < 1 / 2 := by
  have hb := realGenerating_remainder hδ ha hr.le (by linarith)
  have hden : 0 < 1 - r := by linarith
  have hab := abs_le.mp hb
  constructor
  · have ht : r^2 / (1 - r) < r := (div_lt_iff₀ hden).mpr (by nlinarith)
    linarith only [hab.1, ht]
  · have ht : r + r^2 / (1 - r) < 1 / 2 := by
      have hid : r + r^2 / (1 - r) = r / (1 - r) := by field_simp; ring
      rw [hid]
      apply (div_lt_iff₀ hden).mpr
      linarith only [hr3]
    linarith only [hab.2, ht]

end Pinning.Series
