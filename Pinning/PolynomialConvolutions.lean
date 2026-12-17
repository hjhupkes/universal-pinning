module

public import Pinning.Bootstrap

/-! Generated polynomial convolution identities; all proofs use kernel arithmetic. -/
set_option linter.style.longLine false
@[expose] public section
namespace Pinning.Series
open Finset

lemma sum_pow_0 (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ)^0) = (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_pow_1 (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ)^1) = (1 / 2) * (n : ℝ)^2 - (1 / 2) * (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_pow_2 (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ)^2) = (1 / 3) * (n : ℝ)^3 - (1 / 2) * (n : ℝ)^2 + (1 / 6) * (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_pow_3 (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ)^3) = (1 / 4) * (n : ℝ)^4 - (1 / 2) * (n : ℝ)^3 + (1 / 4) * (n : ℝ)^2 + 0 * (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_pow_4 (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ)^4) = (1 / 5) * (n : ℝ)^5 - (1 / 2) * (n : ℝ)^4 + (1 / 3) * (n : ℝ)^3 + 0 * (n : ℝ)^2 - (1 / 30) * (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_pow_5 (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ)^5) = (1 / 6) * (n : ℝ)^6 - (1 / 2) * (n : ℝ)^5 + (5 / 12) * (n : ℝ)^4 + 0 * (n : ℝ)^3 - (1 / 12) * (n : ℝ)^2 + 0 * (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_pow_6 (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ)^6) = (1 / 7) * (n : ℝ)^7 - (1 / 2) * (n : ℝ)^6 + (1 / 2) * (n : ℝ)^5 + 0 * (n : ℝ)^4 - (1 / 6) * (n : ℝ)^3 + 0 * (n : ℝ)^2 + (1 / 42) * (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_pow_7 (n : ℕ) :
    (∑ j ∈ range n, (j : ℝ)^7) = (1 / 8) * (n : ℝ)^8 - (1 / 2) * (n : ℝ)^7 + (7 / 12) * (n : ℝ)^6 + 0 * (n : ℝ)^5 - (7 / 24) * (n : ℝ)^4 + 0 * (n : ℝ)^3 + (1 / 12) * (n : ℝ)^2 + 0 * (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

noncomputable def pairPoly (δ x : ℝ) : ℝ :=
  (1 / 30) * δ^4 * x^5 - (1 / 30) * δ^4 * x + (1 / 3) * δ^3 * x^4 - (1 / 3) * δ^3 * x^2 + (4 / 3) * δ^2 * x^3 + δ^2 * x^2 - (1 / 3) * δ^2 * x + 2 * δ * x^2 + 2 * δ * x + x + 1

lemma pairPoly_sum (δ : ℝ) (n : ℕ) :
    (∑ j ∈ range (n + 1), (δ * j + 1)^2 * (δ * ((n : ℝ) - j) + 1)^2) = pairPoly δ n := by
  have heq (j : ℕ) : (δ * j + 1)^2 * (δ * ((n : ℝ) - j) + 1)^2 =
      (δ^2 * (n : ℝ)^2 + 2 * δ * (n : ℝ) + 1) * (j : ℝ)^0 + (2 * δ^3 * (n : ℝ)^2 + 2 * δ^2 * (n : ℝ)) * (j : ℝ)^1 + (δ^4 * (n : ℝ)^2 - 2 * δ^3 * (n : ℝ) - 2 * δ^2) * (j : ℝ)^2 + (-2 * δ^4 * (n : ℝ)) * (j : ℝ)^3 + (δ^4) * (j : ℝ)^4 := by
    ring
  simp_rw [heq, sum_add_distrib, ← mul_sum]
  simp only [sum_pow_0, sum_pow_1, sum_pow_2, sum_pow_3, sum_pow_4]
  unfold pairPoly
  push_cast
  ring

noncomputable def pairPolyUpper (x : ℝ) : ℝ :=
  (1 / 30) * x^5 + (1 / 3) * x^4 + (4 / 3) * x^3 + (5 / 2) * x^2 + 2 * x + (1 / 2)

lemma pairPoly_upper {δ x : ℝ} (hδ : 0 ≤ δ) (hδh : δ ≤ 1 / 2)
    (hx : 0 ≤ x) : δ^1 * pairPoly δ x ≤ pairPolyUpper (δ * x) := by
  have hp1 : 0 ≤ (1 / 2 : ℝ)^1 - δ^1 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hδ hδh 1)
  have hw : 0 ≤ 1 * (δ * x)^0 * ((1 / 2 : ℝ)^1 - δ^1) + 2 * (δ * x)^1 * ((1 / 2 : ℝ)^1 - δ^1) + 1 * (δ * x)^2 * ((1 / 2 : ℝ)^1 - δ^1) + (1 / 3) * δ^3 * x^1 + (1 / 3) * δ^4 * x^2 + (1 / 30) * δ^5 * x^1 := by positivity
  unfold pairPoly pairPolyUpper
  nlinarith only [hw]

noncomputable def triplePoly (δ x : ℝ) : ℝ :=
  (1 / 5040) * δ^6 * x^8 - (1 / 240) * δ^6 * x^4 + (1 / 252) * δ^6 * x^2 + (1 / 210) * δ^5 * x^7 - (1 / 60) * δ^5 * x^5 - (1 / 60) * δ^5 * x^3 + (1 / 35) * δ^5 * x + (1 / 20) * δ^4 * x^6 + (1 / 20) * δ^4 * x^5 - (1 / 8) * δ^4 * x^4 + (3 / 40) * δ^4 * x^2 - (1 / 20) * δ^4 * x + (4 / 15) * δ^3 * x^5 + (1 / 2) * δ^3 * x^4 - (1 / 3) * δ^3 * x^3 - (1 / 2) * δ^3 * x^2 + (1 / 15) * δ^3 * x + (3 / 4) * δ^2 * x^4 + 2 * δ^2 * x^3 + (3 / 4) * δ^2 * x^2 - (1 / 2) * δ^2 * x + δ * x^3 + 3 * δ * x^2 + 2 * δ * x + (1 / 2) * x^2 + (3 / 2) * x + 1

lemma triplePoly_sum (δ : ℝ) (n : ℕ) :
    (∑ j ∈ range (n + 1), (δ * j + 1)^2 * pairPoly δ ((n : ℝ) - j)) = triplePoly δ n := by
  have heq (j : ℕ) : (δ * j + 1)^2 * pairPoly δ ((n : ℝ) - j) =
      ((1 / 30) * δ^4 * (n : ℝ)^5 - (1 / 30) * δ^4 * (n : ℝ) + (1 / 3) * δ^3 * (n : ℝ)^4 - (1 / 3) * δ^3 * (n : ℝ)^2 + (4 / 3) * δ^2 * (n : ℝ)^3 + δ^2 * (n : ℝ)^2 - (1 / 3) * δ^2 * (n : ℝ) + 2 * δ * (n : ℝ)^2 + 2 * δ * (n : ℝ) + (n : ℝ) + 1) * (j : ℝ)^0 + ((1 / 15) * δ^5 * (n : ℝ)^5 - (1 / 15) * δ^5 * (n : ℝ) + (1 / 2) * δ^4 * (n : ℝ)^4 - (2 / 3) * δ^4 * (n : ℝ)^2 + (1 / 30) * δ^4 + (4 / 3) * δ^3 * (n : ℝ)^3 + 2 * δ^3 * (n : ℝ)^2 + 2 * δ^2 * (n : ℝ) + (1 / 3) * δ^2 - 2 * δ * (n : ℝ) - 1) * (j : ℝ)^1 + ((1 / 30) * δ^6 * (n : ℝ)^5 - (1 / 30) * δ^6 * (n : ℝ) - (1 / 3) * δ^5 * (n : ℝ)^2 + (1 / 15) * δ^5 - 1 * δ^4 * (n : ℝ)^3 + δ^4 * (n : ℝ)^2 + δ^4 * (n : ℝ) - 4 * δ^3 * (n : ℝ)^2 - 2 * δ^3 * (n : ℝ) + (1 / 3) * δ^3 - 3 * δ^2 * (n : ℝ) - 2 * δ^2) * (j : ℝ)^2 + (-(1 / 6) * δ^6 * (n : ℝ)^4 + (1 / 30) * δ^6 - (2 / 3) * δ^5 * (n : ℝ)^3 + (2 / 3) * δ^5 * (n : ℝ) - (1 / 3) * δ^4 * (n : ℝ)^2 - 2 * δ^4 * (n : ℝ) - (1 / 3) * δ^4 + (8 / 3) * δ^3 * (n : ℝ) + (5 / 3) * δ^2) * (j : ℝ)^3 + ((1 / 3) * δ^6 * (n : ℝ)^3 + (4 / 3) * δ^5 * (n : ℝ)^2 - (1 / 3) * δ^5 + (3 / 2) * δ^4 * (n : ℝ) + δ^4 - (1 / 3) * δ^3) * (j : ℝ)^4 + (-(1 / 3) * δ^6 * (n : ℝ)^2 - 1 * δ^5 * (n : ℝ) - (7 / 10) * δ^4) * (j : ℝ)^5 + ((1 / 6) * δ^6 * (n : ℝ) + (4 / 15) * δ^5) * (j : ℝ)^6 + (-(1 / 30) * δ^6) * (j : ℝ)^7 := by
    unfold pairPoly
    ring
  simp_rw [heq, sum_add_distrib, ← mul_sum]
  simp only [sum_pow_0, sum_pow_1, sum_pow_2, sum_pow_3, sum_pow_4, sum_pow_5, sum_pow_6, sum_pow_7]
  unfold triplePoly
  push_cast
  ring

noncomputable def triplePolyUpper (x : ℝ) : ℝ :=
  (1 / 5040) * x^8 + (1 / 210) * x^7 + (1 / 20) * x^6 + (7 / 24) * x^5 + x^4 + 2 * x^3 + (176783 / 80640) * x^2 + (8431 / 6720) * x + (1 / 4)

lemma triplePoly_upper {δ x : ℝ} (hδ : 0 ≤ δ) (hδh : δ ≤ 1 / 2)
    (hx : 0 ≤ x) : δ^2 * triplePoly δ x ≤ triplePolyUpper (δ * x) := by
  have hp1 : 0 ≤ (1 / 2 : ℝ)^1 - δ^1 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hδ hδh 1)
  have hp2 : 0 ≤ (1 / 2 : ℝ)^2 - δ^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hδ hδh 2)
  have hp4 : 0 ≤ (1 / 2 : ℝ)^4 - δ^4 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hδ hδh 4)
  have hp6 : 0 ≤ (1 / 2 : ℝ)^6 - δ^6 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hδ hδh 6)
  have hw : 0 ≤ 1 * (δ * x)^0 * ((1 / 2 : ℝ)^2 - δ^2) + (3 / 2) * (δ * x)^1 * ((1 / 2 : ℝ)^1 - δ^1) + 2 * (δ * x)^1 * ((1 / 2 : ℝ)^2 - δ^2) + 3 * (δ * x)^2 * ((1 / 2 : ℝ)^1 - δ^1) + (3 / 4) * (δ * x)^2 * ((1 / 2 : ℝ)^2 - δ^2) + 2 * (δ * x)^3 * ((1 / 2 : ℝ)^1 - δ^1) + (1 / 2) * δ^4 * x^1 + (1 / 2) * δ^5 * x^2 + (1 / 3) * δ^5 * x^3 + (1 / 15) * (δ * x)^1 * ((1 / 2 : ℝ)^4 - δ^4) + (1 / 2) * (δ * x)^4 * ((1 / 2 : ℝ)^1 - δ^1) + (1 / 20) * (δ * x)^5 * ((1 / 2 : ℝ)^1 - δ^1) + (1 / 8) * δ^6 * x^4 + (3 / 40) * (δ * x)^2 * ((1 / 2 : ℝ)^4 - δ^4) + (1 / 20) * δ^6 * x^1 + (1 / 60) * δ^7 * x^5 + (1 / 60) * δ^7 * x^3 + (1 / 35) * (δ * x)^1 * ((1 / 2 : ℝ)^6 - δ^6) + (1 / 240) * δ^8 * x^4 + (1 / 252) * (δ * x)^2 * ((1 / 2 : ℝ)^6 - δ^6) := by positivity
  unfold triplePoly triplePolyUpper
  nlinarith only [hw]

end Pinning.Series
