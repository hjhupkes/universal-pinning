module

public import Pinning.Sequence

/-! Existence and uniqueness of the normalized positive recursion. -/
@[expose] public section
namespace Pinning.Series
open Finset

lemma pair_congr_below {a b : ℕ → ℝ} {k : ℕ} (h : ∀ j, j < k → a j = b j) :
    pair a k = pair b k := by
  unfold pair
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [h _ (by omega), h _ (by omega)]

lemma triple_congr_below {a b : ℕ → ℝ} {k : ℕ} (h : ∀ j, j < k → a j = b j) :
    triple a k = triple b k := by
  unfold triple
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [h _ (by omega), pair_congr_below (fun i hi => h i (by omega))]

noncomputable def coefficients (δ : ℝ) : ℕ → ℝ :=
  Nat.lt_wfRel.wf.fix fun k prev =>
    if k = 0 then 0 else if k = 1 then 1 else
      let a := fun j => if h : j < k then prev j h else 0
      (triple a k + 3 / 2 * pair a k) / multiplier δ k

lemma coefficients_eq (δ : ℝ) (k : ℕ) :
    coefficients δ k =
      if k = 0 then 0 else if k = 1 then 1 else
        let a := fun j => if j < k then coefficients δ j else 0
        (triple a k + 3 / 2 * pair a k) / multiplier δ k := by
  unfold coefficients
  rw [WellFounded.fix_eq]
  simp only [dite_eq_ite]

theorem coefficients_isSequence {δ : ℝ} (hδ : 0 < δ) : IsSequence δ (coefficients δ) := by
  constructor
  · rw [coefficients_eq]; simp
  · rw [coefficients_eq]; simp
  · intro k hk
    conv_lhs => rw [coefficients_eq]
    simp only [ite_eq_right (show k ≠ 0 by omega), ite_eq_right (show k ≠ 1 by omega)]
    have hb : ∀ j, j < k → (if j < k then coefficients δ j else 0) = coefficients δ j := by
      intro j hj
      simp [hj]
    rw [triple_congr_below hb, pair_congr_below hb]
    exact mul_div_cancel₀ _ (ne_of_gt (multiplier_pos δ hδ hk))

theorem sequence_unique {δ : ℝ} (hδ : 0 < δ) {a b : ℕ → ℝ}
    (ha : IsSequence δ a) (hb : IsSequence δ b) : a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | n
    · rw [ha.zero, hb.zero]
    · rw [ha.one, hb.one]
    · have hra := ha.recurrence (n + 2) (by omega)
      have hrb := hb.recurrence (n + 2) (by omega)
      rw [pair_congr_below ih, triple_congr_below ih] at hra
      exact mul_left_cancel₀ (ne_of_gt (multiplier_pos δ hδ (by omega))) (hra.trans hrb.symm)

theorem existsUnique_sequence {δ : ℝ} (hδ : 0 < δ) : ∃! a, IsSequence δ a :=
  ⟨coefficients δ, coefficients_isSequence hδ,
    fun _ h => sequence_unique hδ h (coefficients_isSequence hδ)⟩

end Pinning.Series
