module

public import Pinning.Multiplier

/-! The positive recursion of Definition 2.2 and the a-priori estimate in §3.
`a 0 = 0` is the zero extension of the paper's sequence, indexed from 1.
-/
@[expose] public section
namespace Pinning.Series
open Finset

noncomputable def pair (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k - 1), a (j + 1) * a (k - 1 - j)

noncomputable def triple (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k - 1), a (j + 1) * pair a (k - 1 - j)

/-- Exactly the positive recursion, with no decay estimates as hypotheses. -/
structure IsSequence (δ : ℝ) (a : ℕ → ℝ) : Prop where
  zero : a 0 = 0
  one : a 1 = 1
  recurrence : ∀ k, 2 ≤ k →
    multiplier δ k * a k = triple a k + 3 / 2 * pair a k

lemma pair_nonneg {a : ℕ → ℝ} {k : ℕ}
    (ha : ∀ j, j < k → 0 ≤ a j) : 0 ≤ pair a k := by
  apply sum_nonneg
  intro j hj
  have hj' := mem_range.mp hj
  exact mul_nonneg (ha _ (by omega)) (ha _ (by omega))

lemma triple_nonneg {a : ℕ → ℝ} {k : ℕ}
    (ha : ∀ j, j < k → 0 ≤ a j) : 0 ≤ triple a k := by
  apply sum_nonneg
  intro j hj
  have hj' := mem_range.mp hj
  exact mul_nonneg (ha _ (by omega)) (pair_nonneg (fun i hi => ha i (by omega)))

lemma pair_le {a : ℕ → ℝ} {k : ℕ}
    (ha : ∀ j, j < k → 0 ≤ a j ∧ a j ≤ 1) : pair a k ≤ (k - 1 : ℕ) := by
  calc
    pair a k ≤ ∑ _j ∈ range (k - 1), (1 : ℝ) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      calc
        _ ≤ 1 * 1 := mul_le_mul (ha _ (by omega)).2 (ha _ (by omega)).2
          (ha _ (by omega)).1 (by norm_num)
        _ = _ := by norm_num
    _ = _ := by simp

lemma sum_descending (n : ℕ) :
    (∑ j ∈ range (n + 1), ((n - j : ℕ) : ℝ)) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [ih]
    push_cast
    ring

lemma triple_le {a : ℕ → ℝ} {n : ℕ}
    (ha : ∀ j, j < n + 2 → 0 ≤ a j ∧ a j ≤ 1) :
    triple a (n + 2) ≤ (n : ℝ) * (n + 1) / 2 := by
  calc
    triple a (n + 2) ≤ ∑ j ∈ range (n + 1), ((n - j : ℕ) : ℝ) := by
      simp only [triple]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hp : pair a (n + 1 - j) ≤ ((n - j : ℕ) : ℝ) := by
        simpa [Nat.sub_sub] using
          (pair_le (k := n + 1 - j) (fun i hi => ha i (by omega)))
      calc
        a (j + 1) * pair a (n + 1 - j) ≤ 1 * ((n - j : ℕ) : ℝ) :=
          mul_le_mul (ha _ (by omega)).2 hp
            (pair_nonneg (fun i hi => (ha i (by omega)).1)) (by norm_num)
        _ = _ := one_mul _
    _ = _ := sum_descending n

/-- Lemma 3.1 (`lem:B1`), together with the nonnegativity used in its proof. -/
theorem sequence_bounds {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ} (ha : IsSequence δ a)
    (k : ℕ) : 0 ≤ a k ∧ a k ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | n
    · simp [ha.zero]
    · simp [ha.one]
    · have hp := multiplier_pos δ hδ (k := n + 2) (by omega)
      have hr := ha.recurrence (n + 2) (by omega)
      have hpair := pair_le (k := n + 2) (fun j hj => ih j hj)
      have htriple := triple_le (n := n) (fun j hj => ih j hj)
      have hl := multiplier_lower δ hδ (n + 2)
      have hpn := pair_nonneg (k := n + 2) (fun j hj => (ih j hj).1)
      have htn := triple_nonneg (k := n + 2) (fun j hj => (ih j hj).1)
      have han : 0 ≤ a (n + 2) := by nlinarith only [hp, hr, hpn, htn]
      constructor
      · exact han
      · change a (n + 2) ≤ 1
        apply (mul_le_mul_iff_right₀ hp).mp
        rw [mul_one, hr]
        rw [show n + 2 - 1 = n + 1 by omega, Nat.cast_add_one] at hpair
        push_cast at hl
        linarith only [hpair, htriple, hl]

lemma pair_le_const {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) {k : ℕ}
    (ha : ∀ j, j < k → 0 ≤ a j ∧ a j ≤ M) :
    pair a k ≤ (k - 1 : ℕ) * M^2 := by
  calc
    pair a k ≤ ∑ _j ∈ range (k - 1), M^2 := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      simpa [pow_two] using mul_le_mul (ha _ (by omega)).2 (ha _ (by omega)).2
        (ha _ (by omega)).1 hM
    _ = _ := by simp

lemma triple_le_const {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) {n : ℕ}
    (ha : ∀ j, j < n + 2 → 0 ≤ a j ∧ a j ≤ M) :
    triple a (n + 2) ≤ ((n : ℝ) * (n + 1) / 2) * M^3 := by
  calc
    triple a (n + 2) ≤ ∑ j ∈ range (n + 1), ((n - j : ℕ) : ℝ) * M^3 := by
      unfold triple
      norm_num
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hp := pair_le_const hM (k := n + 1 - j) (fun i hi => ha i (by omega))
      rw [show n + 1 - j - 1 = n - j by omega] at hp
      calc
        a (j + 1) * pair a (n + 1 - j) ≤ M * (((n - j : ℕ) : ℝ) * M^2) :=
          mul_le_mul (ha _ (by omega)).2 hp
            (pair_nonneg (fun i hi => (ha i (by omega)).1)) hM
        _ = _ := by ring
    _ = _ := by rw [← sum_mul, sum_descending]

theorem sequence_pos {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ} (ha : IsSequence δ a)
    {k : ℕ} (hk : 1 ≤ k) : 0 < a k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | n
    · omega
    · simpa [ha.one]
    · have hprev : 0 < a (n + 1) := ih _ (by omega) (by omega)
      have hterm : a 1 * a (n + 1) ≤ pair a (n + 2) := by
        have hs := Finset.single_le_sum
          (s := Finset.range (n + 1))
          (f := fun j => a (j + 1) * a (n + 1 - j))
          (fun j _ => mul_nonneg (sequence_bounds hδ ha _).1 (sequence_bounds hδ ha _).1)
          (show 0 ∈ Finset.range (n + 1) by simp)
        simpa [pair] using hs
      rw [ha.one, one_mul] at hterm
      have hp : 0 < pair a (n + 2) := hprev.trans_le hterm
      have ht := triple_nonneg (k := n + 2) (fun j _ => (sequence_bounds hδ ha j).1)
      have hr := ha.recurrence (n + 2) (by omega)
      have hm := multiplier_pos δ hδ (k := n + 2) (by omega)
      nlinarith only [hp, ht, hr, hm]

end Pinning.Series
