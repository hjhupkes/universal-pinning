module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Pinning.Series

noncomputable def multiplier (δ : ℝ) (k : ℕ) : ℝ :=
  (Real.cosh (δ * k) - Real.cosh δ) / (2 * (Real.cosh δ - 1))

lemma cosh_nat_mul_lower (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) :
    1 + (k : ℝ)^2 * (Real.cosh δ - 1) ≤ Real.cosh (δ * k) := by
  have hc := Real.one_le_cosh δ
  have hs : 0 ≤ Real.sinh δ := Real.sinh_nonneg_iff.mpr hδ
  have hsq := Real.cosh_sq_sub_sinh_sq δ
  have aux : ∀ n : ℕ,
      1 + (n : ℝ)^2 * (Real.cosh δ - 1) ≤ Real.cosh (δ * n) ∧
      (n : ℝ) * Real.sinh δ ≤ Real.sinh (δ * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hcn := Real.one_le_cosh (δ * n)
      have hsn : 0 ≤ Real.sinh (δ * n) := by positivity
      have h1 := mul_le_mul_of_nonneg_right ih.2 hs
      have h2 := mul_nonneg (sub_nonneg.mpr hcn) (sub_nonneg.mpr hc)
      have h3 := mul_nonneg hn (sq_nonneg (Real.cosh δ - 1))
      have h4 := mul_le_mul_of_nonneg_right hcn hs
      have h5 := mul_nonneg hsn (sub_nonneg.mpr hc)
      rw [Nat.cast_add_one, mul_add, mul_one, Real.cosh_add, Real.sinh_add]
      have h6 : (n : ℝ) * (Real.cosh δ ^ 2 - Real.sinh δ ^ 2) = n := by
        rw [hsq]; ring
      constructor
      · nlinarith only [ih.1, h1, h2, h3, h6]
      · nlinarith only [ih.2, h4, h5]
  exact (aux k).1

lemma multiplier_lower (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ((k : ℝ)^2 - 1) / 2 ≤ multiplier δ k := by
  have hc : 0 < Real.cosh δ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr (ne_of_gt hδ))
  rw [multiplier, le_div_iff₀ (by positivity)]
  nlinarith [cosh_nat_mul_lower δ hδ.le k]

lemma multiplier_pos (δ : ℝ) (hδ : 0 < δ) {k : ℕ} (hk : 2 ≤ k) :
    0 < multiplier δ k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have := multiplier_lower δ hδ k
  nlinarith

/-- An exponential upper bound on the reciprocal multiplier. -/
theorem exists_multiplier_exp_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 2 ≤ k →
      Real.exp (δ * k) ≤ D * multiplier δ k := by
  let c := Real.cosh δ
  let c₂ := Real.cosh (2 * δ)
  have hc : 0 < c - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr (ne_of_gt hδ))
  have hc₂ : 0 < c₂ := Real.cosh_pos _
  have hgap : 0 < c₂ - c := by
    apply sub_pos.mpr
    apply Real.cosh_lt_cosh.mpr
    rw [abs_of_pos hδ, abs_of_pos (by positivity)]
    linarith
  refine ⟨4 * (c - 1) * c₂ / (c₂ - c), by positivity, ?_⟩
  intro k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hck : c₂ ≤ Real.cosh (δ * k) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    nlinarith only [hk', hδ]
  have he : Real.exp (δ * k) ≤ 2 * Real.cosh (δ * k) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(δ * k))]
  have hprod := mul_nonneg (sub_nonneg.mpr hck) (show 0 ≤ c by exact (Real.cosh_pos δ).le)
  have hid :
      4 * (c - 1) * c₂ / (c₂ - c) * multiplier δ k =
      2 * c₂ * (Real.cosh (δ * k) - c) / (c₂ - c) := by
    unfold multiplier
    change 4 * (c - 1) * c₂ / (c₂ - c) *
      ((Real.cosh (δ * k) - c) / (2 * (c - 1))) = _
    field_simp
    ring
  rw [hid, le_div_iff₀ hgap]
  nlinarith only [hprod, mul_le_mul_of_nonneg_right he hgap.le]

open Finset

noncomputable def pair (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k - 1), a (j + 1) * a (k - 1 - j)

noncomputable def triple (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k - 1), a (j + 1) * pair a (k - 1 - j)

/-- Exactly the positive recursion, with no decay estimates as hypotheses. -/
structure IsCoefficientSequence (δ : ℝ) (a : ℕ → ℝ) : Prop where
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

/-- The normalized recurrence bounds every coefficient between zero and one. -/
theorem coefficient_bounds {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ} (ha : IsCoefficientSequence δ a)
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

theorem coefficients_satisfy_recurrence {δ : ℝ} (hδ : 0 < δ) : IsCoefficientSequence δ (coefficients δ) := by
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

end Pinning.Series
