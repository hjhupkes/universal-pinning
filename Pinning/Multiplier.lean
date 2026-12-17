module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-! Characteristic multiplier in Section 3 of `cont_regime_paper_1`.
The parameter is δ, and indices are natural numbers (the recursion starts at 1).
-/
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

lemma two_cosh_sub_one_le (δ : ℝ) (hδ : 0 ≤ δ) :
    2 * (Real.cosh δ - 1) ≤ δ^2 * Real.cosh δ := by
  have h : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := by
    intro x hx
    have hm : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun y _ => ((continuous_id.mul Real.continuous_cosh).sub
          Real.continuous_sinh).continuousWithinAt)
      · intro y hy
        convert (((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub
          (Real.hasDerivAt_sinh y)).hasDerivWithinAt using 1
      · intro y hy
        have hy' : 0 ≤ y := le_of_lt (by simpa using hy)
        simpa using mul_nonneg hy' (Real.sinh_nonneg_iff.mpr hy')
    have := hm (by simp) hx hx
    simpa using this
  have hm : MonotoneOn (fun x : ℝ => x^2 * Real.cosh x - 2 * (Real.cosh x - 1))
      (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => ((continuous_id.pow 2).mul Real.continuous_cosh |>.sub
        ((Real.continuous_cosh.sub continuous_const).const_mul 2)).continuousWithinAt)
    · intro x hx
      convert ((((hasDerivAt_id x).pow 2).mul (Real.hasDerivAt_cosh x)).sub
        (((Real.hasDerivAt_cosh x).sub_const 1).const_mul 2)).hasDerivWithinAt using 1
    · intro x hx
      have hx' : 0 ≤ x := le_of_lt (by simpa using hx)
      have hh := h x hx'
      have hs : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx'
      dsimp
      nlinarith [mul_nonneg (sq_nonneg x) hs]
  have := hm (by simp) hδ hδ
  simpa using this

/-- Lemma 3.3 (`lem:Deltalow`), including strict positivity. -/
theorem multiplier_exp_lower (δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (hk : Real.log (2 * Real.cosh δ) < δ * k) :
    (Real.exp (δ * k) / 2 - Real.cosh δ) / (δ^2 * Real.cosh δ)
      ≤ multiplier δ k ∧
    0 < (Real.exp (δ * k) / 2 - Real.cosh δ) / (δ^2 * Real.cosh δ) := by
  have he : 2 * Real.cosh δ < Real.exp (δ * k) :=
    (Real.log_lt_iff_lt_exp (by positivity)).mp hk
  have hc : 0 < Real.cosh δ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr (ne_of_gt hδ))
  have hd := two_cosh_sub_one_le δ hδ.le
  have hx : Real.exp (δ * k) / 2 ≤ Real.cosh (δ * k) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(δ * k))]
  constructor
  · unfold multiplier
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ δ^2 * Real.cosh δ by positivity),
      mul_nonneg (show 0 ≤ Real.exp (δ * k) / 2 - Real.cosh δ by linarith)
        (sub_nonneg.mpr hd)]
  · exact div_pos (by linarith) (by positivity)

/-- A global version of the eventual exponential bound used in Lemma 3.2.
It avoids a finite exceptional range by choosing a δ-dependent constant. -/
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

end Pinning.Series
