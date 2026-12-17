module

public import ContRegimeI.Section3
public import ContRegimeI.Section11Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Constructions

/-! Conditional Section 2 certificates. All pending facts are ordinary theorem
arguments from Section 11. The actual front and gap, rather than unrelated
placeholder functions, occur in the interfaces. No Section 2 conclusion is
an input. See SECTION2_CERTIFICATE.txt for the precise dependency boundary. -/
@[expose] public section
noncomputable section
namespace ContRegimeI.Section2
open Real Set

private theorem abs_sub_bound (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b

structure Family where
  delta : ℝ → ℝ
  lam : ℝ → ℝ
  midpoint : ℝ → ℝ
  delta_pos : ∀ h, 0 < h → 0 < delta h
  delta_le : ∀ h, 0 < h → delta h ≤ h
  parameter : ∀ h, 0 < h → lam h * h = delta h

def profile (F : Family) (h x : ℝ) : ℝ :=
  (front (coefficients (F.delta h)) (F.lam h) ((F.midpoint h + x : ℝ) : ℂ)).re

def cellGap (F : Family) (h : ℝ) (θ : ℂ) : ℂ :=
  gap (front (coefficients (F.delta h)) (F.lam h)) (F.midpoint h) (θ * h)

def gapSlope (F : Family) (h : ℝ) : ℝ :=
  (deriv (gap (front (coefficients (F.delta h)) (F.lam h)) (F.midpoint h)) h).re

def cellRectangle : Set ℂ := {θ | |θ.re| ≤ 17 / 16 ∧ |θ.im| ≤ 1 / 4}

def cellPolynomial (δ Λ p κ : ℝ) (θ : ℂ) : ℂ :=
  10 * (Real.pi : ℂ)^2 * Complex.sin (Real.pi * θ)^2 -
    40 * Real.pi / 3 * θ * δ * Complex.sin (2 * Real.pi * θ) -
    (δ : ℂ)^2 * Complex.sin (Real.pi * θ)^2 *
      (5 * (Real.pi : ℂ)^2 / 2 * θ^2 + 8 * Real.pi * p / Λ) +
    (δ : ℂ)^3 * θ * Complex.sin (2 * Real.pi * θ) *
      (10 * Real.pi / 9 * θ^2 - 40 * Real.pi / 3 * κ)

def shiftPolynomial (δ : ℝ) (θ : ℂ) : ℂ :=
  5 * (Real.pi : ℂ)^2 / 4 * θ^2 * (δ : ℂ)^2

theorem cell_slope_correction (κ : ℝ) :
    -(3 / (40 * Real.pi)) * (10 * Real.pi / 9 - 40 * Real.pi / 3 * κ) =
      -1 / 12 + κ := by
  field_simp [Real.pi_ne_zero]
  ring

/-- Section 11 thm:main and the separate unshifted/shift residue evaluations
from prop:constants, (cellconstants). The last two are estimates of residues,
not of the gap. Analyticity is local at every point of the closed rectangle,
so it retains the claimed neighbourhood margin, including its boundary. -/
structure PendingSection11Cell (F : Family) (Λ p κ δ₀ C c : ℝ) where
  C_nonneg : 0 ≤ C
  c_pos : 0 < c
  residue : ℝ → ℂ → ℂ
  shift : ℝ → ℂ → ℂ
  residueError : ℝ → ℂ → ℂ
  shiftError : ℝ → ℂ → ℂ
  cut : ℝ → ℂ → ℂ
  fast : ℝ → ℂ → ℂ
  decomposition : ∀ h, 0 < h → F.delta h < δ₀ → ∀ θ ∈ cellRectangle,
    cellGap F h θ =
      (residue h θ - shift h θ) * Real.exp (-2 * Real.pi^2 / F.delta h) +
      cut h θ * Real.exp (-2 * Real.pi^2 / F.delta h) +
      fast h θ * Real.exp (-(2 * Real.pi^2 + c) / F.delta h)
  residue_evaluation : ∀ h, 0 < h → F.delta h < δ₀ → ∀ θ ∈ cellRectangle,
    residue h θ = (Λ : ℂ) / (F.delta h : ℂ)^4 *
      (cellPolynomial (F.delta h) Λ p κ θ + shiftPolynomial (F.delta h) θ +
        (F.delta h : ℂ)^4 * residueError h θ)
  shift_evaluation : ∀ h, 0 < h → F.delta h < δ₀ → ∀ θ ∈ cellRectangle,
    shift h θ = (Λ : ℂ) / (F.delta h : ℂ)^4 *
      (shiftPolynomial (F.delta h) θ + (F.delta h : ℂ)^4 * shiftError h θ)
  holomorphic : ∀ h, 0 < h → F.delta h < δ₀ → ∀ θ ∈ cellRectangle,
    AnalyticAt ℂ (residueError h) θ ∧ AnalyticAt ℂ (shiftError h) θ ∧
      AnalyticAt ℂ (cut h) θ ∧ AnalyticAt ℂ (fast h) θ
  bounds : ∀ h, 0 < h → F.delta h < δ₀ → ∀ θ ∈ cellRectangle,
    ‖residueError h θ‖ ≤ C ∧ ‖shiftError h θ‖ ≤ C ∧
      ‖cut h θ‖ ≤ C ∧ ‖fast h θ‖ ≤ C

def cellError {F : Family} {Λ p κ δ₀ C c : ℝ}
    (D : PendingSection11Cell F Λ p κ δ₀ C c) (h : ℝ) (θ : ℂ) : ℂ :=
  D.residueError h θ - D.shiftError h θ +
    (D.cut h θ + D.fast h θ * Real.exp (-c / F.delta h)) / Λ

theorem cell_error_holomorphic {F : Family} {Λ p κ δ₀ C c : ℝ}
    (D : PendingSection11Cell F Λ p κ δ₀ C c)
    {h : ℝ} (hh : 0 < h) (hδ : F.delta h < δ₀) {θ : ℂ} (hθ : θ ∈ cellRectangle) :
    AnalyticAt ℂ (cellError D h) θ := by
  obtain ⟨hr, hs, hc, hf⟩ := D.holomorphic h hh hδ θ hθ
  exact (hr.sub hs).add ((hc.add (hf.mul analyticAt_const)).div_const)

theorem cell_error_bound {F : Family} {Λ p κ δ₀ C c : ℝ}
    (D : PendingSection11Cell F Λ p κ δ₀ C c) (hΛ : 0 < Λ)
    {h : ℝ} (hh : 0 < h) (hδ : F.delta h < δ₀) {θ : ℂ} (hθ : θ ∈ cellRectangle) :
    ‖cellError D h θ‖ ≤ 2 * C + 2 * C / Λ := by
  obtain ⟨hr, hs, hc, hf⟩ := D.bounds h hh hδ θ hθ
  have he : Real.exp (-c / F.delta h) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr D.c_pos.le) (F.delta_pos h hh).le)
  have hn : ‖(Real.exp (-c / F.delta h) : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using he
  calc
    ‖cellError D h θ‖ ≤ ‖D.residueError h θ - D.shiftError h θ‖ +
        ‖(D.cut h θ + D.fast h θ * Real.exp (-c / F.delta h)) / (Λ : ℂ)‖ := norm_add_le _ _
    _ ≤ (C + C) + (C + C * 1) / Λ := by
      gcongr
      · exact (norm_sub_le _ _).trans (add_le_add hr hs)
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛ]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add hc ((norm_mul_le _ _).trans (mul_le_mul hf hn (norm_nonneg _) D.C_nonneg)))
    _ = _ := by ring

theorem cell_expansion_pending {F : Family} {Λ p κ δ₀ C c : ℝ}
    (D : PendingSection11Cell F Λ p κ δ₀ C c) (hΛ : 0 < Λ)
    {h : ℝ} (hh : 0 < h) (hδ : F.delta h < δ₀) {θ : ℂ} (hθ : θ ∈ cellRectangle) :
    cellGap F h θ = (Λ : ℂ) * Real.exp (-2 * Real.pi^2 / F.delta h) /
      (F.delta h : ℂ)^4 * (cellPolynomial (F.delta h) Λ p κ θ +
        cellError D h θ * (F.delta h : ℂ)^4) := by
  have hd : (F.delta h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (F.delta_pos h hh).ne'
  have hl : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
  have he : Real.exp (-(2 * Real.pi^2 + c) / F.delta h) =
      Real.exp (-2 * Real.pi^2 / F.delta h) * Real.exp (-c / F.delta h) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [D.decomposition h hh hδ θ hθ, D.residue_evaluation h hh hδ θ hθ,
    D.shift_evaluation h hh hδ θ hθ, he]
  simp only [cellError, Complex.ofReal_mul]
  field_simp
  ring

/-- Full cell theorem, with one positive threshold and one bounded holomorphic
remainder on the exact complex rectangle, conditional only on Section 11. -/
theorem gapcell_certificate_pending {F : Family} {Λ p κ δ₀ C c : ℝ}
    (D : PendingSection11Cell F Λ p κ δ₀ C c) (hΛ : 0 < Λ) (hδ₀ : 0 < δ₀) :
    ∃ h₀ B : ℝ, 0 < h₀ ∧ 0 < B ∧ ∀ h, 0 < h → h < h₀ → ∀ θ ∈ cellRectangle,
      cellGap F h θ = (Λ : ℂ) * Real.exp (-2 * Real.pi^2 / F.delta h) /
        (F.delta h : ℂ)^4 * (cellPolynomial (F.delta h) Λ p κ θ +
          cellError D h θ * (F.delta h : ℂ)^4) ∧
      AnalyticAt ℂ (cellError D h) θ ∧ ‖cellError D h θ‖ ≤ B := by
  have hC := D.C_nonneg
  refine ⟨δ₀, 2 * C + 2 * C / Λ + 1, hδ₀, by positivity, ?_⟩
  intro h hh hh₀ θ hθ
  have hδ := (F.delta_le h hh).trans_lt hh₀
  exact ⟨cell_expansion_pending D hΛ hh hδ hθ,
    cell_error_holomorphic D hh hδ hθ,
    (cell_error_bound D hΛ hh hδ hθ).trans (by linarith)⟩

/-- Section 11 weighted decomposition with the improved cut estimate, and
prop:constants(iv)/eq:Kcl BEFORE multiplying the two correction factors.
Neither a sign nor a final relative remainder for the gap slope is assumed. -/
structure PendingSection11Slope (F : Family) (Λ κ δ₀ C c : ℝ) where
  C_nonneg : 0 ≤ C
  c_pos : 0 < c
  residue : ℝ → ℝ
  topError : ℝ → ℝ
  rowError : ℝ → ℝ
  cut : ℝ → ℝ
  fast : ℝ → ℝ
  decomposition : ∀ h, 0 < h → F.delta h < δ₀ →
    gapSlope F h = 2 / h *
      (residue h * Real.exp (-2 * Real.pi^2 / F.delta h) +
       F.delta h * cut h * Real.exp (-2 * Real.pi^2 / F.delta h) +
       fast h * Real.exp (-(2 * Real.pi^2 + c) / F.delta h))
  residue_evaluation : ∀ h, 0 < h → F.delta h < δ₀ →
    residue h = -(40 * Real.pi^2 * Λ / (3 * F.delta h^3)) *
      (1 - F.delta h^2 / 12 + F.delta h^4 * topError h) *
      (1 + κ * F.delta h^2 + F.delta h^4 * rowError h)
  bounds : ∀ h, 0 < h → F.delta h < δ₀ →
    |topError h| ≤ C ∧ |rowError h| ≤ C ∧ |cut h| ≤ C ∧ |fast h| ≤ C

def slopeError {F : Family} {Λ κ δ₀ C c : ℝ}
    (D : PendingSection11Slope F Λ κ δ₀ C c) (h : ℝ) : ℝ :=
  D.topError h + D.rowError h - κ / 12 +
    F.delta h^2 * (κ * D.topError h - D.rowError h / 12) +
    F.delta h^4 * (D.topError h * D.rowError h) -
    3 / (40 * Real.pi^2 * Λ) *
      (D.cut h + D.fast h * (Real.exp (-c / F.delta h) / F.delta h))

theorem slope_expansion_pending {F : Family} {Λ κ δ₀ C c : ℝ}
    (D : PendingSection11Slope F Λ κ δ₀ C c) (hΛ : 0 < Λ)
    {h : ℝ} (hh : 0 < h) (hδ : F.delta h < δ₀) :
    gapSlope F h = -(80 * Real.pi^2 * Λ / (3 * h * F.delta h^3)) *
      Real.exp (-2 * Real.pi^2 / F.delta h) *
        (1 + (-1 / 12 + κ) * F.delta h^2 + slopeError D h * F.delta h^4) := by
  have he : Real.exp (-(2 * Real.pi^2 + c) / F.delta h) =
      Real.exp (-2 * Real.pi^2 / F.delta h) * Real.exp (-c / F.delta h) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [D.decomposition h hh hδ, D.residue_evaluation h hh hδ, he]
  dsimp [slopeError]
  have hd := (F.delta_pos h hh).ne'
  field_simp [hd, hh.ne', hΛ.ne', Real.pi_ne_zero]
  ring

def slopeErrorBound (Λ κ C c : ℝ) : ℝ :=
  C + C + |κ| / 12 + (|κ| * C + C / 12) + C * C +
    3 / (40 * Real.pi^2 * Λ) * (C + C / c)

theorem slope_error_bound {F : Family} {Λ κ δ₀ C c : ℝ}
    (D : PendingSection11Slope F Λ κ δ₀ C c) (hΛ : 0 < Λ)
    {h : ℝ} (hh : 0 < h) (hδ : F.delta h < δ₀) (hsmall : F.delta h ≤ 1) :
    |slopeError D h| ≤ slopeErrorBound Λ κ C c := by
  obtain ⟨ht, hr, hc, hf⟩ := D.bounds h hh hδ
  have hC := D.C_nonneg
  have hd := F.delta_pos h hh
  have he : |Real.exp (-c / F.delta h) / F.delta h| ≤ 1 / c := by
    have ha := Section11.polynomial_exponential_absorption 1 D.c_pos hd
    rw [abs_of_pos (div_pos (Real.exp_pos _) hd)]
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_eq_mul_inv, mul_comm] using ha
  have hd2 : |F.delta h^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hd4 : |F.delta h^4| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hd.le _)]
    have hs : F.delta h^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 1 + F.delta h^2 by positivity)]
  have hk : 0 ≤ 3 / (40 * Real.pi^2 * Λ) := by positivity
  have hab : |D.topError h + D.rowError h - κ / 12| ≤ C + C + |κ| / 12 := by
    calc
      _ ≤ |D.topError h + D.rowError h| + |κ / 12| := abs_sub_bound _ _
      _ ≤ (C + C) + |κ| / 12 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        exact add_le_add ((abs_add_le _ _).trans (add_le_add ht hr)) le_rfl
  have hab2 : |F.delta h^2 * (κ * D.topError h - D.rowError h / 12)| ≤
      |κ| * C + C / 12 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * (|κ * D.topError h| + |D.rowError h / 12|) :=
        mul_le_mul hd2 (abs_sub_bound _ _) (abs_nonneg _) (by norm_num)
      _ ≤ |κ| * C + C / 12 := by
        norm_num only [one_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        gcongr
  have hab4 : |F.delta h^4 * (D.topError h * D.rowError h)| ≤ C * C := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ 1 * (C * C) := mul_le_mul hd4 (mul_le_mul ht hr (abs_nonneg _) D.C_nonneg)
        (by positivity) (by norm_num)
      _ = _ := one_mul _
  have htail : |3 / (40 * Real.pi^2 * Λ) *
      (D.cut h + D.fast h * (Real.exp (-c / F.delta h) / F.delta h))| ≤
      3 / (40 * Real.pi^2 * Λ) * (C + C / c) := by
    rw [abs_mul, abs_of_nonneg hk]
    apply mul_le_mul_of_nonneg_left _ hk
    calc
      _ ≤ |D.cut h| + |D.fast h| * |Real.exp (-c / F.delta h) / F.delta h| := by
        simpa only [abs_mul] using abs_add_le (D.cut h) (D.fast h * (Real.exp (-c / F.delta h) / F.delta h))
      _ ≤ C + C * (1 / c) := add_le_add hc (mul_le_mul hf he (abs_nonneg _) D.C_nonneg)
      _ = _ := by ring
  exact (abs_sub_bound _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hab hab2)) hab4)) htail)

theorem qualitative_certificate_pending {F : Family} {Λ κ δ₀ C c : ℝ}
    (D : PendingSection11Slope F Λ κ δ₀ C c) (hΛ : 0 < Λ) (hδ₀ : 0 < δ₀) :
    ∃ h₀ B : ℝ, 0 < h₀ ∧ 0 < B ∧ ∀ h, 0 < h → h < h₀ →
      gapSlope F h = -(80 * Real.pi^2 * Λ / (3 * h * F.delta h^3)) *
        Real.exp (-2 * Real.pi^2 / F.delta h) *
        (1 + (-1 / 12 + κ) * F.delta h^2 + slopeError D h * F.delta h^4) ∧
      |slopeError D h| ≤ B ∧ gapSlope F h < 0 := by
  let B := slopeErrorBound Λ κ C c + 1
  have hC := D.C_nonneg
  have hc := D.c_pos
  have hB : 0 < B := by dsimp [B, slopeErrorBound]; positivity
  let a := |-1 / 12 + κ| + B + 1
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨min δ₀ (min 1 (1 / (2 * a))), B, lt_min hδ₀ (lt_min (by norm_num) (by positivity)), hB, ?_⟩
  intro h hh hlt
  have hδ₀' : F.delta h < δ₀ := (F.delta_le h hh).trans_lt (lt_of_lt_of_le hlt (min_le_left _ _))
  have hδ1 : F.delta h < 1 := (F.delta_le h hh).trans_lt
    (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _)))
  have hδa : F.delta h < 1 / (2 * a) := (F.delta_le h hh).trans_lt
    (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _)))
  have hd := F.delta_pos h hh
  have hb : |slopeError D h| ≤ B := (slope_error_bound D hΛ hh hδ₀' hδ1.le).trans (by dsimp [B]; linarith)
  have hd2 : F.delta h^2 ≤ F.delta h := by nlinarith
  have hd4 : F.delta h^4 ≤ F.delta h := by
    have hs : F.delta h^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (F.delta h)) (sub_nonneg.mpr hs)]
  have hsum : |-1 / 12 + κ| * F.delta h^2 + B * F.delta h^4 < 1 := by
    have hm := (lt_div_iff₀ (show 0 < 2 * a by positivity)).mp hδa
    have hle := add_le_add (mul_le_mul_of_nonneg_left hd2 (abs_nonneg (-1 / 12 + κ)))
      (mul_le_mul_of_nonneg_left hd4 hB.le)
    dsimp [a] at hm
    nlinarith
  have hp : 0 < 1 + (-1 / 12 + κ) * F.delta h^2 + slopeError D h * F.delta h^4 := by
    have ht := (abs_le.mp hb).1
    have hx := neg_abs_le (-1 / 12 + κ)
    nlinarith [mul_le_mul_of_nonneg_right ht (pow_nonneg hd.le 4),
      mul_le_mul_of_nonneg_right hx (sq_nonneg (F.delta h))]
  refine ⟨slope_expansion_pending D hΛ hh hδ₀', hb, ?_⟩
  rw [slope_expansion_pending D hΛ hh hδ₀']
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (Real.exp_pos _)) hp

end ContRegimeI.Section2
