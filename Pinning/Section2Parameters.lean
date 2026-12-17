module

public import Pinning.Section2Conditional
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! The literal h-parametrization, proved without pending paper inputs. -/
@[expose] public section
noncomputable section
namespace Pinning.Series.Section2
open Real

def paperDelta (h : ℝ) : ℝ := 2 * Real.arsinh (h / (2 * Real.sqrt 2))
def paperLambda (h : ℝ) : ℝ := paperDelta h / h
def characteristic (h lam : ℝ) : ℝ :=
  (Real.exp (lam * h) + Real.exp (-(lam * h)) - 2) / h^2 - 1 / 2

theorem paper_delta_pos {h : ℝ} (hh : 0 < h) : 0 < paperDelta h := by
  dsimp [paperDelta]
  exact mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by positivity))

theorem paper_lambda_pos {h : ℝ} (hh : 0 < h) : 0 < paperLambda h :=
  div_pos (paper_delta_pos hh) hh

theorem paper_parameter {h : ℝ} (hh : 0 < h) : paperLambda h * h = paperDelta h := by
  exact div_mul_cancel₀ _ hh.ne'

theorem paper_step {h : ℝ} : h^2 = 4 * (Real.cosh (paperDelta h) - 1) := by
  let x := Real.arsinh (h / (2 * Real.sqrt 2))
  have hs : Real.sinh x = h / (2 * Real.sqrt 2) := Real.sinh_arsinh _
  have hc := Real.cosh_sq_sub_sinh_sq x
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have ht : Real.cosh (paperDelta h) = Real.cosh x ^ 2 + Real.sinh x ^ 2 := by
    change Real.cosh (2 * x) = _
    rw [two_mul, Real.cosh_add]
    ring
  rw [ht]
  have hss : Real.sinh x ^ 2 = h^2 / 8 := by
    rw [hs]
    field_simp
    nlinarith
  nlinarith

theorem paper_delta_le {h : ℝ} (hh : 0 < h) : paperDelta h ≤ h := by
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : 1 ≤ Real.sqrt 2 := by nlinarith
  have ha : Real.arsinh (h / (2 * Real.sqrt 2)) ≤ h / (2 * Real.sqrt 2) := by
    have hnon : 0 ≤ Real.arsinh (h / (2 * Real.sqrt 2)) :=
      Real.arsinh_nonneg_iff.mpr (by positivity)
    simpa only [Real.sinh_arsinh] using Real.self_le_sinh_iff.mpr hnon
  have hb : h / (2 * Real.sqrt 2) ≤ h / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt 2)).mpr
    nlinarith
  dsimp [paperDelta]
  linarith

theorem characteristic_root {h : ℝ} (hh : 0 < h) :
    characteristic h (paperLambda h) = 0 := by
  have ht := paper_step (h := h)
  dsimp [characteristic]
  rw [paper_parameter hh]
  rw [Real.cosh_eq] at ht
  field_simp
  nlinarith

theorem characteristic_positive_root_unique {h lam : ℝ} (hh : 0 < h)
    (hlam : 0 < lam) (hroot : characteristic h lam = 0) : lam = paperLambda h := by
  have hcosh : Real.cosh (lam * h) = Real.cosh (paperDelta h) := by
    have hs := paper_step (h := h)
    dsimp [characteristic] at hroot
    have he : Real.exp (lam * h) + Real.exp (-(lam * h)) - 2 = h^2 / 2 := by
      have := (div_eq_iff (pow_ne_zero 2 hh.ne')).mp (show
        (Real.exp (lam * h) + Real.exp (-(lam * h)) - 2) / h^2 = 1 / 2 by linarith)
      linarith
    rw [Real.cosh_eq]
    linarith
  have heq : lam * h = paperDelta h := Real.cosh_strictMonoOn.injOn
    (show lam * h ∈ Set.Ici 0 from mul_nonneg hlam.le hh.le) (paper_delta_pos hh).le hcosh
  apply (eq_div_iff hh.ne').mpr
  exact heq

def paperFamily (z : ℝ → ℝ) : Family where
  delta := paperDelta
  lam := paperLambda
  midpoint := z
  delta_pos := fun _ => paper_delta_pos
  delta_le := fun _ => paper_delta_le
  parameter := fun _ => paper_parameter

end Pinning.Series.Section2
