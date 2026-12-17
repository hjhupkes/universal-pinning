import Pinning.Profiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
open scoped ContDiff
namespace Pinning.Lattice
noncomputable section

def tailA (p : ℝ) := (1+p)/(3*p)
def tailB (p : ℝ) := (2-p)/(3*p)
def tailE (p : ℝ) := Real.sqrt ((2-p)/6)/p
def tailW (p x : ℝ) := tailA p + tailB p*Real.cosh (Real.sqrt p*x) +
  tailE p*Real.sinh (Real.sqrt p*x)
def tailW₁ (p x : ℝ) := Real.sqrt p*(tailB p*Real.sinh (Real.sqrt p*x) +
  tailE p*Real.cosh (Real.sqrt p*x))
def cubicTail (p x : ℝ) := (tailW p x)⁻¹
def cubicTailSlope (p x : ℝ) := -tailW₁ p x/(tailW p x)^2

theorem tail_coefficients {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 < tailA p ∧ 0 < tailB p ∧ 0 < tailE p ∧
      tailA p+tailB p=1/p ∧ p*((tailA p)^2-(tailB p)^2+(tailE p)^2)=1/2 := by
  have hspos : 0 < (2-p)/6 := by linarith
  have htwo : 0 < 2-p := by linarith
  have hs := Real.sq_sqrt hspos.le
  refine ⟨by unfold tailA; positivity, by unfold tailB; positivity,
    by unfold tailE; positivity, ?_, ?_⟩
  · unfold tailA tailB; field_simp; ring
  · unfold tailA tailB tailE
    field_simp
    nlinarith

theorem tailW_hasDerivAt (p x : ℝ) : HasDerivAt (tailW p) (tailW₁ p x) x := by
  have hc := (Real.hasDerivAt_cosh (Real.sqrt p*x)).comp x
    ((hasDerivAt_id x).const_mul (Real.sqrt p))
  have hs := (Real.hasDerivAt_sinh (Real.sqrt p*x)).comp x
    ((hasDerivAt_id x).const_mul (Real.sqrt p))
  convert ((hc.const_mul (tailB p)).const_add (tailA p)).add
    (hs.const_mul (tailE p)) using 1 <;> (try funext t) <;>
      (try dsimp [tailW,tailW₁,id]) <;> ring

theorem tailW₁_hasDerivAt {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    HasDerivAt (tailW₁ p) (p*(tailW p x-tailA p)) x := by
  have hc := (Real.hasDerivAt_cosh (Real.sqrt p*x)).comp x
    ((hasDerivAt_id x).const_mul (Real.sqrt p))
  have hs := (Real.hasDerivAt_sinh (Real.sqrt p*x)).comp x
    ((hasDerivAt_id x).const_mul (Real.sqrt p))
  convert ((hs.const_mul (tailB p)).add (hc.const_mul (tailE p))).const_mul
    (Real.sqrt p) using 1
  · rfl
  · dsimp [tailW,tailW₁]
    have hsq := Real.sq_sqrt hp
    linear_combination -(tailB p*Real.cosh (Real.sqrt p*x)+
      tailE p*Real.sinh (Real.sqrt p*x))*hsq

theorem tailW_bounds {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hx : 0 ≤ x) :
    1/p ≤ tailW p x ∧ 0 < tailW₁ p x := by
  obtain ⟨hA,hB,hE,hzero,_⟩ := tail_coefficients hp₀ hp₁
  have hs : 0 ≤ Real.sinh (Real.sqrt p*x) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hc := Real.one_le_cosh (Real.sqrt p*x)
  have hBc := mul_le_mul_of_nonneg_left hc hB.le
  have hEs := mul_nonneg hE.le hs
  constructor
  · dsimp [tailW]; linarith
  · unfold tailW₁
    exact mul_pos (Real.sqrt_pos.mpr hp₀)
      (add_pos_of_nonneg_of_pos (mul_nonneg hB.le hs)
        (mul_pos hE (Real.cosh_pos _)))

theorem tailW_energy {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (x : ℝ) :
    (tailW₁ p x)^2=p*(tailW p x)^2-(2/3)*(1+p)*tailW p x+1/2 := by
  have hcoeff := (tail_coefficients hp₀ hp₁).2.2.2.2
  have hs := Real.sq_sqrt hp₀.le
  have hid : (tailW₁ p x)^2-p*(tailW p x)^2+2*p*tailA p*tailW p x =
      p*((tailA p)^2+((tailE p)^2-(tailB p)^2)*
        ((Real.cosh (Real.sqrt p*x))^2-(Real.sinh (Real.sqrt p*x))^2)) := by
    dsimp [tailW₁,tailW]
    rw [mul_pow,hs]
    ring
  rw [Real.cosh_sq_sub_sinh_sq] at hid
  have hA : 2*p*tailA p=(2/3)*(1+p) := by
    unfold tailA; field_simp <;> ring
  rw [hA] at hid
  nlinarith

theorem cubicTail_initial {p : ℝ} (hp : 0 < p) : cubicTail p 0=p := by
  have hab : tailA p+tailB p=1/p := by unfold tailA tailB; field_simp; ring
  simp [cubicTail,tailW,hab]

theorem cubicTail_bounds {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hx : 0 ≤ x) :
    0 < cubicTail p x ∧ cubicTail p x ≤ p ∧ cubicTailSlope p x < 0 := by
  have hw := tailW_bounds hp₀ hp₁ hx
  have hwpos : 0 < tailW p x := (one_div_pos.mpr hp₀).trans_le hw.1
  refine ⟨inv_pos.mpr hwpos, ?_, ?_⟩
  · change (tailW p x)⁻¹ ≤ p
    have := inv_le_inv₀ hwpos (one_div_pos.mpr hp₀)
    simpa using this.mpr hw.1
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos hw.2) (sq_pos_of_pos hwpos)

theorem cubicTail_hasDerivAt {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hx : 0 ≤ x) :
    HasDerivAt (cubicTail p) (cubicTailSlope p x) x := by
  have hwpos : 0 < tailW p x := (one_div_pos.mpr hp₀).trans_le (tailW_bounds hp₀ hp₁ hx).1
  convert (tailW_hasDerivAt p x).inv hwpos.ne' using 1
  · rfl
  · rfl

theorem cubicTailSlope_hasDerivAt {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hx : 0 ≤ x) :
    HasDerivAt (cubicTailSlope p) (-f p (cubicTail p x)) x := by
  have hwpos : 0 < tailW p x := (one_div_pos.mpr hp₀).trans_le (tailW_bounds hp₀ hp₁ hx).1
  have hd := ((tailW₁_hasDerivAt hp₀.le x).neg).div
    ((tailW_hasDerivAt p x).pow 2) (pow_ne_zero 2 hwpos.ne')
  convert hd using 1
  · rfl
  dsimp [cubicTail,f]
  have he := tailW_energy hp₀ hp₁ x
  have hA : p*tailA p=(1+p)/3 := by unfold tailA; field_simp <;> ring
  simp only [mul_sub,hA]
  field_simp [hwpos.ne']
  linear_combination -6*he

theorem cubicTail_contDiffOn {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ContDiffOn ℝ ∞ (cubicTail p) (Set.Ici 0) := by
  have hW : ContDiff ℝ ∞ (tailW p) := by
    unfold tailW
    exact ((contDiff_const.add (contDiff_const.mul
      (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)))).add
      (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))))
  exact hW.contDiffOn.inv (fun x hx =>
    ne_of_gt ((one_div_pos.mpr hp₀).trans_le (tailW_bounds hp₀ hp₁ hx).1))

end
end Pinning.Lattice
