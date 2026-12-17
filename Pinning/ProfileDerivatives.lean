import Pinning.WeightedProfiles
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
open scoped ContDiff
namespace Pinning.Lattice
noncomputable section

theorem sample_profile_smooth_at {b x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) :
    ContDiffAt ℝ ∞ Z x := by
  have hT {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) : ContDiffAt ℝ ∞ (cubicTail p) x := by
    have hW : ContDiff ℝ ∞ (tailW p) := by
      unfold tailW
      exact (contDiff_const.add (contDiff_const.mul
        (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)))).add
        (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))
    exact hW.contDiffAt.inv
      (ne_of_gt ((one_div_pos.mpr hp₀).trans_le (tailW_bounds hp₀ hp₁ hx).1))
  rcases hZ with rfl | rfl
  · exact hT hb₀ hb₁
  · exact contDiffAt_const.sub (hT (by linarith) (by linarith))

theorem sample_profile_smooth_on {b : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) :
    ContDiffOn ℝ ∞ Z (Set.Ici 0) :=
  fun x hx => (sample_profile_smooth_at hb₀ hb₁ hZ hx).contDiffWithinAt

theorem sample_iterated_smooth_at {b x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) (n : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv n Z) x := by
  induction n with
  | zero => simpa using sample_profile_smooth_at hb₀ hb₁ hZ hx
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

theorem deriv_eq_of_eqOn_halfline {F G : ℝ → ℝ} {x g : ℝ}
    (hx : 0 ≤ x) (heq : Set.EqOn F G (Set.Ici 0))
    (hF : DifferentiableAt ℝ F x) (hG : HasDerivAt G g x) : deriv F x=g := by
  exact (uniqueDiffOn_Ici (0:ℝ) x hx).eq_deriv (Set.Ici 0)
    hF.hasDerivAt.hasDerivWithinAt
    (hG.hasDerivWithinAt.congr_of_mem (fun t ht => heq ht) hx)

theorem sample_second_derivative {b x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) :
    iteratedDeriv 2 Z x = -f b (Z x) := by
  rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
  exact (sample_profile_calculus hb₀ hb₁ hZ x hx).2.2.deriv

theorem sample_third_derivative {b x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) :
    iteratedDeriv 3 Z x = -f' b (Z x)*deriv Z x := by
  rw [show (3:ℕ)=2+1 from rfl,iteratedDeriv_succ]
  have hd := ((derivative_f b (Z x)).comp x
    (sample_profile_calculus hb₀ hb₁ hZ x hx).2.1).neg
  apply deriv_eq_of_eqOn_halfline hx (fun t ht => sample_second_derivative hb₀ hb₁ hZ ht)
    ((sample_iterated_smooth_at hb₀ hb₁ hZ hx 2).differentiableAt (by simp))
  convert hd using 1 <;> (try funext t) <;> (try dsimp [Function.comp]) <;> ring

theorem sample_fourth_derivative {b x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) :
    iteratedDeriv 4 Z x = -f'' b (Z x)*(deriv Z x)^2+f' b (Z x)*f b (Z x) := by
  rw [show (4:ℕ)=3+1 from rfl,iteratedDeriv_succ]
  have hcalc := sample_profile_calculus hb₀ hb₁ hZ x hx
  have hd := (((derivative_f' b (Z x)).comp x hcalc.2.1).neg).mul hcalc.2.2
  apply deriv_eq_of_eqOn_halfline hx (fun t ht => sample_third_derivative hb₀ hb₁ hZ ht)
    ((sample_iterated_smooth_at hb₀ hb₁ hZ hx 3).differentiableAt (by simp))
  convert hd using 1 <;> (try funext t) <;> (try dsimp [Function.comp]) <;> ring

theorem low_squared_weighted_slope {b u v : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1)
    (hu₀ : 0 ≤ u) (hu : u ≤ b) (hv : |v| ≤ Real.sqrt b*u) :
    v^2 ≤ (b^2/(1-b))*weight u := by
  have hs := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hb₀.le] at hs
  apply hs.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < 1-b by linarith)).mpr
  have hp := mul_nonneg (mul_nonneg hb₀.le hu₀) (sub_nonneg.mpr hu)
  dsimp [weight]; nlinarith

theorem high_squared_weighted_slope {b u v : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1)
    (hu : b ≤ u) (hu₁ : u ≤ 1) (hv : |v| ≤ Real.sqrt (1-b)*(1-u)) :
    v^2 ≤ ((1-b)^2/b)*weight u := by
  have hs := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (show 0 ≤ 1-b by linarith)] at hs
  apply hs.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hb₀).mpr
  have hp := mul_nonneg (mul_nonneg (show 0 ≤ 1-b by linarith)
    (sub_nonneg.mpr hu₁)) (sub_nonneg.mpr hu)
  dsimp [weight]; nlinarith

theorem sample_squared_weighted_slope {b x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) :
    (deriv Z x)^2 ≤ max ((1-b)^2/b) (b^2/(1-b))*weight (Z x) := by
  have hr := (sample_profile_calculus hb₀ hb₁ hZ x hx).1
  have hw := weight_nonneg hr.1.le hr.2.le
  rcases hZ with rfl | rfl
  · have hY := cubicTail_bounds hb₀ hb₁ hx
    exact (low_squared_weighted_slope hb₀ hb₁ hY.1.le hY.2.1
      (continuum_profile_slope_bounds hb₀ hb₁ hx).1).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)
  · have hX := cubicTail_bounds (show 0 < 1-b by linarith) (show 1-b < 1 by linarith) hx
    have hu : b ≤ continuumHigh b x := by dsimp [continuumHigh]; linarith [hX.2.1]
    exact (high_squared_weighted_slope hb₀ hb₁ hu hr.2.le
      (continuum_profile_slope_bounds hb₀ hb₁ hx).2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)

theorem sample_fourth_derivative_bound {b x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) :
    |iteratedDeriv 4 Z x| ≤ sampleK b*weight (Z x) := by
  rw [sample_fourth_derivative hb₀ hb₁ hZ hx]
  have hr := (sample_profile_calculus hb₀ hb₁ hZ x hx).1
  have hf := derivative_bounds hb₀.le hb₁.le hr.1.le hr.2.le
  have hreact := reaction_bound hb₀.le hb₁.le hr.1.le hr.2.le
  have hs := sample_squared_weighted_slope hb₀ hb₁ hZ hx
  have hfirst : |-f'' b (Z x)*(deriv Z x)^2| ≤ 4*(deriv Z x)^2 := by
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (deriv Z x))]
    exact mul_le_mul_of_nonneg_right hf.2 (sq_nonneg _)
  have hsecond : |f' b (Z x)*f b (Z x)| ≤ weight (Z x) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hf.1 (abs_nonneg _)).trans
      (by simpa using hreact)
  have htri := (abs_add_le (-f'' b (Z x)*(deriv Z x)^2)
    (f' b (Z x)*f b (Z x))).trans (add_le_add hfirst hsecond)
  dsimp [sampleK]; nlinarith

end
end Pinning.Lattice
