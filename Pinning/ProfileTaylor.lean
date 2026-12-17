import Pinning.ProfileDerivatives
import Pinning.Remainders
import Mathlib.Analysis.Calculus.Taylor

set_option autoImplicit false
open scoped ContDiff
namespace Pinning.Lattice
noncomputable section

theorem sampleK_nonneg {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) : 0 ≤ sampleK b := by
  have hm : 0 ≤ max ((1-b)^2/b) (b^2/(1-b)) :=
    (div_nonneg (sq_nonneg _) hb₀.le).trans (le_max_left _ _)
  dsimp [sampleK]; linarith

theorem sample_taylor_cubic_eval {b x y : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z) (hx : 0 ≤ x) (hxy : x ≠ y) :
    taylorWithinEval Z 3 (Set.uIcc x y) x y = Z x+(y-x)*deriv Z x+
      (y-x)^2*iteratedDeriv 2 Z x/2+(y-x)^3*iteratedDeriv 3 Z x/6 := by
  have hd (n : ℕ) : iteratedDerivWithin n Z (Set.uIcc x y) x=iteratedDeriv n Z x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
      ((sample_profile_smooth_at hb₀ hb₁ hZ hx).of_le (by simp)) (by simp)
  rw [taylorWithinEval_succ Z 2 (Set.uIcc x y) x y,
    taylorWithinEval_succ Z 1 (Set.uIcc x y) x y,
    taylorWithinEval_succ Z 0 (Set.uIcc x y) x y,taylor_within_zero_eval]
  norm_num [hd,iteratedDeriv_one,smul_eq_mul]
  ring

theorem sample_taylor_fourth_remainder {b x y : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Z y-(Z x+(y-x)*deriv Z x+(y-x)^2*iteratedDeriv 2 Z x/2+
      (y-x)^3*iteratedDeriv 3 Z x/6)| ≤
        sampleK b*Real.exp (sampleL b*|y-x|)*weight (Z x)*|y-x|^4/24 := by
  by_cases hxy : x=y
  · subst y; simp
  have hn : ∀ z ∈ Set.uIcc x y, 0 ≤ z := by
    intro z hz
    exact (le_min hx hy).trans hz.1
  have hf : ContDiffOn ℝ (3+1:ℕ) Z (Set.uIcc x y) :=
    fun z hz => (sample_profile_smooth_at hb₀ hb₁ hZ (hn z hz)).contDiffWithinAt.of_le (by simp)
  obtain ⟨z,hz,heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=3) hxy hf
  rw [sample_taylor_cubic_eval hb₀ hb₁ hZ hx hxy] at heq
  have hzc : z ∈ Set.uIcc x y := ⟨hz.1.le,hz.2.le⟩
  have hdist : |z-x| ≤ |y-x| := by
    rcases le_total x y with h | h
    · rw [Set.uIcc_of_le h] at hzc
      rw [abs_of_nonneg (sub_nonneg.mpr hzc.1),abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hzc.2]
    · rw [Set.uIcc_of_ge h] at hzc
      rw [abs_of_nonpos (sub_nonpos.mpr hzc.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hzc.1]
  have hweight := sample_profile_weight_transfer hb₀ hb₁ hZ hx (hn z hzc)
  have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist (sampleL_nonneg hb₀ hb₁))
  have hxr := (sample_profile_calculus hb₀ hb₁ hZ x hx).1
  have hw := weight_nonneg hxr.1.le hxr.2.le
  have hweight' := hweight.trans (mul_le_mul_of_nonneg_right hex hw)
  have hbnd := (sample_fourth_derivative_bound hb₀ hb₁ hZ (hn z hzc)).trans
    (mul_le_mul_of_nonneg_left hweight' (sampleK_nonneg hb₀ hb₁))
  rw [heq]
  norm_num [abs_div,abs_mul,abs_pow]
  nlinarith [mul_le_mul_of_nonneg_right hbnd (pow_nonneg (abs_nonneg (y-x)) 4)]

theorem sample_centered_remainder {b x s : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z)
    (hs : 0 < s) (hx : s ≤ x) :
    |(Z (x-s)-2*Z x+Z (x+s))/s^2-iteratedDeriv 2 Z x| ≤
      sampleK b*Real.exp (sampleL b*s)*weight (Z x)*s^2/12 := by
  have hx₀ : 0 ≤ x := hs.le.trans hx
  have hm := sample_taylor_fourth_remainder hb₀ hb₁ hZ hx₀ (show 0 ≤ x-s by linarith)
  have hp := sample_taylor_fourth_remainder hb₀ hb₁ hZ hx₀ (show 0 ≤ x+s by linarith)
  have hem : (x-s)-x = -s := by ring
  have hep : (x+s)-x = s := by ring
  rw [hem,abs_neg,abs_of_pos hs] at hm
  rw [hep,abs_of_pos hs] at hp
  apply centered_fourth_remainder (p:=deriv Z x) (p₃:=iteratedDeriv 3 Z x) hs
  · convert hm using 1 <;> congr 1 <;> ring
  · exact hp

end
end Pinning.Lattice
