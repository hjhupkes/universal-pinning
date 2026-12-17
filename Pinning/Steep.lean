import Pinning.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def steepPoly (a d A u : ℝ) := -u^3+(1+a)*u^2-(a+3*d)*u+d*A

theorem steepPoly_is_residual (a d A u : ℝ) :
    steepPoly a d A u = f a u+d*(A-3*u) := by
  unfold steepPoly f
  ring

/-- The complete scalar condition used by the closed wedge, not a sampled grid. -/
theorem steep_wedge_scalar {a d : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1/4)
    (hd₀ : 0 < d) (hdlo : a^2/(12*(1/4-a)) < d)
    (hdhi : d < (3/8)*(1/4-a)) :
    ∀ u : ℝ, 0 ≤ u → u ≤ 3/4 → 0 < steepPoly a d (3/4) u := by
  have hden : 0 < 12*(1/4-a) := by linarith
  have hlo := (div_lt_iff₀ hden).mp hdlo
  intro u hu₀ hu₁
  rw [steepPoly_is_residual]
  by_cases hua : u ≤ a
  · have h₁ : 0 ≤ u*(a-u) := mul_nonneg hu₀ (by linarith)
    have h₂ := mul_nonneg h₁ hu₀
    have h₃ := mul_nonneg hd₀.le (show 0 ≤ a-u by linarith)
    have hq : u*(a-u) ≤ a^2/4 := by nlinarith [sq_nonneg (u-a/2)]
    unfold f
    nlinarith
  · have hau : a < u := lt_of_not_ge hua
    by_cases huq : u < 1/4
    · have hf : 0 < f a u := f_pos (lt_trans ha₀ hau) (by linarith) hau
      have hd := mul_pos hd₀ (show 0 < 3/4-3*u by linarith)
      linarith
    · have hl : 1/4 ≤ u := le_of_not_gt huq
      have hfactor := mul_nonneg (show 0 ≤ u-1/4 by linarith)
        (show 0 ≤ 3/4+a-u by linarith)
      have hprod : (3/4)*(1/4-a) ≤ (1-u)*(u-a) := by nlinarith
      have hf := mul_le_mul_of_nonneg_left hprod hu₀
      have hdiff := mul_nonneg hd₀.le (show 0 ≤ 3/4-u by linarith)
      have hpositive := mul_pos (show 0 < u by linarith)
        (show 0 < (3/4)*(1/4-a)-2*d by linarith)
      unfold f
      nlinarith

theorem steep_corner_restriction {a : ℝ} (ha₀ : 0 < a)
    (ha : a < 3/(4*(3+Real.sqrt 2))) : a < 1/4 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < 4*(3+Real.sqrt 2) := by positivity
  have h := (lt_div_iff₀ hden).mp ha
  have hp := mul_pos ha₀ hs
  nlinarith

theorem steep_wedge_nonempty {a : ℝ} (ha₀ : 0 < a)
    (ha : a < 3/(4*(3+Real.sqrt 2))) :
    a^2/(12*(1/4-a)) < (3/8)*(1/4-a) := by
  have hasmall := steep_corner_restriction ha₀ ha
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hden : 0 < 4*(3+Real.sqrt 2) := by positivity
  have h := (lt_div_iff₀ hden).mp ha
  have hgap : 0 < 3*(1/4-a)-Real.sqrt 2*a := by nlinarith
  have hsum : 0 < 3*(1/4-a)+Real.sqrt 2*a := by positivity
  have hp := mul_pos hgap hsum
  rw [div_lt_iff₀ (show 0 < 12*(1/4-a) by linarith)]
  nlinarith

theorem steep_example_bounds :
    (1/10:ℝ)^2/(12*(1/4-1/10))=1/180 ∧ (3/8:ℝ)*(1/4-1/10)=9/160 := by
  norm_num

theorem steep_speed_coefficient {eta ell A : ℝ} (hell : ell ≠ 0) (hA : A ≠ 0) :
    (eta*ell/(3*A))*(3*A/(2*ell)) = eta/2 := by
  field_simp

end
end Pinning.Lattice
