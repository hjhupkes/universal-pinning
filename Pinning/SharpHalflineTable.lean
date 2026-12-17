import Pinning.SharpUniformConstants
import Pinning.SharpPlateau
import Pinning.NumericalBounds

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem sharp_halfline_scale_rows :
    (41/20:ℝ) < scaleRatio (9/25) ∧
    (401/200:ℝ) < scaleRatio (93/250) ∧
    (2001/1000:ℝ) < scaleRatio (373/1000) ∧
    (10001/5000:ℝ) < scaleRatio (3731/10000) := by
  have h (b r : ℝ) (hb0 : 0 < b) (hb1 : b < 1/2) (hr : 0 ≤ r)
      (hs : r^2 < 1+(1-2*b)/(b^3*(2-b))) : r < scaleRatio b := by
    have he := ratio_squared hb0 hb1
    have hp := scaleRatio_pos hb0 hb1
    nlinarith
  refine ⟨?_,?_,?_,?_⟩ <;> apply h <;> norm_num

theorem certified_sharp_half_lines :
    (∀ a d : ℝ, 0 < a → a ≤ 71/200 → 100 ≤ d → ∀ N, IncomingInvasion a d N) ∧
    (∀ a d : ℝ, 0 < a → a ≤ 37/100 → 180 ≤ d → ∀ N, IncomingInvasion a d N) ∧
    (∀ a d : ℝ, 0 < a → a ≤ 149/400 → 800 ≤ d → ∀ N, IncomingInvasion a d N) ∧
    (∀ a d : ℝ, 0 < a → a ≤ 373/1000 → 3500 ≤ d → ∀ N, IncomingInvasion a d N) := by
  have hrow (alpha b r D nu : ℝ) (ha : 0 < alpha) (hab : alpha < b)
      (hb0 : 33/100 ≤ b) (hb1 : b ≤ 3731/10000) (hr : 2 < r) (hrR : r < scaleRatio b)
      (hD : 0 < D) (hnu : 0 < nu)
      (hm : nu ≤ rayMargin alpha b r D ∧ nu ≤ hubMargin alpha b r D) :
      ∀ a d : ℝ, 0 < a → a ≤ alpha → D ≤ d → ∀ N, IncomingInvasion a d N := by
    apply sharp_diffusion_halfline_invades ha hab (show b < 1/2 by linarith)
      (by norm_num : (0:ℝ) < 11/10) (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num : (0:ℝ) ≤ 2/5)
      (sharp_uniform_profile_constants hb0 hb1) hr hrR hD hnu
    exact hm
  have hs := sharp_halfline_scale_rows
  have hm := propagation_halfline_rows
  refine ⟨?_,?_,?_,?_⟩
  · exact hrow (71/200) (9/25) (41/20) 100 (1/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hs.1 (by norm_num) (by norm_num) hm.1
  · exact hrow (37/100) (93/250) (401/200) 180 (1/10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hs.2.1 (by norm_num) (by norm_num) hm.2.1
  · exact hrow (149/400) (373/1000) (2001/1000) 800 (1/10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hs.2.2.1 (by norm_num) (by norm_num) hm.2.2.1
  · exact hrow (373/1000) (3731/10000) (10001/5000) 3500 (1/100000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hs.2.2.2 (by norm_num) (by norm_num) hm.2.2.2

end
end Pinning.Lattice
