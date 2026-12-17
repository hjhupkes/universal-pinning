import Pinning.BroadLogVelocity
import Pinning.Remainders

set_option autoImplicit false
open scoped ContDiff
namespace Pinning.Lattice
noncomputable section

def broadJump (b : ℝ) := f' b b*broadSlope b b*(1-(scaleRatio b)⁻¹^2)
def correctedBroad (b : ℝ) := joinZero (broadLeft b)
  (fun s => broadRight b s-broadJump b*s^3/6)
def correctedBroadV (b : ℝ) := joinZero (broadLeftV b)
  (fun s => broadRightV b s-broadJump b*s^2/2)
def correctedBroadA (b : ℝ) := joinZero (broadLeftA b)
  (fun s => broadRightA b s-broadJump b*s)
def correctedBroadT (b : ℝ) := joinZero
  (fun s => -f' b (broadLeft b s)*broadLeftV b s)
  (fun s => (-f' b (broadRight b s)*broadRightV b s)/(scaleRatio b)^2-broadJump b)

theorem broad_jump_matching {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    0 < broadJump b ∧
      -f' b (broadLeft b 0)*broadLeftV b 0 =
        (-f' b (broadRight b 0)*broadRightV b 0)/(scaleRatio b)^2-broadJump b := by
  have h := broad_profile_actual_jump hb₀ hbhalf
  have hm := broad_matching hb₀ hbhalf
  have hv : broadVelocity b 0 = broadLeftV b 0 := by simp [broadVelocity,joinZero]
  refine ⟨h.2,?_⟩
  rw [hm.1,hm.2.1,← hm.2.2.1,← hv]
  change _ = _-f' b b*broadSlope b b*(1-(scaleRatio b)⁻¹^2)
  linarith [h.1]

theorem corrected_broad_identity (b s : ℝ) :
    correctedBroad b s = broadProfile b s-broadJump b*jumpCubic s := by
  by_cases hs : s ≤ 0
  · simp [correctedBroad,broadProfile,joinZero,hs,jumpCubic,max_eq_left hs]
  · simp [correctedBroad,broadProfile,joinZero,hs,jumpCubic,max_eq_right (le_of_not_ge hs)]
    ring

theorem broad_branch_acceleration_derivatives {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    (∀ s, s ≤ 0 → HasDerivAt (broadLeftA b)
      (-f' b (broadLeft b s)*broadLeftV b s) s) ∧
    (∀ s, 0 ≤ s → HasDerivAt (broadRightA b)
      ((-f' b (broadRight b s)*broadRightV b s)/(scaleRatio b)^2) s) := by
  have hc := broad_branch_calculus hb₀ hbhalf
  constructor
  · intro s hs
    convert ((derivative_f b (broadLeft b s)).comp s (hc.1 s hs).1).neg using 1 <;>
      (try funext t) <;> (try dsimp [Function.comp,broadLeftA]) <;> ring
  · intro s hs
    convert (((derivative_f b (broadRight b s)).comp s (hc.2 s hs).1).neg).div_const
      ((scaleRatio b)^2) using 1 <;>
      (try funext t) <;> (try dsimp [Function.comp,broadRightA]) <;> ring

theorem corrected_broad_calculus {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) (s : ℝ) :
    HasDerivAt (correctedBroad b) (correctedBroadV b s) s ∧
      HasDerivAt (correctedBroadV b) (correctedBroadA b s) s ∧
      HasDerivAt (correctedBroadA b) (correctedBroadT b s) s := by
  have hc := broad_branch_calculus hb₀ hbhalf
  have ha := broad_branch_acceleration_derivatives hb₀ hbhalf
  have hm := broad_matching hb₀ hbhalf
  have hj := (broad_jump_matching hb₀ hbhalf).2
  have hR₀ (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun u => broadRight b u-broadJump b*u^3/6)
        (broadRightV b t-broadJump b*t^2/2) t := by
    convert (hc.2 t ht).1.sub (((hasDerivAt_id t).pow 3).const_mul (broadJump b) |>.div_const 6)
      using 1 <;> (try funext u) <;> (try dsimp [id]) <;> ring
  have hR₁ (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun u => broadRightV b u-broadJump b*u^2/2)
        (broadRightA b t-broadJump b*t) t := by
    convert (hc.2 t ht).2.sub (((hasDerivAt_id t).pow 2).const_mul (broadJump b) |>.div_const 2)
      using 1 <;> (try funext u) <;> (try dsimp [id]) <;> ring
  have hR₂ (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun u => broadRightA b u-broadJump b*u)
        ((-f' b (broadRight b t)*broadRightV b t)/(scaleRatio b)^2-broadJump b) t := by
    convert (ha.2 t ht).sub ((hasDerivAt_id t).const_mul (broadJump b)) using 1 <;>
      (try funext u) <;> (try dsimp [id]) <;> ring
  refine ⟨?_,?_,?_⟩
  · exact joinZero_hasDerivAt (fun t ht => (hc.1 t ht).1) hR₀
      (by simpa using hm.1.trans hm.2.1.symm) (by simpa using hm.2.2.1) s
  · exact joinZero_hasDerivAt (fun t ht => (hc.1 t ht).2) hR₁
      (by simpa using hm.2.2.1) (by simp [hm.2.2.2.1,hm.2.2.2.2]) s
  · exact joinZero_hasDerivAt (fun t ht => ha.1 t ht) hR₂
      (by simp [hm.2.2.2.1,hm.2.2.2.2]) hj s

theorem corrected_broad_third_continuous {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Continuous (correctedBroadT b) := by
  have hc := broad_branch_calculus hb₀ hbhalf
  apply joinZero_continuous
  · intro s hs
    have h := hc.1 s hs
    exact ((((derivative_f' b (broadLeft b s)).continuousAt.comp h.1.continuousAt).neg).mul
      h.2.continuousAt).continuousWithinAt
  · intro s hs
    have h := hc.2 s hs
    exact (((((derivative_f' b (broadRight b s)).continuousAt.comp h.1.continuousAt).neg).mul
      h.2.continuousAt).div_const ((scaleRatio b)^2) |>.sub continuousAt_const).continuousWithinAt
  · exact (broad_jump_matching hb₀ hbhalf).2

theorem derivative_chain_C3 {F V A T : ℝ → ℝ}
    (hF : ∀ s, HasDerivAt F (V s) s) (hV : ∀ s, HasDerivAt V (A s) s)
    (hA : ∀ s, HasDerivAt A (T s) s) (hT : Continuous T) : ContDiff ℝ 3 F := by
  have hdF : deriv F = V := funext (fun s => (hF s).deriv)
  have hdV : deriv V = A := funext (fun s => (hV s).deriv)
  have hdA : deriv A = T := funext (fun s => (hA s).deriv)
  have hA₁ : ContDiff ℝ 1 A := contDiff_one_iff_deriv.mpr
    ⟨fun s => (hA s).differentiableAt,by rw [hdA]; exact hT⟩
  have hV₂ : ContDiff ℝ 2 V := by
    change ContDiff ℝ (1+1) V
    exact contDiff_succ_iff_deriv.mpr ⟨fun s => (hV s).differentiableAt,by simp,
      by rw [hdV]; exact hA₁⟩
  change ContDiff ℝ (2+1) F
  exact contDiff_succ_iff_deriv.mpr ⟨fun s => (hF s).differentiableAt,by simp,
    by rw [hdF]; exact hV₂⟩

theorem corrected_broad_C3 {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    ContDiff ℝ 3 (correctedBroad b) := by
  have hc := corrected_broad_calculus hb₀ hbhalf
  exact derivative_chain_C3 (fun s => (hc s).1) (fun s => (hc s).2.1)
    (fun s => (hc s).2.2) (corrected_broad_third_continuous hb₀ hbhalf)

theorem corrected_broad_iterated {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    iteratedDeriv 1 (correctedBroad b) = correctedBroadV b ∧
      iteratedDeriv 2 (correctedBroad b) = correctedBroadA b ∧
      iteratedDeriv 3 (correctedBroad b) = correctedBroadT b := by
  have hc := corrected_broad_calculus hb₀ hbhalf
  have h₁ : deriv (correctedBroad b) = correctedBroadV b := funext (fun s => (hc s).1.deriv)
  have h₂ : deriv (correctedBroadV b) = correctedBroadA b := funext (fun s => (hc s).2.1.deriv)
  have h₃ : deriv (correctedBroadA b) = correctedBroadT b := funext (fun s => (hc s).2.2.deriv)
  simp only [show (3:ℕ)=2+1 from rfl,show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,
    iteratedDeriv_zero,h₁,h₂,h₃,and_self]

end
end Pinning.Lattice
