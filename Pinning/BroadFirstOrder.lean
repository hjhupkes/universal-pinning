import Pinning.BroadRay
import Mathlib.Analysis.Calculus.Taylor

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem broadP_nonneg (b : ℝ) : 0 ≤ broadP b :=
  (Real.sqrt_nonneg _).trans (le_max_left _ _)

theorem broad_profile_log_velocity_lipschitz {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    LipschitzOnWith ⟨broadP b,broadP_nonneg b⟩
      (fun t => Real.log (broadVelocity b t)) Set.univ := by
  apply (convex_univ : Convex ℝ (Set.univ : Set ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun t => deriv (fun u => Real.log (broadVelocity b u)) t)
  · intro t _
    exact (((broad_profile_calculus hb₀ hbhalf t).2).log
      (broad_profile_range (s:=t) hb₀ hbhalf).2.2.ne').differentiableAt.hasDerivAt.hasDerivWithinAt
  · intro t _
    apply NNReal.coe_le_coe.mp
    exact broad_profile_log_velocity_bound hb₀ hbhalf

theorem broad_profile_velocity_transfer {b x y : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    broadVelocity b y ≤ Real.exp (broadP b*|y-x|)*broadVelocity b x := by
  have h := (broad_profile_log_velocity_lipschitz hb₀ hbhalf).dist_le_mul y
    (Set.mem_univ _) x (Set.mem_univ _)
  change |Real.log (broadVelocity b y)-Real.log (broadVelocity b x)| ≤ broadP b*|y-x| at h
  have hle := (le_abs_self _).trans h
  have hex := Real.exp_le_exp.mpr (show Real.log (broadVelocity b y) ≤
      Real.log (broadVelocity b x)+broadP b*|y-x| by linarith)
  rw [Real.exp_add,Real.exp_log (broad_profile_range (s:=x) hb₀ hbhalf).2.2,
    Real.exp_log (broad_profile_range (s:=y) hb₀ hbhalf).2.2] at hex
  simpa [mul_comm] using hex

theorem broad_profile_first_order_remainder {b x y : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    |broadProfile b y-(broadProfile b x+(y-x)*broadVelocity b x)| ≤
      broadP b*Real.exp (broadP b*|y-x|)*broadVelocity b x*|y-x|^2/2 := by
  by_cases hxy : x=y
  · subst y; simp
  have hf := (broad_profile_C2 hb₀ hbhalf).contDiffOn (s:=Set.uIcc x y)
  obtain ⟨z,hz,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) hxy hf
  have hd : iteratedDerivWithin 1 (broadProfile b) (Set.uIcc x y) x =
      deriv (broadProfile b) x := by
    simpa only [iteratedDeriv_one] using iteratedDerivWithin_eq_iteratedDeriv (n:=1)
      (uniqueDiffOn_uIcc hxy) ((broad_profile_C2 hb₀ hbhalf).contDiffAt.of_le (by norm_num))
      (by simp : x ∈ Set.uIcc x y)
  have ht : taylorWithinEval (broadProfile b) 1 (Set.uIcc x y) x y =
      broadProfile b x+(y-x)*broadVelocity b x := by
    rw [taylorWithinEval_succ _ 0,taylor_within_zero_eval,hd,
      (broad_profile_calculus hb₀ hbhalf x).1.deriv]
    norm_num [smul_eq_mul]
  rw [ht] at he
  have hdist := distance_from_endpoint (show z ∈ Set.uIcc x y from ⟨hz.1.le,hz.2.le⟩)
  have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist (broadP_nonneg b))
  have hvel := broad_profile_velocity_transfer (x:=x) (y:=z) hb₀ hbhalf
  have hvbound := hvel.trans (mul_le_mul_of_nonneg_right hex
    (broad_profile_range (s:=x) hb₀ hbhalf).2.2.le)
  have ha : iteratedDeriv 2 (broadProfile b) z = broadAcceleration b z := by
    rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    have hdφ : deriv (broadProfile b) = broadVelocity b :=
      funext (fun t => (broad_profile_calculus hb₀ hbhalf t).1.deriv)
    rw [hdφ,(broad_profile_calculus hb₀ hbhalf z).2.deriv]
  have hbnd := (broad_profile_relative_curvature (s:=z) hb₀ hbhalf).trans
    (mul_le_mul_of_nonneg_left hvbound (broadP_nonneg b))
  rw [he]
  norm_num [abs_mul,abs_div,abs_pow,ha]
  have h := mul_le_mul_of_nonneg_right hbnd (sq_nonneg (y-x))
  nlinarith [sq_abs (y-x)]

theorem broad_profile_first_order_unit_remainder {b x y : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hstep : |y-x| ≤ 1) :
    |broadProfile b y-(broadProfile b x+(y-x)*broadVelocity b x)| ≤
      broadP b*Real.exp (broadP b)*broadVelocity b x*(y-x)^2/2 := by
  have h := broad_profile_first_order_remainder (x:=x) (y:=y) hb₀ hbhalf
  rw [sq_abs] at h
  apply h.trans
  have hex := Real.exp_le_exp.mpr (show broadP b*|y-x| ≤ broadP b by
    nlinarith [broadP_nonneg b])
  have hcoef := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex (broadP_nonneg b))
    (broad_profile_range (s:=x) hb₀ hbhalf).2.2.le
  nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg (y-x))]

end
end Pinning.Lattice
