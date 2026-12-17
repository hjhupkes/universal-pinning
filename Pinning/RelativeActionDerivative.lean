import Pinning.RelativeCoordinateVariation

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem relative_action_background_analytic (d b : ℝ) (B : RelativeActionBackground)
    (v : LatticeL2) : AnalyticAt ℝ (relativeAction d b B.profile) v := by
  have hp : AnalyticAt ℝ (fun x : LatticeL2 => (x,b)) v := analyticAt_id.prod analyticAt_const
  have ha := AnalyticAt.comp (f:=fun x : LatticeL2 => (x,b))
    (relative_action_polynomial_analytic d B (v,b)) hp
  have he : relativeAction d b B.profile=(fun x => relativeActionPolynomial d B x b) := by
    funext x
    exact relative_action_polynomial_identity d b B x
  rw [he]
  exact ha

/-- The derivative of the original convergent infinite series, as a
    continuous linear functional on the whole l2 space. -/
theorem relative_action_hasFDerivAt (d b : ℝ) (B : RelativeActionBackground)
    (v : LatticeL2) :
    HasFDerivAt (relativeAction d b B.profile) (innerSL ℝ (relativeGradient d B v b)) v := by
  classical
  let D := fderiv ℝ (relativeAction d b B.profile) v
  have hd : HasFDerivAt (relativeAction d b B.profile) D v :=
    (relative_action_background_analytic d b B v).differentiableAt.hasFDerivAt
  have he : D=innerSL ℝ (relativeGradient d B v b) := by
    apply lp.ext_continuousLinearMap (by norm_num : (2:ENNReal)≠⊤)
    intro k
    apply ContinuousLinearMap.ext
    intro t
    have hpath : HasDerivAt (fun t : ℝ => v+lp.single 2 k t) (lp.single 2 k 1) 0 := by
      simpa only [lp.singleContinuousLinearMap_apply] using
        ((lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℝ) 2 k).hasDerivAt.const_add v)
    have hc := hd.comp_hasDerivAt_of_eq 0 hpath (by simp)
    have hu := hc.unique (relative_action_coordinate_derivative d b B v k)
    change D (lp.single 2 k t)=inner ℝ (relativeGradient d B v b) (lp.single 2 k t)
    rw [lp.inner_single_right,Real.inner_apply]
    have ht : lp.single 2 k t=t • (lp.single 2 k (1:ℝ) : LatticeL2) := by
      simpa only [smul_eq_mul,mul_one] using lp.single_smul (E:=fun _ : ℤ => ℝ) 2 k t (1:ℝ)
    rw [ht,map_smul,hu]
    exact mul_comm _ _
  rw [he] at hd
  exact hd

/-- Vanishing of the actual Frechet derivative is equivalent to all
    stationary lattice equations, without a range restriction on the perturbation. -/
theorem relative_action_critical_iff (d b : ℝ) (B : RelativeActionBackground)
    (v : LatticeL2) :
    fderiv ℝ (relativeAction d b B.profile) v=0 ↔
      ∀ k, lineResidual b d (fun j => B.profile j+v j) k=0 := by
  rw [(relative_action_hasFDerivAt d b B v).fderiv]
  constructor
  · intro h k
    have hh := congrArg (fun D : LatticeL2 →L[ℝ] ℝ => D (lp.single 2 k 1)) h
    change inner ℝ (relativeGradient d B v b) (lp.single 2 k 1)=0 at hh
    rw [lp.inner_single_right,Real.inner_apply,relative_gradient_apply] at hh
    linarith
  · intro h
    have hg : relativeGradient d B v b=0 := by
      apply Subtype.ext
      funext k
      rw [relative_gradient_apply,h k]
      simp
    rw [hg]
    simp

end
end Pinning.Lattice
