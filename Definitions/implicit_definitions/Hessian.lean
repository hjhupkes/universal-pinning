import Pinning.PinningAudit
import Pinning.HessianAtEndLimits
import Pinning.RelativeAction

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice

/-
Manuscript, Section 5

The linear part of $\mathcal G(w;0)$ at $w=0$ is $Hw$, where
\[
 H=D_w\mathcal G(0;0)=-d\Delta_\Z+V''(u^*).
\]
Thus $H$ is the Hessian of $\renergy(\cdot;0)$ at the minimum.

The operator
$H_0=-d\Delta_\Z+\tfrac12 I$ satisfies
\[
 \langle H_0v,v\rangle
 =d\sum_{i\in\Z}(v_{i+1}-v_i)^2+\tfrac12\|v\|_2^2
\]
and is therefore invertible.

For $u,v\in K$, the recurrence $Hu=Hv=0$ implies that the discrete Wronskian is constant
\[
 W_i:=u_iv_{i+1}-u_{i+1}v_i=W_{i-1}.
\]
-/

theorem lattice_norm (x : LatticeL2) :
    ‖x‖^2 = ∑' i : ℤ, (x i)^2 := lattice_l2_norm_sq x

theorem shift_and_difference (x : LatticeL2) (i j : ℤ) :
    latticeShift j x i = x (i+j) ∧ latticeDifference x i = x (i+1)-x i :=
  ⟨rfl, rfl⟩

theorem balanced_hessian (d : ℝ) (u : ℤ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (x : LatticeL2) (i : ℤ) :
    balancedHessianOperator d u hu x i =
      -d * (x (i+1) - 2*x i + x (i-1)) + (3*(u i)^2 - 3*u i + 1/2)*x i := by
  rw [balanced_hessian_operator_apply]
  unfold linearizedLine f'
  ring

/-- With only the end limits, the same coordinate formula defines a
    bounded operator, even if the profile leaves the unit interval. -/
theorem hessian_with_end_limits {d : ℝ} (hd : 0 < d) {u : ℤ → ℝ}
    (hl : Tendsto u atBot (nhds 0)) (hr : Tendsto u atTop (nhds 1)) :
    ∃ H : LatticeL2 →L[ℝ] LatticeL2, ∀ x i,
      H x i = -d * (x (i+1) - 2*x i + x (i-1)) + (3*(u i)^2 - 3*u i + 1/2)*x i := by
  obtain ⟨H, hH, _⟩ := hessian_for_end_limits hd hl hr
  refine ⟨H, fun x i => ?_⟩
  rw [hH]
  unfold linearizedLine f'
  ring

theorem comparison_operator (d : ℝ) (x : LatticeL2) (i : ℤ) :
    balancedBaseOperator d x i = -d * (x (i+1) - 2*x i + x (i-1)) + x i/2 := by
  rw [balanced_base_operator_apply]
  ring

theorem discrete_wronskian (x y : ℤ → ℝ) (i : ℤ) :
    latticeWronskian x y i = x i * y (i+1) - x (i+1) * y i := rfl

#check_certificate Pinning.DefinitionChecks.lattice_norm
#check_certificate Pinning.DefinitionChecks.shift_and_difference
#check_certificate Pinning.DefinitionChecks.balanced_hessian
#check_certificate Pinning.DefinitionChecks.hessian_with_end_limits
#check_certificate Pinning.DefinitionChecks.comparison_operator
#check_certificate Pinning.DefinitionChecks.discrete_wronskian

end Pinning.DefinitionChecks
