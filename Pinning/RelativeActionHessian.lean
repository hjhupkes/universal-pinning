import Pinning.RelativeActionDerivative
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem lattice_square_hasFDerivAt_zero :
    HasFDerivAt (fun v : LatticeL2 => latticeProduct v v) (0 : LatticeL2 →L[ℝ] LatticeL2) 0 := by
  have h := latticeProduct.hasFDerivAt_of_bilinear (hasFDerivAt_id (0:LatticeL2))
    (hasFDerivAt_id (0:LatticeL2))
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro x
    simp

theorem lattice_cube_hasFDerivAt_zero :
    HasFDerivAt (fun v : LatticeL2 => latticeProduct (latticeProduct v v) v)
      (0 : LatticeL2 →L[ℝ] LatticeL2) 0 := by
  have h := latticeProduct.hasFDerivAt_of_bilinear lattice_square_hasFDerivAt_zero
    (hasFDerivAt_id (0:LatticeL2))
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro x
    simp

/-- The Frechet derivative of the actual action gradient is precisely
    the previously certified Fredholm Hessian, not merely its coordinate formula. -/
theorem relative_gradient_hasFDerivAt_balance (d : ℝ) (B : RelativeActionBackground) :
    HasFDerivAt (fun v : LatticeL2 => relativeGradient d B v (1/2))
      (balancedHessianOperator d B.profile B.range) 0 := by
  have hdiff := latticeDifference.hasFDerivAt (x:=(0:LatticeL2))
  have hjump := hdiff.const_add B.jumps
  have hlin := ((latticeDifferenceAdjoint.hasFDerivAt
    (x:=B.jumps+latticeDifference 0)).comp 0 hjump).const_smul d
  have hdiag := (balancedDerivativeDiagonal B.profile B.range).hasFDerivAt (x:=(0:LatticeL2))
  have hquad := (((relativeProfileDiagonal B).hasFDerivAt
    (x:=latticeProduct 0 0)).comp (f:=fun v : LatticeL2 => latticeProduct v v) 0
    lattice_square_hasFDerivAt_zero).const_smul (3:ℝ)
  have hsquare := lattice_square_hasFDerivAt_zero.const_smul (1+(1:ℝ)/2)
  have h := (((hlin.sub_const B.reaction).sub hdiag).add hquad).sub hsquare
    |>.add lattice_cube_hasFDerivAt_zero
  have he : (fun v : LatticeL2 => relativeGradient d B v (1/2))=
      (fun v => d • latticeDifferenceAdjoint (B.jumps+latticeDifference v)-B.reaction-
        balancedDerivativeDiagonal B.profile B.range v+
        (3:ℝ) • relativeProfileDiagonal B (latticeProduct v v)-
        (1+(1:ℝ)/2) • latticeProduct v v+latticeProduct (latticeProduct v v) v) := by
    funext v
    simp only [relativeGradient,sub_self,zero_smul,add_zero,sub_zero]
  rw [he]
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    funext k
    simp only [add_apply,sub_apply,
      smul_apply,ContinuousLinearMap.comp_apply,zero_apply,
      map_zero,smul_zero,add_zero,sub_zero]
    change balancedHessianOperator d B.profile B.range x k=
      d*latticeDifferenceAdjoint (latticeDifference x) k-
        balancedDerivativeDiagonal B.profile B.range x k
    rw [balanced_hessian_operator_apply,lattice_difference_adjoint_apply,
      lattice_difference_apply,lattice_difference_apply,balanced_derivative_diagonal_apply]
    simp only [show k-1+1=k by omega]
    dsimp [linearizedLine]
    ring

end
end Pinning.Lattice
