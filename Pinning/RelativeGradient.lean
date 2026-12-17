import Pinning.RelativeActionAnalytic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def latticeDifferenceAdjoint : LatticeL2 →L[ℝ] LatticeL2 :=
  latticeShift (-1)-ContinuousLinearMap.id ℝ LatticeL2

theorem lattice_difference_adjoint_apply (x : LatticeL2) (k : ℤ) :
    latticeDifferenceAdjoint x k=x (k-1)-x k := by
  change x (k+(-1))-x k= _
  rw [show k+(-1)=k-1 by omega]

def relativeGradient (d : ℝ) (B : RelativeActionBackground) (v : LatticeL2) (b : ℝ) : LatticeL2 :=
  d • latticeDifferenceAdjoint (B.jumps+latticeDifference v)-B.reaction+(b-1/2) • B.weights-
    balancedDerivativeDiagonal B.profile B.range v-(b-1/2) • relativeSlopeDiagonal B v+
    (3:ℝ) • relativeProfileDiagonal B (latticeProduct v v)-(1+b) • latticeProduct v v+
    latticeProduct (latticeProduct v v) v

theorem relative_gradient_apply (d b : ℝ) (B : RelativeActionBackground) (v : LatticeL2) (k : ℤ) :
    relativeGradient d B v b k= -lineResidual b d (fun j => B.profile j+v j) k := by
  change d*(latticeDifferenceAdjoint (B.jumps+latticeDifference v) k)-B.reaction k+
    (b-1/2)*B.weights k-balancedDerivativeDiagonal B.profile B.range v k-
    (b-1/2)*relativeSlopeDiagonal B v k+3*relativeProfileDiagonal B (latticeProduct v v) k-
    (1+b)*latticeProduct v v k+latticeProduct (latticeProduct v v) v k= _
  rw [lattice_difference_adjoint_apply]
  change d*((B.jumps (k-1)+latticeDifference v (k-1))-(B.jumps k+latticeDifference v k))-
    B.reaction k+(b-1/2)*B.weights k-balancedDerivativeDiagonal B.profile B.range v k-
    (b-1/2)*relativeSlopeDiagonal B v k+3*relativeProfileDiagonal B (latticeProduct v v) k-
    (1+b)*latticeProduct v v k+latticeProduct (latticeProduct v v) v k= _
  simp only [B.jumps_value,B.reaction_value,B.weights_value,lattice_difference_apply,
    balanced_derivative_diagonal_apply,relative_slope_diagonal_apply,
    relative_profile_diagonal_apply,lattice_product_apply,show k-1+1=k by omega]
  dsimp [lineResidual,ray,f,f',weight]
  ring

theorem relative_gradient_joint_analytic (d : ℝ) (B : RelativeActionBackground) (p : LatticeL2 × ℝ) :
    AnalyticAt ℝ (fun z : LatticeL2 × ℝ => relativeGradient d B z.1 z.2) p := by
  have hv : AnalyticAt ℝ (fun z : LatticeL2 × ℝ => z.1) p := analyticAt_fst
  have hb : AnalyticAt ℝ (fun z : LatticeL2 × ℝ => z.2) p := analyticAt_snd
  have hdiff := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => z.1) (latticeDifference.analyticAt p.1) hv
  have hjump := (analyticAt_const (v:=B.jumps)).add hdiff
  have hdiffadj := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => B.jumps+latticeDifference z.1)
    (latticeDifferenceAdjoint.analyticAt (B.jumps+latticeDifference p.1)) hjump
  have hsq := lattice_product_analytic hv hv
  have hdiag := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => z.1)
    ((balancedDerivativeDiagonal B.profile B.range).analyticAt p.1) hv
  have hslope := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => z.1) ((relativeSlopeDiagonal B).analyticAt p.1) hv
  have hsqdiag := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => latticeProduct z.1 z.1)
    ((relativeProfileDiagonal B).analyticAt (latticeProduct p.1 p.1)) hsq
  unfold relativeGradient
  exact ((((((hdiffadj.const_smul (c:=d)).sub analyticAt_const).add
    ((hb.sub analyticAt_const).smul analyticAt_const)).sub hdiag).sub
    ((hb.sub analyticAt_const).smul hslope)).add (hsqdiag.const_smul (c:=(3:ℝ)))).sub
    ((analyticAt_const.add hb).smul hsq) |>.add (lattice_product_analytic hsq hv)

end
end Pinning.Lattice
