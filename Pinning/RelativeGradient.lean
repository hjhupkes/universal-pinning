import Pinning.RelativeAction
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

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
  dsimp [lineResidual,stationaryResidual,f,f',weight]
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

theorem relative_coordinate_vector_apply (v : LatticeL2) (k : ℤ) (t : ℝ) (j : ℤ) :
    ((v+lp.single 2 k t : LatticeL2) : ℤ → ℝ) j=if j=k then v j+t else v j := by
  classical
  change v j+(Pi.single k t : ℤ → ℝ) j= _
  by_cases hj : j=k
  · subst j; simp
  · simp [hj]

/-- The complete infinite relative action changes by exactly two terms
    under one-coordinate variation; the reference terms cancel. -/
theorem relative_action_coordinate_difference (d b : ℝ) (B : RelativeActionBackground)
    (v : LatticeL2) (k : ℤ) (t : ℝ) :
    relativeAction d b B.profile (v+lp.single 2 k t)-relativeAction d b B.profile v =
      coordinateEnergy b d (B.profile (k-1)+v (k-1)) (B.profile (k+1)+v (k+1)) (B.profile k+v k+t)-
      coordinateEnergy b d (B.profile (k-1)+v (k-1)) (B.profile (k+1)+v (k+1)) (B.profile k+v k) := by
  have hv := (relative_action_hasSum d b B v).summable
  have ht := (relative_action_hasSum d b B (v+lp.single 2 k t)).summable
  have hsame : ∀ j : ℤ, j ≠ k-1 → j ≠ k →
      relativeActionTerm d b B.profile (v+lp.single 2 k t) j=relativeActionTerm d b B.profile v j := by
    intro j hj hk
    simp only [relativeActionTerm,relative_coordinate_vector_apply,ite_eq_right hk,
      ite_eq_right (show j+1 ≠ k by omega)]
  unfold relativeAction
  rw [← ht.tsum_sub hv]
  rw [tsum_eq_sum (s:={k-1,k}) (fun j hj => by
    have h1 : j ≠ k-1 := by intro h; apply hj; simp [h]
    have h2 : j ≠ k := by intro h; apply hj; simp [h]
    rw [hsame j h1 h2,sub_self])]
  rw [Finset.sum_pair (show k-1 ≠ k by omega)]
  simp only [relativeActionTerm,relative_coordinate_vector_apply,show k-1+1=k by omega,
    ite_true,ite_eq_right (show k-1 ≠ k by omega),ite_eq_right (show k+1 ≠ k by omega),coordinateEnergy]
  ring_nf

theorem relative_action_coordinate_derivative (d b : ℝ) (B : RelativeActionBackground)
    (v : LatticeL2) (k : ℤ) :
    HasDerivAt (fun t : ℝ => relativeAction d b B.profile (v+lp.single 2 k t))
      (relativeGradient d B v b k) 0 := by
  let l := B.profile (k-1)+v (k-1)
  let r := B.profile (k+1)+v (k+1)
  let u := B.profile k+v k
  have he : (fun t : ℝ => relativeAction d b B.profile (v+lp.single 2 k t)) =
      (fun t => coordinateEnergy b d l r (u+t)-coordinateEnergy b d l r u+
        relativeAction d b B.profile v) := by
    funext t
    have h := relative_action_coordinate_difference d b B v k t
    dsimp [l,r,u]
    linarith
  rw [he]
  have hout : HasDerivAt (coordinateEnergy b d l r) (-stationaryResidual b d l u r) (u+id 0) := by
    simpa using coordinateEnergy_derivative b d l r u
  have hq := (hout.comp 0
    ((hasDerivAt_id 0).const_add u)).sub_const (coordinateEnergy b d l r u)
  have hh := hq.add_const (relativeAction d b B.profile v)
  rw [relative_gradient_apply]
  simpa only [Function.comp_apply,mul_one,l,r,u,lineResidual] using hh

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

/-- At balance, the Fréchet derivative of the relative action gradient is the Hessian. -/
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

def relativeActionGradient {d : ℝ} (hd : 0 < d) (s : ℤ → ℝ)
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (v : LatticeL2) (b : ℝ) : LatticeL2 :=
  relativeGradient d (relativeActionBackground hd s hs hsum) v b

theorem balanced_relative_action_energy_difference {d : ℝ} (hd : 0 ≤ d)
    {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hsum : Summable (balancedActionTerm d s)) (v : LatticeL2) :
    relativeAction d (1/2) s v=
      (∑' k, balancedActionTerm d (fun j => s j+v j) k)-
      ∑' k, balancedActionTerm d s k := by
  have hp := balanced_l2_perturbation_summable hd hs hsum (lp.memℓp v)
  rw [← hp.tsum_sub hsum]
  apply tsum_congr
  intro k
  dsimp only [relativeActionTerm,balancedActionTerm]
  rw [balanced_well_potential_identity,balanced_well_potential_identity]
  ring

/-- Transfer of the certified affine action minimum to the actual
    renormalized infinite action, with no formal replacement functional. -/
theorem balanced_relative_action_minimum {d : ℝ} (hd : 0 ≤ d)
    {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hsum : Summable (balancedActionTerm d s))
    (hmin : ∀ v : LatticeL2, (∑' k, balancedActionTerm d s k) ≤
      ∑' k, balancedActionTerm d (fun j => s j+v j) k) :
    relativeAction d (1/2) s 0=0 ∧ ∀ v : LatticeL2, 0 ≤ relativeAction d (1/2) s v := by
  have hz : (fun j => s j+(0:LatticeL2) j)=s := by
    funext j
    change s j+0=s j
    exact add_zero _
  constructor
  · rw [balanced_relative_action_energy_difference hd hs hsum 0,hz,sub_self]
  · intro v
    rw [balanced_relative_action_energy_difference hd hs hsum v]
    exact sub_nonneg.mpr (hmin v)

end Pinning.Lattice
