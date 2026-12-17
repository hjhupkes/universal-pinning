import Pinning.RelativeGradient

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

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
  have hout : HasDerivAt (coordinateEnergy b d l r) (-ray b d l u r) (u+id 0) := by
    simpa using coordinateEnergy_derivative b d l r u
  have hq := (hout.comp 0
    ((hasDerivAt_id 0).const_add u)).sub_const (coordinateEnergy b d l r u)
  have hh := hq.add_const (relativeAction d b B.profile v)
  rw [relative_gradient_apply]
  simpa only [Function.comp_apply,mul_one,l,r,u,lineResidual] using hh

end
end Pinning.Lattice
