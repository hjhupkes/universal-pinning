import Pinning.LatticeHilbertOperator
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem balanced_hessian_quadratic_pairing (d : ℝ) (s : ℤ → ℝ)
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (x : LatticeL2) :
    inner ℝ x (balancedHessianOperator d s hs x)=balancedQuadraticForm d s x := by
  have hpot : Summable (fun k => f' (1/2) (s k)*(x k)^2) := by
    have hh := lp.summable_inner (𝕜:=ℝ) x (balancedDerivativeDiagonal s hs x)
    simp only [Real.inner_apply,balanced_derivative_diagonal_apply] at hh
    convert hh using 1
    funext k
    ring
  have hq : balancedQuadraticForm d s x =
      d*(∑' k, (x (k+1)-x k)^2)-(∑' k, f' (1/2) (s k)*(x k)^2) := by
    unfold balancedQuadraticForm balancedQuadraticTerm
    rw [((l2_difference_squares_summable (lp.memℓp x)).mul_left d).tsum_sub hpot,tsum_mul_left]
  have hdiff : (∑' k, (x (k+1)-x k)^2)=‖latticeShift 1 x-x‖^2 := by
    rw [lattice_l2_norm_sq]
    rfl
  have hp : (∑' k, f' (1/2) (s k)*(x k)^2)=inner ℝ x (balancedDerivativeDiagonal s hs x) := by
    rw [lp.inner_eq_tsum]
    apply tsum_congr
    intro k
    rw [Real.inner_apply,balanced_derivative_diagonal_apply]
    ring
  have hnorm : ‖latticeShift 1 x‖=‖x‖ := lattice_shift_norm 1 x
  rw [hq,hdiff,hp,norm_sub_sq_real,hnorm]
  have hadj : inner ℝ x (latticeShift (-1) x)=inner ℝ x (latticeShift 1 x) := by
    rw [← lattice_shift_inner (1:ℤ) x x]
    exact real_inner_comm _ _
  change inner ℝ x (d • ((2:ℝ) • x-latticeShift (-1) x-latticeShift 1 x)-
    balancedDerivativeDiagonal s hs x)=_
  simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hadj]
  rw [real_inner_comm x (latticeShift 1 x)]
  ring

theorem balanced_hessian_nonnegative_of_minimum {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (hmin : ∀ x : ℤ → ℝ, Memℓp x 2 →
      (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d (fun k => s k+x k) k)
    (x : LatticeL2) : 0 ≤ inner ℝ x (balancedHessianOperator d s hs x) := by
  rw [balanced_hessian_quadratic_pairing]
  exact balanced_quadratic_nonneg_of_minimum hd hs hsum hmin x (lp.memℓp x)

/-- The operator kernel is exactly the square-summable recurrence kernel,
    so the earlier Wronskian theorem applies to this actual operator. -/
theorem balanced_hessian_kernel_proportional {d : ℝ} (hd : d ≠ 0) (s : ℤ → ℝ)
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) {x y : LatticeL2}
    (hx : balancedHessianOperator d s hs x=0) (hy : balancedHessianOperator d s hs y=0)
    (hx0 : x ≠ 0) : ∃ c : ℝ, y=c • x := by
  have hxrec : ∀ k, linearizedLine (1/2) d s x k=0 := by
    intro k
    have h := congrArg (fun z : LatticeL2 => z k) hx
    rw [balanced_hessian_operator_apply] at h
    simpa using h
  have hyrec : ∀ k, linearizedLine (1/2) d s y k=0 := by
    intro k
    have h := congrArg (fun z : LatticeL2 => z k) hy
    rw [balanced_hessian_operator_apply] at h
    simpa using h
  have hn : ∃ j, x j ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hx0
    apply Subtype.ext
    funext j
    exact hh j
  obtain ⟨c,hc⟩ := l2_linearized_kernel_proportional hd hxrec hyrec (lp.memℓp x) (lp.memℓp y) hn
  refine ⟨c,?_⟩
  apply Subtype.ext
  funext k
  exact hc k

theorem balanced_hessian_kernel_rank_le_one {d : ℝ} (hd : d ≠ 0) (s : ℤ → ℝ)
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) :
    Module.rank ℝ (LinearMap.ker (balancedHessianOperator d s hs).toLinearMap) ≤ 1 := by
  classical
  let K := LinearMap.ker (balancedHessianOperator d s hs).toLinearMap
  apply rank_le_one_iff.mpr
  by_cases hzero : ∀ x : K, x=0
  · refine ⟨0,fun y => ⟨0,?_⟩⟩
    simp [hzero y]
  · push Not at hzero
    obtain ⟨x,hx⟩ := hzero
    refine ⟨x,fun y => ?_⟩
    have hx0 : (x:LatticeL2) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨c,hc⟩ := balanced_hessian_kernel_proportional hd s hs x.property y.property hx0
    exact ⟨c,Subtype.ext hc.symm⟩

/-- The complete operator conclusions are obtained for the constructed
    balanced action-minimizing stationary front, not an assumed minimizer. -/
theorem exists_balanced_front_nonnegative_self_adjoint_operator {d : ℝ} (hd : 0 < d) :
    ∃ s : ℤ → ℝ, (∀ k, 0 < s k ∧ s k < 1) ∧
      (∀ k, s (k+1) < s k) ∧ (∀ k, lineResidual (1/2) d s k=0) ∧
      Filter.Tendsto s Filter.atBot (nhds 1) ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
      ∃ hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1,
        IsSelfAdjoint (balancedHessianOperator d s hs) ∧
        (∀ x : LatticeL2, 0 ≤ inner ℝ x (balancedHessianOperator d s hs x)) ∧
        (∀ x y : LatticeL2, balancedHessianOperator d s hs x=0 →
          balancedHessianOperator d s hs y=0 → x ≠ 0 → ∃ c : ℝ, y=c • x) := by
  obtain ⟨s,hr,_hm,hstep,hstat,hsum,_hbound,hl,hrgt,_hmin,hl2⟩ := exists_balanced_full_action_minimum hd
  have hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1 := fun k => ⟨(hr k).1.le,(hr k).2.le⟩
  exact ⟨s,hr,hstep,hstat,hl,hrgt,hs,balanced_hessian_self_adjoint d s hs,
    fun x => balanced_hessian_nonnegative_of_minimum hd.le hs hsum (fun x hx => (hl2 x hx).2) x,
    fun _ _ hx hy hx0 => balanced_hessian_kernel_proportional hd.ne' s hs hx hy hx0⟩

end
end Pinning.Lattice
