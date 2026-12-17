import Pinning.BalancedCompactPerturbation
import Pinning.CoerciveHilbertInverse
import Mathlib.Tactic.Abel

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem finite_lattice_diagonal_finite_range (c : ℤ → ℝ) (F : Finset ℤ) :
    (finiteLatticeDiagonal c F).toLinearMap.HasFiniteRange := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [finiteLatticeDiagonal]
  | @insert i F hi ih =>
      rw [finiteLatticeDiagonal,Finset.sum_insert hi]
      change ((c i) • ((lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℝ) 2 i).toLinearMap.comp
        (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 i).toLinearMap)+
          (finiteLatticeDiagonal c F).toLinearMap).HasFiniteRange
      have h := (LinearMap.HasFiniteRange.of_finite_dom (f:=
        (lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℝ) 2 i).toLinearMap)).comp_right
          (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 i).toLinearMap
      exact (h.smul (c i)).add ih

theorem balanced_base_quadratic_pairing (d : ℝ) (x : LatticeL2) :
    inner ℝ x (balancedBaseOperator d x)=d*‖latticeShift 1 x-x‖^2+(1/2)*‖x‖^2 := by
  have hnorm : ‖latticeShift 1 x‖=‖x‖ := lattice_shift_norm 1 x
  have hadj : inner ℝ x (latticeShift (-1) x)=inner ℝ x (latticeShift 1 x) := by
    rw [← lattice_shift_inner (1:ℤ) x x]
    exact real_inner_comm _ _
  change inner ℝ x (d • ((2:ℝ) • x-latticeShift (-1) x-latticeShift 1 x)+(1/2:ℝ) • x)=_
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hadj]
  rw [norm_sub_sq_real,hnorm,real_inner_comm x (latticeShift 1 x)]
  ring

theorem balanced_base_coercive {d : ℝ} (hd : 0 ≤ d) (x : LatticeL2) :
    (1/2)*‖x‖^2 ≤ inner ℝ (balancedBaseOperator d x) x := by
  rw [real_inner_comm x,balanced_base_quadratic_pairing]
  have h : 0 ≤ d*‖latticeShift 1 x-x‖^2 := by positivity
  linarith

theorem balanced_base_invertible {d : ℝ} (hd : 0 ≤ d) : (balancedBaseOperator d).IsInvertible :=
  coercive_hilbert_operator_invertible _ (by norm_num : (0:ℝ)<1/2) (balanced_base_coercive hd)

/-- The explicit finite-tail cutoff reduces Fredholmness to a coercive
    invertible operator plus an actual finite-rank diagonal map. -/
theorem balanced_hessian_fredholm {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    (balancedHessianOperator d s hs).IsFredholm := by
  let c : ℤ → ℝ := balancedPerturbationCoefficient s
  let D := latticeDiagonal c (show (0:ℝ)≤1 by norm_num) (balanced_perturbation_coefficient_bound hs)
  have hnear : ∀ᶠ F : Finset ℤ in Filter.atTop, ‖finiteLatticeDiagonal c F-D‖ < 1/4 := by
    have hlim := lattice_diagonal_finite_approximation c (by norm_num)
      (balanced_perturbation_coefficient_bound hs) (balanced_perturbation_coefficient_zero hd hsum)
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hlim) (1/4) (by norm_num)
  obtain ⟨F,hF⟩ := hnear.exists
  let K := finiteLatticeDiagonal c F
  let R := D-K
  have hR : ‖R‖ ≤ 1/4 := by dsimp [R,K]; rw [norm_sub_rev]; exact hF.le
  let T := balancedBaseOperator d+R
  have hco : ∀ x : LatticeL2, (1/4)*‖x‖^2 ≤ inner ℝ (T x) x := by
    intro x
    have hinner : |inner ℝ (R x) x| ≤ (1/4)*‖x‖^2 := by
      have h1 : |inner ℝ (R x) x| ≤ ‖R x‖*‖x‖ := by
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) (R x) x
      have h2 := R.le_of_opNorm_le hR x
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
      nlinarith
    have hb := balanced_base_coercive hd x
    have hl := (abs_le.mp hinner).1
    change (1/4)*‖x‖^2 ≤ inner ℝ (balancedBaseOperator d x+R x) x
    rw [inner_add_left]
    linarith
  have hT : T.IsInvertible := coercive_hilbert_operator_invertible T (by norm_num) hco
  have he : balancedHessianOperator d s hs=T+K := by
    dsimp [T,R,D,K,c]
    rw [← balanced_hessian_perturbation_identity d s hs]
    abel
  rw [he]
  exact hT.isFredholm.add_hasFiniteRange (finite_lattice_diagonal_finite_range c F)

theorem balanced_hessian_closed_range {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    IsClosed ((balancedHessianOperator d s hs).range : Set LatticeL2) :=
  (balanced_hessian_fredholm hd hs hsum).isClosed_range

theorem balanced_hessian_range_eq_orthogonal_kernel {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    (balancedHessianOperator d s hs).range=(balancedHessianOperator d s hs).kerᗮ := by
  have he := (balancedHessianOperator d s hs).orthogonal_ker
  have hself := ContinuousLinearMap.isSelfAdjoint_iff'.mp (balanced_hessian_self_adjoint d s hs)
  rw [hself,(balanced_hessian_closed_range hd hs hsum).submodule_topologicalClosure_eq] at he
  exact he.symm

end
end Pinning.Lattice
