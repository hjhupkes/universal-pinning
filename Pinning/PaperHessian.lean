import Pinning.BalancedOrthogonalInverse
import Pinning.LatticeHilbertQuadratic

namespace Pinning
open Pinning.Lattice Filter
noncomputable section

/-- The diagonal correction is bounded and tends to zero at both ends, even for
profiles outside the unit interval or with infinite action. -/
theorem hessian_coefficient_decay {u : ℤ → ℝ}
    (hl : Tendsto u atBot (nhds 0)) (hr : Tendsto u atTop (nhds 1)) :
    Tendsto (balancedPerturbationCoefficient u) cofinite (nhds 0) := by
  let f := fun x : ℝ => -Pinning.Lattice.f' (1/2) x - 1/2
  have hc : Continuous f := by unfold f Pinning.Lattice.f'; fun_prop
  change Tendsto (f ∘ u) cofinite (nhds 0)
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · rw [← show f 0 = 0 by norm_num [f,Pinning.Lattice.f']]
    exact hc.continuousAt.tendsto.comp hl
  · rw [← show f 1 = 0 by norm_num [f,Pinning.Lattice.f']]
    exact hc.continuousAt.tendsto.comp hr

theorem hessian_bounded_diagonal {u : ℤ → ℝ}
    (hl : Tendsto u atBot (nhds 0)) (hr : Tendsto u atTop (nhds 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |balancedPerturbationCoefficient u k| ≤ C := by
  have ht := (hessian_coefficient_decay hl hr).abs
  obtain ⟨C,hC⟩ := ht.bddAbove_range_of_cofinite
  have bound (k : ℤ) := hC (Set.mem_range_self k)
  exact ⟨C,(abs_nonneg _).trans (bound 0),bound⟩

theorem hessian_for_end_limits {d : ℝ} (hd : 0 < d) {u : ℤ → ℝ}
    (hl : Tendsto u atBot (nhds 0)) (hr : Tendsto u atTop (nhds 1)) :
    ∃ H : LatticeL2 →L[ℝ] LatticeL2,
      (∀ x k, H x k = -linearizedLine (1/2) d u x k) ∧ IsSelfAdjoint H ∧
      Module.rank ℝ H.ker ≤ 1 ∧
      ∃ e : H.kerᗮ ≃L[ℝ] H.kerᗮ, ∀ x : H.kerᗮ, (e x : LatticeL2) = H x := by
  obtain ⟨C,hC,hb⟩ := hessian_bounded_diagonal hl hr
  let c := balancedPerturbationCoefficient u
  let D := latticeDiagonal c hC hb
  let H := balancedBaseOperator d + D
  have hform (x : LatticeL2) (k : ℤ) : H x k = -linearizedLine (1/2) d u x k := by
    change balancedBaseOperator d x k + latticeDiagonal c hC hb x k = _
    rw [balanced_base_operator_apply,lattice_diagonal_apply]
    dsimp [c,balancedPerturbationCoefficient,linearizedLine]
    ring
  have hself : IsSelfAdjoint H := by
    apply LinearMap.IsSymmetric.isSelfAdjoint
    intro x y
    have diag : inner ℝ (D x) y = inner ℝ x (D y) := by
      simp only [lp.inner_eq_tsum,Real.inner_apply,D,lattice_diagonal_apply]
      apply tsum_congr; intro k; ring
    change inner ℝ ((balancedBaseOperator d) x + D x) y =
      inner ℝ x ((balancedBaseOperator d) y + D y)
    simp only [balancedBaseOperator, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    rw [diag,lattice_shift_inner,lattice_shift_inner]
    simp only [neg_neg]
    ring
  have hnear : ∀ᶠ F : Finset ℤ in atTop, ‖finiteLatticeDiagonal c F-D‖ < 1/4 := by
    have hlim := lattice_diagonal_finite_approximation c hC hb (hessian_coefficient_decay hl hr)
    simpa only [Metric.tendsto_nhds,dist_eq_norm] using
      (Metric.tendsto_nhds.mp hlim (1/4) (by norm_num))
  obtain ⟨F,hF⟩ := hnear.exists
  let K := finiteLatticeDiagonal c F
  let R := D-K
  have hR : ‖R‖ ≤ 1/4 := by dsimp only [R,K]; rw [norm_sub_rev]; exact hF.le
  let T := balancedBaseOperator d+R
  have hco (x : LatticeL2) : (1/4)*‖x‖^2 ≤ inner ℝ (T x) x := by
    have hh : |inner ℝ (R x) x| ≤ ‖R x‖ * ‖x‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) (R x) x
    have h₂ := mul_le_mul_of_nonneg_right (R.le_of_opNorm_le hR x) (norm_nonneg x)
    change (1/4)*‖x‖^2 ≤ inner ℝ (balancedBaseOperator d x+R x) x
    rw [inner_add_left]
    nlinarith [(abs_le.mp hh).1,balanced_base_coercive hd.le x]
  have hi := coercive_hilbert_operator_invertible T (by norm_num : (0:ℝ)<1/4) hco
  have he : H=T+K := by dsimp only [H,T,R]; abel
  have hf : H.IsFredholm := he ▸ hi.isFredholm.add_hasFiniteRange (finite_lattice_diagonal_finite_range c F)
  have heq := H.orthogonal_ker
  rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hself,hf.isClosed_range.submodule_topologicalClosure_eq] at heq
  refine ⟨H,hform,hself,?_,hilbert_orthogonal_restriction_inverse H heq.symm⟩
  apply rank_le_one_iff.mpr
  by_cases hz : ∀ x : H.ker, x=0
  · exact ⟨0,fun y => ⟨0,by simp [hz y]⟩⟩
  push Not at hz
  obtain ⟨x,hx⟩ := hz
  have recEq (v : H.ker) (k : ℤ) : linearizedLine (1/2) d u (v:LatticeL2) k=0 := by
    have h := hform (v:LatticeL2) k
    rw [show H (v:LatticeL2)=0 from v.property] at h
    simpa using h.symm
  have hn : ∃ k, (x:LatticeL2) k ≠ 0 := by
    by_contra! h
    exact hx (Subtype.ext (Subtype.ext (funext h)))
  refine ⟨x,fun y => ?_⟩
  obtain ⟨r,h⟩ := l2_linearized_kernel_proportional hd.ne' (recEq x) (recEq y)
    (lp.memℓp (x:LatticeL2)) (lp.memℓp (y:LatticeL2)) hn
  exact ⟨r,Subtype.ext (Subtype.ext (funext fun k => (h k).symm))⟩

end
end Pinning
