import Pinning.ProjectedLatticeReduction
import Pinning.ReducedActionLifting
import Mathlib.Analysis.Normed.Module.Normalize

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem nonzero_hessian_kernel_unit {d : ℝ} {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hn : (balancedHessianOperator d s hs).ker ≠ ⊥) :
    ∃ ψ : LatticeL2, ‖ψ‖=1 ∧ balancedHessianOperator d s hs ψ=0 := by
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp hn
  refine ⟨NormedSpace.normalize x,NormedSpace.norm_normalize hx0,?_⟩
  change balancedHessianOperator d s hs (‖x‖⁻¹ • x)=0
  rw [map_smul,show balancedHessianOperator d s hs x=0 from hx,smul_zero]

theorem hessian_projection_zero_unit {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) {ψ x : LatticeL2}
    (hψ : ‖ψ‖=1) (hψker : balancedHessianOperator d s hs ψ=0)
    (hQ : (balancedHessianOperator d s hs).kerᗮ.orthogonalProjectionOnto x=0) :
    x-(inner ℝ ψ x) • ψ=0 := by
  have hx : x ∈ (balancedHessianOperator d s hs).ker := by
    simpa only [Submodule.orthogonal_orthogonal] using
      (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hQ)
  have hψ0 : ψ ≠ 0 := by intro hh; rw [hh,norm_zero] at hψ; norm_num at hψ
  obtain ⟨c,hc⟩ := balanced_hessian_kernel_proportional hd.ne' s hs hψker hx hψ0
  rw [hc]
  simp [real_inner_smul_right,hψ]

/-- The constructed subspace reduction in unit scalar coordinates,
    with the exact projection used by the actual-action lifting theorem. -/
theorem balanced_scalar_analytic_reduction {d : ℝ} (hd : 0 < d)
    {s : ℤ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hsum : Summable (balancedActionTerm d s))
    (hstat : ∀ k, lineResidual (1/2) d s k=0)
    (hn : (balancedHessianOperator d s hs).ker ≠ ⊥) :
    ∃ (ψ : LatticeL2) (z : ℝ × ℝ → LatticeL2), ‖ψ‖=1 ∧
      balancedHessianOperator d s hs ψ=0 ∧ AnalyticAt ℝ z (0,1/2) ∧
      z (0,1/2)=0 ∧ (∀ p, inner ℝ ψ (z p)=0) ∧
      ∀ᶠ p in nhds ((0:ℝ),(1/2:ℝ)),
        relativeActionGradient hd s hs hsum (p.1 • ψ+z p) p.2-
          (inner ℝ ψ (relativeActionGradient hd s hs hsum (p.1 • ψ+z p) p.2)) • ψ=0 := by
  let N := (balancedHessianOperator d s hs).ker
  let K := Nᗮ
  obtain ⟨ψ,hψ,hψker⟩ := nonzero_hessian_kernel_unit hs hn
  let ψN : N := ⟨ψ,hψker⟩
  let line : ℝ →L[ℝ] N := (ContinuousLinearMap.id ℝ ℝ).smulRight ψN
  let C : ℝ × ℝ → N × ℝ := fun p => (line p.1,p.2)
  have hC0 : C (0,1/2)=((0:N),(1/2:ℝ)) := by simp [C]
  have hC : AnalyticAt ℝ C ((0:ℝ),(1/2:ℝ)) := by
    exact (AnalyticAt.comp (x:=((0:ℝ),(1/2:ℝ))) (f:=fun p : ℝ × ℝ => p.1)
      (line.analyticAt 0) analyticAt_fst).prod analyticAt_snd
  obtain ⟨Z,hZa,hZ0,hZe,_⟩ := balanced_projected_analytic_reduction hd hs hsum hstat
  let z : ℝ × ℝ → LatticeL2 := fun p => (Z (C p):LatticeL2)
  have hZC : AnalyticAt ℝ (fun p => Z (C p)) ((0:ℝ),(1/2:ℝ)) :=
    AnalyticAt.comp_of_eq hZa hC hC0
  have hza : AnalyticAt ℝ z (0,1/2) :=
    AnalyticAt.comp (x:=((0:ℝ),(1/2:ℝ))) (f:=fun p : ℝ × ℝ => Z (C p))
      (K.subtypeL.analyticAt _) hZC
  have hz0 : z (0,1/2)=0 := by simp only [z,hC0,hZ0,Submodule.coe_zero]
  have hperp : ∀ p, inner ℝ ψ (z p)=0 := fun p =>
    N.inner_right_of_mem_orthogonal (show ψ ∈ N from hψker) (Z (C p)).property
  have hEq : ∀ᶠ p in nhds ((0:ℝ),(1/2:ℝ)),
      K.orthogonalProjectionOnto
        (relativeActionGradient hd s hs hsum (p.1 • ψ+z p) p.2)=0 := by
    have hcont : Filter.Tendsto C (nhds ((0:ℝ),(1/2:ℝ)))
        (nhds ((0:N),(1/2:ℝ))) := by simpa only [ContinuousAt,hC0] using hC.continuousAt
    filter_upwards [hcont.eventually hZe] with p hp
    exact hp
  refine ⟨ψ,z,hψ,hψker,hza,hz0,hperp,?_⟩
  filter_upwards [hEq] with p hp
  exact hessian_projection_zero_unit hd hs hψ hψker hp

end
end Pinning.Lattice
