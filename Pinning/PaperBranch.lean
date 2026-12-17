import Junction.NondegenerateLatticeBranch

open Junction
namespace PinningNote
noncomputable section

/-- All solutions in a neighborhood of the nondegenerate balanced profile lie on the branch. -/
theorem analytic_unique_branch {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (hstat : ∀ k, lineResidual (1/2) d s k=0)
    (hker : (balancedHessianOperator d s hs).ker=⊥) :
    ∃ v : ℝ → LatticeL2, AnalyticAt ℝ v (1/2) ∧ v (1/2)=0 ∧
      (∀ᶠ b in nhds (1/2:ℝ), relativeActionGradient hd s hs hsum (v b) b=0) ∧
      (∀ᶠ q : ℝ × LatticeL2 in nhds (1/2,0), relativeActionGradient hd s hs hsum q.2 q.1=0 ↔ v q.1=q.2) := by
  let B := relativeActionBackground hd s hs hsum
  let A := balancedHessianOperator d s hs
  have hArange : A.range=⊤ := by
    rw [balanced_hessian_range_eq_orthogonal_kernel hd.le hs hsum,hker]
    simp
  let e : LatticeL2 ≃L[ℝ] LatticeL2 :=
    ContinuousLinearEquiv.ofBijective A hker hArange
  let F : ℝ × LatticeL2 → LatticeL2 := fun p => relativeGradient d B p.2 p.1
  have ha : AnalyticAt ℝ F (1/2,0) := by
    have hp : AnalyticAt ℝ (fun p : ℝ × LatticeL2 => (p.2,p.1))
        ((1/2:ℝ),(0:LatticeL2)) := analyticAt_snd.prod analyticAt_fst
    exact AnalyticAt.comp (x:=((1/2:ℝ),(0:LatticeL2)))
      (f:=fun p : ℝ × LatticeL2 => (p.2,p.1))
      (relative_gradient_joint_analytic d B (0,1/2)) hp
  have hder : HasFDerivAt (fun v : LatticeL2 => F (1/2,v))
      (e : LatticeL2 →L[ℝ] LatticeL2) 0 :=
    relative_gradient_hasFDerivAt_balance d B
  obtain ⟨v,hva,hv0,heq,hunique⟩ := analytic_implicit_branch ha e hder
  have hzero : F (1/2,0)=0 := relative_gradient_zero_of_stationary d B hstat
  rw [hzero] at heq hunique
  exact ⟨v,hva,hv0,heq,hunique⟩
end
end PinningNote
