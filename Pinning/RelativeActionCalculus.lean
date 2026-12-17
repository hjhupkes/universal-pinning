import Pinning.RelativeActionHessian

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def relativeActionGradient {d : ℝ} (hd : 0 < d) (s : ℤ → ℝ)
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (v : LatticeL2) (b : ℝ) : LatticeL2 :=
  relativeGradient d (relativeActionBackground hd s hs hsum) v b

/-- Full relative-action calculus under exactly the manuscript's finite-action
    and range hypotheses. No stationary, isolation or persistence premise is imported. -/
theorem relative_action_calculus {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    (∀ b (v : LatticeL2), Summable (relativeActionTerm d b s v)) ∧
    (∀ p : LatticeL2 × ℝ, AnalyticAt ℝ (fun z => relativeAction d z.2 s z.1) p) ∧
    (∀ p : LatticeL2 × ℝ, AnalyticAt ℝ
      (fun z => relativeActionGradient hd s hs hsum z.1 z.2) p) ∧
    (∀ b (v : LatticeL2), HasFDerivAt (relativeAction d b s)
      (innerSL ℝ (relativeActionGradient hd s hs hsum v b)) v) ∧
    (∀ b (v : LatticeL2) k, relativeActionGradient hd s hs hsum v b k=
      -lineResidual b d (fun j => s j+v j) k) ∧
    HasFDerivAt (fun v : LatticeL2 => relativeActionGradient hd s hs hsum v (1/2))
      (balancedHessianOperator d s hs) 0 ∧
    (∀ b (v : LatticeL2), fderiv ℝ (relativeAction d b s) v=0 ↔
      ∀ k, lineResidual b d (fun j => s j+v j) k=0) := by
  let B := relativeActionBackground hd s hs hsum
  exact ⟨fun b v => relative_action_series_summable hd hs hsum b v,
    relative_action_joint_analytic hd hs hsum,
    relative_gradient_joint_analytic d B,
    fun b v => relative_action_hasFDerivAt d b B v,
    fun b v k => relative_gradient_apply d b B v k,
    relative_gradient_hasFDerivAt_balance d B,
    fun b v => relative_action_critical_iff d b B v⟩

end
end Pinning.Lattice
