import Mathlib.Analysis.Calculus.ImplicitContDiff

set_option autoImplicit false
open scoped Topology ContDiff
namespace Pinning.Lattice
noncomputable section

/-- Analytic implicit continuation with a supplied derivative equivalence.
    Both the equation and uniqueness are conclusions, not premises. -/
theorem analytic_implicit_branch {P H : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {F : P × H → H} {p0 : P}
    (ha : AnalyticAt ℝ F (p0,0)) (e : H ≃L[ℝ] H)
    (hd : HasFDerivAt (fun v : H => F (p0,v)) (e : H →L[ℝ] H) 0) :
    ∃ v : P → H, AnalyticAt ℝ v p0 ∧ v p0=0 ∧
      (∀ᶠ p in nhds p0, F (p,v p)=F (p0,0)) ∧
      (∀ᶠ q in nhds (p0,(0:H)), F q=F (p0,0) ↔ v q.1=q.2) := by
  have hfull := ha.differentiableAt.hasFDerivAt
  have hslice := hfull.comp (0:H) (hasFDerivAt_prodMk_right p0 (0:H))
  have hpartial : fderiv ℝ F (p0,0) ∘L ContinuousLinearMap.inr ℝ P H=
      (e : H →L[ℝ] H) := by
    convert hslice.unique hd using 1
  have hi : (fderiv ℝ F (p0,0) ∘L ContinuousLinearMap.inr ℝ P H).IsInvertible := by
    rw [hpartial]
    exact ContinuousLinearMap.isInvertible_equiv
  have hc : ContDiffAt ℝ ω F (p0,(0:H)) := ha.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨hc.implicitFunction hn hi,(hc.contDiffAt_implicitFunction hn hi).analyticAt,
    hc.implicitFunction_apply_self hn hi,hc.eventually_apply_implicitFunction hn hi,
    hc.eventually_apply_eq_iff_implicitFunction hn hi⟩

end
end Pinning.Lattice
