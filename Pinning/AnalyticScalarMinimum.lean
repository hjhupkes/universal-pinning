import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- A nonconstant analytic germ with a local minimum has a strict
    punctured minimum on one whole neighborhood. -/
theorem analytic_minimum_strict_neighborhood {f : ℝ → ℝ}
    (ha : AnalyticAt ℝ f 0) (hm : IsLocalMin f 0)
    (hn : ¬ ∀ᶠ t in nhds (0:ℝ), f t=f 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → t ≠ 0 → f 0 < f t := by
  have hne := (ha.eventually_eq_or_eventually_ne (analyticAt_const (v:=f 0))).resolve_left hn
  have he : ∀ᶠ t in nhds (0:ℝ), t ≠ 0 → f 0 < f t := by
    filter_upwards [hm,eventually_nhdsWithin_iff.mp hne] with t hmin hneq ht
    change f 0 ≤ f t at hmin
    exact lt_of_le_of_ne hmin (Ne.symm (hneq ht))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨ε,hε,fun t ht hzero => he ?_ hzero⟩
  simpa only [Real.dist_eq,sub_zero] using ht

/-- A continuous interval function whose two endpoints are above its
    center has a genuine differentiable critical point in the interior. -/
theorem interval_minimum_critical_point {f : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hc : ContinuousOn f (Set.Icc (-r) r))
    (hd : ∀ t ∈ Set.Ioo (-r) r, DifferentiableAt ℝ f t)
    (hl : f 0 < f (-r)) (hu : f 0 < f r) :
    ∃ t ∈ Set.Ioo (-r) r, HasDerivAt f 0 t ∧ f t ≤ f 0 := by
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show -r ≤ r by linarith)) hc
  have h0 : (0:ℝ) ∈ Set.Icc (-r) r := ⟨by linarith,hr.le⟩
  have hmin0 : f t ≤ f 0 := hmin h0
  have hleft : t ≠ -r := by intro h; rw [h] at hmin0; linarith
  have hright : t ≠ r := by intro h; rw [h] at hmin0; linarith
  have hti : t ∈ Set.Ioo (-r) r :=
    ⟨lt_of_le_of_ne ht.1 hleft.symm,lt_of_le_of_ne ht.2 hright⟩
  have hloc := hmin.isLocalMin (Icc_mem_nhds hti.1 hti.2)
  have hder := (hd t hti).hasDerivAt
  have hz := hloc.hasDerivAt_eq_zero hder
  rw [hz] at hder
  exact ⟨t,hti,hder,hmin0⟩

end
end Pinning.Lattice
