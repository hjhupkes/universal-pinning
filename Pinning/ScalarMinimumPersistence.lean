import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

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

theorem interval_minimum_interior {f : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hc : ContinuousOn f (Set.Icc (-r) r))
    (hd : ∀ t ∈ Set.Ioo (-r) r, DifferentiableAt ℝ f t)
    (hl : f 0 < f (-r)) (hu : f 0 < f r) :
    ∃ t ∈ Set.Ioo (-r) r, HasDerivAt f 0 t ∧ IsMinOn f (Set.Icc (-r) r) t := by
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
  exact ⟨t,hti,hder,hmin⟩

/-- Persistence of an interior minimum under analytic variation of the parameter. -/
theorem analytic_scalar_minimum_persistence {g : ℝ × ℝ → ℝ} {b0 : ℝ}
    (hg : AnalyticAt ℝ g (0,b0))
    (hm : IsLocalMin (fun t : ℝ => g (t,b0)) 0)
    (hn : ¬ ∀ᶠ t in nhds (0:ℝ), g (t,b0)=g (0,b0))
    {R : ℝ} (hR : 0 < R) :
    ∃ r δ : ℝ, 0 < r ∧ r < R ∧ 0 < δ ∧ ∀ b : ℝ, |b-b0| < δ →
      ∃ t ∈ Set.Ioo (-r) r,
        HasDerivAt (fun x : ℝ => g (x,b)) 0 t ∧ IsMinOn (fun x => g (x,b)) (Set.Icc (-r) r) t := by
  have hbase : AnalyticAt ℝ (fun t : ℝ => g (t,b0)) 0 :=
    AnalyticAt.comp (f:=fun t : ℝ => (t,b0)) hg (analyticAt_id.prod analyticAt_const)
  obtain ⟨α,hα,hstrict⟩ := analytic_minimum_strict_neighborhood hbase hm hn
  obtain ⟨ε,hε,hball⟩ := hg.exists_ball_analyticOnNhd
  have hmem : ∀ t b : ℝ, |t| < ε → |b-b0| < ε →
      (t,b) ∈ Metric.ball (0,b0) ε := by
    intro t b ht hb
    simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using
      (show |t| < ε ∧ |b-b0| < ε from ⟨ht,hb⟩)
  have hslice : ∀ t b : ℝ, |t| < ε → |b-b0| < ε →
      AnalyticAt ℝ (fun x : ℝ => g (x,b)) t := by
    intro t b ht hb
    exact AnalyticAt.comp (f:=fun x : ℝ => (x,b)) (hball (t,b) (hmem t b ht hb))
      (analyticAt_id.prod analyticAt_const)
  have hparameter : ∀ t : ℝ, |t| < ε →
      AnalyticAt ℝ (fun b : ℝ => g (t,b)) b0 := by
    intro t ht
    exact AnalyticAt.comp (f:=fun b : ℝ => (t,b))
      (hball (t,b0) (hmem t b0 ht (by simpa using hε)))
      (analyticAt_const.prod analyticAt_id)
  let r := min R (min ε α)/2
  have hr : 0 < r := half_pos (lt_min hR (lt_min hε hα))
  have hrR : r < R := by
    have h := min_le_left R (min ε α)
    dsimp [r] at *
    linarith
  have hrε : r < ε := by
    have h := (min_le_right R (min ε α)).trans (min_le_left ε α)
    dsimp [r] at *
    linarith
  have hrα : r < α := by
    have h := (min_le_right R (min ε α)).trans (min_le_right ε α)
    dsimp [r] at *
    linarith
  have hleft : g (0,b0) < g (-r,b0) :=
    hstrict (-r) (by simpa only [abs_neg,abs_of_pos hr] using hrα) (by linarith)
  have hright : g (0,b0) < g (r,b0) :=
    hstrict r (by simpa only [abs_of_pos hr] using hrα) (ne_of_gt hr)
  have hcenter := (hparameter 0 (by simpa using hε)).continuousAt
  have hleftC := ((hparameter (-r) (by simpa only [abs_neg,abs_of_pos hr] using hrε)).continuousAt).sub hcenter
  have hrightC := ((hparameter r (by simpa only [abs_of_pos hr] using hrε)).continuousAt).sub hcenter
  have he : ∀ᶠ b in nhds b0, g (0,b) < g (-r,b) ∧ g (0,b) < g (r,b) := by
    filter_upwards [hleftC.eventually (eventually_gt_nhds (sub_pos.mpr hleft)),
      hrightC.eventually (eventually_gt_nhds (sub_pos.mpr hright))] with b hl hb
    exact ⟨sub_pos.mp hl,sub_pos.mp hb⟩
  obtain ⟨η,hη,hηbound⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r,min η (ε/2),hr,hrR,lt_min hη (half_pos hε),?_⟩
  intro b hb
  have hbε : |b-b0| < ε := (hb.trans_le (min_le_right _ _)).trans (half_lt_self hε)
  have hbη : dist b b0 < η := by
    rw [Real.dist_eq]
    exact hb.trans_le (min_le_left _ _)
  have hends := hηbound hbη
  apply interval_minimum_interior hr ?_ ?_ hends.1 hends.2
  · intro t ht
    exact (hslice t b ((abs_le.mpr ht).trans_lt hrε) hbε).continuousAt.continuousWithinAt
  · intro t ht
    exact (hslice t b ((abs_le.mpr ⟨ht.1.le,ht.2.le⟩).trans_lt hrε) hbε).differentiableAt

end Pinning.Lattice
