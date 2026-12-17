import Junction.NearbyStationaryFront
import Junction.ScalarMinimumPersistence

namespace PinningNote
open Junction
noncomputable section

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

theorem analytic_interior_minimum {g : ℝ × ℝ → ℝ} {b0 : ℝ}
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

/-- Uniform neighborhood where every supplied stationary connection
    retains range and order, using tail convexity and finitely many core gaps. -/
theorem uniformly_nearby_quarter {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, s (k+1) < s k)
    (hl : Filter.Tendsto s Filter.atBot (nhds 1))
    (hr : Filter.Tendsto s Filter.atTop (nhds 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ ∀ (b : ℝ) (u : ℤ → ℝ),
      |b-1/2| < 1/4 → (∀ k, |u k-s k| < ρ) →
      Filter.Tendsto u Filter.atBot (nhds 1) →
      Filter.Tendsto u Filter.atTop (nhds 0) →
      (∀ k, lineResidual b d u k=0) →
      (∀ k, 0 < u k ∧ u k < 1) ∧ StrictAnti u := by
  obtain ⟨L,hL⟩ := Filter.eventually_atBot.mp
    (hl.eventually (eventually_gt_nhds (by norm_num : (7/8:ℝ)<1)))
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp
    (hr.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/8)))
  obtain ⟨r,hrpos,hmargin⟩ := finite_strict_step_margin hs (Finset.Icc L R)
  refine ⟨min r (1/8),lt_min hrpos (by norm_num),min_le_right _ _,?_⟩
  intro b u hb hclose huL huR heq
  have hb0 : 0 < b := by have hh := abs_lt.mp hb; linarith
  have hb1 : b < 1 := by have hh := abs_lt.mp hb; linarith
  have hu := stationary_line_strict_range hb0 hb1 hd huL huR heq
  have hhigh : ∀ j ≤ L, b < u j := by
    intro j hj
    have hc := (abs_lt.mp (hclose j)).1
    have hsmall := min_le_right r (1/8:ℝ)
    have hparam := (abs_lt.mp hb).2
    linarith [hL j hj]
  have hlow : ∀ j ≥ R, u j < b := by
    intro j hj
    have hc := (abs_lt.mp (hclose j)).2
    have hsmall := min_le_right r (1/8:ℝ)
    have hparam := (abs_lt.mp hb).1
    linarith [hR j hj]
  refine ⟨hu,strictAnti_int_of_succ_lt (fun k => ?_)⟩
  by_cases hkL : k < L
  · exact stationary_high_tail_strict_step hd hu heq hhigh hkL
  · by_cases hkR : R ≤ k
    · exact stationary_low_tail_strict_step hd hu heq hlow hkR
    · have hgap := hmargin k (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      have hm := min_le_left r (1/8:ℝ)
      have h0 := (abs_lt.mp (hclose k)).1
      have h1 := (abs_lt.mp (hclose (k+1))).2
      linarith

/-- Complete range, end-state and order preservation for the actual
    square-summable perturbations used in the analytic persistence proof.
    The perturbed stationary equations are explicit hypotheses. -/
theorem nearby_l2_quarter {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, s (k+1) < s k)
    (hl : Filter.Tendsto s Filter.atBot (nhds 1))
    (hr : Filter.Tendsto s Filter.atTop (nhds 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ ∀ (b : ℝ) (v : LatticeL2),
      |b-1/2| < 1/4 → ‖v‖ < ρ →
      (∀ k, lineResidual b d (fun j => s j+v j) k=0) →
      (∀ k, 0 < s k+v k ∧ s k+v k < 1) ∧
      StrictAnti (fun k => s k+v k) ∧
      Filter.Tendsto (fun k => s k+v k) Filter.atBot (nhds 1) ∧
      Filter.Tendsto (fun k => s k+v k) Filter.atTop (nhds 0) := by
  obtain ⟨ρ,hρ,hρsmall,hnear⟩ := uniformly_nearby_quarter hd hs hl hr
  refine ⟨ρ,hρ,hρsmall,?_⟩
  intro b v hb hv heq
  have hv0 := real_l2_sequence_tendsto_cofinite_zero (lp.memℓp v)
  have huL : Filter.Tendsto (fun k => s k+v k) Filter.atBot (nhds 1) := by
    simpa using hl.add (hv0.mono_left Filter.atBot_le_cofinite)
  have huR : Filter.Tendsto (fun k => s k+v k) Filter.atTop (nhds 0) := by
    simpa using hr.add (hv0.mono_left Filter.atTop_le_cofinite)
  have hclose : ∀ k, |s k+v k-s k| < ρ := by
    intro k
    simpa only [add_sub_cancel_left,Real.norm_eq_abs] using
      (lp.norm_apply_le_norm (by norm_num : (2:ENNReal)≠0) v k).trans_lt hv
  have hh := hnear b (fun k => s k+v k) hb hclose huL huR heq
  exact ⟨hh.1,hh.2,huL,huR⟩

/-- The increasing orientation and the parameter interval used in the paper. -/
theorem nearby_increasing_front {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ} (hs : StrictMono s)
    (hl : Filter.Tendsto s Filter.atBot (nhds 0)) (hr : Filter.Tendsto s Filter.atTop (nhds 1)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ) (w : LatticeL2), 1/4<a → a<3/4 → ‖w‖<r →
      (∀ k, lineResidual a d (fun j => s j+w j) k=0) →
      StrictMono (fun j => s j+w j) ∧ ∀ j, 0<s j+w j ∧ s j+w j<1 := by
  let v := fun j => 1-s j
  have hl' : Filter.Tendsto v Filter.atBot (nhds 1) := by
    simpa [v] using (tendsto_const_nhds (x:=(1:ℝ))).sub hl
  have hr' : Filter.Tendsto v Filter.atTop (nhds 0) := by
    simpa [v] using (tendsto_const_nhds (x:=(1:ℝ))).sub hr
  have hstep (k : ℤ) : v (k+1)<v k := sub_lt_sub_left (hs (by omega : k<k+1)) 1
  obtain ⟨r,hpos,_,h⟩ := nearby_l2_quarter hd hstep hl' hr'
  refine ⟨r,hpos,?_⟩
  intro a w ha hb hw he
  have eq (j : ℤ) : v j + (-w) j = 1-(s j+w j) := by
    change 1-s j + -w j = _; ring
  have hstat (k : ℤ) : lineResidual (1-a) d (fun j => v j+(-w) j) k=0 := by
    simp_rw [eq]
    rw [line_state_reflection,he,neg_zero]
  obtain ⟨hrange,hanti,_,_⟩ := h (1-a) (-w) (abs_lt.mpr ⟨by linarith,by linarith⟩)
    (by simpa using hw) hstat
  constructor
  · intro j k hjk
    have H := hanti hjk
    change v k + (-w) k < v j + (-w) j at H
    rw [eq,eq] at H
    linarith
  · intro j
    have H := hrange j
    rw [eq] at H
    constructor <;> linarith [H.1,H.2]

end
end PinningNote
