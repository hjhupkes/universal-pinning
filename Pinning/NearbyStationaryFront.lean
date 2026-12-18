import Pinning.BalancedHessian
import Pinning.StationaryFrontOrder

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

theorem finite_strict_step_margin {s : ℤ → ℝ} (hs : ∀ k, s (k+1) < s k)
    (F : Finset ℤ) : ∃ r : ℝ, 0 < r ∧ ∀ k ∈ F, 2*r < s k-s (k+1) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert k F hk ih =>
    obtain ⟨r,hr,hF⟩ := ih
    have hg : 0 < s k-s (k+1) := sub_pos.mpr (hs k)
    refine ⟨min r ((s k-s (k+1))/4),lt_min hr (by positivity),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have hh := min_le_right r ((s j-s (j+1))/4)
      linarith
    · have hh := min_le_left r ((s k-s (k+1))/4)
      linarith [hF j hj]

/-- Uniform neighborhood where every supplied stationary connection
    retains range and order, using tail convexity and finitely many core gaps. -/
theorem uniformly_nearby_stationary_front {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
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
theorem nearby_stationary_l2_front {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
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
  obtain ⟨ρ,hρ,hρsmall,hnear⟩ := uniformly_nearby_stationary_front hd hs hl hr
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

end Pinning.Lattice

namespace Pinning

open Pinning.Lattice Filter

/-- Strict increase of nearby solutions for parameters between one quarter and three quarters. -/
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
  obtain ⟨r,hpos,_,h⟩ := nearby_stationary_l2_front hd hstep hl' hr'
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

end Pinning
