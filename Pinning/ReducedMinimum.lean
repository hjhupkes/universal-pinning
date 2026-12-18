import Pinning.LyapunovSchmidtReduction
import Pinning.ScalarMinimumPersistence

set_option autoImplicit false
noncomputable section
namespace Pinning

open Pinning.Lattice

open Filter

/-- Differentiate the rank-one range equation along its analytic graph at balance. -/
theorem reduced_derivatives_at_balance {A : LatticeL2 → LatticeL2} {H : LatticeL2 →L[ℝ] LatticeL2}
    (hH : HasFDerivAt A H 0) (hsym : IsSelfAdjoint H) {φ : LatticeL2}
    (hker : H φ=0) (hspan : ∀ v, H v=0 → ∃ a : ℝ, v=a • φ) (hunit : ‖φ‖=1)
    {y : ℝ → LatticeL2} {G : ℝ → ℝ} (hy : DifferentiableAt ℝ y 0) (hy0 : y 0=0)
    (hg : DifferentiableAt ℝ G 0) (hort : ∀ᶠ s in nhds 0, inner ℝ φ (y s)=0)
    (heq : ∀ᶠ s in nhds 0, A (s • φ + y s) = G s • φ) :
    deriv y 0 = 0 ∧ deriv G 0 = 0 := by
  let L : ℝ →L[ℝ] LatticeL2 := (ContinuousLinearMap.id ℝ ℝ).smulRight φ
  have hL (s : ℝ) : HasDerivAt (fun r : ℝ => r • φ) φ s := by
    convert (L.hasDerivAt (x:=s)) using 1 <;> (try funext x) <;>
      simp [L,ContinuousLinearMap.smulRight_apply]
  have lhs := hH.comp_hasDerivAt_of_eq 0 ((hL 0).add hy.hasDerivAt) (by simp [hy0])
  have rhs := hg.hasDerivAt.smul_const φ
  have e : H (φ+deriv y 0) = deriv G 0 • φ := lhs.unique (rhs.congr_of_eventuallyEq heq)
  rw [map_add,hker,zero_add] at e
  have hzero : inner ℝ (H (deriv y 0)) φ = 0 := by
    calc
      _ = inner ℝ (deriv y 0) (H φ) := hsym.isSymmetric _ _
      _ = 0 := by rw [hker,inner_zero_right]
  rw [e,real_inner_smul_left,real_inner_self_eq_norm_sq,hunit] at hzero
  have hG : deriv G 0 = 0 := by linarith
  rw [hG,zero_smul] at e
  obtain ⟨a,ha⟩ := hspan _ e
  have ho := orthogonal_curve_derivative hy.hasDerivAt hort
  rw [ha,real_inner_smul_right,real_inner_self_eq_norm_sq,hunit] at ho
  have : a=0 := by linarith
  exact ⟨by simpa [this] using ha,hG⟩

/-- Choose the scalar interval inside a prescribed profile ball, with a closed parameter interval. -/
theorem reduced_minimum_in_ball {g : ℝ × ℝ → ℝ} {w : ℝ × ℝ → LatticeL2}
    {b : ℝ} (hg : AnalyticAt ℝ g (0,b))
    (hm : IsLocalMin (fun t => g (t,b)) 0)
    (hn : ¬ ∀ᶠ t in nhds (0:ℝ), g (t,b)=g (0,b))
    (hw : ContinuousAt w (0,b)) (hz : w (0,b)=0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r η : ℝ, 0<r ∧ 0<η ∧ ∀ a : ℝ, |a-b| ≤ η →
      ∃ s ∈ Set.Ioo (-r) r, IsMinOn (fun t => g (t,a)) (Set.Icc (-r) r) s ∧
        HasDerivAt (fun t => g (t,a)) 0 s ∧ ‖w (s,a)‖ < ρ := by
  have he := hw.norm.eventually (eventually_lt_nhds (by simpa [hz] using hρ : ‖w (0,b)‖ < ρ))
  obtain ⟨R,hR,hs⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨r,δ,hr,hrR,hδ,h⟩ := analytic_scalar_minimum_persistence hg hm hn hR
  refine ⟨r,(min R δ)/2,hr,half_pos (lt_min hR hδ),?_⟩
  intro a ha
  have hlt := ha.trans_lt (half_lt_self (lt_min hR hδ))
  obtain ⟨s,hsi,hder,hmin⟩ := h a (hlt.trans_le (min_le_right _ _))
  refine ⟨s,hsi,hmin,hder,hs ?_⟩
  simpa [Prod.dist_eq,Real.dist_eq] using
    (max_lt ( (abs_lt.mpr hsi).trans hrR) (hlt.trans_le (min_le_left _ _)))

end Pinning
