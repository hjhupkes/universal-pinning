import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin

set_option autoImplicit false
noncomputable section
open Filter Set Metric
open scoped Topology
namespace PinningNote

/-- A regular scalar projection gives a single analytic candidate for every
nearby matching pair of two parametrized plane curves. -/
theorem analytic_curve_local_chart
    {S T : ℂ → ℂ × ℂ} {z w : ℂ} (π : (ℂ × ℂ) →L[ℂ] ℂ)
    (hS : AnalyticAt ℂ S z) (hT : ∀ r, AnalyticAt ℂ T r)
    (hregular : deriv (fun r => π (T r)) w ≠ 0) (heq : S z = T w) :
    ∃ (ψ : ℂ → ℂ) (V W : Set ℂ),
      IsOpen V ∧ IsPreconnected V ∧ z ∈ V ∧ IsOpen W ∧ w ∈ W ∧
      AnalyticOnNhd ℂ ψ V ∧ AnalyticOnNhd ℂ (T ∘ ψ) V ∧
      ψ z = w ∧
      ∀ q ∈ V, ∀ r ∈ W, S q = T r → r = ψ q := by
  let t : ℂ → ℂ := fun r => π (T r)
  let s : ℂ → ℂ := fun q => π (S q)
  have hta : AnalyticAt ℂ t w := (π.analyticAt (T w)).comp (hT w)
  have hsa : AnalyticAt ℂ s z := (π.analyticAt (S z)).comp hS
  let r : ℂ → ℂ := hta.hasStrictDerivAt.localInverse _ _ _ hregular
  have hra : AnalyticAt ℂ r (t w) := hta.analyticAt_localInverse hregular
  have hleft : ∀ᶠ u in nhds w, r (t u) = u :=
    hta.hasStrictDerivAt.eventually_left_inverse hregular
  have hrw : r (t w) = w := hleft.self_of_nhds
  have hst : s z = t w := congrArg π heq
  let ψ : ℂ → ℂ := r ∘ s
  have hψa : AnalyticAt ℂ ψ z := by
    change AnalyticAt ℂ (r ∘ s) z
    rw [← hst] at hra
    exact hra.comp hsa
  obtain ⟨ε, hε, hball⟩ := hψa.exists_ball_analyticOnNhd
  obtain ⟨W, hW, hWo, hwW⟩ := _root_.eventually_nhds_iff.mp hleft
  refine ⟨ψ, ball z ε, W, isOpen_ball, (convex_ball z ε).isPreconnected, mem_ball_self hε, hWo, hwW,
    hball, ?_, ?_, ?_⟩
  · intro q hq
    exact (hT (ψ q)).comp (hball q hq)
  · change r (s z) = w
    rw [hst, hrw]
  · intro q _ u hu hqu
    change u = r (s q)
    rw [show s q = t u from congrArg π hqu]
    exact (hW u hu).symm

/-- Any nonzero tangent vector has a regular coordinate projection. -/
theorem regular_coordinate_projection {v : ℂ × ℂ} (hv : v ≠ 0) :
    ∃ π : (ℂ × ℂ) →L[ℂ] ℂ, π v ≠ 0 := by
  by_cases h : v.1 = 0
  · refine ⟨ContinuousLinearMap.snd ℂ ℂ ℂ, ?_⟩
    change v.2 ≠ 0
    intro h2
    exact hv (Prod.ext h h2)
  · exact ⟨ContinuousLinearMap.fst ℂ ℂ ℂ, h⟩

/-- The chart exists for an immersed analytic curve, without selecting a
coordinate projection in later geometric arguments. -/
theorem immersed_analytic_curve_local_chart
    {S T : ℂ → ℂ × ℂ} {z w : ℂ} {v : ℂ × ℂ}
    (hS : AnalyticAt ℂ S z) (hT : ∀ r, AnalyticAt ℂ T r)
    (hderiv : HasDerivAt T v w) (hv : v ≠ 0) (heq : S z = T w) :
    ∃ (ψ : ℂ → ℂ) (V W : Set ℂ),
      IsOpen V ∧ IsPreconnected V ∧ z ∈ V ∧ IsOpen W ∧ w ∈ W ∧
      AnalyticOnNhd ℂ ψ V ∧ AnalyticOnNhd ℂ (T ∘ ψ) V ∧
      ψ z = w ∧
      ∀ q ∈ V, ∀ r ∈ W, S q = T r → r = ψ q := by
  obtain ⟨π, hπ⟩ := regular_coordinate_projection hv
  apply analytic_curve_local_chart π hS hT ?_ heq
  change deriv (π ∘ T) w ≠ 0
  rw [(π.hasFDerivAt.comp_hasDerivAt w hderiv).deriv]
  exact hπ

end PinningNote