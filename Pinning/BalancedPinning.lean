import Pinning.BalancedCoreCurveCapture
import Pinning.BalancedSeparatrixNoncoincidence

set_option autoImplicit false
noncomputable section
open Complex Filter Set
open scoped Topology
namespace Pinning
open Pinning.Lattice

/-- Isolation for actual increasing balanced fronts, with no geometric input. -/
theorem balanced_front_stationary_isolated {d : ℝ} (hd : 0 < d)
    {w : ℤ → ℝ} (hw : IncreasingFront (1/2) d w) : StationaryIsolated d w := by
  let h : ℝ := Real.sqrt d⁻¹
  have hh : 0 < h := Real.sqrt_pos.mpr (inv_pos.mpr hd)
  have hscale : h^2*d=1 := by
    dsimp [h]
    rw [Real.sq_sqrt (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']
  have hS : AnalyticOnNhd ℂ (stableOne h) univ :=
    fun z _ => (stable_one_entire hh).analyticAt z
  have hT : AnalyticOnNhd ℂ (unstableZero h) univ :=
    fun z _ => (unstable_zero_entire hh).analyticAt z
  exact stationary_isolation_of_curve_capture hd hw.2.2.1 hS
    (regular_curve_charts_of_immersion hS hT (unstable_zero_immersion hh))
    (balanced_separatrices_no_common_germ hh)
    (balanced_core_curve_capture hd hh hscale hw)

/-- The literal all-diffusion pinning conclusion: no isolation, transversality,
or positive-width premise is imported. -/
theorem homogeneous_pinning_all_diffusions {d : ℝ} (hd : 0 < d) :
    (∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      Set.Icc (1/2-ε) (1/2+ε) ⊆ pinningSet d) ∧
      sInf (pinningSet d) < 1/2 ∧ 1/2 < sSup (pinningSet d) := by
  exact homogeneous_pinning_from_note_isolation hd
    (fun _ hw _ => balanced_front_stationary_isolated hd hw)

end Pinning
