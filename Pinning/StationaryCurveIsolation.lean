import Pinning.IncreasingFrontPersistence
import Pinning.ReciprocalTransition

set_option autoImplicit false
noncomputable section
namespace Pinning

open Complex Filter Set
open scoped Topology
open Pinning.Lattice

/-- Capturing fixed local strands includes continuity of their parameters.
This guards against other portions of nonproper entire immersed curves. -/
def HasStationaryCurveCapture (d : ℝ) (w : ℤ → ℝ)
    (S T : ℂ → ℂ × ℂ) : Prop :=
  ∃ (j : ℤ) (η : ℝ) (σ τ : LatticeL2 → ℂ), 0 < η ∧
    ContinuousAt σ 0 ∧ ContinuousAt τ 0 ∧
    ∀ x : LatticeL2, ‖x‖ < η →
      (∀ k, lineResidual (1/2) d (fun i => w i+x i) k=0) →
      (((w j+x j:ℝ):ℂ),((w (j+1)+x (j+1):ℝ):ℂ))=S (σ x) ∧
      (((w j+x j:ℝ):ℂ),((w (j+1)+x (j+1):ℝ):ℂ))=T (τ x)

/-- A fully local geometric-to-lattice implication. Its application must
construct the capture and rule out common germs for the actual curves. -/
theorem stationary_isolation_of_curve_capture {d : ℝ} (hd : 0 < d)
    {w : ℤ → ℝ} (hstat : ∀ k, lineResidual (1/2) d w k=0)
    {S T : ℂ → ℂ × ℂ} (hS : AnalyticOnNhd ℂ S univ)
    (hcharts : HasRegularCurveCharts S T)
    (hno : ∀ z t, ¬curveGermCoincidence S T z t)
    (hcap : HasStationaryCurveCapture d w S T) : StationaryIsolated d w := by
  obtain ⟨j, η, σ, τ, hη, hσ, hτ, hc⟩ := hcap
  have hzero := hc 0 (by simpa using hη) (by simpa using hstat)
  have hzero' : ((w j:ℂ),(w (j+1):ℂ))=S (σ 0) ∧
      ((w j:ℂ),(w (j+1):ℂ))=T (τ 0) := by simpa using hzero
  have heq : S (σ 0)=T (τ 0) := hzero'.1.symm.trans hzero'.2
  obtain ⟨A, B, hA, hσA, hB, hτB, hisol⟩ :=
    curve_intersection_locally_isolated hS hcharts heq (hno (σ 0) (τ 0))
  have hn : ∀ᶠ x in nhds (0:LatticeL2), σ x ∈ A ∧ τ x ∈ B :=
    (hσ.eventually (hA.mem_nhds hσA)).and (hτ.eventually (hB.mem_nhds hτB))
  obtain ⟨δ, hδ, hδn⟩ := Metric.eventually_nhds_iff.mp hn
  let K : Set (ℝ × ℝ) := {p | ∃ z ∈ A, ∃ t ∈ B,
    ((p.1:ℂ),(p.2:ℂ))=S z ∧ ((p.1:ℂ),(p.2:ℂ))=T t}
  apply stationary_isolation_of_isolated_pair hd hstat j K
    (ρ:=min η δ) (r:=1) (lt_min hη hδ) (by norm_num)
  · intro x hx hxstat
    have hAB : σ x ∈ A ∧ τ x ∈ B :=
      hδn (by simpa [dist_zero_right] using hx.trans_le (min_le_right η δ))
    have hp := hc x (hx.trans_le (min_le_left η δ)) hxstat
    exact ⟨σ x, hAB.1, τ x, hAB.2, hp⟩
  · intro p hp _
    obtain ⟨z, hz, t, ht, hzp, htp⟩ := hp
    have hz0 : z=σ 0 := hisol z hz t ht (hzp.symm.trans htp)
    have he : ((p.1:ℂ),(p.2:ℂ))=((w j:ℂ),(w (j+1):ℂ)) := by
      rw [hzp, hz0, ← hzero'.1]
    apply Prod.ext
    · exact Complex.ofReal_injective (congrArg Prod.fst he)
    · exact Complex.ofReal_injective (congrArg Prod.snd he)

end Pinning
