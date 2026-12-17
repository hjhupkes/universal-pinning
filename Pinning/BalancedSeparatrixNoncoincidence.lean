import Pinning.BalancedEntireSeparatrices
import Pinning.AnalyticCurveCharts
import Pinning.ReciprocalTransition
import Pinning.RadoRemovability

set_option autoImplicit false
noncomputable section
open Complex Filter Set
open scoped Topology
namespace Pinning

/-- Opposite contraction dynamics exclude common germs for two entire
regular curves with distinct, excluded endpoint states. The proof uses
the compact-annulus maximum principle, not a separatrix theorem. -/
theorem opposite_contraction_curves_no_common_germ
    {S T : ℂ → ℂ × ℂ} {F G : (ℂ × ℂ) → ℂ × ℂ} {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρ1 : ‖ρ‖ < 1)
    (hS : Differentiable ℂ S) (hT : Differentiable ℂ T)
    (hTinj : Function.Injective T) (hTimm : ∀ w, deriv T w ≠ 0)
    (hSF : ∀ z, F (S z) = S (ρ*z))
    (hTF : ∀ z, F (T z) = T (ρ⁻¹*z))
    (hSG : ∀ z, G (S z) = S (ρ⁻¹*z))
    (hTG : ∀ z, G (T z) = T (ρ*z))
    (hends : (∀ z, S z ≠ T 0) ∧ (∀ w, S 0 ≠ T w)) :
    ∀ z w, ¬curveGermCoincidence S T z w := by
  have hSa : AnalyticOnNhd ℂ S univ := fun z _ => hS.analyticAt z
  have hTa : AnalyticOnNhd ℂ T univ := fun z _ => hT.analyticAt z
  have hcharts : HasRegularCurveCharts S T := by
    intro z w heq
    obtain ⟨ψ,V,W,hV,hVc,hz,hW,hw,hψ,hcomp,hψz,hchart⟩ :=
      immersed_analytic_curve_local_chart (hS.analyticAt z) (fun u => hT.analyticAt u)
        (hT w).hasDerivAt (hTimm w) heq
    exact ⟨V,W,ψ,hV,hVc,hz,hW,hw,hψ,hcomp,hψz,hchart⟩
  let U := curveOverlapDomain S T
  let H := curveOverlapTransition S T
  have hU : IsOpen U := curve_overlap_domain_open S T
  have hHa : AnalyticOnNhd ℂ H U := curve_overlap_transition_analytic hTinj
  have hgraph : IsClosed (finiteTransitionGraph U H) :=
    curve_overlap_graph_closed hSa hTa hTinj hcharts
  have hHnz : ∀ z ∈ U, H z ≠ 0 := curve_overlap_transition_nonzero hends.1
  have hzero : (0 : ℂ) ∉ U := curve_overlap_excludes_zero hends.2
  have hmatch : ∀ z ∈ U, S z = T (H z) := by
    intro z hz
    exact curve_germ_coincidence_value (curve_overlap_transition_spec hz)
  have hUiff : ∀ z, ρ*z ∈ U ↔ z ∈ U :=
    curve_overlap_domain_scaling hρ0 hSF hTF hSG hTG
  have hTFdiv : ∀ z, F (T z) = T (z/ρ) := by
    intro z
    simpa [div_eq_mul_inv,mul_comm] using hTF z
  have hHscale : ∀ z ∈ U, H (ρ*z) = H z/ρ :=
    transition_scaling hTinj hSF hTFdiv hmatch (fun z hz => (hUiff z).mpr hz)
  intro z w hcommon
  have hUne : U.Nonempty := ⟨z,w,hcommon⟩
  apply continuous_reciprocal_overlap_impossible hρ0 hρ1 hS hT.continuous.continuousAt
    (hends.2 0)
    (reciprocal_extension_continuous hU hHa.continuousOn hHnz hgraph).continuousOn
    (fun z _ hz => reciprocal_extension_differentiable_on_nonzero hU hHa hHnz z hz)
    (reciprocal_extension_zero hzero)
    (reciprocal_extension_nontrivial hUne hHnz)
    (reciprocal_extension_scaling hUiff hHscale)
    (reciprocal_extension_matching hHnz hmatch)

/-- The concrete balanced cubic spatial map has no common stable/unstable
analytic germ, for every positive spacing. No external theorem is an input. -/
theorem balanced_separatrices_no_common_germ {h : ℝ} (hh : 0 < h) :
    ∀ z w, ¬curveGermCoincidence (stableOne h) (unstableZero h) z w := by
  have hρ0 := (balanced_rho_bounds hh).1
  have hSG : ∀ z, spatialInverse (1/2) (h:ℂ) (stableOne h z) =
      stableOne h ((balancedRho h)⁻¹*z) := by
    intro z
    have he := stable_one_equivariance hh ((balancedRho h)⁻¹*z)
    have hc : balancedRho h*((balancedRho h)⁻¹*z) = z := by field_simp
    rw [hc] at he
    rw [← he,(spatial_map_biholomorphic (1/2) (h:ℂ)).1]
  apply opposite_contraction_curves_no_common_germ hρ0 (balanced_rho_bounds hh).2.2
    (stable_one_entire hh) (unstable_zero_entire hh)
    (unstable_zero_injective hh) (unstable_zero_immersion hh)
    (stable_one_equivariance hh) ?_ hSG (unstable_zero_inverse_equivariance hh)
    (separatrix_opposite_endpoints hh)
  intro z
  simpa [div_eq_mul_inv,mul_comm] using unstable_zero_equivariance hh z

end Pinning