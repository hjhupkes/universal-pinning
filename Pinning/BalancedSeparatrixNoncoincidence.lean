import Pinning.BalancedEntireSeparatrices
import Pinning.ReciprocalTransition
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
noncomputable section
namespace Pinning

open Complex Filter
open scoped Topology

/-- Once the parameter change is reciprocal-linear, distinct endpoint
values contradict Liouville. No separatrix theorem is an input. -/
theorem reciprocal_entire_curves_impossible
    {S T : ℂ → ℂ × ℂ} {c : ℂ} (_hc : c ≠ 0)
    (hS : Differentiable ℂ S) (hT : ContinuousAt T 0)
    (hend : S 0 ≠ T 0)
    (hmatch : ∀ z : ℂ, z ≠ 0 → S z = T ((c*z)⁻¹)) : False := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (nhds 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  have harg : Tendsto (fun z : ℂ => (c*z)⁻¹) (cocompact ℂ) (nhds 0) := by
    simpa only [mul_inv_rev, zero_mul] using hi.mul_const c⁻¹
  have ht : Tendsto S (cocompact ℂ) (nhds (T 0)) := by
    apply (hT.tendsto.comp harg).congr'
    filter_upwards [isCompact_singleton.compl_mem_cocompact] with z hz
    exact (hmatch z (by simpa using hz)).symm
  exact hend (hS.apply_eq_of_tendsto_cocompact 0 ht)

open Set Metric

/-- Integer iterates of a nonzero scaling preserve an invariant function. -/
theorem scaling_invariant_zpow {q : ℂ → ℂ} {ρ : ℂ} (hρ : ρ ≠ 0)
    (hs : ∀ z, q (ρ*z) = q z) (n : ℤ) (z : ℂ) :
    q (ρ^n*z) = q z := by
  have hi (w : ℂ) : q (ρ⁻¹*w) = q w := by
    have hh := hs (ρ⁻¹*w)
    simpa [← mul_assoc, hρ] using hh.symm
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one₀ hρ, show ρ^(n : ℤ)*ρ*z = ρ*(ρ^(n : ℤ)*z) by ring, hs, ih]
  | pred n ih =>
    rw [zpow_sub_one₀ hρ, show ρ^(-(n : ℤ))*ρ⁻¹*z = ρ⁻¹*(ρ^(-(n : ℤ))*z) by ring, hi, ih]

/-- Scaling puts each nonzero complex number in one fixed compact annulus. -/
theorem scaling_into_compact_annulus {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ‖ρ‖ < 1)
    {z : ℂ} (hz : z ≠ 0) :
    ∃ n : ℤ, 1 ≤ ‖ρ^n*z‖ ∧ ‖ρ^n*z‖ ≤ ‖ρ‖⁻¹ := by
  have hp : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  have hb : 1 < ‖ρ‖⁻¹ := (one_lt_inv₀ hp).mpr hρ1
  obtain ⟨n, hn0, hn1⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hz) hb
  refine ⟨n, ?_, ?_⟩
  · rw [norm_mul, norm_zpow]
    have he : (‖ρ‖⁻¹)^n * ‖ρ‖^n = 1 := by
      rw [inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ (ne_of_gt hp))]
    nlinarith [mul_le_mul_of_nonneg_right hn0 (le_of_lt (zpow_pos hp n))]
  · rw [norm_mul, norm_zpow]
    have hh := mul_lt_mul_of_pos_right hn1 (zpow_pos hp n)
    have he : (‖ρ‖⁻¹)^(n+1)*‖ρ‖^n = ‖ρ‖⁻¹ := by
      rw [zpow_add_one₀ (inv_ne_zero (ne_of_gt hp)), inv_zpow]
      field_simp
    rw [he] at hh
    simpa [mul_comm] using hh.le

/-- A positive global norm maximum propagates through the punctured plane,
although differentiability is only assumed off the zero set. -/
theorem punctured_constant_of_positive_maximum {q : ℂ → ℂ} {z₀ : ℂ}
    (hc : ContinuousOn q {z | z ≠ 0})
    (hd : ∀ z, z ≠ 0 → q z ≠ 0 → DifferentiableAt ℂ q z)
    (hz₀ : z₀ ≠ 0) (hq₀ : q z₀ ≠ 0)
    (hm : ∀ z, z ≠ 0 → ‖q z‖ ≤ ‖q z₀‖) :
    ∀ z, z ≠ 0 → q z = q z₀ := by
  let V : Set ℂ := {z | z ≠ 0}
  have hVo : IsOpen V := isOpen_ne
  have hVp : IsPreconnected V := by
    convert (isConnected_compl_singleton_of_one_lt_rank
      (by simp) (0 : ℂ)).isPreconnected using 1
    ext z
    simp [V]
  letI : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hVp
  let s : Set V := {z | q z = q z₀}
  have hsclosed : IsClosed s := by
    exact isClosed_eq hc.domRestrict continuous_const
  have hsopen : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hqz : q z ≠ 0 := by rw [show q z = q z₀ from hz]; exact hq₀
    have hdz : ∀ᶠ w in nhds (z : ℂ), DifferentiableAt ℂ q w := by
      filter_upwards [hVo.mem_nhds z.property,
        (hc.continuousAt (hVo.mem_nhds z.property)).eventually_ne hqz] with w hw hwq
      exact hd w hw hwq
    have hmax : IsLocalMax (norm ∘ q) (z : ℂ) := by
      filter_upwards [hVo.mem_nhds z.property] with w hw
      simpa only [Function.comp_apply, show q z = q z₀ from hz] using hm w hw
    have he := Complex.eventually_eq_of_isLocalMax_norm hdz hmax
    have he' := continuous_subtype_val.continuousAt.tendsto.eventually he
    filter_upwards [he'] with w hw
    exact hw.trans hz
  have hsuniv : s = univ := (show IsClopen s from ⟨hsclosed, hsopen⟩).eq_univ
    ⟨⟨z₀, hz₀⟩, rfl⟩
  intro z hz
  exact (show (⟨z, hz⟩ : V) ∈ s by rw [hsuniv]; trivial)

/-- Discrete scaling replaces Radó removability in the balanced application.
No differentiability at zero or discreteness of the zero set is assumed. -/
theorem scaling_invariant_holomorphic_off_zeros_constant {q : ℂ → ℂ} {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρ1 : ‖ρ‖ < 1)
    (hc : ContinuousOn q {z | z ≠ 0})
    (hd : ∀ z, z ≠ 0 → q z ≠ 0 → DifferentiableAt ℂ q z)
    (hs : ∀ z, q (ρ*z) = q z)
    (hne : ∃ z, z ≠ 0 ∧ q z ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, z ≠ 0 → q z = c := by
  let K : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ ‖ρ‖⁻¹}
  have hK : IsCompact K := by
    convert (isCompact_closedBall (0 : ℂ) ‖ρ‖⁻¹).inter_right
      (isClosed_le (continuous_const : Continuous (fun _ : ℂ => (1 : ℝ))) continuous_norm) using 1
    ext z
    simp [K, and_comm]
  have hKsub : K ⊆ {z | z ≠ 0} := by
    intro z hz hz0
    change 1 ≤ ‖z‖ ∧ ‖z‖ ≤ ‖ρ‖⁻¹ at hz
    rw [hz0, norm_zero] at hz
    linarith [hz.1]
  have hKne : K.Nonempty := by
    refine ⟨1, ?_⟩
    change 1 ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ ‖ρ‖⁻¹
    simpa using (show (1 : ℝ) ≤ 1 ∧ 1 ≤ ‖ρ‖⁻¹ from
      ⟨le_rfl, ((one_lt_inv₀ (norm_pos_iff.mpr hρ0)).mpr hρ1).le⟩)
  obtain ⟨z₀, hz₀K, hmaxK⟩ := hK.exists_isMaxOn hKne (hc.mono hKsub).norm
  have hm : ∀ z, z ≠ 0 → ‖q z‖ ≤ ‖q z₀‖ := by
    intro z hz
    obtain ⟨n, hn⟩ := scaling_into_compact_annulus hρ0 hρ1 hz
    have hh := hmaxK hn
    change ‖q (ρ^n*z)‖ ≤ ‖q z₀‖ at hh
    rwa [scaling_invariant_zpow hρ0 hs] at hh
  have hq₀ : q z₀ ≠ 0 := by
    obtain ⟨w, hw, hwq⟩ := hne
    intro he
    have hh := hm w hw
    rw [he, norm_zero] at hh
    exact hwq (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  exact ⟨q z₀, hq₀, punctured_constant_of_positive_maximum hc hd
    (hKsub hz₀K) hq₀ hm⟩

/-- The reciprocal extension is linear without assuming any derivative
at its zero set. Global scaling supplies the compact maximum argument. -/
theorem contraction_homogeneity_linear_off_zero {g : ℂ → ℂ} {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρ1 : ‖ρ‖ < 1)
    (hc : ContinuousOn g {z | z ≠ 0})
    (hd : ∀ z, z ≠ 0 → g z ≠ 0 → DifferentiableAt ℂ g z)
    (hg0 : g 0 = 0) (hne : ∃ z, g z ≠ 0)
    (hs : ∀ z, g (ρ*z) = ρ*g z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, g z = c*z := by
  let q : ℂ → ℂ := fun z => g z/z
  have hqc : ContinuousOn q {z | z ≠ 0} :=
    hc.div continuousOn_id (fun _ hz => hz)
  have hqd : ∀ z, z ≠ 0 → q z ≠ 0 → DifferentiableAt ℂ q z := by
    intro z hz hqz
    have hgz : g z ≠ 0 := by
      intro he
      exact hqz (by simp [q, he])
    exact (hd z hz hgz).div differentiableAt_id hz
  have hqs : ∀ z, q (ρ*z) = q z := by
    intro z
    dsimp [q]
    rw [hs]
    exact mul_div_mul_left _ _ hρ0
  have hqne : ∃ z, z ≠ 0 ∧ q z ≠ 0 := by
    obtain ⟨z, hz⟩ := hne
    have hz0 : z ≠ 0 := by intro he; exact hz (he ▸ hg0)
    exact ⟨z, hz0, div_ne_zero hz hz0⟩
  obtain ⟨c, hc0, hlin⟩ := scaling_invariant_holomorphic_off_zeros_constant
    hρ0 hρ1 hqc hqd hqs hqne
  refine ⟨c, hc0, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz, hg0]
  · exact (div_eq_iff hz).mp (hlin z hz)

/-- Exact no-overlap terminal conclusion from the continuous reciprocal
extension. All regularity assumptions at the zero set have been removed. -/
theorem continuous_reciprocal_overlap_impossible
    {S T : ℂ → ℂ × ℂ} {g : ℂ → ℂ} {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρ1 : ‖ρ‖ < 1)
    (hS : Differentiable ℂ S) (hT : ContinuousAt T 0)
    (hend : S 0 ≠ T 0)
    (hc : ContinuousOn g {z | z ≠ 0})
    (hd : ∀ z, z ≠ 0 → g z ≠ 0 → DifferentiableAt ℂ g z)
    (hg0 : g 0 = 0) (hne : ∃ z, g z ≠ 0)
    (hs : ∀ z, g (ρ*z) = ρ*g z)
    (hmatch : ∀ z, g z ≠ 0 → S z = T ((g z)⁻¹)) : False := by
  obtain ⟨c, hc0, hlin⟩ := contraction_homogeneity_linear_off_zero
    hρ0 hρ1 hc hd hg0 hne hs
  apply reciprocal_entire_curves_impossible hc0 hS hT hend
  intro z hz
  rw [← hlin z]
  exact hmatch z (by rw [hlin z]; exact mul_ne_zero hc0 hz)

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
