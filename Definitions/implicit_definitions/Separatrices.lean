import Pinning.PinningAudit
import Pinning.BalancedSeparatrixNoncoincidence

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice Pinning.Series

/- Appendix A. These checks concern the paper's particular map and curves.
   The general theorem of Ushiki is an external result. -/

theorem biholomorphic_map (h : ℂ) :
    let F := spatialMap (1/2) h
    let G := spatialInverse (1/2) h
    Function.Bijective F ∧ Function.LeftInverse G F ∧ Function.RightInverse G F ∧
      (∀ p, AnalyticAt ℂ F p) ∧ (∀ p, AnalyticAt ℂ G p) := by
  obtain ⟨hl, hr, hb, hf, hg⟩ := spatial_map_biholomorphic (1/2) h
  exact ⟨hb, hl, hr, hf, hg⟩

/-- Fixed points and the characteristic roots on either side of the unit circle. -/
theorem saddle_parameters {h : ℝ} (hh : 0 < h) :
    let F := spatialMap (1/2) (h:ℂ)
    let ρ := Real.exp (-characteristicExponent h)
    let unstableRoot := Real.exp (characteristicExponent h)
    F (0,0) = (0,0) ∧ F (1,1) = (1,1) ∧
      0 < ρ ∧ ρ < 1 ∧ 1 < unstableRoot ∧
      ρ^2 - (2+h^2/2)*ρ + 1 = 0 ∧
      unstableRoot^2 - (2+h^2/2)*unstableRoot + 1 = 0 := by
  obtain ⟨h0, h1⟩ := spatial_fixed_points (1/2) h
  obtain ⟨hu, hp, hs, _, hqu, hqs⟩ := balanced_characteristic_roots hh
  exact ⟨h0, h1, hp, hs, hu, hqs, hqu⟩

/-- Forward iteration on S and backward iteration on T approach the respective
    fixed points for every complex parameter. -/
theorem separatrix_limits {h : ℝ} (hh : 0 < h) (s t : ℂ) :
    Tendsto (fun n : ℕ => (spatialMap (1/2) (h:ℂ))^[n] (stableOne h s))
      atTop (nhds (1,1)) ∧
    Tendsto (fun n : ℕ => (spatialInverse (1/2) (h:ℂ))^[n] (unstableZero h t))
      atTop (nhds (0,0)) := by
  have limit (C : ℂ → ℂ × ℂ) (F : ℂ × ℂ → ℂ × ℂ) (hc : Continuous C)
      (he : ∀ z, F (C z) = C (balancedRho h*z)) (z : ℂ) :
      Tendsto (fun n : ℕ => F^[n] (C z)) atTop (nhds (C 0)) := by
    have iter (n : ℕ) : F^[n] (C z) = C (balancedRho h ^ n * z) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', ih, he, pow_succ', mul_assoc]
    simp_rw [iter]
    apply (hc.tendsto 0).comp
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (balanced_rho_bounds hh).2.2).mul_const z
  rw [← (separatrix_endpoints hh).1, ← (separatrix_endpoints hh).2]
  exact ⟨limit _ _ (stable_one_entire hh).continuous (stable_one_equivariance hh) s,
    limit _ _ (unstable_zero_entire hh).continuous (unstable_zero_inverse_equivariance hh) t⟩

/-- In local parameter coordinates, coincidence on a disk would give the
    analytic reparametrization excluded in Section 4. -/
theorem no_local_overlap {h : ℝ} (hh : 0 < h) (s : ℂ) :
    s ∉ curveOverlapDomain (stableOne h) (unstableZero h) := by
  rintro ⟨t, ht⟩
  exact balanced_separatrices_no_common_germ hh s t ht

#check_certificate Pinning.DefinitionChecks.biholomorphic_map
#check_certificate Pinning.DefinitionChecks.saddle_parameters
#check_certificate Pinning.DefinitionChecks.separatrix_limits
#check_certificate Pinning.DefinitionChecks.no_local_overlap

end Pinning.DefinitionChecks
