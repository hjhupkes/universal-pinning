import Pinning.PinningAudit
import Pinning.BalancedFrontTailCapture

set_option autoImplicit false
namespace Pinning.DefinitionChecks

open Filter Pinning.Lattice Pinning.Series

/- Section 4. The spatial map at balance and the stable and unstable curves. -/

theorem mesh_parameter {d : ℝ} (hd : 0 < d) :
    (Real.sqrt d⁻¹)^2 * d = 1 := by
  rw [Real.sq_sqrt (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']

/-- The paper labels each pair by its second site. -/
theorem orbit_pair (u : ℤ → ℝ) (i : ℤ) :
    complexSequencePair u (i-1) = ((u (i-1) : ℂ), (u i : ℂ)) := by
  simp [complexSequencePair]

theorem spatial_maps (h x y : ℂ) :
    spatialMap (1/2) h (x,y) = (y, 2*y-x-h^2*(y*(1-y)*(y-1/2))) ∧
    spatialInverse (1/2) h (x,y) = (2*x-y-h^2*(x*(1-x)*(x-1/2)), x) :=
  ⟨rfl, rfl⟩

theorem spatial_orbit {d : ℝ} (hd : 0 < d) (u : ℤ → ℝ) (i : ℤ) :
    spatialMap (1/2) (Real.sqrt d⁻¹) (complexSequencePair u (i-1)) =
      complexSequencePair u i ↔ lineResidual (1/2) d u i = 0 := by
  rw [orbit_pair]
  simpa only [complexSequencePair, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    (stationary_spatial_mesh_encoding (a := 1/2) hd.ne' (mesh_parameter hd) u i)

theorem characteristic_parameters (h : ℝ) :
    characteristicExponent h = 2 * Real.arsinh (h / (2 * Real.sqrt 2)) ∧
    balancedRho h = (Real.exp (-characteristicExponent h) : ℂ) ∧
    h^2 = 4 * (Real.cosh (characteristicExponent h) - 1) :=
  ⟨rfl, rfl, mesh_characteristic_identity⟩

theorem stable_and_unstable_curves (h : ℝ) (s t : ℂ) :
    stableOne h s = (1-canonicalQ h s, 1-canonicalQ h (balancedRho h*s)) ∧
    unstableZero h t = (canonicalQ h (balancedRho h*t), canonicalQ h t) :=
  ⟨rfl, rfl⟩

theorem curve_scaling {h : ℝ} (hh : 0 < h) (s t : ℂ) :
    spatialMap (1/2) h (stableOne h s) = stableOne h (balancedRho h * s) ∧
    spatialMap (1/2) h (unstableZero h t) = unstableZero h (t / balancedRho h) :=
  ⟨stable_one_equivariance hh s, unstable_zero_equivariance hh t⟩

#check_certificate Pinning.DefinitionChecks.curve_scaling
#check_certificate Pinning.DefinitionChecks.mesh_parameter
#check_certificate Pinning.DefinitionChecks.orbit_pair
#check_certificate Pinning.DefinitionChecks.spatial_maps
#check_certificate Pinning.DefinitionChecks.spatial_orbit
#check_certificate Pinning.DefinitionChecks.characteristic_parameters
#check_certificate Pinning.DefinitionChecks.stable_and_unstable_curves

end Pinning.DefinitionChecks
