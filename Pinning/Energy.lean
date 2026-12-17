import Pinning.Potential
import Pinning.Halfline
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- An explicit coercive constant for the potential part of the half-line energy. -/
theorem potential_gap_coercive {beta z : ℝ} (hb : beta < 1/2) (hz : 0 ≤ z) :
    ((1-2*beta)/12)*(1-z)^2 ≤ potential beta 1-potential beta z := by
  have hb' : 0 ≤ 1-2*beta := by linarith
  have hcoef : 0 ≤ 2*(1-2*beta)*z+3*z^2 := by
    positivity
  have h := mul_nonneg (sq_nonneg (1-z)) hcoef
  have hid := potential_max_factor beta z
  nlinarith [h]

/-- Finite potential energy forces precisely the far-field state claimed in
    the variational construction, without importing compactness of a minimizer. -/
theorem finite_potential_energy_limit {beta : ℝ} {Z : ℕ → ℝ}
    (hb : beta < 1/2) (hrange : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1)
    (henergy : Summable (fun n => potential beta 1-potential beta (Z (n+1)))) :
    Filter.Tendsto Z Filter.atTop (nhds 1) := by
  have hgap := henergy.tendsto_atTop_zero
  have hshift : Filter.Tendsto (fun n => Z (n+1)) Filter.atTop (nhds 1) := by
    apply Metric.tendsto_atTop.mpr
    intro eps heps
    have hc : 0 < (1-2*beta)/12 := by linarith
    have he : 0 < ((1-2*beta)/12)*eps^2 := mul_pos hc (sq_pos_of_pos heps)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hgap.eventually (eventually_lt_nhds he))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hrange (n+1)).2)]
    have hbound := potential_gap_coercive hb (hrange (n+1)).1
    have hsmall := hN n hn
    by_contra h
    have hsq : eps^2 ≤ (1-Z (n+1))^2 :=
      (sq_le_sq₀ heps.le (sub_nonneg.mpr (hrange (n+1)).2)).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hsq hc.le
    linarith
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

/-- Pairing the two nonnegative series gives exactly the manuscript energy:
    the n-th bond term and the potential at site n+1. -/
def energyTerm (beta d : ℝ) (Z : ℕ → ℝ) (n : ℕ) : ℝ :=
  d/2*(Z (n+1)-Z n)^2+potential beta 1-potential beta (Z (n+1))

theorem finite_halfline_energy_limit {beta d : ℝ} {Z : ℕ → ℝ}
    (hb : beta < 1/2) (hd : 0 ≤ d) (hrange : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1)
    (henergy : Summable (energyTerm beta d Z)) :
    Filter.Tendsto Z Filter.atTop (nhds 1) := by
  apply finite_potential_energy_limit hb hrange
  apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) henergy
  · have h := potential_gap_coercive hb (hrange (n+1)).1
    have hb' : 0 ≤ 1-2*beta := by linarith
    have hpos : 0 ≤ ((1-2*beta)/12)*(1-Z (n+1))^2 := by positivity
    linarith
  · have hkin : 0 ≤ d/2*(Z (n+1)-Z n)^2 := mul_nonneg (by positivity) (sq_nonneg _)
    dsimp [energyTerm]
    linarith

/-- The limit and deficit clauses for any finite-energy stationary layer.
    In particular the limit is a conclusion here, not an imported hypothesis. -/
theorem finite_energy_layer_asymptotics {beta d : ℝ} {Z : ℕ → ℝ}
    (hb₀ : 0 ≤ beta) (hb₁ : beta < 1/2) (hd : 0 < d)
    (hzero : Z 0 = 0) (hrange : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1)
    (heq : ∀ n, ray beta d (Z n) (Z (n+1)) (Z (n+2)) = 0)
    (henergy : Summable (energyTerm beta d Z)) :
    Filter.Tendsto Z Filter.atTop (nhds 1) ∧ ∀ n, rho (1-beta) d ^ n ≤ 1-Z n := by
  have hlim := finite_halfline_energy_limit hb₁ hd.le hrange henergy
  exact ⟨hlim, halfline_layer_deficit hb₀ hb₁ hd hzero hrange heq hlim⟩

end
end Pinning.Lattice
