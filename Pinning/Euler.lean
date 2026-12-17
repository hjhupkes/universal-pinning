import Pinning.Variational
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def coordinateEnergy (beta d left right s : ℝ) : ℝ :=
  d/2*((s-left)^2+(right-s)^2)-potential beta s

theorem coordinateEnergy_derivative (beta d left right s : ℝ) :
    HasDerivAt (coordinateEnergy beta d left right) (-ray beta d left s right) s := by
  convert (((((hasDerivAt_id s).sub_const left).pow 2).add
    (((hasDerivAt_const s right).sub (hasDerivAt_id s)).pow 2)).const_mul (d/2)).sub
      (derivative_potential beta s) using 1 <;>
    (try funext x) <;> (try dsimp [coordinateEnergy, ray, id]) <;> ring

theorem coordinate_update_admissible {Z : ℕ → ℝ} (hZ : AdmissibleLayer Z)
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    AdmissibleLayer (Function.update Z (n+1) s) := by
  constructor
  · intro k
    by_cases hk : k=n+1
    · simpa [hk] using hs
    · simpa [Function.update_of_ne hk] using hZ.1 k
  · simpa using hZ.2

/-- A coordinate perturbation affects exactly two energy terms. Both summability
    and the exact infinite-energy difference are verified, without differentiating a series. -/
theorem coordinate_energy_difference {beta d : ℝ} {Z : ℕ → ℝ}
    (hsum : Summable (energyTerm beta d Z)) (n : ℕ) (s : ℝ) :
    Summable (energyTerm beta d (Function.update Z (n+1) s)) ∧
    (∑' k, energyTerm beta d (Function.update Z (n+1) s) k) -
      (∑' k, energyTerm beta d Z k) =
      coordinateEnergy beta d (Z n) (Z (n+2)) s -
      coordinateEnergy beta d (Z n) (Z (n+2)) (Z (n+1)) := by
  have hsame : ∀ k, k≠n → k≠n+1 →
      energyTerm beta d (Function.update Z (n+1) s) k = energyTerm beta d Z k := by
    intro k hkn hk
    have hk' : k+1≠n+1 := by omega
    simp only [energyTerm, Function.update_of_ne hk, Function.update_of_ne hk']
  have hu : Summable (energyTerm beta d (Function.update Z (n+1) s)) := by
    apply hsum.congr_atTop
    exact Filter.eventually_atTop.2 ⟨n+2, fun k hk => (hsame k (by omega) (by omega)).symm⟩
  refine ⟨hu, ?_⟩
  rw [← hu.tsum_sub hsum]
  rw [tsum_eq_sum (s := {n,n+1}) (fun k hk => by
    have hkn : k≠n := by intro he; apply hk; simp [he]
    have hk' : k≠n+1 := by intro he; apply hk; simp [he]
    rw [hsame k hkn hk', sub_self])]
  rw [Finset.sum_pair (show n≠n+1 by omega)]
  have hn : n≠n+1 := by omega
  have hn₂ : n+2≠n+1 := by omega
  simp only [energyTerm, coordinateEnergy, Function.update_self,
    Function.update_of_ne hn, Function.update_of_ne hn₂]
  ring

theorem minimizer_coordinate_minimum {beta d : ℝ} {Z : ℕ → ℝ}
    (hb : beta < 1/2) (hd : 0 ≤ d) (hZ : AdmissibleLayer Z)
    (hsum : Summable (energyTerm beta d Z))
    (hmin : ∀ W, AdmissibleLayer W → extendedEnergy beta d Z ≤ extendedEnergy beta d W)
    (n : ℕ) :
    IsMinOn (coordinateEnergy beta d (Z n) (Z (n+2))) (Set.Icc 0 1) (Z (n+1)) := by
  intro s hs
  have hW := coordinate_update_admissible hZ n hs
  obtain ⟨hsW, hdiff⟩ := coordinate_energy_difference hsum n s
  have hle := ENNReal.toReal_mono hsW.tsum_ofReal_ne_top (hmin _ hW)
  change (extendedEnergy beta d Z).toReal ≤
    (extendedEnergy beta d (Function.update Z (n+1) s)).toReal at hle
  rw [extendedEnergy_toReal hb hd hZ.1, extendedEnergy_toReal hb hd hW.1] at hle
  change coordinateEnergy beta d (Z n) (Z (n+2)) (Z (n+1)) ≤
    coordinateEnergy beta d (Z n) (Z (n+2)) s
  linarith

/-- First-order variational inequality on the closed admissible interval, including
    both endpoints. The tangent direction is justified by convexity of the interval. -/
theorem coordinate_euler_inequality {beta d left right z : ℝ}
    (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hmin : IsMinOn (coordinateEnergy beta d left right) (Set.Icc 0 1) z)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (-ray beta d left z right)*(s-z) := by
  have ht := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (𝕜 := ℝ) (0:ℝ) 1).segment_subset hz hs)
  have he := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    (coordinateEnergy_derivative beta d left right z).hasFDerivAt.hasFDerivWithinAt ht
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    mul_comm] using he

end
end Pinning.Lattice
