import Pinning.SmallBalance
import Pinning.LatticePinningTransfer

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- This parameter set requires the actual monotone stationary lattice
    connection, including its range and both end limits. -/
def homogeneousPinningParameters (d : ℝ) : Set ℝ :=
  {b | 0 < b ∧ b < 1 ∧ HasOrderedLatticeConnection b d}

def HomogeneousPinningInput (d : ℝ) : Prop :=
  ∃ b ∈ homogeneousPinningParameters d, (1/2:ℝ) < b

theorem homogeneous_pinning_transfer {b d : ℝ} (hd : 0 < d)
    (hb : b ∈ homogeneousPinningParameters d) (hh : 1/2 < b) :
    (∀ a : ℝ, 1/2 ≤ a → a < b → HasOrderedStationaryConnection a d) ∧
      0 < (b-1/2)/2 ∧
      (∀ a : ℝ, 1/2 ≤ a → a ≤ 1/2+(b-1/2)/2 →
        HasOrderedStationaryConnection a d) ∧
      b ≤ mergingThreshold d ∧ 1/2 < mergingThreshold d ∧ mergingThreshold d < 1 := by
  have hc := single_superbalanced_front_junction_interval hd hh hb.2.1 hb.2.2
  have hq := single_superbalanced_front_strict_merging hd hh hb.2.1 hb.2.2
  have hbound : b ≤ mergingThreshold d := by
    by_contra hn
    have hlt : mergingThreshold d < b := lt_of_not_ge hn
    let a : ℝ := (mergingThreshold d+b)/2
    have hhalf := (full_uniform_threshold_separation hd).2.2.1
    have ha : 1/2 ≤ a := by dsimp [a]; linarith
    have hab : a < b := by dsimp [a]; linarith
    have hc' := (ordered_stationary_connection_iff_threshold_interval
      ⟨by linarith,hab.trans hb.2.1⟩ hd).mp (hc a ha hab)
    dsimp [a] at hc'
    linarith [hc'.2]
  exact ⟨hc,hq.1,hq.2.1,hbound,hh.trans_le hbound,hq.2.2.2.2⟩

theorem input_or_small_strict_merging {d : ℝ} (hd : 0 < d)
    (hinput : HomogeneousPinningInput d ∨ d ≤ 1/16) :
    1/2 < mergingThreshold d := by
  rcases hinput with ⟨b,hb,hh⟩ | hs
  · exact (homogeneous_pinning_transfer hd hb hh).2.2.2.2.1
  · exact small_diffusion_strict_merging_balance hd hs

theorem homogeneous_input_robust_regions {a d : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) :
    (RightTransmissionRegion a d ↔ a < incomingThreshold d) ∧
      (1/2 < a → (LeftTransmissionRegion a d ↔ mergingThreshold d ≤ a)) ∧
      ((HomogeneousPinningInput d ∨ d ≤ 1/16) →
        (LeftTransmissionRegion a d ↔ mergingThreshold d ≤ a)) ∧
      ((HomogeneousPinningInput d ∨ d ≤ 1/16) →
        ¬ LeftTransmissionRegion (1/2) d) := by
  refine ⟨right_transmission_region_exact ha ha1 hd,
    fun hh => left_transmission_region_exact_above_half hh ha1 hd,
    fun hi => left_transmission_region_exact_of_strict_balance ha ha1 hd
      (input_or_small_strict_merging hd hi),?_⟩
  intro hi hleft
  have hb := left_region_threshold_bound hleft
  linarith [input_or_small_strict_merging hd hi]

end
end Pinning.Lattice
