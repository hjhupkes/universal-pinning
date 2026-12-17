import Pinning.HomogeneousPinningInput

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem right_region_incoming_waves {a d : ℝ} (h : RightTransmissionRegion a d) :
    ∃ H : ℝ, a < H ∧ H < 1 ∧ HighTailInvasion a d H ∧
      ∀ Q : Vertex → ℝ, (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) →
        (H < Filter.liminf (fun n => Q (.site .incoming n)) Filter.atTop ∨
          Filter.Tendsto (fun n => Q (.site .incoming n)) Filter.atTop (nhds 1)) →
        HighOrbit a d Q := by
  obtain ⟨H,haH,hH,hT⟩ := right_region_high_tail h
  refine ⟨H,haH,hH,hT,fun Q hQ hq => ?_⟩
  rcases hq with hi | hl
  · exact high_tail_criterion_incoming_liminf hT Q hQ hi
  · exact high_tail_criterion_incoming_waves hT hH Q hQ hl

theorem left_region_incoming_waves {a d : ℝ} (h : LeftTransmissionRegion a d) :
    ∃ H : ℝ, 1-a < H ∧ H < 1 ∧
      (∀ Q : Vertex → ℝ, (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) →
        (∃ N : ℕ, ∀ n ≥ N, H ≤ 1-Q (.site .out₁ n) ∧ H ≤ 1-Q (.site .out₂ n)) →
        LowOrbit a d Q) ∧
      ∀ Q : Vertex → ℝ, (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) →
        (max (Filter.limsup (fun n => Q (.site .out₁ n)) Filter.atTop)
          (Filter.limsup (fun n => Q (.site .out₂ n)) Filter.atTop) < 1-H ∨
          (Filter.Tendsto (fun n => Q (.site .out₁ n)) Filter.atTop (nhds 0) ∧
           Filter.Tendsto (fun n => Q (.site .out₂ n)) Filter.atTop (nhds 0))) →
        LowOrbit a d Q := by
  obtain ⟨H,haH,hH,hT⟩ := left_region_low_tail h
  refine ⟨H,haH,hH,hT,fun Q hQ hq => hT Q hQ ?_⟩
  rcases hq with hi | ⟨h1,h2⟩
  · exact merging_limsups_below_cap (fun x => (hQ x).2)
      ((le_max_left _ _).trans_lt hi) ((le_max_right _ _).trans_lt hi)
  · exact merging_limits_zero_exceed_reflected_cap hH h1 h2

theorem threshold_regions_for_incoming_waves {a d : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) :
    (a < incomingThreshold d → RightTransmissionRegion a d) ∧
      (mergingThreshold d ≤ a →
        (1/2 < a ∨ HomogeneousPinningInput d ∨ d ≤ 1/16) →
        LeftTransmissionRegion a d) := by
  refine ⟨(right_transmission_region_exact ha ha1 hd).mpr,fun hm hi => ?_⟩
  rcases hi with hh | hi
  · exact (left_transmission_region_exact_above_half hh ha1 hd).mpr hm
  · exact ((homogeneous_input_robust_regions ha ha1 hd).2.2.1 hi).mpr hm

end
end Pinning.Lattice
