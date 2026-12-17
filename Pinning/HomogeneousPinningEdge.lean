import Pinning.HomogeneousPinningInput

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def homogeneousPinningRightEdge (d : ℝ) : ℝ := sSup (homogeneousPinningParameters d)

theorem homogeneous_pinning_parameter_bound {c d : ℝ} (hd : 0 < d)
    (hc : c ∈ homogeneousPinningParameters d) : c ≤ mergingThreshold d := by
  by_cases hh : 1/2 < c
  · exact (homogeneous_pinning_transfer hd hc hh).2.2.2.1
  · exact (le_of_not_gt hh).trans (full_uniform_threshold_separation hd).2.2.1

theorem homogeneous_pinning_right_edge_transfer {d : ℝ} (hd : 0 < d)
    (hne : (homogeneousPinningParameters d).Nonempty) :
    homogeneousPinningRightEdge d ≤ mergingThreshold d ∧ mergingThreshold d < 1 ∧
      (∀ a : ℝ, 1/2 ≤ a → a < homogeneousPinningRightEdge d →
        HasOrderedStationaryConnection a d) ∧
      (1/2 < homogeneousPinningRightEdge d →
        0 < (homogeneousPinningRightEdge d-1/2)/2 ∧
          (∀ a : ℝ, 1/2 ≤ a → a ≤ 1/2+(homogeneousPinningRightEdge d-1/2)/2 →
            HasOrderedStationaryConnection a d) ∧
          1/2 < mergingThreshold d) := by
  have hb : homogeneousPinningRightEdge d ≤ mergingThreshold d :=
    csSup_le hne (fun _ hc => homogeneous_pinning_parameter_bound hd hc)
  have hconn : ∀ a : ℝ, 1/2 ≤ a → a < homogeneousPinningRightEdge d →
      HasOrderedStationaryConnection a d := by
    intro a ha hab
    obtain ⟨c,hc,hac⟩ := exists_lt_of_lt_csSup hne hab
    exact (homogeneous_pinning_transfer hd hc (ha.trans_lt hac)).1 a ha hac
  refine ⟨hb,merging_threshold_strictly_below_one hd,hconn,fun hh => ?_⟩
  refine ⟨by linarith,fun a ha ha' => hconn a ha (by linarith),hh.trans_le hb⟩

theorem homogeneous_pinning_input_iff_right_edge {d : ℝ}
    (hne : (homogeneousPinningParameters d).Nonempty) :
    HomogeneousPinningInput d ↔ 1/2 < homogeneousPinningRightEdge d := by
  have hbounded : BddAbove (homogeneousPinningParameters d) :=
    ⟨1,fun _ hc => hc.2.1.le⟩
  exact (lt_csSup_iff hbounded hne).symm

end
end Pinning.Lattice
