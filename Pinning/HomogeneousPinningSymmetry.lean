import Pinning.HomogeneousPinningEdge
import Pinning.BalancedStationaryFront
import Pinning.StationaryTailOrder
import Pinning.HomogeneousWaveConsequences

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem balanced_mem_homogeneous_pinning {d : ℝ} (hd : 0 < d) :
    (1/2:ℝ) ∈ homogeneousPinningParameters d := by
  obtain ⟨s,hs,hm,_hstep,hstat,_hsum,_hbound,hl,hr,_hmin⟩ :=
    exists_balanced_stationary_front hd
  have hn : Filter.Tendsto (fun n : ℕ => (n:ℤ)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro k
    exact Filter.eventually_atTop.mpr ⟨k.toNat,fun n hn => by omega⟩
  refine ⟨by norm_num,by norm_num,s,fun k => ⟨(hs k).1.le,(hs k).2.le⟩,
    hstat,hm,?_,hr.comp hn⟩
  exact hl.comp (Filter.tendsto_neg_atTop_atBot.comp hn)

theorem homogeneous_pinning_reflection {a d : ℝ}
    (ha : a ∈ homogeneousPinningParameters d) :
    1-a ∈ homogeneousPinningParameters d := by
  obtain ⟨ha0,ha1,s,hs,hstat,hm,hl,hr⟩ := ha
  refine ⟨by linarith,by linarith,fun k => 1-s (-k),?_,?_,?_,?_,?_⟩
  · intro k
    constructor <;> linarith [(hs (-k)).1,(hs (-k)).2]
  · intro k
    rw [line_space_state_reflection,hstat,neg_zero]
  · intro i j hij
    have h := hm (show -j ≤ -i by omega)
    dsimp only
    linarith
  · simpa only [neg_neg,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub hr
  · simpa only [sub_self] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub hl

theorem homogeneous_pinning_edge_unconditional {d : ℝ} (hd : 0 < d) :
    1/2 ≤ homogeneousPinningRightEdge d ∧
      homogeneousPinningRightEdge d ≤ mergingThreshold d ∧ mergingThreshold d < 1 ∧
      (1/2 < homogeneousPinningRightEdge d →
        (∀ a : ℝ, 1/2 ≤ a → a < homogeneousPinningRightEdge d →
          HasOrderedStationaryConnection a d) ∧ 1/2 < mergingThreshold d) ∧
      (HomogeneousPinningInput d ↔ 1/2 < homogeneousPinningRightEdge d) := by
  have hne : (homogeneousPinningParameters d).Nonempty :=
    ⟨1/2,balanced_mem_homogeneous_pinning hd⟩
  have hbounded : BddAbove (homogeneousPinningParameters d) :=
    ⟨1,fun _ hc => hc.2.1.le⟩
  have hh : 1/2 ≤ homogeneousPinningRightEdge d := by
    obtain ⟨a,ha⟩ := hne
    have h1 := le_csSup hbounded ha
    have h2 := le_csSup hbounded (homogeneous_pinning_reflection ha)
    change 1/2 ≤ sSup (homogeneousPinningParameters d)
    linarith
  have ht := homogeneous_pinning_right_edge_transfer hd hne
  exact ⟨hh,ht.1,ht.2.1,fun hb => ⟨ht.2.2.1,hb.trans_le ht.1⟩,
    homogeneous_pinning_input_iff_right_edge hne⟩

theorem homogeneous_edge_robust_regions {a d : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) :
    (RightTransmissionRegion a d ↔ a < incomingThreshold d) ∧
      (1/2 < a → (LeftTransmissionRegion a d ↔ mergingThreshold d ≤ a)) ∧
      ((1/2 < homogeneousPinningRightEdge d ∨ d ≤ 1/16) →
        (LeftTransmissionRegion a d ↔ mergingThreshold d ≤ a)) ∧
      ((1/2 < homogeneousPinningRightEdge d ∨ d ≤ 1/16) →
        ¬ LeftTransmissionRegion (1/2) d) := by
  simpa only [(homogeneous_pinning_edge_unconditional hd).2.2.2.2] using
    homogeneous_input_robust_regions ha ha1 hd

theorem homogeneous_edge_threshold_wave_regions {a d : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) :
    (a < incomingThreshold d → RightTransmissionRegion a d) ∧
      (mergingThreshold d ≤ a →
        (1/2 < a ∨ 1/2 < homogeneousPinningRightEdge d ∨ d ≤ 1/16) →
        LeftTransmissionRegion a d) := by
  simpa only [(homogeneous_pinning_edge_unconditional hd).2.2.2.2] using
    threshold_regions_for_incoming_waves ha ha1 hd

end
end Pinning.Lattice
