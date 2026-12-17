import Pinning.HomogeneousPinningSymmetry
import Pinning.CenteredProfiles
import Mathlib.Topology.Order.IsLUB

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def homogeneousPinningLeftEdge (d : ℝ) : ℝ := sInf (homogeneousPinningParameters d)

theorem homogeneous_pinning_edges_reflect {d : ℝ} (hd : 0 < d) :
    homogeneousPinningLeftEdge d = 1-homogeneousPinningRightEdge d := by
  have hne : (homogeneousPinningParameters d).Nonempty :=
    ⟨1/2,balanced_mem_homogeneous_pinning hd⟩
  have hb : BddBelow (homogeneousPinningParameters d) := ⟨0,fun _ h => h.1.le⟩
  have ht : BddAbove (homogeneousPinningParameters d) := ⟨1,fun _ h => h.2.1.le⟩
  have hlo : 1-homogeneousPinningRightEdge d ≤ homogeneousPinningLeftEdge d := by
    apply le_csInf hne
    intro b h
    have hu := le_csSup ht (homogeneous_pinning_reflection h)
    change 1-b ≤ homogeneousPinningRightEdge d at hu
    linarith
  have hhi : homogeneousPinningRightEdge d ≤ 1-homogeneousPinningLeftEdge d := by
    apply csSup_le hne
    intro b h
    have hu := csInf_le hb (homogeneous_pinning_reflection h)
    change homogeneousPinningLeftEdge d ≤ 1-b at hu
    linarith
  linarith

theorem homogeneous_lower_edge_range {d : ℝ} (hd : 0 < d) :
    0 < homogeneousPinningLeftEdge d ∧ homogeneousPinningLeftEdge d ≤ 1/2 := by
  rw [homogeneous_pinning_edges_reflect hd]
  have h := homogeneous_pinning_edge_unconditional hd
  constructor <;> linarith [h.1,h.2.1,h.2.2.1]

theorem ordered_lattice_connections_closed {A : ℕ → ℝ} {a d : ℝ}
    (ha : Filter.Tendsto A Filter.atTop (nhds a)) (ha01 : 0 < a ∧ a < 1)
    (hd : 0 < d) (hc : ∀ m, HasOrderedLatticeConnection (A m) d) :
    HasOrderedLatticeConnection a d := by
  classical
  choose s hr hs hm hi ho using hc
  let theta : ℝ := (1+a)/2
  have hcross : ∀ m, ∃ k : ℤ, theta ≤ s m k ∧ s m (k+1) < theta := by
    intro m
    have hh := signed_connection_crossing (U:=junctionFromLine (s m))
      ((hi m).comp (Filter.tendsto_add_atTop_nat 1))
      ((ho m).comp (Filter.tendsto_add_atTop_nat 1))
      (by simpa only [signed_junction_from_line] using hm m)
      (show 0 < theta by dsimp [theta]; linarith [ha01.1])
      (show theta < 1 by dsimp [theta]; linarith [ha01.2])
    simpa only [signed_junction_from_line] using hh
  choose centers hh hl using hcross
  let U : ℕ → ℤ → ℝ := fun m k => s m (k+centers m)
  obtain ⟨v,hvr,phi,hphi,hv⟩ := bounded_profiles_subsequence (U:=U) (fun m k => hr m _)
  have hvs : ∀ k, lineResidual a d v k=0 := by
    apply lattice_parameter_limit_stationary (ha.comp hphi.tendsto_atTop) hv
    intro k
    apply Filter.Eventually.of_forall
    intro m
    exact (centered_line_residual (A (phi m)) d (s (phi m)) (centers (phi m)) k).trans (hs _ _)
  have hvm : Antitone v := antitone_profile_limit
    (fun m k l hkl => hm (phi m) (show k+centers (phi m) ≤ l+centers (phi m) by omega)) hv
  have hvc : theta ≤ v 0 ∧ v 1 ≤ theta := by
    constructor
    · exact ge_of_tendsto (hv 0) (Filter.Eventually.of_forall (fun m => by
        simpa only [U,zero_add] using hh (phi m)))
    · exact le_of_tendsto (hv 1) (Filter.Eventually.of_forall (fun m => by
        simpa only [U,add_comm] using (hl (phi m)).le))
  obtain ⟨hI,hO⟩ := stationary_lattice_spatial_order_ends hd hvr hvs hvm
    (lattice_crossing_nonconstant hvs (crossing_height_nonroot ha01) hvc)
  exact ⟨v,hvr,hvs,hvm,hI,hO⟩

theorem homogeneous_lower_edge_attained {d : ℝ} (hd : 0 < d) :
    homogeneousPinningLeftEdge d ∈ homogeneousPinningParameters d := by
  have hne : (homogeneousPinningParameters d).Nonempty :=
    ⟨1/2,balanced_mem_homogeneous_pinning hd⟩
  obtain ⟨A,_hm,ha,hA⟩ := exists_seq_tendsto_sInf hne
    (show BddBelow (homogeneousPinningParameters d) from ⟨0,fun _ h => h.1.le⟩)
  have hr := homogeneous_lower_edge_range hd
  have hc : homogeneousPinningLeftEdge d < 1 := by linarith [hr.2]
  exact ⟨hr.1,hc,ordered_lattice_connections_closed ha ⟨hr.1,hc⟩ hd (fun m => (hA m).2.2)⟩

end
end Pinning.Lattice
