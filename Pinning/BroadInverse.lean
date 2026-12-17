import Pinning.BroadScalarSlope
import Mathlib.Topology.Order.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def broadPhase (b : ℝ) := Function.invFun (broadProfile b)

theorem broad_profile_exact_range {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Set.range (broadProfile b) = Set.Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨s,rfl⟩
    have hu := broad_profile_range (s:=s) hb₀ hbhalf
    exact ⟨hu.1,hu.2.1⟩
  · intro hu
    exact broad_profile_mem_range hb₀ hbhalf hu.1 hu.2

theorem broad_profile_phase_inverse {b u : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hu₀ : 0 < u) (hu₁ : u < 1) : broadProfile b (broadPhase b u) = u :=
  Function.invFun_eq (broad_profile_mem_range hb₀ hbhalf hu₀ hu₁)

theorem broad_phase_profile_inverse {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) (s : ℝ) :
    broadPhase b (broadProfile b s) = s :=
  Function.leftInverse_invFun (broad_profile_strictMono hb₀ hbhalf).injective s

theorem broad_profile_embedding {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Topology.IsEmbedding (broadProfile b) := by
  apply (broad_profile_strictMono hb₀ hbhalf).isEmbedding_of_ordConnected
  rw [broad_profile_exact_range hb₀ hbhalf]
  exact Set.ordConnected_Ioo

theorem broad_phase_continuousAt {b u : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hu₀ : 0 < u) (hu₁ : u < 1) : ContinuousAt (broadPhase b) u := by
  apply (broad_profile_embedding hb₀ hbhalf).tendsto_nhds_iff.mpr
  rw [broad_profile_phase_inverse hb₀ hbhalf hu₀ hu₁]
  apply (continuousAt_id : ContinuousAt (fun x : ℝ => x) u).tendsto.congr'
  filter_upwards [Ioo_mem_nhds hu₀ hu₁] with v hv
  exact (broad_profile_phase_inverse hb₀ hbhalf hv.1 hv.2).symm

theorem broad_phase_low_limit {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Filter.Tendsto (broadPhase b) (nhdsWithin 0 (Set.Ioo 0 1)) Filter.atBot := by
  apply Filter.tendsto_atBot.2
  intro B
  have hp := (broad_profile_range (s:=B) hb₀ hbhalf).1
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hp)] with u hu hub
  apply (broad_profile_strictMono hb₀ hbhalf).le_iff_le.mp
  rw [broad_profile_phase_inverse hb₀ hbhalf hu.1 hu.2]
  exact (show u < broadProfile b B from hub).le

theorem broad_phase_high_limit {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Filter.Tendsto (broadPhase b) (nhdsWithin 1 (Set.Ioo 0 1)) Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro B
  have hp := (broad_profile_range (s:=B) hb₀ hbhalf).2.1
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds hp)] with u hu hub
  apply (broad_profile_strictMono hb₀ hbhalf).le_iff_le.mp
  rw [broad_profile_phase_inverse hb₀ hbhalf hu.1 hu.2]
  exact (show broadProfile b B < u from hub).le

end
end Pinning.Lattice
