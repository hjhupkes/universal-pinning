import Pinning.StaticClippedSeeds
import Pinning.UnpinnedSeedInvasion

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- A single explicitly chosen cap height works for every incoming distance. -/
theorem no_connection_below_half_right_transmission {a d : ℝ}
    (ha : 0 < a) (hh : a < 1/2) (hd : 0 < d)
    (hn : ¬ HasStationaryConnection a d) : RightTransmissionRegion a d := by
  let beta := (a+1/2)/2
  have hb : 0 < beta := by dsimp [beta]; linarith
  have hbhalf : beta < 1/2 := by dsimp [beta]; linarith
  have hab : a < beta := by dsimp [beta]; linarith
  have ha1 : a < 1 := by linarith
  obtain ⟨Z,hz,hstrict,hm,heq,hl,_⟩ := discrete_monotone_halfline_layer hb hbhalf hd
  have hZ : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1 := by
    intro n; cases n with
    | zero => simp [hz]
    | succ n => exact ⟨(hstrict n).1.le,(hstrict n).2.le⟩
  let e := clippingAllowance a beta
  obtain ⟨he,hgap,heA,heOne,hheight⟩ := clipping_allowance_properties ha hab ha1
  have he1 : e < 1 := by dsimp [e]; linarith
  refine ⟨ha,ha1,hd,1-e,hheight,(by linarith),fun N => ?_⟩
  obtain ⟨hs,hLr,hI,_⟩ := shifted_layer_barrier (le_rfl : beta ≤ beta) hd.le hz hZ heq hl N
  let V := lowerClip (incomingLayer N Z) e
  have hVr := static_lower_clip_bounds he1.le hLr
  have hVs := static_lower_clip_subsolution ha hab ha1 hd.le he.le le_rfl hLr hs
  have hVc := lower_clip_spatial_cone (e:=e) (incoming_layer_cone hz hm hZ N)
  have hVI := lower_clip_arm_limit he1.le hI
  have hInv : HighOrbit a d V := high_seed_invades_of_no_connection ⟨ha.le,ha1.le⟩ hd hheight
    (fun x => ⟨(hVr x).1,(hVr x).2.trans (by linarith)⟩) hVc hVs hVI hn
  have hcap := (incomingCap_bounds (show 0 ≤ 1-e by linarith) (by linarith : 1-e ≤ 1) N).1
  apply ordered_data_high_invasion ⟨ha.le,ha1.le⟩ hd.le
    (fun x => ⟨(hcap x).1,(hcap x).2.trans (by linarith)⟩) hInv
  exact lower_clip_le_binary_cap he.le he1.le (fun x => (hLr x).2)
    (incoming_layer_below_step hz hZ N) (incoming_step_binary N)

/-- No reflection symmetry of the abstract transmission regions is used. -/
theorem no_connection_above_half_left_transmission {a d : ℝ}
    (hh : 1/2 < a) (ha : a < 1) (hd : 0 < d)
    (hn : ¬ HasStationaryConnection a d) : LeftTransmissionRegion a d := by
  let beta := (1-a+1/2)/2
  have hb : 0 < beta := by dsimp [beta]; linarith
  have hbhalf : beta < 1/2 := by dsimp [beta]; linarith
  have hab : 1-a < beta := by dsimp [beta]; linarith
  have ha0 : 0 < a := by linarith
  have hat : 0 < 1-a := by linarith
  have hat1 : 1-a < 1 := by linarith
  obtain ⟨Z,hz,hstrict,hm,heq,hl,_⟩ := discrete_monotone_halfline_layer hb hbhalf hd
  have hZ : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1 := by
    intro n; cases n with
    | zero => simp [hz]
    | succ n => exact ⟨(hstrict n).1.le,(hstrict n).2.le⟩
  let e := clippingAllowance (1-a) beta
  obtain ⟨he,hgap,heA,heOne,hheight⟩ := clipping_allowance_properties hat hab hat1
  have he1 : e < 1 := by dsimp [e]; linarith
  have hea : e < a := by dsimp [e]; linarith
  refine ⟨ha0,ha,hd,1-e,hheight,(by linarith),fun N1 N2 => ?_⟩
  let M := max N1 N2
  obtain ⟨hs,hLr,hO⟩ := outgoing_layer_subsolution (le_rfl : beta ≤ beta) hd.le hz hZ heq hl M
  let V := lowerClip (outgoingLayer M Z) e
  let S : Vertex → ℝ := fun x => 1-V x
  have hVr := static_lower_clip_bounds he1.le hLr
  have hSr : ∀ x, 0 ≤ S x ∧ S x ≤ 1 := by
    intro x; dsimp [S]; constructor <;> linarith [(hVr x).1,(hVr x).2]
  have hVs := static_lower_clip_subsolution hat hab hat1 hd.le he.le le_rfl hLr hs
  have hSs : IsSupersolution a d S := by
    intro x
    change residual a d (fun y => 1-V y) x ≤ 0
    rw [residual_reflection]
    exact neg_nonpos.mpr (hVs x)
  have hSc := reflected_lower_clip_spatial_cone (e:=e) (reflected_outgoing_layer_cone hz hm hZ M)
  have hSO : Filter.Tendsto (fun n => S (.site .out₁ n)) Filter.atTop (nhds e) := by
    simpa only [S,sub_sub_cancel] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (lower_clip_arm_limit he1.le hO)
  have hInv : LowOrbit a d S := low_seed_invades_of_no_connection ⟨ha0.le,ha.le⟩ hd hea
    hSr hSc hSs hSO hn
  apply ordered_data_low_invasion ⟨ha0.le,ha.le⟩ hd.le
    (mergingCap_bounds (show 0 ≤ 1-e by linarith) (by linarith) N1 N2) hInv
  have horder := left_preparation_below_reflected_layer hz hZ (le_max_left N1 N2) (le_max_right N1 N2)
  have hcap := lower_clip_le_binary_cap (L:=outgoingLayer M Z)
    (P:=fun x => 1-leftPreparation N1 N2 x) he.le he1.le (fun x => (hLr x).2)
    (fun x => by linarith [horder x]) (reflected_left_preparation_binary N1 N2)
  intro x
  dsimp [mergingCap,S,V]
  linarith [hcap x]

/-- Entire clipped-layer invasion lemma for the actual graph and cap tests. -/
theorem robust_clipped_layer_invasion {a d : ℝ} (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d)
    (hn : ¬ HasStationaryConnection a d) :
    (a < 1/2 → RightTransmissionRegion a d) ∧
      (1/2 < a → LeftTransmissionRegion a d) :=
  ⟨fun hh => no_connection_below_half_right_transmission ha hh hd hn,
    fun hh => no_connection_above_half_left_transmission hh ha1 hd hn⟩

end
end Pinning.Lattice
