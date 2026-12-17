import Pinning.AmplitudeTransfer

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem low_orbit_reflected_high {a d : ℝ} {Q : Vertex → ℝ}
    (h : LowOrbit a d Q) : HighOrbit (1-a) d (fun x => 1-Q x) := by
  obtain ⟨u,hu,hl⟩ := h
  refine ⟨fun t x => 1-u t x,⟨?_,?_,?_,?_⟩,?_⟩
  · funext x; change 1-u 0 x=1-Q x; rw [hu.1]
  · intro x; exact continuousOn_const.sub (hu.2.1 x)
  · intro x t ht; constructor <;> linarith [(hu.2.2.1 x t ht).1,(hu.2.2.1 x t ht).2]
  · intro x t ht
    have hd := (hu.2.2.2 x t ht).const_sub 1
    convert hd using 1
    rw [residual_reflection]
    congr 1
    congr 1; ring
  · intro x
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (hl x)

theorem low_orbit_amplitude_transfer {a b d : ℝ} {P : Vertex → ℝ}
    (hb : 0 < b) (hba : b < a) (ha : a < 1) (hd : 0 ≤ d)
    (hp : LowOrbit b d P) :
    LowOrbit a d (fun x => 1-amplitudeHeight (1-a) (1-b)*(1-P x)) := by
  apply invading_orbit_reflection
  have h := high_orbit_amplitude_transfer (show 0 < 1-a by linarith)
    (show 1-a < 1-b by linarith) (show 1-b < 1 by linarith) hd
    (low_orbit_reflected_high hp)
  simpa only [HighOrbit,sub_sub_cancel] using h

/-- A successful detuning strictly above a gives one common cap height,
    simultaneously for every incoming preparation distance. -/
theorem right_region_of_larger_invading_detuning {a b d : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hd : 0 < d)
    (hp : ∀ N : ℕ, IncomingInvasion b d N) : RightTransmissionRegion a d := by
  obtain ⟨_,_,_,haH,hH1,_⟩ := amplitude_constants ha hab hb
  refine ⟨ha,hab.trans hb,hd,amplitudeHeight a b,haH,hH1,fun N => ?_⟩
  obtain ⟨p,hi,hc,hr,hODE,hl⟩ := hp N
  exact high_orbit_amplitude_transfer ha hab hb hd.le ⟨p,⟨hi,hc,hr,hODE⟩,hl⟩

theorem left_region_of_smaller_invading_detuning {a b d : ℝ}
    (hb : 0 < b) (hba : b < a) (ha : a < 1) (hd : 0 < d)
    (hp : ∀ N1 N2 : ℕ, LeftInvasion b d N1 N2) : LeftTransmissionRegion a d := by
  obtain ⟨_,_,_,haH,hH1,_⟩ := amplitude_constants (show 0 < 1-a by linarith)
    (show 1-a < 1-b by linarith) (show 1-b < 1 by linarith)
  refine ⟨hb.trans hba,ha,hd,amplitudeHeight (1-a) (1-b),haH,hH1,fun N1 N2 => ?_⟩
  obtain ⟨p,hi,hc,hr,hODE,hl⟩ := hp N1 N2
  exact low_orbit_amplitude_transfer hb hba ha hd.le ⟨p,⟨hi,hc,hr,hODE⟩,hl⟩

/-- Supremum selection uses the anchored definition, so no nonemptiness
    of the successful-detuning set is imported as an extra hypothesis. -/
theorem below_incoming_threshold_in_right_region {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (h : a < incomingThreshold d) :
    RightTransmissionRegion a d := by
  obtain ⟨b,hb,hab⟩ := exists_lt_of_lt_csSup
    (Set.insert_nonempty 0 {b : ℝ | 0<b ∧ b<1 ∧ ∀ N : ℕ, IncomingInvasion b d N}) h
  rcases hb with rfl | hb
  · exact False.elim (by linarith)
  · exact right_region_of_larger_invading_detuning ha hab hb.2.1 hd hb.2.2

theorem above_merging_threshold_in_left_region {a d : ℝ}
    (ha : a < 1) (hd : 0 < d) (h : mergingThreshold d < a) :
    LeftTransmissionRegion a d := by
  obtain ⟨b,hb,hba⟩ := exists_lt_of_csInf_lt
    (Set.insert_nonempty 1 {b : ℝ | 0<b ∧ b<1 ∧ ∀ N1 N2 : ℕ, LeftInvasion b d N1 N2}) h
  rcases hb with rfl | hb
  · exact False.elim (by linarith)
  · exact left_region_of_smaller_invading_detuning hb.1 hba ha hd hb.2.2

/-- Both strict-domain inner inclusions and closed outer inclusions in the
    updated regional proposition, proved for the actual graph dynamics. -/
theorem robust_region_threshold_sandwich {d : ℝ} (hd : 0 < d) :
    (∀ a, 0 < a → a < incomingThreshold d → RightTransmissionRegion a d) ∧
    (∀ a, RightTransmissionRegion a d → a ≤ incomingThreshold d) ∧
    (∀ a, mergingThreshold d < a → a < 1 → LeftTransmissionRegion a d) ∧
    (∀ a, LeftTransmissionRegion a d → mergingThreshold d ≤ a) :=
  ⟨fun _ ha h => below_incoming_threshold_in_right_region ha hd h,
    fun _ h => right_region_threshold_bound h,
    fun _ h ha => above_merging_threshold_in_left_region ha hd h,
    fun _ h => left_region_threshold_bound h⟩

end
end Pinning.Lattice
