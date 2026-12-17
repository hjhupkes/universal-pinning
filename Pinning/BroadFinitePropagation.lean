import Pinning.BroadStateTest
import Pinning.SharpHalflineSpeed

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem broad_ray_state_formula {b u : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hu₀ : 0 < u) (hu₁ : u < 1) (alpha d q : ℝ) :
    broadRayStateTest alpha b d q u =
      (d*(broadProfile b (broadPhase b u-q)-2*u+broadProfile b (broadPhase b u+q))+
        f alpha u)/broadSlope b u := by
  have hi := broad_profile_phase_inverse hb₀ hbhalf hu₀ hu₁
  have he := broad_state_extension_at_profile hb₀ hbhalf
    (broad_ray_phase_continuous hb₀ hbhalf alpha d q) (broadPhase b u)
  rw [hi] at he
  simpa [broadRayStateTest,broadRayPhaseTest,broad_velocity_equals_slope hb₀ hbhalf,hi] using he

theorem broad_hub_state_formula {b u : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hu₀ : 0 < u) (hu₁ : u < 1) (alpha d ti outShift : ℝ) :
    broadHubStateTest alpha b d ti outShift u =
      (d*(broadProfile b (broadPhase b u+ti)+2*broadProfile b (broadPhase b u-outShift)-3*u)+
        f alpha u)/broadSlope b u := by
  have hi := broad_profile_phase_inverse hb₀ hbhalf hu₀ hu₁
  have he := broad_state_extension_at_profile hb₀ hbhalf
    (broad_hub_phase_continuous hb₀ hbhalf alpha d ti outShift) (broadPhase b u)
  rw [hi] at he
  simpa [broadHubStateTest,broadHubPhaseTest,broad_velocity_equals_slope hb₀ hbhalf,hi] using he

theorem broad_scalar_phase_margins {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha r d s : ℝ) :
    broadScalarMinimum alpha b r d ≤ broadRayPhaseTest alpha b d (1/Real.sqrt d) s ∧
    broadScalarMinimum alpha b r d ≤ broadRayPhaseTest alpha b d (r/Real.sqrt d) s ∧
    broadScalarMinimum alpha b r d ≤ broadHubPhaseTest alpha b d (r/Real.sqrt d) (1/Real.sqrt d) s := by
  obtain ⟨q,hq,heq,hbound⟩ := broad_scalar_minimum_attained hb₀ hbhalf alpha r d
  have hrange := broad_profile_range (s:=s) hb₀ hbhalf
  have h := hbound (broadProfile b s) ⟨hrange.1.le,hrange.2.1.le⟩
  simpa only [broadRayStateTest,broadHubStateTest,
    broad_state_extension_at_profile hb₀ hbhalf (broad_ray_phase_continuous hb₀ hbhalf _ _ _) s,
    broad_state_extension_at_profile hb₀ hbhalf (broad_hub_phase_continuous hb₀ hbhalf _ _ _ _) s] using h

theorem broad_finite_graph_margin {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha r d v shift t : ℝ) (x : Vertex) :
    broadScalarMinimum alpha b r d * broadVelocity b (v*t-shift+broadOffset r d x) ≤
      residual alpha d (broadMoving b r d v shift t) x := by
  have hm := broad_scalar_phase_margins hb₀ hbhalf alpha r d
    (v*t-shift+broadOffset r d x)
  have hv := (broad_profile_range (s:=v*t-shift+broadOffset r d x) hb₀ hbhalf).2.2
  cases x with
  | junction =>
    have h := (le_div_iff₀ hv).mp hm.2.2
    dsimp [broadHubPhaseTest,broadOffset] at h
    simp only [residual,hub,broadMoving,broadOffset,Nat.cast_zero,zero_add,mul_one,add_zero]
    convert h using 1 <;> congr 1 <;> ring
  | site j n =>
    rw [broad_moving_site_residual]
    cases j with
    | incoming =>
      exact (le_div_iff₀ hv).mp hm.2.1
    | out₁ =>
      exact (le_div_iff₀ hv).mp hm.1
    | out₂ =>
      exact (le_div_iff₀ hv).mp hm.1

theorem broad_finite_scalar_propagation {a alpha b r d : ℝ}
    (ha : 0 < a) (haa : a ≤ alpha) (halpha : alpha < 1)
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hr : 0 ≤ r) (hd : 0 < d)
    (hnu : 0 < broadScalarMinimum alpha b r d) (N : ℕ) :
    SharpPlateauInvasion a b r d (broadScalarMinimum alpha b r d) N := by
  obtain ⟨e,shift,u,he,hplateau,hui,huc,hur,huode,hinv,hcmp⟩ :=
    strict_broad_profile_propagation ha haa halpha hb₀ hbhalf hr hd hnu
      (fun shift x t => broad_finite_graph_margin hb₀ hbhalf alpha r d _ shift t x) N
  refine ⟨e,shift,u,he,hplateau,hui,huc,hur,huode,hinv,hcmp,?_⟩
  intro level hl hlone
  exact sharp_outgoing_plateau_speed hb₀ hbhalf hd he.le hl hlone r _ shift

end
end Pinning.Lattice
