import Pinning.StationarySpatialOrder

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def junctionFromLine (v : ℤ → ℝ) : Vertex → ℝ :=
  starProfile (v 0) (fun n => v (-((n+1:ℕ):ℤ))) (fun n => v ((n+1:ℕ):ℤ))

theorem signed_junction_from_line (v : ℤ → ℝ) : signedProfile (junctionFromLine v)=v := by
  funext k
  cases k with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem signed_profile_range {U : Vertex → ℝ} (hr : ∀ x, 0 ≤ U x ∧ U x ≤ 1) :
    ∀ k, 0 ≤ signedProfile U k ∧ signedProfile U k ≤ 1 := by
  intro k
  cases k with
  | ofNat n => cases n <;> exact hr _
  | negSucc n => exact hr _

theorem signed_positive_residual (a d : ℝ) (U : Vertex → ℝ) (n : ℕ) :
    lineResidual a d (signedProfile U) ((n+1:ℕ):ℤ)=residual a d U (.site .out₁ n) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : ((n+2:ℕ):ℤ)-1=((n+1:ℕ):ℤ) := by omega
    have h2 : ((n+2:ℕ):ℤ)+1=((n+3:ℕ):ℤ) := by omega
    rw [lineResidual,h1,h2]
    rfl

theorem signed_negative_residual (a d : ℝ) (U : Vertex → ℝ) (n : ℕ) :
    lineResidual a d (signedProfile U) (-((n+1:ℕ):ℤ))=residual a d U (.site .incoming n) := by
  cases n with
  | zero =>
    have hm1 : signedProfile U (-1)=U (.site .incoming 0) := signed_profile_negative U 0
    have hm2 : signedProfile U (-2)=U (.site .incoming 1) := signed_profile_negative U 1
    change ray a d (signedProfile U (-2)) (signedProfile U (-1)) (U .junction)=_
    rw [hm1,hm2]
    dsimp [residual,ray]
    ring
  | succ n =>
    have h1 : -((n+2:ℕ):ℤ)-1= -((n+3:ℕ):ℤ) := by omega
    have h2 : -((n+2:ℕ):ℤ)+1= -((n+1:ℕ):ℤ) := by omega
    rw [lineResidual,h1,h2]
    rw [signed_profile_negative U (n+2),signed_profile_negative U (n+1),signed_profile_negative U n]
    dsimp [residual,ray]
    ring

theorem signed_hub_residual (a d : ℝ) {U : Vertex → ℝ} (hs : OutgoingSymmetric U) :
    lineResidual a d (signedProfile U) 0=residual a d U .junction+
      d*(U .junction-U (.site .out₁ 0)) := by
  have hm1 : signedProfile U (-1)=U (.site .incoming 0) := signed_profile_negative U 0
  change ray a d (signedProfile U (-1)) (U .junction) (U (.site .out₁ 0))=_
  rw [hm1]
  dsimp [residual,ray,hub]
  rw [← hs 0]
  ring

theorem stationary_signed_line_subsolution {b d : ℝ} {U : Vertex → ℝ}
    (hd : 0 ≤ d) (hs : ∀ x, residual b d U x=0) (hc : InSpatialCone U) :
    ∀ k, 0 ≤ lineResidual b d (signedProfile U) k := by
  intro k
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change 0 ≤ lineResidual b d (signedProfile U) 0
      rw [signed_hub_residual b d hc.1,hs,zero_add]
      exact mul_nonneg hd (sub_nonneg.mpr (sub_nonpos.mp (hc.2 .junction)))
    | succ n =>
      change 0 ≤ lineResidual b d (signedProfile U) ((n+1:ℕ):ℤ)
      rw [signed_positive_residual,hs]
  | negSucc n => rw [show (Int.negSucc n:ℤ)= -((n+1:ℕ):ℤ) by omega,
      signed_negative_residual,hs]

theorem line_subsolution_zero_right_junction {a d : ℝ} {v : ℤ → ℝ}
    (hd : 0 ≤ d) (hr : ∀ k, 0 ≤ v k) (hs : ∀ k, 0 ≤ lineResidual a d v k)
    (hz : ∀ k, 0 ≤ k → v k=0) : ∀ x, 0 ≤ residual a d (junctionFromLine v) x := by
  intro x
  cases x with
  | junction =>
    simpa [residual,junctionFromLine,starProfile,hub,hz 0 le_rfl,hz 1 (by norm_num),f]
      using mul_nonneg hd (hr (-1))
  | site j n =>
    cases j with
    | incoming =>
      have he := signed_negative_residual a d (junctionFromLine v) n
      rw [signed_junction_from_line] at he
      rw [← he]
      exact hs _
    | out₁ =>
      have he := signed_positive_residual a d (junctionFromLine v) n
      rw [signed_junction_from_line] at he
      rw [← he]
      exact hs _
    | out₂ =>
      have he : residual a d (junctionFromLine v) (.site .out₂ n)=
          residual a d (junctionFromLine v) (.site .out₁ n) := by cases n <;> rfl
      rw [he,← signed_positive_residual,signed_junction_from_line]
      exact hs _

theorem line_antitone_junction_cone {v : ℤ → ℝ} (hm : Antitone v) :
    InSpatialCone (junctionFromLine v) := by
  apply signed_order_in_spatial_cone (fun _ => rfl)
  simpa only [signed_junction_from_line] using hm

end
end Pinning.Lattice
