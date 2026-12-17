import Pinning.SpatialOrderFlow
import Pinning.StationaryRays

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- The signed chain uses manuscript site n=1 at Lean ray index zero. -/
def signedProfile (U : Vertex → ℝ) : ℤ → ℝ
  | .ofNat 0 => U .junction
  | .ofNat (n+1) => U (.site .out₁ n)
  | .negSucc n => U (.site .incoming n)

theorem signed_profile_positive (U : Vertex → ℝ) (n : ℕ) :
    signedProfile U ((n+1:ℕ):ℤ)=U (.site .out₁ n) := rfl

theorem signed_profile_negative (U : Vertex → ℝ) (n : ℕ) :
    signedProfile U (-((n+1:ℕ):ℤ))=U (.site .incoming n) := rfl

theorem spatial_cone_signed_order {U : Vertex → ℝ} (h : InSpatialCone U) :
    Antitone (signedProfile U) := by
  apply antitone_int_of_succ_le
  intro k
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact sub_nonpos.mp (h.2 .junction)
    | succ n => exact sub_nonpos.mp (h.2 (.site .out₁ n))
  | negSucc n =>
    cases n with
    | zero => exact sub_nonpos.mp (h.2 (.site .incoming 0))
    | succ n =>
      have he : (Int.negSucc (n+1):ℤ)+1=Int.negSucc n := by omega
      rw [he]
      exact sub_nonpos.mp (h.2 (.site .incoming (n+1)))

theorem signed_order_in_spatial_cone {U : Vertex → ℝ} (hs : OutgoingSymmetric U)
    (hm : Antitone (signedProfile U)) : InSpatialCone U := by
  refine ⟨hs,fun x => ?_⟩
  cases x with
  | junction => exact sub_nonpos.mpr (hm (show (0:ℤ) ≤ 1 by omega))
  | site j n =>
    cases j with
    | incoming =>
      cases n with
      | zero => exact sub_nonpos.mpr (hm (show (-1:ℤ) ≤ 0 by omega))
      | succ n =>
        have h := hm (show -((n+2:ℕ):ℤ) ≤ -((n+1:ℕ):ℤ) by omega)
        exact sub_nonpos.mpr h
    | out₁ =>
      have h := hm (show ((n+1:ℕ):ℤ) ≤ ((n+2:ℕ):ℤ) by omega)
      exact sub_nonpos.mpr h
    | out₂ =>
      have h := hm (show ((n+1:ℕ):ℤ) ≤ ((n+2:ℕ):ℤ) by omega)
      change U (.site .out₂ (n+1))-U (.site .out₂ n) ≤ 0
      rw [← hs (n+1),← hs n]
      exact sub_nonpos.mpr h

theorem junction_signed_order_preserved {a d : ℝ} {Q : Vertex → ℝ} {u : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hu : IsGlobalJunctionOrbit a d Q u)
    (hs : OutgoingSymmetric Q) (hm : Antitone (signedProfile Q)) :
    ∀ t, 0 ≤ t → OutgoingSymmetric (u t) ∧ Antitone (signedProfile (u t)) := by
  intro t ht
  have h := junction_spatial_cone_preserved ha hd hu (signed_order_in_spatial_cone hs hm) t ht
  exact ⟨h.1,spatial_cone_signed_order h⟩

theorem stationary_junction_spatial_cone_ends {a d : ℝ} {U : Vertex → ℝ}
    (hd : 0 < d) (hr : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hs : ∀ x, residual a d U x=0) (hc : InSpatialCone U)
    (hnc : ∃ x y, U x≠U y) :
    Filter.Tendsto (fun n => U (.site .incoming n)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => U (.site .out₁ n)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => U (.site .out₂ n)) Filter.atTop (nhds 0) := by
  let v := extendedArm U .incoming
  let w := extendedArm U .out₁
  have hvr : ∀ n, 0 ≤ v n ∧ v n ≤ 1 := by
    intro n; cases n <;> exact hr _
  have hwr : ∀ n, 0 ≤ w n ∧ w n ≤ 1 := by
    intro n; cases n <;> exact hr _
  have hvm : Monotone v := by
    apply monotone_nat_of_le_succ
    intro n; cases n with
    | zero => exact sub_nonpos.mp (hc.2 (.site .incoming 0))
    | succ n => exact sub_nonpos.mp (hc.2 (.site .incoming (n+1)))
  have hwm : Antitone w := by
    apply antitone_nat_of_succ_le
    intro n; cases n with
    | zero => exact sub_nonpos.mp (hc.2 .junction)
    | succ n => exact sub_nonpos.mp (hc.2 (.site .out₁ n))
  have hvs : ∀ n, ray a d (v n) (v (n+1)) (v (n+2))=0 := by
    intro n; cases n with
    | zero => exact hs (.site .incoming 0)
    | succ n => exact hs (.site .incoming (n+1))
  have hws : ∀ n, ray a d (w n) (w (n+1)) (w (n+2))=0 := by
    intro n; cases n with
    | zero => exact hs (.site .out₁ 0)
    | succ n => exact hs (.site .out₁ (n+1))
  have hh : d*(v 1+(2:ℝ)*w 1-(1+2)*v 0)+f a (v 0)=0 := by
    have h := hs .junction
    dsimp [residual,hub] at h
    rw [← hc.1 0] at h
    dsimp [v,w,extendedArm]
    nlinarith
  rcases stationary_monotone_fork_classification hd (by norm_num : (0:ℝ)<2)
      hvr hwr hvm hwm rfl hvs hws hh with hconst | hends
  · obtain ⟨r,hh⟩ := hconst
    have hall : ∀ x, U x=r := by
      intro x
      cases x with
      | junction => exact (hh 0).1
      | site j n =>
        cases j with
        | incoming => exact (hh (n+1)).1
        | out₁ => exact (hh (n+1)).2
        | out₂ => exact (hc.1 n).symm.trans (hh (n+1)).2
    obtain ⟨x,y,hxy⟩ := hnc
    exact False.elim (hxy ((hall x).trans (hall y).symm))
  · have hi := hends.1.comp (Filter.tendsto_add_atTop_nat 1)
    have ho := hends.2.comp (Filter.tendsto_add_atTop_nat 1)
    refine ⟨hi,ho,?_⟩
    apply ho.congr'
    exact Filter.Eventually.of_forall (fun n => hc.1 n)

theorem stationary_lattice_spatial_order_ends {a d : ℝ} {U : ℤ → ℝ}
    (hd : 0 < d) (hr : ∀ k, 0 ≤ U k ∧ U k ≤ 1)
    (hs : ∀ k, lineResidual a d U k=0) (hm : Antitone U)
    (hnc : ∃ k l, U k≠U l) :
    Filter.Tendsto (fun n : ℕ => U (-(n:ℤ))) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n : ℕ => U (n:ℤ)) Filter.atTop (nhds 0) := by
  let v : ℕ → ℝ := fun n => U (-(n:ℤ))
  let w : ℕ → ℝ := fun n => U (n:ℤ)
  have hvm : Monotone v := by
    intro n m hnm
    exact hm (by omega)
  have hwm : Antitone w := by
    intro n m hnm
    exact hm (by omega)
  have hvs : ∀ n, ray a d (v n) (v (n+1)) (v (n+2))=0 := by
    intro n
    have h := hs (-((n+1:ℕ):ℤ))
    dsimp [lineResidual,ray] at h
    have h1 : -((n:ℤ)+1)-1 = -((n:ℤ)+2) := by omega
    have h2 : -((n:ℤ)+1)+1 = -(n:ℤ) := by omega
    rw [h1,h2] at h
    dsimp [v,ray]
    nlinarith
  have hws : ∀ n, ray a d (w n) (w (n+1)) (w (n+2))=0 := by
    intro n
    have h := hs (((n+1:ℕ):ℤ))
    dsimp [lineResidual,ray] at h
    have h1 : (n:ℤ)+1-1=(n:ℤ) := by omega
    have h2 : (n:ℤ)+1+1=(n:ℤ)+2 := by omega
    rw [h1,h2] at h
    exact h
  have hh : d*(v 1+(1:ℝ)*w 1-(1+1)*v 0)+f a (v 0)=0 := by
    have h := hs 0
    dsimp [lineResidual,ray] at h
    dsimp [v,w]
    norm_num at h ⊢
    nlinarith
  rcases stationary_monotone_fork_classification hd (by norm_num : (0:ℝ)<1)
      (fun n => hr _) (fun n => hr _) hvm hwm (by change U (0:ℤ)=U 0; rfl) hvs hws hh
      with hconst | hends
  · obtain ⟨r,hh⟩ := hconst
    have hall : ∀ k : ℤ, U k=r := by
      intro k
      cases k with
      | ofNat n => exact (hh n).2
      | negSucc n => exact (hh (n+1)).1
    obtain ⟨k,l,hkl⟩ := hnc
    exact False.elim (hkl ((hall k).trans (hall l).symm))
  · exact hends

end
end Pinning.Lattice
