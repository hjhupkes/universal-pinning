import Pinning.MonotoneLayer
import Pinning.ShiftedLayer
import Pinning.StationarySpatialOrder

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def incomingLayer (N : ℕ) (Z : ℕ → ℝ) : Vertex → ℝ :=
  starProfile 0 (fun n => shiftLayer N Z (n+1)) (fun _ => 0)

def outgoingLayer (N : ℕ) (Z : ℕ → ℝ) : Vertex → ℝ :=
  starProfile 0 (fun _ => 0) (fun n => shiftLayer N Z (n+1))

theorem shifted_layer_eq_truncation {Z : ℕ → ℝ} (hz : Z 0=0) (N n : ℕ) :
    shiftLayer N Z n=Z (n-N) := by
  by_cases hn : n ≤ N
  · simp [shiftLayer,hn,Nat.sub_eq_zero_of_le hn,hz]
  · simp [shiftLayer,hn]

theorem shifted_layer_spatial_monotone {Z : ℕ → ℝ} (hz : Z 0=0)
    (hm : Monotone Z) (N : ℕ) : Monotone (shiftLayer N Z) := by
  intro n m hnm
  simp only [shifted_layer_eq_truncation hz]
  exact hm (Nat.sub_le_sub_right hnm N)

theorem incoming_layer_cone {Z : ℕ → ℝ} (hz : Z 0=0) (hm : Monotone Z)
    (hr : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1) (N : ℕ) : InSpatialCone (incomingLayer N Z) := by
  have hq := shifted_layer_spatial_monotone hz hm N
  have hpos : 0 ≤ shiftLayer N Z 1 := by
    rw [shifted_layer_eq_truncation hz]; exact (hr _).1
  refine ⟨fun _ => rfl,fun x => ?_⟩
  cases x with
  | junction => simp [reverseEdgeGap,edgeLow,edgeHigh,incomingLayer,starProfile]
  | site j n =>
    cases j with
    | incoming =>
      cases n with
      | zero => simpa [reverseEdgeGap,edgeLow,edgeHigh,incomingLayer,starProfile] using neg_nonpos.mpr hpos
      | succ n => exact sub_nonpos.mpr (hq (show n+1 ≤ n+1+1 by omega))
    | out₁ => simp [reverseEdgeGap,edgeLow,edgeHigh,incomingLayer,starProfile]
    | out₂ => simp [reverseEdgeGap,edgeLow,edgeHigh,incomingLayer,starProfile]

theorem incoming_layer_below_step {Z : ℕ → ℝ} (hz : Z 0=0)
    (hr : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1) (N : ℕ) :
    ∀ x, incomingLayer N Z x ≤ incomingStep N x := by
  intro x
  cases x with
  | junction => rfl
  | site j n =>
    cases j with
    | incoming =>
      by_cases hn : N ≤ n
      · simpa [incomingLayer,starProfile,incomingStep,hn,shifted_layer_eq_truncation hz] using (hr (n+1-N)).2
      · simp [incomingLayer,starProfile,incomingStep,hn,shiftLayer,show n+1 ≤ N by omega]
    | out₁ => rfl
    | out₂ => rfl

theorem outgoing_layer_subsolution {a beta d : ℝ} {Z : ℕ → ℝ}
    (hab : a ≤ beta) (hd : 0 ≤ d) (hz : Z 0=0)
    (hr : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1)
    (heq : ∀ n, ray beta d (Z n) (Z (n+1)) (Z (n+2))=0)
    (hl : Filter.Tendsto Z Filter.atTop (nhds 1)) (N : ℕ) :
    (∀ x, 0 ≤ residual a d (outgoingLayer N Z) x) ∧
    (∀ x, 0 ≤ outgoingLayer N Z x ∧ outgoingLayer N Z x ≤ 1) ∧
    Filter.Tendsto (fun n => outgoingLayer N Z (.site .out₁ n)) Filter.atTop (nhds 1) := by
  obtain ⟨hs,hR,hL,_⟩ := shifted_layer_barrier hab hd hz hr heq hl N
  have hq : 0 ≤ shiftLayer N Z 1 := by
    rw [shifted_layer_eq_truncation hz]; exact (hr _).1
  refine ⟨?_,?_,hL⟩
  · intro x
    cases x with
    | junction => simpa [residual,outgoingLayer,starProfile,hub,f] using
        mul_nonneg hd (show 0 ≤ shiftLayer N Z 1+shiftLayer N Z 1 by linarith)
    | site j n =>
      cases j with
      | incoming => cases n <;> simp [residual,outgoingLayer,starProfile,ray,f]
      | out₁ => cases n with
        | zero => exact hs (.site .incoming 0)
        | succ n => exact hs (.site .incoming (n+1))
      | out₂ => cases n with
        | zero => exact hs (.site .incoming 0)
        | succ n => exact hs (.site .incoming (n+1))
  · intro x
    cases x with
    | junction => norm_num [outgoingLayer,starProfile]
    | site j n =>
      cases j with
      | incoming => norm_num [outgoingLayer,starProfile]
      | out₁ => exact hR (.site .incoming n)
      | out₂ => exact hR (.site .incoming n)

theorem reflected_outgoing_layer_cone {Z : ℕ → ℝ} (hz : Z 0=0) (hm : Monotone Z)
    (hr : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1) (N : ℕ) :
    InSpatialCone (fun x => 1-outgoingLayer N Z x) := by
  have hq := shifted_layer_spatial_monotone hz hm N
  have hpos : 0 ≤ shiftLayer N Z 1 := by
    rw [shifted_layer_eq_truncation hz]; exact (hr _).1
  refine ⟨fun _ => rfl,fun x => ?_⟩
  cases x with
  | junction => simpa [reverseEdgeGap,edgeLow,edgeHigh,outgoingLayer,starProfile] using neg_nonpos.mpr hpos
  | site j n =>
    cases j with
    | incoming => cases n <;> simp [reverseEdgeGap,edgeLow,edgeHigh,outgoingLayer,starProfile]
    | out₁ =>
      have h := hq (show n+1 ≤ (n+1)+1 by omega)
      change (1-shiftLayer N Z (n+1+1))-(1-shiftLayer N Z (n+1)) ≤ 0
      linarith
    | out₂ =>
      have h := hq (show n+1 ≤ (n+1)+1 by omega)
      change (1-shiftLayer N Z (n+1+1))-(1-shiftLayer N Z (n+1)) ≤ 0
      linarith

theorem left_preparation_below_reflected_layer {Z : ℕ → ℝ} (hz : Z 0=0)
    (hr : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1) {N1 N2 M : ℕ}
    (h1 : N1 ≤ M) (h2 : N2 ≤ M) :
    ∀ x, leftPreparation N1 N2 x ≤ 1-outgoingLayer M Z x := by
  intro x
  have hout (N n : ℕ) (hN : N ≤ M) :
      (if N ≤ n then (0:ℝ) else 1) ≤ 1-shiftLayer M Z (n+1) := by
    by_cases hn : N ≤ n
    · simpa [hn,shifted_layer_eq_truncation hz] using sub_nonneg.mpr (hr (n+1-M)).2
    · simp [hn,shiftLayer,show n+1 ≤ M by omega]
  cases x with
  | junction => norm_num [leftPreparation,outgoingLayer,starProfile]
  | site j n =>
    cases j with
    | incoming => norm_num [leftPreparation,outgoingLayer,starProfile]
    | out₁ => exact hout N1 n h1
    | out₂ => exact hout N2 n h2

end
end Pinning.Lattice
