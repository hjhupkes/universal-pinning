import Pinning.OrderedData

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def swapOutgoing : Vertex → Vertex
  | .junction => .junction
  | .site .incoming n => .site .incoming n
  | .site .out₁ n => .site .out₂ n
  | .site .out₂ n => .site .out₁ n

def OutgoingSymmetric (U : Vertex → ℝ) : Prop :=
  ∀ n, U (.site .out₁ n)=U (.site .out₂ n)

def edgeHigh : Vertex → Vertex
  | .junction => .junction
  | .site .incoming n => .site .incoming n
  | .site .out₁ n => .site .out₁ n
  | .site .out₂ n => .site .out₂ n

def edgeLow : Vertex → Vertex
  | .junction => .site .out₁ 0
  | .site .incoming 0 => .junction
  | .site .incoming (n+1) => .site .incoming n
  | .site .out₁ n => .site .out₁ (n+1)
  | .site .out₂ n => .site .out₂ (n+1)

/-- Nonpositive reverse gaps express spatial decrease from the incoming
    ray through the junction to either outgoing ray. -/
def reverseEdgeGap (U : Vertex → ℝ) (x : Vertex) : ℝ := U (edgeLow x)-U (edgeHigh x)

def InSpatialCone (U : Vertex → ℝ) : Prop :=
  OutgoingSymmetric U ∧ ∀ x, reverseEdgeGap U x ≤ 0

theorem swap_outgoing_residual (a d : ℝ) (U : Vertex → ℝ) (x : Vertex) :
    residual a d (fun y => U (swapOutgoing y)) x=residual a d U (swapOutgoing x) := by
  cases x with
  | junction => dsimp [residual,swapOutgoing,hub]; ring
  | site j n => cases j <;> cases n <;> rfl

theorem outgoing_symmetry_preserved {a d : ℝ} {Q : Vertex → ℝ} {u : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hu : IsGlobalJunctionOrbit a d Q u)
    (hs : OutgoingSymmetric Q) : ∀ t, 0 ≤ t → OutgoingSymmetric (u t) := by
  let v : ℝ → Vertex → ℝ := fun t x => u t (swapOutgoing x)
  have hi : u 0=v 0 := by
    funext x
    dsimp [v]
    rw [hu.1]
    cases x with
    | junction => rfl
    | site j n => cases j with
      | incoming => rfl
      | out₁ => exact hs n
      | out₂ => exact (hs n).symm
  have hvODE : ∀ x t, 0 < t → HasDerivAt (fun s => v s x) (residual a d (v t) x) t := by
    intro x t ht
    dsimp [v]
    rw [swap_outgoing_residual]
    exact hu.2.2.2 (swapOutgoing x) t ht
  have heq := global_orbit_unique ha hd hu.2.1 (fun x => hu.2.1 (swapOutgoing x))
    hu.2.2.2 hvODE hu.2.2.1 (fun x t ht => hu.2.2.1 (swapOutgoing x) t ht) hi
  intro t ht n
  exact heq (.site .out₁ n) t ht

/-- The exceptional incoming edge has off-diagonal weight two at the hub.
    The shifts 3d+1 and 4d+2 control every edge on the infinite junction. -/
theorem spatial_cooperative_bound {a d B : ℝ} {U : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hr : ∀ x, 0 ≤ U x ∧ U x ≤ 1) (hs : OutgoingSymmetric U)
    (hg : ∀ x, reverseEdgeGap U x ≤ B) (x : Vertex) :
    residual a d U (edgeLow x)-residual a d U (edgeHigh x)+
      (3*d+1)*reverseEdgeGap U x ≤ (4*d+2)*B := by
  have hreact := reaction_shift_bound ha.1 ha.2 (hr (edgeLow x)) (hr (edgeHigh x)) hB (hg x)
  cases x with
  | junction =>
    have h1 := hg (.site .incoming 0)
    have h2 := hg (.site .out₁ 0)
    have hm := mul_nonneg hd (show 0 ≤ 4*B-reverseEdgeGap U (.site .incoming 0)-
      reverseEdgeGap U (.site .out₁ 0) by linarith)
    dsimp [reverseEdgeGap,edgeLow,edgeHigh,residual,ray,hub] at *
    rw [← hs 0] at *
    nlinarith
  | site j n =>
    cases j with
    | incoming =>
      cases n with
      | zero =>
        have h1 := hg (.site .incoming 1)
        have h2 := hg (.site .incoming 0)
        have h3 := hg .junction
        have hm := mul_nonneg hd (show 0 ≤ 4*B-reverseEdgeGap U (.site .incoming 1)-
          reverseEdgeGap U (.site .incoming 0)-2*reverseEdgeGap U .junction by linarith)
        dsimp [reverseEdgeGap,edgeLow,edgeHigh,residual,ray,hub] at *
        rw [← hs 0] at *
        nlinarith
      | succ n =>
        have h1 := hg (.site .incoming n)
        have h2 := hg (.site .incoming (n+1))
        have h3 := hg (.site .incoming (n+2))
        have hm := mul_nonneg hd (show 0 ≤ 4*B-reverseEdgeGap U (.site .incoming n)-
          reverseEdgeGap U (.site .incoming (n+1))-reverseEdgeGap U (.site .incoming (n+2)) by linarith)
        cases n <;> dsimp [reverseEdgeGap,edgeLow,edgeHigh,residual,ray] at * <;> nlinarith
    | out₁ =>
      cases n with
      | zero =>
        have h1 := hg .junction
        have h2 := hg (.site .out₁ 0)
        have h3 := hg (.site .out₁ 1)
        have hm := mul_nonneg hd (show 0 ≤ 4*B-reverseEdgeGap U .junction-
          reverseEdgeGap U (.site .out₁ 0)-reverseEdgeGap U (.site .out₁ 1) by linarith)
        dsimp [reverseEdgeGap,edgeLow,edgeHigh,residual,ray] at *
        nlinarith
      | succ n =>
        have h1 := hg (.site .out₁ n)
        have h2 := hg (.site .out₁ (n+1))
        have h3 := hg (.site .out₁ (n+2))
        have hm := mul_nonneg hd (show 0 ≤ 4*B-reverseEdgeGap U (.site .out₁ n)-
          reverseEdgeGap U (.site .out₁ (n+1))-reverseEdgeGap U (.site .out₁ (n+2)) by linarith)
        dsimp [reverseEdgeGap,edgeLow,edgeHigh,residual,ray] at *
        nlinarith
    | out₂ =>
      cases n with
      | zero =>
        have h1 := hg .junction
        have h2 := hg (.site .out₂ 0)
        have h3 := hg (.site .out₂ 1)
        have hm := mul_nonneg hd (show 0 ≤ 4*B-reverseEdgeGap U .junction-
          reverseEdgeGap U (.site .out₂ 0)-reverseEdgeGap U (.site .out₂ 1) by linarith)
        dsimp [reverseEdgeGap,edgeLow,edgeHigh,residual,ray] at *
        rw [hs 0] at *
        nlinarith
      | succ n =>
        have h1 := hg (.site .out₂ n)
        have h2 := hg (.site .out₂ (n+1))
        have h3 := hg (.site .out₂ (n+2))
        have hm := mul_nonneg hd (show 0 ≤ 4*B-reverseEdgeGap U (.site .out₂ n)-
          reverseEdgeGap U (.site .out₂ (n+1))-reverseEdgeGap U (.site .out₂ (n+2)) by linarith)
        dsimp [reverseEdgeGap,edgeLow,edgeHigh,residual,ray] at *
        nlinarith

end
end Pinning.Lattice
