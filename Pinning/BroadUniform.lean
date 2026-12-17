import Pinning.BroadPropagation

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def IncomingInvasion (a d : ℝ) (N : ℕ) : Prop :=
  ∃ u : ℝ → Vertex → ℝ, u 0=incomingStep N ∧
    (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
    (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
    (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
    (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1))

theorem broad_incoming_invasion {a alpha b r d : ℝ} (ha : 0 < a) (haa : a < alpha)
    (halpha : alpha < b) (hbhalf : b < 1/2) (hr : 2 < r) (hrR : r ≤ scaleRatio b)
    (hD : broadD alpha b r ≤ d) (N : ℕ) : IncomingInvasion a d N := by
  obtain ⟨e,shift,u,_,_,hui,huc,hur,huODE,hinv,_⟩ :=
    broad_profile_propagation ha haa halpha hbhalf hr hrR hD N
  exact ⟨u,hui,huc,hur,huODE,hinv⟩

theorem broad_uniform_compact_propagation {astar A B : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0)
    (hA : 0 < A) (hAB : A ≤ B) (hB : B < astar) :
    ∃ D : ℝ, 0 < D ∧ ∀ d, D ≤ d → ∀ a ∈ Set.Icc A B, ∀ N : ℕ, IncomingInvasion a d N := by
  let alpha := (2*B+astar)/3
  let b := (B+2*astar)/3
  have hB₀ : 0 < B := hA.trans_le hAB
  have hBa : B < alpha := by dsimp [alpha]; linarith
  have hab : alpha < b := by dsimp [alpha,b]; linarith
  have hb₀ : 0 < b := hB₀.trans (hBa.trans hab)
  have hbast : b < astar := by dsimp [b]; linarith
  have hbhalf : b < 1/2 := hbast.trans_le hastar.2
  have hR := ratio_from_critical_root hb₀ hbhalf hastar hroot hbast
  let r := (2+scaleRatio b)/2
  have hr : 2 < r := by dsimp [r]; linarith
  have hrR : r ≤ scaleRatio b := by dsimp [r]; linarith
  refine ⟨broadD alpha b r,?_,?_⟩
  · have h : (1:ℝ) ≤ broadD alpha b r := le_max_left _ _
    linarith
  · intro d hd a ha N
    exact broad_incoming_invasion (hA.trans_le ha.1) (ha.2.trans_lt hBa) hab hbhalf hr hrR hd N

theorem broad_below_critical_propagation {astar a : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0)
    (ha : 0 < a) (haast : a < astar) :
    ∃ D : ℝ, 0 < D ∧ ∀ d, D ≤ d → ∀ N : ℕ, IncomingInvasion a d N := by
  obtain ⟨D,hD,hprop⟩ := broad_uniform_compact_propagation hastar hroot ha le_rfl haast
  exact ⟨D,hD,fun d hd N => hprop d hd a ⟨le_rfl,le_rfl⟩ N⟩

end
end Pinning.Lattice
