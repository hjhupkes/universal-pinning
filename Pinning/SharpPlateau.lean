import Pinning.SharpPropagation

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem sharp_outgoing_plateau_speed {b d e level : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hd : 0 < d) (he : 0 ≤ e) (hl : 0 < level) (hlone : level < 1-e)
    (r nu shift : ℝ) :
    ∃ z : ℝ, broadProfile b z = level+e ∧ ∀ (n : ℕ) (t : ℝ),
      (level ≤ broadClipped b r d (nu/2) shift e t (.site .out₁ n) ↔
        (n:ℝ)+1 ≤ (nu*Real.sqrt d/2)*t-(shift+z)*Real.sqrt d) ∧
      (level ≤ broadClipped b r d (nu/2) shift e t (.site .out₂ n) ↔
        (n:ℝ)+1 ≤ (nu*Real.sqrt d/2)*t-(shift+z)*Real.sqrt d) := by
  simpa only [show nu/2*Real.sqrt d = nu*Real.sqrt d/2 by ring] using
    broad_clipped_outgoing_speed hb₀ hbhalf hd he hl hlone r (nu/2) shift

end
end Pinning.Lattice
