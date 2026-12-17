import Pinning.SharpHalflineTable

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def SharpPlateauInvasion (a b r d nu : ℝ) (N : ℕ) : Prop :=
  ∃ e shift : ℝ, ∃ u : ℝ → Vertex → ℝ,
    0 < e ∧ a < 1-e ∧ u 0 = incomingStep N ∧
    (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
    (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
    (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
    (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) ∧
    (∀ x t, 0 ≤ t → broadClipped b r d (nu/2) shift e t x ≤ u t x) ∧
    (∀ level, 0 < level → level < 1-e →
      ∃ z : ℝ, broadProfile b z = level+e ∧ ∀ (n : ℕ) (t : ℝ),
        (level ≤ broadClipped b r d (nu/2) shift e t (.site .out₁ n) ↔
          (n:ℝ)+1 ≤ (nu*Real.sqrt d/2)*t-(shift+z)*Real.sqrt d) ∧
        (level ≤ broadClipped b r d (nu/2) shift e t (.site .out₂ n) ↔
          (n:ℝ)+1 ≤ (nu*Real.sqrt d/2)*t-(shift+z)*Real.sqrt d))

theorem certified_sharp_plateau_row {alpha b r D nu : ℝ}
    (halpha : 0 < alpha) (hab : alpha < b) (hb0 : 33/100 ≤ b) (hb1 : b ≤ 3731/10000)
    (hr : 2 < r) (hrR : r < scaleRatio b) (hD : 0 < D) (hnu : 0 < nu)
    (hm : nu ≤ rayMargin alpha b r D ∧ nu ≤ hubMargin alpha b r D) :
    ∀ a d, 0 < a → a ≤ alpha → D ≤ d → ∀ N, SharpPlateauInvasion a b r d nu N := by
  intro a d ha haa hd N
  have hb₀ : 0 < b := by linarith
  have hbhalf : b < 1/2 := by linarith
  obtain ⟨e,shift,u,he,hplateau,hui,huc,hur,huode,hinv,hcmp⟩ :=
    sharp_profile_propagation ha haa hab hbhalf (by norm_num : (0:ℝ) < 11/10)
      (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 1/5)
      (by norm_num : (0:ℝ) ≤ 2/5) (sharp_uniform_profile_constants hb0 hb1)
      hr hrR hD hd hnu hm N
  refine ⟨e,shift,u,he,hplateau,hui,huc,hur,huode,hinv,hcmp,?_⟩
  intro level hl hlone
  exact sharp_outgoing_plateau_speed hb₀ hbhalf (hD.trans_le hd) he.le hl hlone r nu shift

theorem certified_sharp_half_lines_with_speed :
    (∀ a d : ℝ, 0 < a → a ≤ 71/200 → 100 ≤ d →
      ∀ N, SharpPlateauInvasion a (9/25) (41/20) d (1/1000) N) ∧
    (∀ a d : ℝ, 0 < a → a ≤ 37/100 → 180 ≤ d →
      ∀ N, SharpPlateauInvasion a (93/250) (401/200) d (1/10000) N) ∧
    (∀ a d : ℝ, 0 < a → a ≤ 149/400 → 800 ≤ d →
      ∀ N, SharpPlateauInvasion a (373/1000) (2001/1000) d (1/10000) N) ∧
    (∀ a d : ℝ, 0 < a → a ≤ 373/1000 → 3500 ≤ d →
      ∀ N, SharpPlateauInvasion a (3731/10000) (10001/5000) d (1/100000) N) := by
  have hs := sharp_halfline_scale_rows
  have hm := propagation_halfline_rows
  refine ⟨?_,?_,?_,?_⟩
  · exact certified_sharp_plateau_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hs.1 (by norm_num) (by norm_num) hm.1
  · exact certified_sharp_plateau_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hs.2.1 (by norm_num) (by norm_num) hm.2.1
  · exact certified_sharp_plateau_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hs.2.2.1 (by norm_num) (by norm_num) hm.2.2.1
  · exact certified_sharp_plateau_row (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hs.2.2.2 (by norm_num) (by norm_num) hm.2.2.2

end
end Pinning.Lattice
