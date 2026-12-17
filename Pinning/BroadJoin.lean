import Pinning.ContinuumSlopes
import Pinning.WeightedProfiles

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def joinZero (L R : ℝ → ℝ) (s : ℝ) := if s ≤ 0 then L s else R s

theorem joinZero_hasDerivAt {L R V W : ℝ → ℝ}
    (hL : ∀ s, s ≤ 0 → HasDerivAt L (V s) s)
    (hR : ∀ s, 0 ≤ s → HasDerivAt R (W s) s)
    (hzero : L 0 = R 0) (hmatch : V 0 = W 0) (s : ℝ) :
    HasDerivAt (joinZero L R) (joinZero V W s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have he : ∀ᶠ t in nhds s, joinZero L R t = L t := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      change t < 0 at ht
      simp [joinZero, le_of_lt ht]
    simpa [joinZero, hs.le] using (hL s hs.le).congr_of_eventuallyEq he
  · have hl : HasDerivWithinAt (joinZero L R) (V 0) (Set.Iic 0) 0 := by
      apply (hL 0 le_rfl).hasDerivWithinAt.congr_of_mem
      · intro t ht; change t ≤ 0 at ht; simp [joinZero, ht]
      · change (0:ℝ) ≤ 0; exact le_rfl
    have hr : HasDerivWithinAt (joinZero L R) (V 0) (Set.Ici 0) 0 := by
      rw [hmatch]
      apply (hR 0 le_rfl).hasDerivWithinAt.congr_of_mem
      · intro t ht
        change 0 ≤ t at ht
        by_cases hz : t = 0
        · subst t; simpa [joinZero] using hzero
        · simp [joinZero, show ¬t ≤ 0 by intro h; exact hz (le_antisymm h ht)]
      · change (0:ℝ) ≤ 0; exact le_rfl
    have h := hl.union hr
    have hu : Set.Iic (0:ℝ) ∪ Set.Ici 0 = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
      exact le_total x 0
    rw [hu] at h
    simpa [joinZero] using h.hasDerivAt (by simp)
  · have he : ∀ᶠ t in nhds s, joinZero L R t = R t := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      change 0 < t at ht
      simp [joinZero, not_le.mpr ht]
    simpa [joinZero, not_le.mpr hs] using (hR s hs.le).congr_of_eventuallyEq he

theorem joinZero_continuous {L R : ℝ → ℝ}
    (hL : ContinuousOn L (Set.Iic 0)) (hR : ContinuousOn R (Set.Ici 0))
    (hzero : L 0 = R 0) : Continuous (joinZero L R) := by
  apply continuous_if_le continuous_id continuous_const hL hR
  intro x hx
  change x = 0 at hx
  simpa only [hx] using hzero

theorem scaleRatio_pos {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    0 < scaleRatio b := by
  unfold scaleRatio
  apply Real.sqrt_pos.mpr
  have hd : 0 < b^3*(2-b) := mul_pos (pow_pos hb₀ 3) (by linarith)
  have hn : 0 < 1-2*b := by linarith
  linarith [div_pos hn hd]

theorem scaleRatio_energy {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    (scaleRatio b)^2*(-2*potential b b) = 2*(potential b 1-potential b b) := by
  rw [ratio_squared hb₀ hbhalf]
  have hb : b ≠ 0 := ne_of_gt hb₀
  have hd : 2-b ≠ 0 := by linarith
  unfold potential
  field_simp [hb,hd]
  ring

theorem broad_slope_matching {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Real.sqrt (2*(potential b 1-potential b b))/scaleRatio b =
      Real.sqrt (-2*potential b b) := by
  have hR := scaleRatio_pos hb₀ hbhalf
  have hb₂ : 0 < 2-b := by linarith
  have hlow : 0 ≤ -2*potential b b := by
    rw [low_potential_factor]
    exact mul_nonneg (sq_nonneg _) ((qLow_bounds hb₀.le (by linarith) hb₀.le le_rfl).1.trans'
      (by positivity))
  have henergy := scaleRatio_energy hb₀ hbhalf
  have hhigh : 0 ≤ 2*(potential b 1-potential b b) := by
    rw [← henergy]; positivity
  have he : scaleRatio b*Real.sqrt (-2*potential b b) =
      Real.sqrt (2*(potential b 1-potential b b)) := by
    apply (sq_eq_sq₀ (mul_nonneg hR.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hlow,Real.sq_sqrt hhigh]
    exact henergy
  rw [← he,mul_div_cancel_left₀ _ hR.ne']

end
end Pinning.Lattice
