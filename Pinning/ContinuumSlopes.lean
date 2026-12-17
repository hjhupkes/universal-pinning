import Pinning.ContinuumProfiles

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem cubicTail_first_integral {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hx : 0 ≤ x) :
    (deriv (cubicTail p) x)^2 = -2*potential p (cubicTail p x) := by
  rw [(cubicTail_hasDerivAt hp₀ hp₁ hx).deriv]
  have hwpos : 0 < tailW p x := (one_div_pos.mpr hp₀).trans_le (tailW_bounds hp₀ hp₁ hx).1
  have he := tailW_energy hp₀ hp₁ x
  dsimp [cubicTailSlope,cubicTail,potential]
  field_simp [hwpos.ne']
  linear_combination 12*he

theorem continuumLow_slope {b x : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hx : 0 ≤ x) :
    deriv (continuumLow b) x = -Real.sqrt (-2*potential b (continuumLow b x)) := by
  have he : (deriv (continuumLow b) x)^2 = -2*potential b (continuumLow b x) :=
    cubicTail_first_integral hb₀ hb₁ hx
  have hneg := ((continuumLow_properties hb₀ hb₁).2.2.1 x hx).2.2.1
  rw [← he,Real.sqrt_sq_eq_abs,abs_of_neg hneg,neg_neg]

theorem potential_complement (b u : ℝ) :
    potential (1-b) u=potential b (1-u)-potential b 1 := by
  unfold potential; ring

theorem continuumHigh_slope {b x : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hx : 0 ≤ x) :
    deriv (continuumHigh b) x = Real.sqrt (2*(potential b 1-potential b (continuumHigh b x))) := by
  have hp₀ : 0 < 1-b := by linarith
  have hp₁ : 1-b < 1 := by linarith
  have hd := (cubicTail_hasDerivAt hp₀ hp₁ hx).const_sub 1
  have hl := continuumLow_slope hp₀ hp₁ hx
  change deriv (fun t => 1-cubicTail (1-b) t) x = _
  rw [hd.deriv]
  have he : cubicTailSlope (1-b) x = -Real.sqrt (-2*potential (1-b) (cubicTail (1-b) x)) := by
    rw [← (cubicTail_hasDerivAt hp₀ hp₁ hx).deriv]
    exact hl
  rw [he,neg_neg,potential_complement]
  congr 1
  dsimp [continuumHigh]
  ring

theorem continuum_profile_slope_bounds {b x : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hx : 0 ≤ x) :
    |deriv (continuumLow b) x| ≤ Real.sqrt b*continuumLow b x ∧
      |deriv (continuumHigh b) x| ≤ Real.sqrt (1-b)*(1-continuumHigh b x) := by
  have hY := cubicTail_bounds hb₀ hb₁ hx
  have hX := cubicTail_bounds (show 0 < 1-b by linarith) (show 1-b < 1 by linarith) hx
  have hXr : b ≤ continuumHigh b x ∧ continuumHigh b x ≤ 1 := by
    dsimp [continuumHigh]; constructor <;> linarith [hX.1,hX.2.1]
  constructor
  · rw [continuumLow_slope hb₀ hb₁ hx,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (low_slope_bounds hb₀.le hb₁.le hY.1.le hY.2.1).2
  · rw [continuumHigh_slope hb₀ hb₁ hx,abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using (high_slope_bounds hb₀.le hb₁.le hXr.1 hXr.2
      (show (0:ℝ) < 1 by norm_num)).2

end
end Pinning.Lattice
