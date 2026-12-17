import Pinning.BroadScalarSlope

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem broad_scalar_slope_derivative_at_join {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    HasDerivAt (broadSlope b) 0 b := by
  have hR := scaleRatio_pos hb₀ hbhalf
  have hp := broad_scalar_slope_positive hb₀ hbhalf hb₀ (show b < 1 by linarith)
  have hlow : 0 < Real.sqrt (-2*potential b b) := by simpa [broadSlope] using hp
  have hhigh : 0 < Real.sqrt (2*(potential b 1-potential b b)) := by
    have h := (broad_slope_matching hb₀ hbhalf).symm
    have hp' : 0 < Real.sqrt (2*(potential b 1-potential b b))/scaleRatio b := by
      rw [broad_slope_matching hb₀ hbhalf]; exact hlow
    have h := mul_pos hp' hR
    simpa only [div_mul_cancel₀ _ hR.ne'] using h
  have hL : HasDerivAt (fun u => Real.sqrt (-2*potential b u)) 0 b := by
    convert ((derivative_potential b b).const_mul (-2)).sqrt (Real.sqrt_pos.mp hlow).ne'
      using 1 <;> simp [f]
  have hR' : HasDerivAt (fun u => Real.sqrt (2*(potential b 1-potential b u))/scaleRatio b) 0 b := by
    convert ((((derivative_potential b b).const_sub (potential b 1)).const_mul 2).sqrt
      (Real.sqrt_pos.mp hhigh).ne').div_const (scaleRatio b) using 1 <;> simp [f]
  have hl : HasDerivWithinAt (broadSlope b) 0 (Set.Iic b) b := by
    apply hL.hasDerivWithinAt.congr_of_mem
    · intro u hu; simp [broadSlope,(show u ≤ b from hu)]
    · simp
  have hr : HasDerivWithinAt (broadSlope b) 0 (Set.Ici b) b := by
    apply hR'.hasDerivWithinAt.congr_of_mem
    · intro u hu
      change b ≤ u at hu
      by_cases hub : u = b
      · subst u; simpa [broadSlope] using (broad_slope_matching hb₀ hbhalf).symm
      · simp [broadSlope,not_le.mpr (lt_of_le_of_ne hu (Ne.symm hub))]
    · simp
  have h := hl.union hr
  have hu : Set.Iic b ∪ Set.Ici b = Set.univ := by
    ext u
    simp only [Set.mem_union,Set.mem_Iic,Set.mem_Ici,Set.mem_univ,iff_true]
    exact le_total u b
  rw [hu] at h
  exact h.hasDerivAt (by simp)

theorem broad_scalar_slope_derivative_everywhere {b u : ℝ} (hb₀ : 0 < b)
    (hbhalf : b < 1/2) (hu₀ : 0 < u) (hu₁ : u < 1) :
    HasDerivAt (broadSlope b) (-broadScalarScale b u*f b u/broadSlope b u) u := by
  by_cases hub : u = b
  · subst u
    simpa [f] using broad_scalar_slope_derivative_at_join hb₀ hbhalf
  · exact broad_scalar_slope_derivative hb₀ hbhalf hu₀ hu₁ hub

theorem broad_scalar_derivative_full_bound {b u : ℝ} (hb₀ : 0 < b)
    (hbhalf : b < 1/2) (hu₀ : 0 < u) (hu₁ : u < 1) :
    |deriv (broadSlope b) u| ≤ broadP b := by
  by_cases hub : u = b
  · subst u
    rw [(broad_scalar_slope_derivative_at_join hb₀ hbhalf).deriv,abs_zero]
    exact broadP_nonneg b
  · exact broad_scalar_derivative_existing_bound hb₀ hbhalf hu₀ hu₁ hub

end
end Pinning.Lattice
