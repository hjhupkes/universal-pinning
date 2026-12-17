import Pinning.SharpSlopeBounds

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def broadLowRate (b : ℝ) := Real.sqrt b
def broadHighRate (b : ℝ) := Real.sqrt (1-b)/scaleRatio b

theorem broad_profile_low_asymptotic {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    0 < tailCoefficient b ∧
      Filter.Tendsto (fun s => broadProfile b s/Real.exp (broadLowRate b*s))
        Filter.atBot (nhds (tailCoefficient b)) := by
  have h := cubicTail_asymptotic hb₀ (show b < 1 by linarith)
  refine ⟨h.1,?_⟩
  apply (h.2.comp Filter.tendsto_neg_atBot_atTop).congr'
  filter_upwards [Filter.eventually_le_atBot (0:ℝ)] with s hs
  simp only [Function.comp_def,broadProfile,joinZero,if_pos hs,broadLeft,continuumLow,
    broadLowRate,show -(Real.sqrt b*(-s))=Real.sqrt b*s by ring]

theorem broad_profile_high_asymptotic {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    0 < tailCoefficient (1-b) ∧
      Filter.Tendsto (fun s => (1-broadProfile b s)/Real.exp (-(broadHighRate b*s)))
        Filter.atTop (nhds (tailCoefficient (1-b))) := by
  have hR := scaleRatio_pos hb₀ hbhalf
  have ht : Filter.Tendsto (fun s : ℝ => s/scaleRatio b) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv,mul_comm] using
      Filter.Tendsto.const_mul_atTop (inv_pos.mpr hR) Filter.tendsto_id
  have h := cubicTail_asymptotic (show 0 < 1-b by linarith) (show 1-b < 1 by linarith)
  refine ⟨h.1,?_⟩
  apply (h.2.comp ht).congr'
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with s hs
  simp only [Function.comp_def,broadProfile,joinZero,if_neg (not_le.mpr hs),broadRight,
    continuumHigh,sub_sub_cancel]
  congr 2; dsimp [broadHighRate]; ring

theorem exponential_shift_ratio {F : ℝ → ℝ} {l : Filter ℝ} {C k : ℝ}
    (hC : C ≠ 0) (hF : Filter.Tendsto (fun s => F s/Real.exp (k*s)) l (nhds C))
    (t : ℝ) (hshift : Filter.Tendsto (fun s => s+t) l l) :
    Filter.Tendsto (fun s => F (s+t)/F s) l (nhds (Real.exp (k*t))) := by
  have h := ((hF.comp hshift).div hF hC).mul_const (Real.exp (k*t))
  have hlim : C/C*Real.exp (k*t) = Real.exp (k*t) := by simp [hC]
  rw [hlim] at h
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro s
  dsimp [Function.comp]
  rw [show k*(s+t)=k*s+k*t by ring,Real.exp_add]
  by_cases hs : F s = 0
  · simp [hs]
  · field_simp [hs,Real.exp_ne_zero] <;> ring

theorem broad_low_shift_ratio {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) (t : ℝ) :
    Filter.Tendsto (fun s => broadProfile b (s+t)/broadProfile b s)
      Filter.atBot (nhds (Real.exp (broadLowRate b*t))) := by
  have h := broad_profile_low_asymptotic hb₀ hbhalf
  exact exponential_shift_ratio h.1.ne' h.2 t (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id)

theorem broad_high_shift_ratio {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) (t : ℝ) :
    Filter.Tendsto (fun s => (1-broadProfile b (s+t))/(1-broadProfile b s))
      Filter.atTop (nhds (Real.exp (-(broadHighRate b*t)))) := by
  have h := broad_profile_high_asymptotic hb₀ hbhalf
  have hbase : Filter.Tendsto (fun s => (1-broadProfile b s)/Real.exp ((-broadHighRate b)*s))
      Filter.atTop (nhds (tailCoefficient (1-b))) := by simpa only [neg_mul] using h.2
  simpa only [neg_mul] using exponential_shift_ratio h.1.ne' hbase t
    (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id)

theorem broad_low_velocity_ratio {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Filter.Tendsto (fun s => broadVelocity b s/broadProfile b s)
      Filter.atBot (nhds (broadLowRate b)) := by
  have hphi := (broad_profile_limits hb₀ hbhalf).1
  have hq : Continuous (fun u => Real.sqrt (qLow b u)) := by unfold qLow; fun_prop
  have h := hq.continuousAt.tendsto.comp hphi
  rw [show qLow b 0=b by simp [qLow]] at h
  apply h.congr'
  filter_upwards [Filter.eventually_le_atBot (0:ℝ)] with s hs
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hub := (broad_profile_value_sides hb₀ hbhalf).1.mpr hs
  rw [broad_velocity_equals_slope hb₀ hbhalf,broadSlope,if_pos hub,
    broad_low_slope_factor hu.1.le]
  exact (mul_div_cancel_left₀ _ hu.1.ne').symm

theorem broad_high_velocity_ratio {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    Filter.Tendsto (fun s => broadVelocity b s/(1-broadProfile b s))
      Filter.atTop (nhds (broadHighRate b)) := by
  have hphi := (broad_profile_limits hb₀ hbhalf).2
  have hd := (tendsto_const_nhds (x:=(1:ℝ))).sub hphi
  have hq : Continuous (fun z => Real.sqrt (qLow (1-b) z)/scaleRatio b) := by unfold qLow; fun_prop
  have h := hq.continuousAt.tendsto.comp hd
  rw [show qLow (1-b) (1-1)=1-b by simp [qLow]] at h
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with s hs
  have hu := broad_profile_range (s:=s) hb₀ hbhalf
  have hub : b < broadProfile b s := by
    have hmono := broad_profile_strictMono hb₀ hbhalf hs
    simpa [broad_profile_initial hb₀ hbhalf] using hmono
  rw [broad_velocity_equals_slope hb₀ hbhalf,broadSlope,if_neg (not_le.mpr hub),
    broad_high_slope_factor hu.2.1.le]
  dsimp [Function.comp]
  have hn : 1-broadProfile b s ≠ 0 := ne_of_gt (sub_pos.mpr hu.2.1)
  field_simp [hn,(scaleRatio_pos hb₀ hbhalf).ne'] <;> ring

end
end Pinning.Lattice
