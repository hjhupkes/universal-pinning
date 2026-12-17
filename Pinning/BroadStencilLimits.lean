import Pinning.BroadAsymptotics

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def broadRayPhaseTest (alpha b d q s : ℝ) :=
  (d*(broadProfile b (s-q)-2*broadProfile b s+broadProfile b (s+q))+
    f alpha (broadProfile b s))/broadVelocity b s

def broadHubPhaseTest (alpha b d ti outShift s : ℝ) :=
  (d*(broadProfile b (s+ti)+2*broadProfile b (s-outShift)-3*broadProfile b s)+
    f alpha (broadProfile b s))/broadVelocity b s

def broadRayLowEnd (alpha b d q : ℝ) :=
  (2*d*(Real.cosh (broadLowRate b*q)-1)-alpha)/broadLowRate b
def broadRayHighEnd (alpha b d q : ℝ) :=
  (1-alpha-2*d*(Real.cosh (broadHighRate b*q)-1))/broadHighRate b
def broadHubLowEnd (alpha b d ti outShift : ℝ) :=
  (d*(Real.exp (broadLowRate b*ti)+2*Real.exp (-(broadLowRate b*outShift))-3)-alpha)/broadLowRate b
def broadHubHighEnd (alpha b d ti outShift : ℝ) :=
  (d*(3-Real.exp (-(broadHighRate b*ti))-2*Real.exp (broadHighRate b*outShift))+1-alpha)/broadHighRate b

theorem normalize_ray_low (alpha d zm z zp v : ℝ) (hz : z ≠ 0) (hv : v ≠ 0) :
    (d*(zm-2*z+zp)+f alpha z)/v =
      (d*(zm/z-2+zp/z)+(1-z)*(z-alpha))/(v/z) := by
  unfold f; field_simp [hz,hv] <;> ring

theorem normalize_ray_high (alpha d zm z zp v : ℝ) (hz : 1-z ≠ 0) (hv : v ≠ 0) :
    (d*(zm-2*z+zp)+f alpha z)/v =
      (d*(2-(1-zm)/(1-z)-(1-zp)/(1-z))+z*(z-alpha))/(v/(1-z)) := by
  unfold f; field_simp [hz,hv] <;> ring

theorem normalize_hub_low (alpha d zi z zo v : ℝ) (hz : z ≠ 0) (hv : v ≠ 0) :
    (d*(zi+2*zo-3*z)+f alpha z)/v =
      (d*(zi/z+2*(zo/z)-3)+(1-z)*(z-alpha))/(v/z) := by
  unfold f; field_simp [hz,hv] <;> ring

theorem normalize_hub_high (alpha d zi z zo v : ℝ) (hz : 1-z ≠ 0) (hv : v ≠ 0) :
    (d*(zi+2*zo-3*z)+f alpha z)/v =
      (d*(3-(1-zi)/(1-z)-2*((1-zo)/(1-z)))+z*(z-alpha))/(v/(1-z)) := by
  unfold f; field_simp [hz,hv] <;> ring

theorem broad_ray_low_phase_limit {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha d q : ℝ) :
    Filter.Tendsto (broadRayPhaseTest alpha b d q) Filter.atBot (nhds (broadRayLowEnd alpha b d q)) := by
  have hm := broad_low_shift_ratio hb₀ hbhalf (-q)
  have hp := broad_low_shift_ratio hb₀ hbhalf q
  have hu := (broad_profile_limits hb₀ hbhalf).1
  have hf : Filter.Tendsto (fun s => (1-broadProfile b s)*(broadProfile b s-alpha))
      Filter.atBot (nhds (-alpha)) := by
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub hu).mul (hu.sub_const alpha)
    simpa using h
  have h := ((((hm.sub_const 2).add hp).const_mul d).add hf).div
    (broad_low_velocity_ratio hb₀ hbhalf) (Real.sqrt_pos.mpr hb₀).ne'
  have he : (d*(Real.exp (broadLowRate b*(-q))-2+Real.exp (broadLowRate b*q))+-alpha)/broadLowRate b =
      broadRayLowEnd alpha b d q := by
    unfold broadRayLowEnd
    rw [show broadLowRate b*(-q)= -(broadLowRate b*q) by ring,Real.cosh_eq]
    ring
  rw [he] at h
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro s
  have hr := broad_profile_range (s:=s) hb₀ hbhalf
  simpa only [broadRayPhaseTest,broadHubPhaseTest,Pi.div_apply,sub_eq_add_neg] using
    (normalize_ray_low alpha d (broadProfile b (s-q)) (broadProfile b s)
      (broadProfile b (s+q)) (broadVelocity b s) hr.1.ne' hr.2.2.ne').symm

theorem broad_ray_high_phase_limit {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha d q : ℝ) :
    Filter.Tendsto (broadRayPhaseTest alpha b d q) Filter.atTop (nhds (broadRayHighEnd alpha b d q)) := by
  have hm := broad_high_shift_ratio hb₀ hbhalf (-q)
  have hp := broad_high_shift_ratio hb₀ hbhalf q
  have hu := (broad_profile_limits hb₀ hbhalf).2
  have hf : Filter.Tendsto (fun s => broadProfile b s*(broadProfile b s-alpha))
      Filter.atTop (nhds (1-alpha)) := by simpa using hu.mul (hu.sub_const alpha)
  have h := (((((tendsto_const_nhds (x:=(2:ℝ))).sub hm).sub hp).const_mul d).add hf).div
    (broad_high_velocity_ratio hb₀ hbhalf)
    (div_pos (Real.sqrt_pos.mpr (show 0 < 1-b by linarith)) (scaleRatio_pos hb₀ hbhalf)).ne'
  have he : (d*(2-Real.exp (-(broadHighRate b*(-q)))-Real.exp (-(broadHighRate b*q)))+(1-alpha))/broadHighRate b =
      broadRayHighEnd alpha b d q := by
    unfold broadRayHighEnd
    rw [show -(broadHighRate b*(-q))=broadHighRate b*q by ring,Real.cosh_eq]
    ring
  rw [he] at h
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro s
  have hr := broad_profile_range (s:=s) hb₀ hbhalf
  simpa only [broadRayPhaseTest,broadHubPhaseTest,Pi.div_apply,sub_eq_add_neg] using
    (normalize_ray_high alpha d (broadProfile b (s-q)) (broadProfile b s)
      (broadProfile b (s+q)) (broadVelocity b s)
      (ne_of_gt (sub_pos.mpr hr.2.1)) hr.2.2.ne').symm

theorem broad_hub_low_phase_limit {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha d ti outShift : ℝ) :
    Filter.Tendsto (broadHubPhaseTest alpha b d ti outShift) Filter.atBot
      (nhds (broadHubLowEnd alpha b d ti outShift)) := by
  have hi := broad_low_shift_ratio hb₀ hbhalf ti
  have ho := broad_low_shift_ratio hb₀ hbhalf (-outShift)
  have hu := (broad_profile_limits hb₀ hbhalf).1
  have hf : Filter.Tendsto (fun s => (1-broadProfile b s)*(broadProfile b s-alpha))
      Filter.atBot (nhds (-alpha)) := by
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub hu).mul (hu.sub_const alpha)
    simpa using h
  have h := (((((hi.add (ho.const_mul 2)).sub_const 3).const_mul d).add hf).div
    (broad_low_velocity_ratio hb₀ hbhalf) (Real.sqrt_pos.mpr hb₀).ne')
  have he : (d*(Real.exp (broadLowRate b*ti)+2*Real.exp (broadLowRate b*(-outShift))-3)+-alpha)/broadLowRate b =
      broadHubLowEnd alpha b d ti outShift := by
    unfold broadHubLowEnd
    rw [show broadLowRate b*(-outShift)= -(broadLowRate b*outShift) by ring]
    ring
  rw [he] at h
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro s
  have hr := broad_profile_range (s:=s) hb₀ hbhalf
  simpa only [broadRayPhaseTest,broadHubPhaseTest,Pi.div_apply,sub_eq_add_neg] using
    (normalize_hub_low alpha d (broadProfile b (s+ti)) (broadProfile b s)
      (broadProfile b (s-outShift)) (broadVelocity b s) hr.1.ne' hr.2.2.ne').symm

theorem broad_hub_high_phase_limit {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha d ti outShift : ℝ) :
    Filter.Tendsto (broadHubPhaseTest alpha b d ti outShift) Filter.atTop
      (nhds (broadHubHighEnd alpha b d ti outShift)) := by
  have hi := broad_high_shift_ratio hb₀ hbhalf ti
  have ho := broad_high_shift_ratio hb₀ hbhalf (-outShift)
  have hu := (broad_profile_limits hb₀ hbhalf).2
  have hf : Filter.Tendsto (fun s => broadProfile b s*(broadProfile b s-alpha))
      Filter.atTop (nhds (1-alpha)) := by simpa using hu.mul (hu.sub_const alpha)
  have h := (((((tendsto_const_nhds (x:=(3:ℝ))).sub hi).sub (ho.const_mul 2)).const_mul d).add hf).div
    (broad_high_velocity_ratio hb₀ hbhalf)
    (div_pos (Real.sqrt_pos.mpr (show 0 < 1-b by linarith)) (scaleRatio_pos hb₀ hbhalf)).ne'
  have he : (d*(3-Real.exp (-(broadHighRate b*ti))-2*Real.exp (-(broadHighRate b*(-outShift))))+(1-alpha))/broadHighRate b =
      broadHubHighEnd alpha b d ti outShift := by
    unfold broadHubHighEnd
    rw [show -(broadHighRate b*(-outShift))=broadHighRate b*outShift by ring]
    ring
  rw [he] at h
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro s
  have hr := broad_profile_range (s:=s) hb₀ hbhalf
  simpa only [broadRayPhaseTest,broadHubPhaseTest,Pi.div_apply,sub_eq_add_neg] using
    (normalize_hub_high alpha d (broadProfile b (s+ti)) (broadProfile b s)
      (broadProfile b (s-outShift)) (broadVelocity b s)
      (ne_of_gt (sub_pos.mpr hr.2.1)) hr.2.2.ne').symm

theorem broad_ray_phase_continuous {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha d q : ℝ) : Continuous (broadRayPhaseTest alpha b d q) := by
  have hp := (broad_profile_C2 hb₀ hbhalf).continuous
  have hv : Continuous (broadVelocity b) := continuous_iff_continuousAt.mpr
    (fun s => (broad_profile_calculus hb₀ hbhalf s).2.continuousAt)
  have hf : Continuous (f alpha) := continuous_iff_continuousAt.mpr
    (fun u => (derivative_f alpha u).continuousAt)
  unfold broadRayPhaseTest
  exact ((continuous_const.mul (((hp.comp (continuous_id.sub continuous_const)).sub
    (continuous_const.mul hp)).add (hp.comp (continuous_id.add continuous_const)))).add
      (hf.comp hp)).div hv (fun s => (broad_profile_range (s:=s) hb₀ hbhalf).2.2.ne')

theorem broad_hub_phase_continuous {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha d ti outShift : ℝ) : Continuous (broadHubPhaseTest alpha b d ti outShift) := by
  have hp := (broad_profile_C2 hb₀ hbhalf).continuous
  have hv : Continuous (broadVelocity b) := continuous_iff_continuousAt.mpr
    (fun s => (broad_profile_calculus hb₀ hbhalf s).2.continuousAt)
  have hf : Continuous (f alpha) := continuous_iff_continuousAt.mpr
    (fun u => (derivative_f alpha u).continuousAt)
  unfold broadHubPhaseTest
  exact ((continuous_const.mul (((hp.comp (continuous_id.add continuous_const)).add
    (continuous_const.mul (hp.comp (continuous_id.sub continuous_const)))).sub
      (continuous_const.mul hp))).add (hf.comp hp)).div hv
    (fun s => (broad_profile_range (s:=s) hb₀ hbhalf).2.2.ne')

end
end Pinning.Lattice
