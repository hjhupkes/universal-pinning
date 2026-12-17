import Pinning.BroadStencilLimits
import Pinning.BroadInverse
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def broadStateExtension (b : ℝ) (F : ℝ → ℝ) : ℝ → ℝ :=
  extendFrom (Set.Ioo 0 1) (F ∘ broadPhase b)

theorem broad_state_extension_continuous {b L H : ℝ} {F : ℝ → ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hF : Continuous F)
    (hL : Filter.Tendsto F Filter.atBot (nhds L))
    (hH : Filter.Tendsto F Filter.atTop (nhds H)) :
    ContinuousOn (broadStateExtension b F) (Set.Icc 0 1) := by
  change ContinuousOn (extendFrom (Set.Ioo 0 1) (F ∘ broadPhase b)) (Set.Icc 0 1)
  have hcont : ContinuousOn (F ∘ broadPhase b) (Set.Ioo 0 1) :=
    fun u hu => (hF.continuousAt.comp
      (broad_phase_continuousAt hb₀ hbhalf hu.1 hu.2)).continuousWithinAt
  have hlow := hL.comp (broad_phase_low_limit hb₀ hbhalf)
  have hhigh := hH.comp (broad_phase_high_limit hb₀ hbhalf)
  have h := continuousOn_uIcc_extendFrom_uIoo (a:=(0:ℝ)) (b:=1) (la:=L) (lb:=H)
    (f:=F ∘ broadPhase b) (by simpa using hcont) (by simpa using hlow) (by simpa using hhigh)
  simpa using h

theorem broad_state_extension_at_profile {b : ℝ} {F : ℝ → ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) (hF : Continuous F) (s : ℝ) :
    broadStateExtension b F (broadProfile b s) = F s := by
  have hcont : ContinuousOn (F ∘ broadPhase b) (Set.Ioo 0 1) :=
    fun u hu => (hF.continuousAt.comp
      (broad_phase_continuousAt hb₀ hbhalf hu.1 hu.2)).continuousWithinAt
  have hr := broad_profile_range (s:=s) hb₀ hbhalf
  have he := extendFrom_extends hcont (broadProfile b s) ⟨hr.1,hr.2.1⟩
  simpa [broadStateExtension,Function.comp_def,broad_phase_profile_inverse hb₀ hbhalf s] using he

theorem broad_state_extension_endpoints {b L H : ℝ} {F : ℝ → ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hL : Filter.Tendsto F Filter.atBot (nhds L))
    (hH : Filter.Tendsto F Filter.atTop (nhds H)) :
    broadStateExtension b F 0 = L ∧ broadStateExtension b F 1 = H := by
  have hc : closure (Set.Ioo (0:ℝ) 1) = Set.Icc 0 1 := closure_Ioo (by norm_num)
  constructor
  · apply extendFrom_eq
    · rw [hc]; norm_num
    · exact hL.comp (broad_phase_low_limit hb₀ hbhalf)
  · apply extendFrom_eq
    · rw [hc]; norm_num
    · exact hH.comp (broad_phase_high_limit hb₀ hbhalf)

def broadRayStateTest (alpha b d q : ℝ) :=
  broadStateExtension b (broadRayPhaseTest alpha b d q)

def broadHubStateTest (alpha b d ti outShift : ℝ) :=
  broadStateExtension b (broadHubPhaseTest alpha b d ti outShift)

theorem broad_ray_state_continuous {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha d q : ℝ) : ContinuousOn (broadRayStateTest alpha b d q) (Set.Icc 0 1) :=
  broad_state_extension_continuous hb₀ hbhalf (broad_ray_phase_continuous hb₀ hbhalf alpha d q)
    (broad_ray_low_phase_limit hb₀ hbhalf alpha d q)
    (broad_ray_high_phase_limit hb₀ hbhalf alpha d q)

theorem broad_hub_state_continuous {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha d ti outShift : ℝ) :
    ContinuousOn (broadHubStateTest alpha b d ti outShift) (Set.Icc 0 1) :=
  broad_state_extension_continuous hb₀ hbhalf (broad_hub_phase_continuous hb₀ hbhalf alpha d ti outShift)
    (broad_hub_low_phase_limit hb₀ hbhalf alpha d ti outShift)
    (broad_hub_high_phase_limit hb₀ hbhalf alpha d ti outShift)

theorem broad_ray_state_endpoints {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha d q : ℝ) :
    broadRayStateTest alpha b d q 0 = broadRayLowEnd alpha b d q ∧
    broadRayStateTest alpha b d q 1 = broadRayHighEnd alpha b d q :=
  broad_state_extension_endpoints hb₀ hbhalf
    (broad_ray_low_phase_limit hb₀ hbhalf alpha d q)
    (broad_ray_high_phase_limit hb₀ hbhalf alpha d q)

theorem broad_hub_state_endpoints {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha d ti outShift : ℝ) :
    broadHubStateTest alpha b d ti outShift 0 = broadHubLowEnd alpha b d ti outShift ∧
    broadHubStateTest alpha b d ti outShift 1 = broadHubHighEnd alpha b d ti outShift :=
  broad_state_extension_endpoints hb₀ hbhalf
    (broad_hub_low_phase_limit hb₀ hbhalf alpha d ti outShift)
    (broad_hub_high_phase_limit hb₀ hbhalf alpha d ti outShift)

def broadScalarMinimum (alpha b r d : ℝ) : ℝ := sInf
  ((fun u => min (broadRayStateTest alpha b d (1/Real.sqrt d) u)
    (min (broadRayStateTest alpha b d (r/Real.sqrt d) u)
      (broadHubStateTest alpha b d (r/Real.sqrt d) (1/Real.sqrt d) u))) '' Set.Icc 0 1)

theorem broad_scalar_minimum_attained {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (alpha r d : ℝ) : ∃ q ∈ Set.Icc (0:ℝ) 1,
    broadScalarMinimum alpha b r d =
      min (broadRayStateTest alpha b d (1/Real.sqrt d) q)
        (min (broadRayStateTest alpha b d (r/Real.sqrt d) q)
          (broadHubStateTest alpha b d (r/Real.sqrt d) (1/Real.sqrt d) q)) ∧
    ∀ u ∈ Set.Icc (0:ℝ) 1,
      broadScalarMinimum alpha b r d ≤ broadRayStateTest alpha b d (1/Real.sqrt d) u ∧
      broadScalarMinimum alpha b r d ≤ broadRayStateTest alpha b d (r/Real.sqrt d) u ∧
      broadScalarMinimum alpha b r d ≤ broadHubStateTest alpha b d (r/Real.sqrt d) (1/Real.sqrt d) u := by
  let G := fun u => min (broadRayStateTest alpha b d (1/Real.sqrt d) u)
    (min (broadRayStateTest alpha b d (r/Real.sqrt d) u)
      (broadHubStateTest alpha b d (r/Real.sqrt d) (1/Real.sqrt d) u))
  have hcont : ContinuousOn G (Set.Icc 0 1) :=
    (broad_ray_state_continuous hb₀ hbhalf _ _ _).inf
      ((broad_ray_state_continuous hb₀ hbhalf _ _ _).inf
        (broad_hub_state_continuous hb₀ hbhalf _ _ _ _))
  obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,by norm_num⟩ hcont
  have hleast : IsLeast (G '' Set.Icc 0 1) (G q) := by
    refine ⟨⟨q,hq,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hmin hu
  have heq : broadScalarMinimum alpha b r d = G q := hleast.csInf_eq
  refine ⟨q,hq,heq,?_⟩
  intro u hu
  have h := heq.trans_le (hmin hu)
  exact ⟨h.trans (min_le_left _ _),h.trans ((min_le_right _ _).trans (min_le_left _ _)),
    h.trans ((min_le_right _ _).trans (min_le_right _ _))⟩

end
end Pinning.Lattice
