import Pinning.BroadCorrection

set_option autoImplicit false
open scoped ContDiff
namespace Pinning.Lattice
noncomputable section

theorem continuous_derivative_bound_except_zero {F : ℝ → ℝ} {a b C : ℝ}
    (hc : ContinuousOn F (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, t ≠ 0 → DifferentiableAt ℝ F t)
    (hb : ∀ t ∈ Set.Ioo a b, t ≠ 0 → |deriv F t| ≤ C)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |F y-F x| ≤ C*|y-x| := by
  have hside (u v : ℝ) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
      (huv : u ≤ v) (hside : v ≤ 0 ∨ 0 ≤ u) : |F v-F u| ≤ C*(v-u) := by
    rcases eq_or_lt_of_le huv with rfl | huv
    · simp
    have hi (t : ℝ) (ht : t ∈ Set.Ioo u v) : t ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_lt hu.1 ht.1,lt_of_lt_of_le ht.2 hv.2⟩
    have hn (t : ℝ) (ht : t ∈ Set.Ioo u v) : t ≠ 0 := by
      rcases hside with h | h <;> intro hz <;> subst t <;> linarith [ht.1,ht.2]
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope F huv
      (hc.mono (Set.Icc_subset_Icc hu.1 hv.2))
      (fun t ht => (hd t (hi t ht) (hn t ht)).differentiableWithinAt)
    have h := hb t (hi t ht) (hn t ht)
    rw [he,abs_div,abs_of_pos (sub_pos.mpr huv)] at h
    exact (div_le_iff₀ (sub_pos.mpr huv)).mp h
  have hpair (u v : ℝ) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
      (huv : u ≤ v) : |F v-F u| ≤ C*(v-u) := by
    by_cases hv₀ : v ≤ 0
    · exact hside u v hu hv huv (Or.inl hv₀)
    by_cases hu₀ : 0 ≤ u
    · exact hside u v hu hv huv (Or.inr hu₀)
    have hz : (0:ℝ) ∈ Set.Icc a b := ⟨by linarith [hu.1],by linarith [hv.2]⟩
    have h₁ := hside u 0 hu hz (by linarith) (Or.inl le_rfl)
    have h₂ := hside 0 v hz hv (by linarith) (Or.inr le_rfl)
    have h := (abs_add_le (F v-F 0) (F 0-F u)).trans (add_le_add h₂ h₁)
    have he : (F v-F 0)+(F 0-F u)=F v-F u := by ring
    rw [he] at h
    nlinarith
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hpair x y hx hy hxy
  · rw [abs_sub_comm (F y) (F x),abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hpair y x hy hx hyx

theorem corrected_broad_third_derivative {b s : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hs : s ≠ 0) :
    HasDerivAt (correctedBroadT b) (iteratedDeriv 4 (broadProfile b) s) s := by
  have hi (n : ℕ) : ContDiffAt ℝ ∞ (iteratedDeriv n (broadProfile b)) s := by
    induction n with
    | zero => simpa using broad_profile_piecewise_smooth hb₀ hbhalf hs
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.derivWithin (by simp)
  have hd : HasDerivAt (iteratedDeriv 3 (broadProfile b))
      (iteratedDeriv 4 (broadProfile b) s) s := by
    simpa only [show (4:ℕ)=3+1 from rfl,iteratedDeriv_succ] using
      (hi 3).differentiableAt (by simp) |>.hasDerivAt
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · apply hd.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hneg] with t ht
    change t < 0 at ht
    rw [broad_profile_third_left hb₀ hbhalf ht]
    simp [correctedBroadT,broadProfile,broadVelocity,joinZero,ht.le]
  · apply (hd.sub_const (broadJump b)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hpos] with t ht
    change 0 < t at ht
    rw [broad_profile_third_right hb₀ hbhalf ht]
    simp [correctedBroadT,broadProfile,broadVelocity,joinZero,not_le.mpr ht]

theorem corrected_broad_third_weighted_lipschitz {b x y : ℝ}
    (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    |correctedBroadT b y-correctedBroadT b x| ≤
      broadK b*Real.exp (broadM b*|y-x|)*weight (broadProfile b x)*|y-x| := by
  have hK : 0 ≤ broadK b := by
    have hden : 0 < 1-b := by linarith
    have hh : 0 ≤ broadH b := (div_nonneg (sq_nonneg b) hden.le).trans (le_max_left _ _)
    unfold broadK; linarith
  apply continuous_derivative_bound_except_zero
    (corrected_broad_third_continuous hb₀ hbhalf).continuousOn
    (fun t _ ht => (corrected_broad_third_derivative hb₀ hbhalf ht).differentiableAt)
    (a:=min x y) (b:=max x y)
  · intro t ht ht₀
    rw [(corrected_broad_third_derivative hb₀ hbhalf ht₀).deriv]
    have hdist : |t-x| ≤ |y-x| := by
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy,max_eq_right hxy] at ht
        rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t-x),abs_of_nonneg (by linarith : 0 ≤ y-x)]
        linarith [ht.2]
      · rw [min_eq_right hyx,max_eq_left hyx] at ht
        rw [abs_of_nonpos (by linarith [ht.2] : t-x ≤ 0),abs_of_nonpos (by linarith : y-x ≤ 0)]
        linarith [ht.1]
    have hweight := broad_profile_weight_transfer (x:=x) (y:=t) hb₀ hbhalf
    have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist
      (broad_constants_pos hb₀ hbhalf).1.le)
    have hu := broad_profile_range (s:=x) hb₀ hbhalf
    apply (broad_profile_fourth_bound hb₀ hbhalf ht₀).trans
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left (hweight.trans
        (mul_le_mul_of_nonneg_right hex (weight_nonneg hu.1.le hu.2.1.le))) hK)
  · exact ⟨min_le_left _ _,le_max_left _ _⟩
  · exact ⟨min_le_right _ _,le_max_right _ _⟩

end
end Pinning.Lattice
