import Pinning.LipschitzTaylor
import Pinning.CorrectedLipschitz

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem primitive_power_lower {F G : ℝ → ℝ} {x y C : ℝ} (n : ℕ) (hxy : x ≤ y)
    (hF : ∀ t ∈ Set.Icc x y, HasDerivAt F (G t) t)
    (hG : ∀ t ∈ Set.Icc x y, -C*(t-x)^n ≤ G t) :
    -C*(y-x)^(n+1)/(n+1) ≤ F y-F x := by
  let H : ℝ → ℝ := fun t => F t+C*(t-x)^(n+1)/((n:ℝ)+1)
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) :
      HasDerivAt H (G t+C*(t-x)^n) t := by
    convert (hF t ht).add
      ((((hasDerivAt_id t).sub_const x).pow (n+1)).const_mul C |>.div_const ((n:ℝ)+1))
      using 1 <;> (try funext u) <;> (try dsimp [H,id]) <;>
      (try push_cast) <;> field_simp <;> ring
  have hm : MonotoneOn H (Set.Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      linarith [hG t (interior_subset ht)]
  have h := hm ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy
  dsimp [H] at h
  have hz : C*(x-x)^(n+1)/((n:ℝ)+1) = 0 := by simp
  rw [hz] at h
  have he : -C*(y-x)^(n+1)/((n:ℝ)+1) = -(C*(y-x)^(n+1)/((n:ℝ)+1)) := by ring
  rw [he]; linarith

theorem continuous_derivative_lower_except_zero {F : ℝ → ℝ} {a b C : ℝ}
    (hc : ContinuousOn F (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, t ≠ 0 → DifferentiableAt ℝ F t)
    (hb : ∀ t ∈ Set.Ioo a b, t ≠ 0 → -C ≤ deriv F t)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    -C*(y-x) ≤ F y-F x := by
  have hside (u v : ℝ) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
      (huv : u ≤ v) (hs : v ≤ 0 ∨ 0 ≤ u) : -C*(v-u) ≤ F v-F u := by
    rcases eq_or_lt_of_le huv with rfl | huv
    · simp
    have hi (t : ℝ) (ht : t ∈ Set.Ioo u v) : t ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_lt hu.1 ht.1,lt_of_lt_of_le ht.2 hv.2⟩
    have hn (t : ℝ) (ht : t ∈ Set.Ioo u v) : t ≠ 0 := by
      rcases hs with h | h <;> intro hz <;> subst t <;> linarith [ht.1,ht.2]
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope F huv
      (hc.mono (Set.Icc_subset_Icc hu.1 hv.2))
      (fun t ht => (hd t (hi t ht) (hn t ht)).differentiableWithinAt)
    have h := hb t (hi t ht) (hn t ht)
    rw [he] at h
    exact (le_div_iff₀ (sub_pos.mpr huv)).mp h
  by_cases hy₀ : y ≤ 0
  · exact hside x y hx hy hxy (Or.inl hy₀)
  by_cases hx₀ : 0 ≤ x
  · exact hside x y hx hy hxy (Or.inr hx₀)
  have hz : (0:ℝ) ∈ Set.Icc a b := ⟨by linarith [hx.1],by linarith [hy.2]⟩
  have h₁ := hside x 0 hx hz (by linarith) (Or.inl le_rfl)
  have h₂ := hside 0 y hz hy (by linarith) (Or.inr le_rfl)
  linarith

theorem third_lower_taylor_right {F V A T : ℝ → ℝ} {x y C : ℝ} (hxy : x ≤ y)
    (hF : ∀ t ∈ Set.Icc x y, HasDerivAt F (V t) t)
    (hV : ∀ t ∈ Set.Icc x y, HasDerivAt V (A t) t)
    (hA : ∀ t ∈ Set.Icc x y, HasDerivAt A (T t) t)
    (hT : ∀ t ∈ Set.Icc x y, -C*(t-x) ≤ T t-T x) :
    -C*(y-x)^4/24 ≤ F y-(F x+(y-x)*V x+(y-x)^2*A x/2+(y-x)^3*T x/6) := by
  let E₂ : ℝ → ℝ := fun t => A t-A x-T x*(t-x)
  let E₁ : ℝ → ℝ := fun t => V t-V x-A x*(t-x)-T x*(t-x)^2/2
  let E₀ : ℝ → ℝ := fun t => F t-F x-V x*(t-x)-A x*(t-x)^2/2-T x*(t-x)^3/6
  have hd₂ (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt E₂ (T t-T x) t := by
    convert ((hA t ht).sub_const (A x)).sub (((hasDerivAt_id t).sub_const x).const_mul (T x))
      using 1 <;> (try funext u) <;> (try dsimp [E₂,id]) <;> ring
  have hb₂ (t : ℝ) (ht : t ∈ Set.Icc x y) : -C*(t-x)^2/2 ≤ E₂ t := by
    have h := primitive_power_lower 1 ht.1 (fun u hu => hd₂ u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu => by simpa using hT u ⟨hu.1,hu.2.trans ht.2⟩)
    norm_num [E₂] at h ⊢; exact h
  have hd₁ (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt E₁ (E₂ t) t := by
    convert (((hV t ht).sub_const (V x)).sub (((hasDerivAt_id t).sub_const x).const_mul (A x))).sub
      ((((hasDerivAt_id t).sub_const x).pow 2).const_mul (T x) |>.div_const 2)
      using 1 <;> (try funext u) <;> (try dsimp [E₁,E₂,id]) <;> ring
  have hb₁ (t : ℝ) (ht : t ∈ Set.Icc x y) : -C*(t-x)^3/6 ≤ E₁ t := by
    have h := primitive_power_lower (C:=C/2) 2 ht.1
      (fun u hu => hd₁ u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu => by convert hb₂ u ⟨hu.1,hu.2.trans ht.2⟩ using 1 <;> ring)
    convert h using 1 <;> (try simp [E₁]) <;> ring
  have hd₀ (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt E₀ (E₁ t) t := by
    convert ((((hF t ht).sub_const (F x)).sub (((hasDerivAt_id t).sub_const x).const_mul (V x))).sub
      ((((hasDerivAt_id t).sub_const x).pow 2).const_mul (A x) |>.div_const 2)).sub
      ((((hasDerivAt_id t).sub_const x).pow 3).const_mul (T x) |>.div_const 6)
      using 1 <;> (try funext u) <;> (try dsimp [E₀,E₁,id]) <;> ring
  have h := primitive_power_lower (C:=C/6) 3 hxy hd₀
    (fun t ht => by convert hb₁ t ht using 1 <;> ring)
  have hz : E₀ x = 0 := by simp [E₀]
  rw [hz,sub_zero] at h
  convert h using 1
  · norm_num; ring
  · dsimp [E₀]; ring

theorem third_lower_taylor {F V A T : ℝ → ℝ} {x y C : ℝ}
    (hF : ∀ t, HasDerivAt F (V t) t) (hV : ∀ t, HasDerivAt V (A t) t)
    (hA : ∀ t, HasDerivAt A (T t) t)
    (hT : ∀ u ∈ Set.uIcc x y, ∀ v ∈ Set.uIcc x y,
      u ≤ v → -C*(v-u) ≤ T v-T u) :
    -C*(y-x)^4/24 ≤ F y-(F x+(y-x)*V x+(y-x)^2*A x/2+(y-x)^3*T x/6) := by
  rcases le_total x y with hxy | hyx
  · apply third_lower_taylor_right hxy (fun t _ => hF t) (fun t _ => hV t) (fun t _ => hA t)
    intro t ht
    exact hT x (by simp) t (by simpa [Set.uIcc_of_le hxy] using ht) ht.1
  · have hF' (t : ℝ) : HasDerivAt (fun u => F (-u)) (-V (-t)) t := by
      convert (hF (-t)).comp t (hasDerivAt_id t).neg using 1 <;>
        (try funext u) <;> (try dsimp [Function.comp,id]) <;> ring
    have hV' (t : ℝ) : HasDerivAt (fun u => -V (-u)) (A (-t)) t := by
      convert ((hV (-t)).comp t (hasDerivAt_id t).neg).neg using 1 <;>
        (try funext u) <;> (try dsimp [Function.comp,id]) <;> ring
    have hA' (t : ℝ) : HasDerivAt (fun u => A (-u)) (-T (-t)) t := by
      convert (hA (-t)).comp t (hasDerivAt_id t).neg using 1 <;>
        (try funext u) <;> (try dsimp [Function.comp,id]) <;> ring
    have h := third_lower_taylor_right (x := -x) (y := -y) (C:=C) (by linarith)
      (fun t _ => hF' t) (fun t _ => hV' t) (fun t _ => hA' t) (by
        intro t ht
        have ht' : -t ∈ Set.uIcc x y := by
          rw [Set.uIcc_of_ge hyx]; exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
        have hb := hT (-t) ht' x (by simp) (by linarith [ht.1])
        simp only [neg_neg]
        linarith)
    simp only [neg_neg] at h
    convert h using 1 <;> ring

theorem lipschitz_second_taylor_right {F V A : ℝ → ℝ} {x y C : ℝ} (hxy : x ≤ y)
    (hF : ∀ t ∈ Set.Icc x y, HasDerivAt F (V t) t)
    (hV : ∀ t ∈ Set.Icc x y, HasDerivAt V (A t) t)
    (hA : ∀ t ∈ Set.Icc x y, |A t-A x| ≤ C*(t-x)) :
    |F y-(F x+(y-x)*V x+(y-x)^2*A x/2)| ≤ C*(y-x)^3/6 := by
  let E₁ : ℝ → ℝ := fun t => V t-V x-A x*(t-x)
  let E₀ : ℝ → ℝ := fun t => F t-F x-V x*(t-x)-A x*(t-x)^2/2
  have hd₁ (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt E₁ (A t-A x) t := by
    convert ((hV t ht).sub_const (V x)).sub (((hasDerivAt_id t).sub_const x).const_mul (A x))
      using 1 <;> (try funext u) <;> (try dsimp [E₁,id]) <;> ring
  have hb₁ (t : ℝ) (ht : t ∈ Set.Icc x y) : |E₁ t| ≤ C*(t-x)^2/2 := by
    have h := primitive_power_bound 1 ht.1 (fun u hu => hd₁ u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu => by simpa using hA u ⟨hu.1,hu.2.trans ht.2⟩)
    norm_num [E₁] at h ⊢; exact h
  have hd₀ (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt E₀ (E₁ t) t := by
    convert (((hF t ht).sub_const (F x)).sub (((hasDerivAt_id t).sub_const x).const_mul (V x))).sub
      ((((hasDerivAt_id t).sub_const x).pow 2).const_mul (A x) |>.div_const 2)
      using 1 <;> (try funext u) <;> (try dsimp [E₀,E₁,id]) <;> ring
  have h := primitive_power_bound (C:=C/2) 2 hxy hd₀
    (fun t ht => by convert hb₁ t ht using 1 <;> ring)
  have hz : E₀ x = 0 := by simp [E₀]
  rw [hz,sub_zero] at h
  convert h using 1
  · congr 1; dsimp [E₀]; ring
  · norm_num; ring

theorem lipschitz_second_taylor {F V A : ℝ → ℝ} {x y C : ℝ}
    (hF : ∀ t, HasDerivAt F (V t) t) (hV : ∀ t, HasDerivAt V (A t) t)
    (hA : ∀ t ∈ Set.uIcc x y, |A t-A x| ≤ C*|t-x|) :
    |F y-(F x+(y-x)*V x+(y-x)^2*A x/2)| ≤ C*|y-x|^3/6 := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    apply lipschitz_second_taylor_right hxy (fun t _ => hF t) (fun t _ => hV t)
    intro t ht
    simpa [Set.uIcc_of_le hxy,abs_of_nonneg (sub_nonneg.mpr ht.1)] using
      hA t (by simpa [Set.uIcc_of_le hxy] using ht)
  · have hF' (t : ℝ) : HasDerivAt (fun u => F (-u)) (-V (-t)) t := by
      convert (hF (-t)).comp t (hasDerivAt_id t).neg using 1 <;>
        (try funext u) <;> (try dsimp [Function.comp,id]) <;> ring
    have hV' (t : ℝ) : HasDerivAt (fun u => -V (-u)) (A (-t)) t := by
      convert ((hV (-t)).comp t (hasDerivAt_id t).neg).neg using 1 <;>
        (try funext u) <;> (try dsimp [Function.comp,id]) <;> ring
    have h := lipschitz_second_taylor_right (x := -x) (y := -y) (C:=C) (by linarith)
      (fun t _ => hF' t) (fun t _ => hV' t) (by
        intro t ht
        have ht' : -t ∈ Set.uIcc x y := by
          rw [Set.uIcc_of_ge hyx]; exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
        have hb := hA (-t) ht'
        rw [abs_of_nonpos (show -t-x ≤ 0 by linarith [ht.1])] at hb
        simp only [neg_neg]
        convert hb using 1 <;> ring)
    simp only [neg_neg] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
    convert h using 1
    · congr 1; ring
    · ring

end
end Pinning.Lattice
