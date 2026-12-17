import Pinning.BroadCorrection

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem primitive_power_bound {F G : ℝ → ℝ} {x y C : ℝ} (n : ℕ) (hxy : x ≤ y)
    (hF : ∀ t ∈ Set.Icc x y, HasDerivAt F (G t) t)
    (hG : ∀ t ∈ Set.Icc x y, |G t| ≤ C*(t-x)^n) :
    |F y-F x| ≤ C*(y-x)^(n+1)/(n+1) := by
  let P : ℝ → ℝ := fun t => C*(t-x)^(n+1)/(n+1)
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hP (t : ℝ) : HasDerivAt P (C*(t-x)^n) t := by
    convert (((hasDerivAt_id t).sub_const x).pow (n+1)).const_mul C |>.div_const ((n:ℝ)+1)
      using 1 <;> (try funext u) <;> (try dsimp [P,id]) <;> (try push_cast) <;>
      field_simp <;> ring
  have hm (e : ℝ) (he : e = 1 ∨ e = -1) : MonotoneOn (fun t => P t+e*F t) (Set.Icc x y) := by
    have hd (t : ℝ) (ht : t ∈ Set.Icc x y) := (hP t).add ((hF t ht).const_mul e)
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc x y := interior_subset ht
      exact (hd t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc x y := interior_subset ht
      change 0 ≤ deriv (P+fun u => e*F u) t
      rw [(hd t ht').deriv]
      rcases he with rfl | rfl <;> nlinarith [(abs_le.mp (hG t ht')).1,(abs_le.mp (hG t ht')).2]
  have h₁ := hm 1 (Or.inl rfl) ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy
  have h₂ := hm (-1) (Or.inr rfl) ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy
  change P x+1*F x ≤ P y+1*F y at h₁
  change P x+(-1)*F x ≤ P y+(-1)*F y at h₂
  have hPx : P x = 0 := by simp [P]
  rw [hPx] at h₁ h₂
  change |F y-F x| ≤ P y
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem lipschitz_third_taylor_right {F V A T : ℝ → ℝ} {x y C : ℝ}
    (hxy : x ≤ y)
    (hF : ∀ t ∈ Set.Icc x y, HasDerivAt F (V t) t)
    (hV : ∀ t ∈ Set.Icc x y, HasDerivAt V (A t) t)
    (hA : ∀ t ∈ Set.Icc x y, HasDerivAt A (T t) t)
    (hT : ∀ t ∈ Set.Icc x y, |T t-T x| ≤ C*(t-x)) :
    |F y-(F x+(y-x)*V x+(y-x)^2*A x/2+(y-x)^3*T x/6)| ≤ C*(y-x)^4/24 := by
  let E₂ : ℝ → ℝ := fun t => A t-A x-T x*(t-x)
  let E₁ : ℝ → ℝ := fun t => V t-V x-A x*(t-x)-T x*(t-x)^2/2
  let E₀ : ℝ → ℝ := fun t => F t-F x-V x*(t-x)-A x*(t-x)^2/2-T x*(t-x)^3/6
  have hd₂ (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt E₂ (T t-T x) t := by
    convert ((hA t ht).sub_const (A x)).sub (((hasDerivAt_id t).sub_const x).const_mul (T x))
      using 1 <;> (try funext u) <;> (try dsimp [E₂,id]) <;> ring
  have hb₂ (t : ℝ) (ht : t ∈ Set.Icc x y) : |E₂ t| ≤ C*(t-x)^2/2 := by
    have h := primitive_power_bound 1 ht.1 (fun u hu => hd₂ u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu => by simpa using hT u ⟨hu.1,hu.2.trans ht.2⟩)
    norm_num [E₂] at h ⊢
    exact h
  have hd₁ (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt E₁ (E₂ t) t := by
    convert (((hV t ht).sub_const (V x)).sub (((hasDerivAt_id t).sub_const x).const_mul (A x))).sub
      ((((hasDerivAt_id t).sub_const x).pow 2).const_mul (T x) |>.div_const 2)
      using 1 <;> (try funext u) <;> (try dsimp [E₁,E₂,id]) <;> ring
  have hb₁ (t : ℝ) (ht : t ∈ Set.Icc x y) : |E₁ t| ≤ C*(t-x)^3/6 := by
    have h := primitive_power_bound (C:=C/2) 2 ht.1
      (fun u hu => hd₁ u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu => by convert hb₂ u ⟨hu.1,hu.2.trans ht.2⟩ using 1 <;> ring)
    convert h using 1 <;> (try simp [E₁]) <;> ring
  have hd₀ (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt E₀ (E₁ t) t := by
    convert ((((hF t ht).sub_const (F x)).sub (((hasDerivAt_id t).sub_const x).const_mul (V x))).sub
      ((((hasDerivAt_id t).sub_const x).pow 2).const_mul (A x) |>.div_const 2)).sub
      ((((hasDerivAt_id t).sub_const x).pow 3).const_mul (T x) |>.div_const 6)
      using 1 <;> (try funext u) <;> (try dsimp [E₀,E₁,id]) <;> ring
  have h := primitive_power_bound (C:=C/6) 3 hxy hd₀
    (fun t ht => by convert hb₁ t ht using 1 <;> ring)
  have hz : E₀ x = 0 := by simp [E₀]
  rw [hz,sub_zero] at h
  convert h using 1
  · congr 1; dsimp [E₀]; ring
  · norm_num; ring

theorem lipschitz_third_taylor {F V A T : ℝ → ℝ} {x y C : ℝ}
    (hF : ∀ t, HasDerivAt F (V t) t) (hV : ∀ t, HasDerivAt V (A t) t)
    (hA : ∀ t, HasDerivAt A (T t) t)
    (hT : ∀ t ∈ Set.uIcc x y, |T t-T x| ≤ C*|t-x|) :
    |F y-(F x+(y-x)*V x+(y-x)^2*A x/2+(y-x)^3*T x/6)| ≤ C*|y-x|^4/24 := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    apply lipschitz_third_taylor_right hxy (fun t _ => hF t) (fun t _ => hV t) (fun t _ => hA t)
    intro t ht
    simpa [Set.uIcc_of_le hxy,abs_of_nonneg (sub_nonneg.mpr ht.1)] using
      hT t (by simpa [Set.uIcc_of_le hxy] using ht)
  · have hF' (t : ℝ) : HasDerivAt (fun u => F (-u)) (-V (-t)) t := by
      convert (hF (-t)).comp t (hasDerivAt_id t).neg using 1 <;>
        (try funext u) <;> (try dsimp [Function.comp,id]) <;> ring
    have hV' (t : ℝ) : HasDerivAt (fun u => -V (-u)) (A (-t)) t := by
      convert ((hV (-t)).comp t (hasDerivAt_id t).neg).neg using 1 <;>
        (try funext u) <;> (try dsimp [Function.comp,id]) <;> ring
    have hA' (t : ℝ) : HasDerivAt (fun u => A (-u)) (-T (-t)) t := by
      convert (hA (-t)).comp t (hasDerivAt_id t).neg using 1 <;>
        (try funext u) <;> (try dsimp [Function.comp,id]) <;> ring
    have h := lipschitz_third_taylor_right (x := -x) (y := -y) (C:=C) (by linarith)
      (fun t _ => hF' t) (fun t _ => hV' t) (fun t _ => hA' t) (by
        intro t ht
        have ht' : -t ∈ Set.uIcc x y := by
          rw [Set.uIcc_of_ge hyx]; exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
        have hbnd := hT (-t) ht'
        rw [abs_of_nonpos (show -t-x ≤ 0 by linarith [ht.1])] at hbnd
        rw [neg_sub_neg,abs_sub_comm]
        convert hbnd using 1 <;> ring)
    simp only [neg_neg] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
    convert h using 1
    · congr 1; ring
    · ring

end
end Pinning.Lattice
