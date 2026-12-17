import Pinning.LowerClipping
import Pinning.Cooperative

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def strictClipCorner (alpha : ℝ) := min (alpha/8) ((1-alpha)/8)
def strictClipAllowance (alpha k m : ℝ) :=
  min (strictClipCorner alpha) (k*m*(strictClipCorner alpha)^2)

theorem cubic_derivative_nonpos_near_ends {a u : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hcorner : u ≤ a/4 ∨ 1-(1-a)/4 ≤ u) :
    f' a u ≤ 0 := by
  have hlow {c z : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hz : 0 ≤ z) (hzc : z ≤ c/4) :
      f' c z ≤ 0 := by
    have h := mul_le_mul_of_nonneg_right (show 1+c ≤ 2 by linarith) hz
    dsimp [f']; nlinarith [sq_nonneg z]
  rcases hcorner with h | h
  · exact hlow ha₀ ha₁ hu₀ h
  · have he : f' a u = f' (1-a) (1-u) := by unfold f'; ring
    rw [he]; exact hlow (by linarith) (by linarith) (by linarith) (by linarith)

theorem cubic_corner_shift {a u e eta : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hu₁ : u ≤ 1) (he₀ : 0 ≤ e) (heu : e ≤ u) (heeta : e ≤ eta)
    (hetaA : 8*eta ≤ a) (hetaB : 8*eta ≤ 1-a)
    (hcorner : u ≤ eta ∨ 1-eta ≤ u) : f a u ≤ f a (u-e) := by
  rcases eq_or_lt_of_le he₀ with rfl | hepos
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (f a) (f' a)
    (show u-e < u by linarith)
    (fun t _ => (derivative_f a t).continuousAt.continuousWithinAt)
    (fun t _ => derivative_f a t)
  have hsign : f' a c ≤ 0 := by
    apply cubic_derivative_nonpos_near_ends ha₀ ha₁ (by linarith [hc.1])
      (by linarith [hc.2])
    rcases hcorner with h | h
    · left; linarith [hc.2]
    · right; linarith [hc.1]
  rw [show u-(u-e)=e by ring] at he
  have hid := (eq_div_iff hepos.ne').mp he
  have h := mul_nonpos_of_nonpos_of_nonneg hsign hepos.le
  linarith

theorem strict_shift_reaction {a alpha u e eta k m p : ℝ}
    (ha : 0 ≤ a) (haa : a ≤ alpha) (halpha : alpha ≤ 1)
    (hu : u ≤ 1) (he : 0 ≤ e) (heu : e ≤ u)
    (heta : 0 ≤ eta) (heeta : e ≤ eta)
    (hetaA : 8*eta ≤ alpha) (hetaB : 8*eta ≤ 1-alpha)
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hp : m*weight u ≤ p)
    (hesmall : e ≤ k*m*eta^2) : f alpha u-k*p ≤ f a (u-e) := by
  have halpha₀ : 0 ≤ alpha := ha.trans haa
  have hu₀ : 0 ≤ u := he.trans heu
  have hw := weight_nonneg hu₀ hu
  have hp₀ : 0 ≤ p := (mul_nonneg hm hw).trans hp
  have hs : f alpha u-k*p ≤ f alpha (u-e) := by
    by_cases hc : u ≤ eta ∨ 1-eta ≤ u
    · have h := cubic_corner_shift halpha₀ halpha hu he heu heeta hetaA hetaB hc
      linarith [mul_nonneg hk hp₀]
    · push_neg at hc
      have hweight : eta^2 ≤ weight u := by
        have h := mul_le_mul hc.1.le (show eta ≤ 1-u by linarith [hc.2]) heta
          hu₀
        simpa [weight,pow_two] using h
      have hr := (cubic_secant_bounds halpha₀ halpha (show 0 ≤ u-e by linarith) hu
        (show u-e ≤ u by linarith)).2
      have hkp := mul_le_mul_of_nonneg_left hp hk
      have hkmw := mul_le_mul_of_nonneg_left hweight (mul_nonneg hk hm)
      simp only [mul_assoc] at hkmw
      nlinarith
  have hdiff : f alpha (u-e) ≤ f a (u-e) := by
    rw [detuning a alpha (u-e)]
    have hw' := weight_nonneg (show 0 ≤ u-e by linarith) (show u-e ≤ 1 by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr haa) hw']
  exact hs.trans hdiff

theorem strict_clip_allowance_properties {alpha k m : ℝ}
    (ha₀ : 0 < alpha) (ha₁ : alpha < 1) (hk : 0 < k) (hm : 0 < m) :
    0 < strictClipAllowance alpha k m ∧
      strictClipAllowance alpha k m ≤ strictClipCorner alpha ∧
      strictClipAllowance alpha k m ≤ k*m*(strictClipCorner alpha)^2 ∧
      8*strictClipCorner alpha ≤ alpha ∧ 8*strictClipCorner alpha ≤ 1-alpha ∧
      alpha < 1-strictClipAllowance alpha k m := by
  have hη : 0 < strictClipCorner alpha := by unfold strictClipCorner; positivity
  have hA : 8*strictClipCorner alpha ≤ alpha := by
    have h := min_le_left (alpha/8) ((1-alpha)/8)
    change 8*min (alpha/8) ((1-alpha)/8) ≤ alpha; linarith
  have hB : 8*strictClipCorner alpha ≤ 1-alpha := by
    have h := min_le_right (alpha/8) ((1-alpha)/8)
    change 8*min (alpha/8) ((1-alpha)/8) ≤ 1-alpha; linarith
  have hsmall := min_le_left (strictClipCorner alpha) (k*m*(strictClipCorner alpha)^2)
  refine ⟨by unfold strictClipAllowance; positivity,hsmall,min_le_right _ _,hA,hB,?_⟩
  change alpha < 1-min (strictClipCorner alpha) (k*m*(strictClipCorner alpha)^2)
  linarith

theorem lower_clipped_residual_with_loss {a alpha d e loss : ℝ} {U : Vertex → ℝ}
    (hd : 0 ≤ d) (x : Vertex) (hpos : e ≤ U x)
    (hr : f alpha (U x)-loss ≤ f a (U x-e)) :
    residual alpha d U x-loss ≤ residual a d (lowerClip U e) x := by
  have hpair (l u r : ℝ) (hu : e ≤ u) (hreact : f alpha u-loss ≤ f a (u-e)) :
      ray alpha d l u r-loss ≤ ray a d (max 0 (l-e)) (max 0 (u-e)) (max 0 (r-e)) := by
    rw [max_eq_right (sub_nonneg.mpr hu)]
    have hl := le_max_right 0 (l-e)
    have hr' := le_max_right 0 (r-e)
    have h := mul_nonneg hd (show 0 ≤ max 0 (l-e)-(l-e)+max 0 (r-e)-(r-e) by linarith)
    dsimp [ray]; nlinarith
  cases x with
  | junction =>
    change hub alpha d _ _ _ _-loss ≤ hub a d _ _ _ _
    dsimp [hub,lowerClip]
    rw [max_eq_right (sub_nonneg.mpr hpos)]
    have h₁ := le_max_right 0 (U (.site .incoming 0)-e)
    have h₂ := le_max_right 0 (U (.site .out₁ 0)-e)
    have h₃ := le_max_right 0 (U (.site .out₂ 0)-e)
    have h := mul_nonneg hd (show 0 ≤ max 0 (U (.site .incoming 0)-e)-(U (.site .incoming 0)-e)+
      max 0 (U (.site .out₁ 0)-e)-(U (.site .out₁ 0)-e)+
      max 0 (U (.site .out₂ 0)-e)-(U (.site .out₂ 0)-e) by linarith)
    nlinarith
  | site j n => cases n <;> exact hpair _ _ _ hpos hr

theorem strict_clipped_moving_subsolution {a alpha d e eta k m : ℝ}
    {W V : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a) (haa : a ≤ alpha) (halpha : alpha ≤ 1) (hd : 0 ≤ d)
    (he : 0 ≤ e) (heta : 0 ≤ eta) (heeta : e ≤ eta)
    (hetaA : 8*eta ≤ alpha) (hetaB : 8*eta ≤ 1-alpha)
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hesmall : e ≤ k*m*eta^2)
    (hWr : ∀ x t, 0 ≤ W t x ∧ W t x ≤ 1)
    (hV : ∀ x t, m*weight (W t x) ≤ V t x)
    (hWd : ∀ x t, DifferentiableAt ℝ (fun s => W s x) t)
    (hWs : ∀ x t, deriv (fun s => W s x) t+k*V t x ≤ residual alpha d (W t) x)
    (x : Vertex) (t : ℝ) :
    deriv (fun s => lowerClip (W s) e x) t ≤ residual a d (lowerClip (W t) e) x := by
  by_cases hpos : e < W t x
  · have hder := ((hWd x t).hasDerivAt).sub_const e
    have heq : ∀ᶠ s in nhds t, lowerClip (W s) e x = W s x-e := by
      filter_upwards [(hWd x t).continuousAt.eventually (Ioi_mem_nhds hpos)] with s hs
      exact max_eq_right (sub_nonneg.mpr (show e ≤ W s x from (show e < W s x from hs).le))
    rw [(hder.congr_of_eventuallyEq heq).deriv]
    have hr := strict_shift_reaction ha haa halpha (hWr x t).2 he hpos.le heta heeta
      hetaA hetaB hk hm (hV x t) hesmall
    have h := lower_clipped_residual_with_loss hd x hpos.le hr
    linarith [hWs x t]
  · have hz : lowerClip (W t) e x = 0 := max_eq_left (by linarith)
    have hder : deriv (fun s => lowerClip (W s) e x) t = 0 := by
      apply IsLocalMin.deriv_eq_zero
      exact Filter.Eventually.of_forall (fun s => by
        change lowerClip (W t) e x ≤ lowerClip (W s) e x
        rw [hz]; exact le_max_left _ _)
    rw [hder]
    exact nonnegative_residual_at_zero hd (fun y => le_max_left _ _) x hz

end
end Pinning.Lattice
