import Pinning.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def thresholdQ (b : ℝ) := 1 - 2*b - 3*b^3*(2-b)

theorem potential_values (b : ℝ) :
    potential b 1 = (1-2*b)/12 ∧ potential b b = -(b^3*(2-b))/12 := by
  dsimp [potential]
  constructor <;> ring

theorem potential_min_factor (b u : ℝ) :
    potential b u - potential b b =
      (u-b)^2*((1-u)*b*(2-b)+u*(1-b^2)+3*u*(1-u))/12 := by
  unfold potential
  ring

theorem potential_minimum {b u : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1/2)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) : potential b b ≤ potential b u := by
  have h₁ : 0 ≤ (1-u)*b*(2-b) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hu₁) hb₀) (by linarith)
  have h₂ : 0 ≤ u*(1-b^2) :=
    mul_nonneg hu₀ (by nlinarith [mul_nonneg hb₀ (show 0 ≤ 1-b by linarith)])
  have h₃ : 0 ≤ 3*u*(1-u) := mul_nonneg (by positivity) (sub_nonneg.mpr hu₁)
  have := mul_nonneg (sq_nonneg (u-b)) (show 0 ≤ (1-u)*b*(2-b)+u*(1-b^2)+3*u*(1-u) by linarith)
  have := potential_min_factor b u
  nlinarith

theorem potential_max_factor (b u : ℝ) :
    potential b 1 - potential b u =
      (1-u)^2*((1-2*b)*(1+2*u)+3*u^2)/12 := by
  unfold potential
  ring

theorem potential_strict_maximum {b u : ℝ} (hb : b < 1/2)
    (hu₀ : 0 ≤ u) (hu₁ : u < 1) : potential b u < potential b 1 := by
  have h₁ : 0 < (1-2*b)*(1+2*u) := mul_pos (by linarith) (by linarith)
  have h₂ : 0 < (1-u)^2 := sq_pos_of_pos (by linarith)
  have h₃ := mul_pos h₂ (show 0 < (1-2*b)*(1+2*u)+3*u^2 by nlinarith [sq_nonneg u])
  have := potential_max_factor b u
  nlinarith

theorem flux_polynomial (b : ℝ) :
    potential b 1 + 3*potential b b = thresholdQ b / 12 := by
  unfold potential thresholdQ
  ring

theorem flux_tangency {b h : ℝ} (hh₀ : 0 < h) (hh₁ : h < 1) :
    (potential b 1 + 3*potential b h = 0 ∧ 3*f b h = 0) ↔
      (h = b ∧ thresholdQ b = 0) := by
  constructor
  · rintro ⟨hbal, ht⟩
    have hw := weight_pos hh₀ hh₁
    have heq : h = b := by
      have hf : weight h * (h-b) = 0 := by dsimp [f, weight] at *; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (ne_of_gt hw))
    subst h
    exact ⟨rfl, by rw [flux_polynomial] at hbal; linarith⟩
  · rintro ⟨rfl, hq⟩
    constructor
    · rw [flux_polynomial, hq]; norm_num
    · simp [f]

theorem thresholdQ_derivative (b : ℝ) :
    HasDerivAt thresholdQ (-2-18*b^2+12*b^3) b := by
  convert (((hasDerivAt_const b (1:ℝ)).sub ((hasDerivAt_id b).const_mul 2)).sub
    ((((hasDerivAt_id b).pow 3).const_mul 3).mul
      ((hasDerivAt_const b (2:ℝ)).sub (hasDerivAt_id b)))) using 1 <;>
      (try funext x) <;> (try dsimp [thresholdQ, id]) <;> ring

theorem thresholdQ_strictAnti : StrictAntiOn thresholdQ (Set.Icc 0 (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (1/2))
  · exact (show Continuous thresholdQ by unfold thresholdQ; fun_prop).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(thresholdQ_derivative x).deriv]
    have := mul_nonneg (sq_nonneg x) (show 0 ≤ 3-2*x by linarith [hx.2])
    nlinarith

theorem critical_root_exists_unique :
    ∃! b : ℝ, b ∈ Set.Icc 0 (1/2) ∧ thresholdQ b = 0 := by
  have hc : Continuous thresholdQ := by unfold thresholdQ; fun_prop
  obtain ⟨b, hb, heq⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1/2 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (thresholdQ (1/2)) (thresholdQ 0) by
      norm_num [thresholdQ])
  refine ⟨b, ⟨hb, heq⟩, ?_⟩
  intro y hy
  exact thresholdQ_strictAnti.injOn hy.1 hb (hy.2.trans heq.symm)

theorem critical_root_bracket {b : ℝ} (hb : b ∈ Set.Icc 0 (1/2))
    (hq : thresholdQ b = 0) :
    (3731802866302704:ℝ)/10^16 < b ∧ b < (3731802866302706:ℝ)/10^16 := by
  have hlo : (3731802866302704:ℝ)/10^16 ∈ Set.Icc 0 (1/2) := by norm_num
  have hhi : (3731802866302706:ℝ)/10^16 ∈ Set.Icc 0 (1/2) := by norm_num
  have hqlo : 0 < thresholdQ ((3731802866302704:ℝ)/10^16) := by norm_num [thresholdQ]
  have hqhi : thresholdQ ((3731802866302706:ℝ)/10^16) < 0 := by norm_num [thresholdQ]
  constructor
  · by_contra h
    have := thresholdQ_strictAnti.antitoneOn hb hlo (le_of_not_gt h)
    linarith
  · by_contra h
    have := thresholdQ_strictAnti.antitoneOn hhi hb (le_of_not_gt h)
    linarith

theorem continuum_flux_balance {g₁ gh : ℝ} (hlow : gh ≤ 0) (hhigh : 0 ≤ g₁-gh) :
    Real.sqrt (2*(g₁-gh)) = 2*Real.sqrt (-2*gh) ↔ g₁+3*gh=0 := by
  have ha := Real.sq_sqrt (show 0 ≤ 2*(g₁-gh) by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ -2*gh by linarith)
  have h₁ := Real.sqrt_nonneg (2*(g₁-gh))
  have h₂ := Real.sqrt_nonneg (-2*gh)
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem critical_root_precise {b : ℝ} (hb : b ∈ Set.Icc 0 (1/2))
    (hq : thresholdQ b=0) :
    (373180286630270450923293243945:ℝ)/10^30<b ∧ b<(373180286630270450923293243946:ℝ)/10^30 := by
  have hlo : (373180286630270450923293243945:ℝ)/10^30 ∈ Set.Icc 0 (1/2) := by norm_num
  have hhi : (373180286630270450923293243946:ℝ)/10^30 ∈ Set.Icc 0 (1/2) := by norm_num
  have hqlo : 0<thresholdQ ((373180286630270450923293243945:ℝ)/10^30) := by norm_num [thresholdQ]
  have hqhi : thresholdQ ((373180286630270450923293243946:ℝ)/10^30)<0 := by norm_num [thresholdQ]
  constructor
  · by_contra h
    have := thresholdQ_strictAnti.antitoneOn hb hlo (le_of_not_gt h)
    linarith
  · by_contra h
    have := thresholdQ_strictAnti.antitoneOn hhi hb (le_of_not_gt h)
    linarith

theorem limiting_gap_precise {b : ℝ} (hb : b ∈ Set.Icc 0 (1/2))
    (hq : thresholdQ b=0) :
    (126819713369729549076706756054:ℝ)/10^30<1/2-b ∧ 1/2-b<(126819713369729549076706756055:ℝ)/10^30 := by
  have h := critical_root_precise hb hq
  constructor <;> linarith [h.1, h.2]

end
end Pinning.Lattice
