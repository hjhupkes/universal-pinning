import Pinning.Graph
import Pinning.Spectral

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem frozen_profile_transfer (a c d d₀ lap u : ℝ) (hd₀ : d₀ ≠ 0) :
    d*lap+f a u = (d/d₀)*(d₀*lap+f c u)-
      ((a-c)+(d/d₀-1)*(u-c))*weight u := by
  unfold f weight
  field_simp [hd₀]
  ring

theorem tail_transfer_bound {a c d d₀ lap u eta margin : ℝ}
    (hd : 0≤d) (hd₀ : 0<d₀) (hc₀ : 0≤c) (hc₁ : c≤1)
    (hu₀ : 0<u) (hu₁ : u<1) (heta : |d/d₀-1|≤eta)
    (hreserve : margin≤a-c-eta*max c (1-c))
    (hbase : d₀*lap+f c u≤0) :
    (d*lap+f a u)/weight u≤-margin := by
  have hw := weight_pos hu₀ hu₁
  have he₀ : 0≤eta := (abs_nonneg _).trans heta
  have hB₀ : 0≤max c (1-c) := hc₀.trans (le_max_left _ _)
  have huc : |u-c|≤max c (1-c) := by
    rw [abs_le]
    constructor
    · linarith [le_max_left c (1-c)]
    · linarith [le_max_right c (1-c)]
  have habs : |(d/d₀-1)*(u-c)|≤eta*max c (1-c) := by
    rw [abs_mul]
    exact mul_le_mul heta huc (abs_nonneg _) he₀
  have hbracket : margin≤(a-c)+(d/d₀-1)*(u-c) := by
    have := (abs_le.mp habs).1
    linarith
  have hbase' := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hd hd₀.le) hbase
  have hm := mul_le_mul_of_nonneg_right hbracket hw.le
  rw [frozen_profile_transfer a c d d₀ lap u (ne_of_gt hd₀)]
  apply (div_le_iff₀ hw).mpr
  nlinarith

theorem characteristic_comparison {mu₁ mu₂ d r₁ r₂ : ℝ}
    (hd : 0<d) (hr₁ : 0<r₁) (hr₂ : 0<r₂) (h₁ : r₁<1) (h₂ : r₂<1)
    (hm : mu₂<mu₁)
    (he₁ : d*(r₁+r₁⁻¹-2)=mu₁) (he₂ : d*(r₂+r₂⁻¹-2)=mu₂) : r₁<r₂ := by
  have hp₁ := characteristic_polynomial (ne_of_gt hr₁) he₁
  have hp₂ := characteristic_polynomial (ne_of_gt hr₂) he₂
  have hid : (mu₁-mu₂)*r₁*r₂=d*(r₂-r₁)*(1-r₁*r₂) := by
    linear_combination -r₂*hp₁+r₁*hp₂
  have hprod : r₁*r₂<1 := by nlinarith [mul_pos (sub_pos.mpr h₁) hr₂]
  by_contra h
  have hsign := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hd.le (show r₂-r₁≤0 by linarith))
    (show 0≤1-r₁*r₂ by linarith)
  have hpos := mul_pos (mul_pos (sub_pos.mpr hm) hr₁) hr₂
  linarith

theorem halfline_deficit_equation {beta d left u right : ℝ}
    (h : ray beta d left u right=0) :
    d*((1-left)-2*(1-u)+(1-right))=(1-u)*u*(u-beta) := by
  unfold ray f at h
  nlinarith

theorem halfline_deficit_bound {beta q : ℝ} (hb₀ : 0≤beta) (hb₁ : beta≤1/2)
    (hq₀ : 0≤q) (hq₁ : q≤1) : q*(1-q)*(1-beta-q)≤(1-beta)*q := by
  have hprod := mul_nonneg (mul_nonneg hq₀ hq₀) (show 0≤2-beta-q by linarith)
  nlinarith

theorem endpoint_linearizations (a : ℝ) : f' a 0=-a ∧ f' a 1=-(1-a) := by
  dsimp [f']
  constructor <;> ring

end
end Pinning.Lattice
