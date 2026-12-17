import Pinning.CoreChain
import Pinning.RationalCoreSound

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def rationalCoreValue (c : RationalCoreCell) (j : ℕ) : ℝ :=
  (c.core.getD j 0:ℝ)/(coreValueScale:ℝ)
def rationalHighRatio (c : RationalCoreCell) : ℝ := (c.t:ℝ)/(coreRatioScale:ℝ)
def rationalLowRatio (c : RationalCoreCell) : ℝ := (c.r:ℝ)/(coreRatioScale:ℝ)

theorem scaled_characteristic (z : ℤ) (hz : 0<z) :
    (z:ℝ)/(coreRatioScale:ℝ)+((z:ℝ)/(coreRatioScale:ℝ))⁻¹-2 =
      ((coreRatioScale:ℝ)-(z:ℝ))^2/((coreRatioScale:ℝ)*(z:ℝ)) := by
  have hz' : (z:ℝ)≠0 := ne_of_gt (by exact_mod_cast hz)
  norm_num [coreRatioScale]
  field_simp
  ring

theorem rationalCoreAccepts_tail_bounds {c : RationalCoreCell}
    (h : rationalCoreAccepts c=true) {d : ℝ}
    (hdlo : (c.lo:ℝ)/(coreDiffusionScale:ℝ) ≤ d)
    (hdhi : d ≤ (c.hi:ℝ)/(coreDiffusionScale:ℝ)) :
    0<d ∧ 0<rationalHighRatio c ∧ rationalHighRatio c<1 ∧
      0<rationalLowRatio c ∧ rationalLowRatio c<1 ∧
      (603/1000:ℝ) ≤ d*(rationalHighRatio c+(rationalHighRatio c)⁻¹-2) ∧
      d*(rationalLowRatio c+(rationalLowRatio c)⁻¹-2)+
        (7/5)*rationalCoreValue c (2*c.m)+(3/1000) ≤ 2/5 := by
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  rcases hp with ⟨hlo,_,_,_,ht₀,ht₁,hr₀,hr₁,hI,hO⟩
  have hlo' : (0:ℝ)<(c.lo:ℝ) := by exact_mod_cast hlo
  have ht₀' : (0:ℝ)<(c.t:ℝ) := by exact_mod_cast ht₀
  have hr₀' : (0:ℝ)<(c.r:ℝ) := by exact_mod_cast hr₀
  have ht₁' : (c.t:ℝ)<(coreRatioScale:ℝ) := by exact_mod_cast ht₁
  have hr₁' : (c.r:ℝ)<(coreRatioScale:ℝ) := by exact_mod_cast hr₁
  have hS := core_scales_positive.2.2
  have hT := core_scales_positive.2.1
  refine ⟨(div_pos hlo' hS).trans_le hdlo,div_pos ht₀' hT,
    (div_lt_one hT).mpr ht₁',div_pos hr₀' hT,(div_lt_one hT).mpr hr₁',?_,?_⟩
  · have hcast : 603*(coreDiffusionScale:ℝ)*(coreRatioScale:ℝ)*(c.t:ℝ) ≤
        1000*(c.lo:ℝ)*((coreRatioScale:ℝ)-(c.t:ℝ))^2 := by exact_mod_cast hI
    have hbase : (603/1000:ℝ) ≤ (c.lo:ℝ)/(coreDiffusionScale:ℝ)*
        (((c.t:ℝ)/(coreRatioScale:ℝ))+((c.t:ℝ)/(coreRatioScale:ℝ))⁻¹-2) := by
      rw [scaled_characteristic c.t ht₀]
      rw [show (c.lo:ℝ)/(coreDiffusionScale:ℝ)*
          (((coreRatioScale:ℝ)-(c.t:ℝ))^2/((coreRatioScale:ℝ)*(c.t:ℝ))) =
          (c.lo:ℝ)*((coreRatioScale:ℝ)-(c.t:ℝ))^2/
            ((coreDiffusionScale:ℝ)*(coreRatioScale:ℝ)*(c.t:ℝ)) by ring]
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    have hc₀ : 0≤((c.t:ℝ)/(coreRatioScale:ℝ))+((c.t:ℝ)/(coreRatioScale:ℝ))⁻¹-2 := by
      rw [scaled_characteristic c.t ht₀]; positivity
    exact hbase.trans (mul_le_mul_of_nonneg_right hdlo hc₀)
  · have hcast : 1000*(c.hi:ℝ)*((coreRatioScale:ℝ)-(c.r:ℝ))^2*(coreValueScale:ℝ) ≤
        (coreDiffusionScale:ℝ)*(coreRatioScale:ℝ)*(c.r:ℝ)*
          (397*(coreValueScale:ℝ)-1400*(c.core.getD (2*c.m) 0:ℝ)) := by exact_mod_cast hO
    have hbase : (c.hi:ℝ)/(coreDiffusionScale:ℝ)*
        (((c.r:ℝ)/(coreRatioScale:ℝ))+((c.r:ℝ)/(coreRatioScale:ℝ))⁻¹-2) ≤
          397/1000-(7/5)*rationalCoreValue c (2*c.m) := by
      rw [scaled_characteristic c.r hr₀]
      rw [show (c.hi:ℝ)/(coreDiffusionScale:ℝ)*
          (((coreRatioScale:ℝ)-(c.r:ℝ))^2/((coreRatioScale:ℝ)*(c.r:ℝ))) =
          (c.hi:ℝ)*((coreRatioScale:ℝ)-(c.r:ℝ))^2/
            ((coreDiffusionScale:ℝ)*(coreRatioScale:ℝ)*(c.r:ℝ)) by ring]
      apply (div_le_iff₀ (by positivity)).mpr
      norm_num [rationalCoreValue,coreValueScale,coreRatioScale,coreDiffusionScale] at hcast ⊢
      nlinarith
    have hc₀ : 0≤((c.r:ℝ)/(coreRatioScale:ℝ))+((c.r:ℝ)/(coreRatioScale:ℝ))⁻¹-2 := by
      rw [scaled_characteristic c.r hr₀]; positivity
    have hh := (mul_le_mul_of_nonneg_right hdhi hc₀).trans hbase
    dsimp [rationalLowRatio]
    linarith

theorem rationalCoreAccepts_core {c : RationalCoreCell}
    (h : rationalCoreAccepts c=true) {d : ℝ}
    (hdlo : (c.lo:ℝ)/(coreDiffusionScale:ℝ) ≤ d)
    (hdhi : d ≤ (c.hi:ℝ)/(coreDiffusionScale:ℝ)) (j : ℕ) (hj : j≤2*c.m) :
    0<rationalCoreValue c j ∧ rationalCoreValue c j<1 ∧
      coreChainStencil (2/5) d (rationalCoreValue c) c.m (rationalHighRatio c) (rationalLowRatio c) j ≤
        -(3/1000)*weight (rationalCoreValue c j) := by
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hsize : c.core.length=2*c.m+1 := hp.2.2.2.1
  have hs := rationalCoreAccepts_nodes h j (by omega)
  let value := c.core.getD j 0
  let left : ℤ := if j=0 then coreValueScale*coreRatioScale-(coreValueScale-c.core.getD 0 0)*c.t
    else coreRatioScale*c.core.getD (j-1) 0
  let right : ℤ := if j=2*c.m then value*c.r else coreRatioScale*c.core.getD (j+1) 0
  let degree : ℤ := if j=c.m then 2 else 1
  let lap := left+degree*right-(degree+1)*coreRatioScale*value
  have hcond : (j+1<c.core.length) ↔ j≠2*c.m := by omega
  have hspec : 0<value ∧ value<coreValueScale ∧
      coreNumerator c.lo lap value ≤ 0 ∧ coreNumerator c.hi lap value ≤ 0 := by
    dsimp [coreNodeSpec] at hs
    dsimp [value,left,right,degree,lap]
    by_cases he : j=2*c.m
    · simpa only [Nat.zero_add,if_pos he,if_neg (by omega : ¬j+1<c.core.length)] using hs
    · simpa only [Nat.zero_add,if_neg he,if_pos (by omega : j+1<c.core.length)] using hs
  have hreal := coreNumerator_interval_sound hdlo hdhi hspec.2.2.1 hspec.2.2.2
  have hid : coreChainStencil (2/5) d (rationalCoreValue c) c.m (rationalHighRatio c) (rationalLowRatio c) j =
      d*((lap:ℝ)/((coreValueScale:ℝ)*(coreRatioScale:ℝ)))+
        f (2/5) ((value:ℝ)/(coreValueScale:ℝ)) := by
    dsimp [lap,left,right,degree,value,coreChainStencil,coreChainLeft,coreChainRight,
      rationalCoreValue,rationalHighRatio,rationalLowRatio,high]
    split_ifs <;> push_cast <;>
      norm_num [hub,ray,coreValueScale,coreRatioScale] <;> (first | (left; ring) | ring)
  refine ⟨div_pos (by exact_mod_cast hspec.1) core_scales_positive.1,
    (div_lt_one core_scales_positive.1).mpr (by exact_mod_cast hspec.2.1),?_⟩
  rw [hid]
  exact hreal

theorem rationalCoreAccepts_barrier {c : RationalCoreCell}
    (h : rationalCoreAccepts c=true) {d : ℝ}
    (hdlo : (c.lo:ℝ)/(coreDiffusionScale:ℝ) ≤ d)
    (hdhi : d ≤ (c.hi:ℝ)/(coreDiffusionScale:ℝ)) :
    IsConnectionBarrier (2/5) d
      (coreChainGraph (rationalCoreValue c) c.m (rationalHighRatio c) (rationalLowRatio c)) := by
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hm : 0<c.m := hp.2.2.1
  obtain ⟨_,ht₀,ht₁,hr₀,hr₁,hI,hO⟩ := rationalCoreAccepts_tail_bounds h hdlo hdhi
  apply coreChain_barrier hm (by norm_num) (by norm_num) ht₀ ht₁ hr₀ hr₁
  · linarith
  · norm_num at hO ⊢
    linarith
  · intro j hj
    have hjr := rationalCoreAccepts_core h hdlo hdhi j hj
    exact ⟨hjr.1.le,hjr.2.1.le⟩
  · intro j hj
    have hjr := rationalCoreAccepts_core h hdlo hdhi j hj
    exact hjr.2.2.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (weight_nonneg hjr.1.le hjr.2.1.le))

end
end Pinning.Lattice
