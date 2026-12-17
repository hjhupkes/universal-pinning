import Pinning.CoreBarrier
import Pinning.Uniform

set_option autoImplicit false
namespace Pinning.Lattice

def coreValueScale : ℤ := 10^40
def coreRatioScale : ℤ := 10^12
def coreDiffusionScale : ℤ := 2^80

structure RationalCoreCell where
  lo : ℤ
  hi : ℤ
  m : ℕ
  t : ℤ
  r : ℤ
  core : List ℤ

def coreNumerator (diffusion lap value : ℤ) : ℤ :=
  1000*diffusion*lap*coreValueScale^2 +
    coreDiffusionScale*coreRatioScale*value*(coreValueScale-value)*(1000*value-397*coreValueScale)

def coreNodeChecks (lo hi : ℤ) (m : ℕ) (r : ℤ) : ℕ → ℤ → List ℤ → Bool
  | _, _, [] => true
  | j, previous, value::rest =>
    let next := match rest with
      | [] => value*r
      | next::_ => coreRatioScale*next
    let degree : ℤ := if j=m then 2 else 1
    let lap := previous+degree*next-(degree+1)*coreRatioScale*value
    decide (0<value ∧ value<coreValueScale ∧
      coreNumerator lo lap value ≤ 0 ∧ coreNumerator hi lap value ≤ 0) &&
      coreNodeChecks lo hi m r (j+1) (coreRatioScale*value) rest

def rationalCoreAccepts (c : RationalCoreCell) : Bool :=
  let first := c.core.getD 0 0
  let last := c.core.getD (2*c.m) 0
  decide (0<c.lo ∧ c.lo≤c.hi ∧ 0<c.m ∧ c.core.length=2*c.m+1 ∧
    0<c.t ∧ c.t<coreRatioScale ∧ 0<c.r ∧ c.r<coreRatioScale ∧
    1000*c.lo*(coreRatioScale-c.t)^2 ≥ 603*coreDiffusionScale*coreRatioScale*c.t ∧
    1000*c.hi*(coreRatioScale-c.r)^2*coreValueScale ≤
      coreDiffusionScale*coreRatioScale*c.r*(397*coreValueScale-1400*last)) &&
    coreNodeChecks c.lo c.hi c.m c.r 0
      (coreValueScale*coreRatioScale-(coreValueScale-first)*c.t) c.core

noncomputable section

theorem core_scales_positive : (0:ℝ) < (coreValueScale:ℝ) ∧
    (0:ℝ) < (coreRatioScale:ℝ) ∧ (0:ℝ) < (coreDiffusionScale:ℝ) := by
  norm_num [coreValueScale,coreRatioScale,coreDiffusionScale]

theorem coreNumerator_sound (diffusion lap value : ℤ)
    (h : coreNumerator diffusion lap value ≤ 0) :
    (diffusion:ℝ)/(coreDiffusionScale:ℝ)*
        ((lap:ℝ)/((coreValueScale:ℝ)*(coreRatioScale:ℝ))) +
      f (2/5) ((value:ℝ)/(coreValueScale:ℝ)) ≤
        -(3/1000)*weight ((value:ℝ)/(coreValueScale:ℝ)) := by
  have hcast : (coreNumerator diffusion lap value:ℝ) ≤ 0 := by exact_mod_cast h
  have hid : (coreNumerator diffusion lap value:ℝ) =
      1000*(coreDiffusionScale:ℝ)*(coreRatioScale:ℝ)*(coreValueScale:ℝ)^3*
        ((diffusion:ℝ)/(coreDiffusionScale:ℝ)*
            ((lap:ℝ)/((coreValueScale:ℝ)*(coreRatioScale:ℝ))) +
          f (2/5) ((value:ℝ)/(coreValueScale:ℝ)) +
          (3/1000)*weight ((value:ℝ)/(coreValueScale:ℝ))) := by
    push_cast [coreNumerator]
    norm_num [f,weight,coreValueScale,coreRatioScale,coreDiffusionScale]
    ring
  rw [hid] at hcast
  have hpos : 0 < 1000*(coreDiffusionScale:ℝ)*(coreRatioScale:ℝ)*(coreValueScale:ℝ)^3 := by
    norm_num [coreValueScale,coreRatioScale,coreDiffusionScale]
  rcases mul_nonpos_iff.mp hcast with h | h
  · linarith [h.2]
  · linarith [h.1]

end
end Pinning.Lattice
