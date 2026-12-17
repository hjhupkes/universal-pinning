import Pinning.PinningNoteVariational
import Pinning.Section2Parameters

set_option autoImplicit false
noncomputable section
open Complex
namespace Pinning
open Pinning.Lattice Pinning.Series.Section2

def spatialMap (a h : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2,2*p.2-p.1-h^2*complexCubic a p.2)

def spatialInverse (a h : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (2*p.1-p.2-h^2*complexCubic a p.1,p.1)

theorem spatial_map_backend (a h : ℂ) :
    spatialMap a h = cubicSpatialMap a ((h^2)⁻¹) := by
  funext p
  simp only [spatialMap,cubicSpatialMap,div_inv_eq_mul,mul_comm]

theorem spatial_inverse_backend (a h : ℂ) :
    spatialInverse a h = cubicSpatialInverse a ((h^2)⁻¹) := by
  funext p
  simp only [spatialInverse,cubicSpatialInverse,div_inv_eq_mul,mul_comm]

theorem spatial_map_biholomorphic (a h : ℂ) :
    Function.LeftInverse (spatialInverse a h) (spatialMap a h) ∧
    Function.RightInverse (spatialInverse a h) (spatialMap a h) ∧
    Function.Bijective (spatialMap a h) ∧
    (∀ p, AnalyticAt ℂ (spatialMap a h) p) ∧
    (∀ p, AnalyticAt ℂ (spatialInverse a h) p) := by
  rw [spatial_map_backend,spatial_inverse_backend]
  exact ⟨cubic_spatial_left_inverse _ _,cubic_spatial_right_inverse _ _,
    cubic_spatial_biholomorphic _ _⟩

theorem spatial_fixed_points (a h : ℂ) :
    spatialMap a h (0,0)=(0,0) ∧ spatialMap a h (1,1)=(1,1) := by
  norm_num [spatialMap,complexCubic]

theorem stationary_spatial_note_encoding {a d h : ℝ} (hd : d ≠ 0)
    (hscale : h^2*d=1) (w : ℤ → ℝ) (n : ℤ) :
    spatialMap (a:ℂ) (h:ℂ) ((w (n-1):ℂ),(w n:ℂ))=
      ((w n:ℂ),(w (n+1):ℂ)) ↔ lineResidual a d w n=0 := by
  have he : (h^2)⁻¹=d := by
    have hh : h^2 ≠ 0 := by intro hz; rw [hz,zero_mul] at hscale; norm_num at hscale
    rw [inv_eq_one_div]
    exact (div_eq_iff hh).mpr (by nlinarith)
  rw [spatial_map_backend]
  have hc : (((h:ℂ)^2)⁻¹)=(d:ℂ) := by exact_mod_cast he
  rw [hc]
  exact stationary_spatial_encoding hd w n

theorem balanced_characteristic_roots {h : ℝ} (hh : 0 < h) :
    1 < Real.exp (paperDelta h) ∧
    0 < Real.exp (-paperDelta h) ∧ Real.exp (-paperDelta h) < 1 ∧
    Real.exp (paperDelta h) * Real.exp (-paperDelta h)=1 ∧
    (Real.exp (paperDelta h))^2-(2+h^2/2)*Real.exp (paperDelta h)+1=0 ∧
    (Real.exp (-paperDelta h))^2-(2+h^2/2)*Real.exp (-paperDelta h)+1=0 := by
  have hp := paper_delta_pos hh
  have hr : Real.exp (paperDelta h)*Real.exp (-paperDelta h)=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hs : 2+h^2/2=Real.exp (paperDelta h)+Real.exp (-paperDelta h) := by
    have he := paper_step (h:=h)
    rw [Real.cosh_eq] at he
    linarith
  refine ⟨Real.one_lt_exp_iff.mpr hp,Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith),hr,?_,?_⟩ <;> rw [hs] <;> nlinarith [hr]

#print axioms spatial_map_biholomorphic
#print axioms stationary_spatial_note_encoding
#print axioms balanced_characteristic_roots
end Pinning
