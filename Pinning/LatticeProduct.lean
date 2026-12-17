import Pinning.LatticeHilbertOperator
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem lattice_product_mem_l2 (x y : LatticeL2) : Memℓp (fun k => x k*y k) 2 := by
  apply Memℓp.of_norm
  apply ((lp.memℓp y).norm.const_mul ‖x‖).mono
  intro k
  have h := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) x k
  simpa only [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (norm_nonneg x)] using
    mul_le_mul_of_nonneg_right h (abs_nonneg (y k))

def latticeProductLinear : LatticeL2 →ₗ[ℝ] LatticeL2 →ₗ[ℝ] LatticeL2 where
  toFun x :=
    { toFun := fun y => ⟨fun k => x k*y k,lattice_product_mem_l2 x y⟩
      map_add' := fun y z => by apply Subtype.ext; funext k; exact mul_add _ _ _
      map_smul' := fun r y => by apply Subtype.ext; funext k; change x k*(r*y k)=r*(x k*y k); ring }
  map_add' x y := by apply LinearMap.ext; intro z; apply Subtype.ext; funext k; exact add_mul _ _ _
  map_smul' r x := by apply LinearMap.ext; intro y; apply Subtype.ext; funext k; change (r*x k)*y k=r*(x k*y k); ring

theorem lattice_product_norm (x y : LatticeL2) : ‖latticeProductLinear x y‖ ≤ ‖x‖*‖y‖ := by
  have h : ‖latticeProductLinear x y‖ ≤ ‖‖x‖ • y‖ := by
    apply lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0)
    intro k
    change |x k*y k| ≤ |‖x‖*y k|
    rw [abs_mul,abs_mul,abs_norm]
    have hb := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) x k
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  simpa only [norm_smul,Real.norm_eq_abs,abs_norm] using h

def latticeProduct : LatticeL2 →L[ℝ] LatticeL2 →L[ℝ] LatticeL2 :=
  latticeProductLinear.mkContinuous₂ 1 (fun x y => by simpa using lattice_product_norm x y)

theorem lattice_product_apply (x y : LatticeL2) (k : ℤ) : latticeProduct x y k=x k*y k := rfl

theorem lattice_product_comm (x y : LatticeL2) : latticeProduct x y=latticeProduct y x := by
  apply Subtype.ext
  funext k
  exact mul_comm _ _

theorem lattice_product_inner (x y z : LatticeL2) :
    inner ℝ (latticeProduct x y) z=inner ℝ x (latticeProduct y z) := by
  simp only [lp.inner_eq_tsum,Real.inner_apply,lattice_product_apply]
  apply tsum_congr
  intro k
  ring

theorem lattice_product_summable (x y : LatticeL2) : Summable (fun k => x k*y k) := by
  simpa only [Real.inner_apply] using lp.summable_inner (𝕜:=ℝ) x y

theorem lattice_product_analytic {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u v : H → LatticeL2} {p : H} (hu : AnalyticAt ℝ u p) (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun z => latticeProduct (u z) (v z)) p :=
  AnalyticAt.comp (f:=fun z => (u z,v z))
    (latticeProduct.analyticAt_bilinear (u p,v p)) (hu.prod hv)

theorem lattice_inner_analytic {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u v : H → LatticeL2} {p : H} (hu : AnalyticAt ℝ u p) (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun z => inner ℝ (u z) (v z)) p := by
  exact AnalyticAt.comp (f:=fun z => (u z,v z))
    ((innerSL ℝ : LatticeL2 →L[ℝ] LatticeL2 →L[ℝ] ℝ).analyticAt_bilinear (u p,v p)) (hu.prod hv)

end
end Pinning.Lattice
