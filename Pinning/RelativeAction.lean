import Pinning.BalancedFredholm
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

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

/-- Concrete l2 coefficients, all constructed from finite balanced action. -/
structure RelativeActionBackground where
  profile : ℤ → ℝ
  range : ∀ k, 0 ≤ profile k ∧ profile k ≤ 1
  jumps : LatticeL2
  jumps_value : ∀ k, jumps k=profile (k+1)-profile k
  reaction : LatticeL2
  reaction_value : ∀ k, reaction k=f (1/2) (profile k)
  weights : LatticeL2
  weights_value : ∀ k, weights k=weight (profile k)

def relativeActionBackground {d : ℝ} (hd : 0 < d) (s : ℤ → ℝ)
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    RelativeActionBackground := by
  have hcoeff := balanced_relative_linear_coefficients hd (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1:ℝ)/2≤1) hs hsum
  have hweights : Memℓp (fun k => weight (s k)) 2 := by
    have hsq : Summable (fun k => (weight (s k))^2) := by
      have he : (fun k => (weight (s k))^2)=(fun k => 4*balancedWell (s k)) := by
        funext k
        dsimp [weight,balancedWell]
        ring
      rw [he]
      exact (balanced_finite_action_well_summable hd.le hsum).mul_left 4
    apply memℓp_gen
    simpa [Real.norm_eq_abs,Real.rpow_two,ENNReal.toReal_ofNat] using hsq
  exact ⟨s,hs,⟨_,hcoeff.1⟩,fun _ => rfl,⟨_,hcoeff.2⟩,fun _ => rfl,
    ⟨_,hweights⟩,fun _ => rfl⟩

def latticeDifference : LatticeL2 →L[ℝ] LatticeL2 := latticeShift 1-ContinuousLinearMap.id ℝ LatticeL2

theorem lattice_difference_apply (x : LatticeL2) (k : ℤ) : latticeDifference x k=x (k+1)-x k := rfl

def relativeProfileDiagonal (B : RelativeActionBackground) : LatticeL2 →L[ℝ] LatticeL2 :=
  latticeDiagonal B.profile (by norm_num : (0:ℝ)≤1)
    (fun k => by rw [abs_of_nonneg (B.range k).1]; exact (B.range k).2)

theorem relative_profile_diagonal_apply (B : RelativeActionBackground) (x : LatticeL2) (k : ℤ) :
    relativeProfileDiagonal B x k=B.profile k*x k := rfl

def relativeSlopeDiagonal (B : RelativeActionBackground) : LatticeL2 →L[ℝ] LatticeL2 :=
  (2:ℝ) • relativeProfileDiagonal B-ContinuousLinearMap.id ℝ LatticeL2

theorem relative_slope_diagonal_apply (B : RelativeActionBackground) (x : LatticeL2) (k : ℤ) :
    relativeSlopeDiagonal B x k=(2*B.profile k-1)*x k := by
  change 2*(B.profile k*x k)-x k= _
  ring

def relativeActionTerm (d b : ℝ) (s : ℤ → ℝ) (v : LatticeL2) (k : ℤ) : ℝ :=
  d/2*((s (k+1)+v (k+1)-s k-v k)^2-(s (k+1)-s k)^2)-
    potential b (s k+v k)+potential b (s k)

def relativeAction (d b : ℝ) (s : ℤ → ℝ) (v : LatticeL2) : ℝ :=
  ∑' k, relativeActionTerm d b s v k

/-- A continuous polynomial representation of the manuscript's series. -/
def relativeActionPolynomial (d : ℝ) (B : RelativeActionBackground) (v : LatticeL2) (b : ℝ) : ℝ :=
  d*inner ℝ B.jumps (latticeDifference v)+d/2*inner ℝ (latticeDifference v) (latticeDifference v)-
    inner ℝ B.reaction v+(b-1/2)*inner ℝ B.weights v-
    (1/2)*inner ℝ v (balancedDerivativeDiagonal B.profile B.range v)-
    (b-1/2)/2*inner ℝ v (relativeSlopeDiagonal B v)+
    inner ℝ v (relativeProfileDiagonal B (latticeProduct v v))-
    (1+b)/3*inner ℝ v (latticeProduct v v)+
    (1/4)*inner ℝ (latticeProduct v v) (latticeProduct v v)

theorem lattice_product_hasSum (x y : LatticeL2) :
    HasSum (fun k => x k*y k) (inner ℝ x y) := by
  simpa only [Real.inner_apply] using lp.hasSum_inner (𝕜:=ℝ) x y

/-- Full convergence of the original relative-action series and its exact
    value, not just convergence of a separate formal polynomial. -/
theorem relative_action_hasSum (d b : ℝ) (B : RelativeActionBackground) (v : LatticeL2) :
    HasSum (relativeActionTerm d b B.profile v) (relativeActionPolynomial d B v b) := by
  have h0 := (lattice_product_hasSum B.jumps (latticeDifference v)).mul_left d
  have h1 := h0.add ((lattice_product_hasSum (latticeDifference v) (latticeDifference v)).mul_left (d/2))
  have h2 := h1.sub (lattice_product_hasSum B.reaction v)
  have h3 := h2.add ((lattice_product_hasSum B.weights v).mul_left (b-1/2))
  have h4 := h3.sub ((lattice_product_hasSum v (balancedDerivativeDiagonal B.profile B.range v)).mul_left (1/2))
  have h5 := h4.sub ((lattice_product_hasSum v (relativeSlopeDiagonal B v)).mul_left ((b-1/2)/2))
  have h6 := h5.add (lattice_product_hasSum v (relativeProfileDiagonal B (latticeProduct v v)))
  have h7 := h6.sub ((lattice_product_hasSum v (latticeProduct v v)).mul_left ((1+b)/3))
  have h := h7.add ((lattice_product_hasSum (latticeProduct v v) (latticeProduct v v)).mul_left (1/4))
  convert h using 1
  · funext k
    simp only [relativeActionTerm,lattice_difference_apply,
      relative_profile_diagonal_apply,relative_slope_diagonal_apply,lattice_product_apply,
      balanced_derivative_diagonal_apply,B.jumps_value,B.reaction_value,B.weights_value]
    dsimp [potential,f,f',weight]
    ring
  · rfl

theorem relative_action_polynomial_identity (d b : ℝ) (B : RelativeActionBackground) (v : LatticeL2) :
    relativeAction d b B.profile v=relativeActionPolynomial d B v b :=
  (relative_action_hasSum d b B v).tsum_eq

theorem relative_action_polynomial_analytic (d : ℝ) (B : RelativeActionBackground)
    (p : LatticeL2 × ℝ) :
    AnalyticAt ℝ (fun z : LatticeL2 × ℝ => relativeActionPolynomial d B z.1 z.2) p := by
  have hv : AnalyticAt ℝ (fun z : LatticeL2 × ℝ => z.1) p := analyticAt_fst
  have hb : AnalyticAt ℝ (fun z : LatticeL2 × ℝ => z.2) p := analyticAt_snd
  have hdiff := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => z.1) (latticeDifference.analyticAt p.1) hv
  have hsq := lattice_product_analytic hv hv
  have hdiag := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => z.1)
    ((balancedDerivativeDiagonal B.profile B.range).analyticAt p.1) hv
  have hslope := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => z.1) ((relativeSlopeDiagonal B).analyticAt p.1) hv
  have hcube := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => latticeProduct z.1 z.1)
    ((relativeProfileDiagonal B).analyticAt (latticeProduct p.1 p.1)) hsq
  unfold relativeActionPolynomial
  apply AnalyticAt.add
  · apply AnalyticAt.sub
    · apply AnalyticAt.add
      · apply AnalyticAt.sub
        · apply AnalyticAt.sub
          · apply AnalyticAt.add
            · apply AnalyticAt.sub
              · exact (analyticAt_const.mul (lattice_inner_analytic analyticAt_const hdiff)).add
                  (analyticAt_const.mul (lattice_inner_analytic hdiff hdiff))
              · exact lattice_inner_analytic analyticAt_const hv
            · exact (hb.sub analyticAt_const).mul (lattice_inner_analytic analyticAt_const hv)
          · exact analyticAt_const.mul (lattice_inner_analytic hv hdiag)
        · exact ((hb.sub analyticAt_const).div_const (c:=2)).mul (lattice_inner_analytic hv hslope)
      · exact lattice_inner_analytic hv hcube
    · exact ((analyticAt_const.add hb).div_const (c:=3)).mul (lattice_inner_analytic hv hsq)
  · exact analyticAt_const.mul (lattice_inner_analytic hsq hsq)

/-- Joint analyticity of the actual renormalized infinite sum on the
    entire affine l2 space and for every real reaction parameter. -/
theorem relative_action_joint_analytic {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (p : LatticeL2 × ℝ) :
    AnalyticAt ℝ (fun z : LatticeL2 × ℝ => relativeAction d z.2 s z.1) p := by
  let B := relativeActionBackground hd s hs hsum
  have he : (fun z : LatticeL2 × ℝ => relativeAction d z.2 s z.1)=
      (fun z : LatticeL2 × ℝ => relativeActionPolynomial d B z.1 z.2) := by
    funext z
    exact relative_action_polynomial_identity d z.2 B z.1
  rw [he]
  exact relative_action_polynomial_analytic d B p

end Pinning.Lattice
