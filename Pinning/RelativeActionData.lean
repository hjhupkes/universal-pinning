import Pinning.LatticeProduct
import Pinning.BalancedFiniteEnergy
import Pinning.LatticeCompactDiagonal

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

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

theorem relative_action_background_profile {d : ℝ} (hd : 0 < d) (s : ℤ → ℝ)
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    (relativeActionBackground hd s hs hsum).profile=s := rfl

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

theorem relative_action_series_summable {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (b : ℝ) (v : LatticeL2) : Summable (relativeActionTerm d b s v) :=
  (relative_action_hasSum d b (relativeActionBackground hd s hs hsum) v).summable

end
end Pinning.Lattice
