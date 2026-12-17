import Pinning.RelativeActionCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem orthogonal_curve_derivative {ψ z' : LatticeL2} {z : ℝ → LatticeL2} {t : ℝ}
    (hz : HasDerivAt z z' t)
    (hperp : ∀ᶠ x in nhds t, inner ℝ ψ (z x)=0) : inner ℝ ψ z'=0 := by
  have hi := (innerSL ℝ ψ).hasFDerivAt.comp_hasDerivAt t hz
  have hc : HasDerivAt (fun x : ℝ => inner ℝ ψ (z x)) 0 t :=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hperp
  exact hi.unique hc

/-- Chain rule for the actual infinite relative action, using the
    explicit unit-vector orthogonal-complement projection equation. -/
theorem reduced_relative_action_derivative (d b : ℝ) (B : RelativeActionBackground)
    {ψ z' : LatticeL2} {z : ℝ → LatticeL2} {t : ℝ}
    (hψ : ‖ψ‖=1) (hz : HasDerivAt z z' t)
    (hperp : ∀ᶠ x in nhds t, inner ℝ ψ (z x)=0)
    (hproj : relativeGradient d B (t • ψ+z t) b-
      (inner ℝ ψ (relativeGradient d B (t • ψ+z t) b)) • ψ=0) :
    HasDerivAt (fun x : ℝ => relativeAction d b B.profile (x • ψ+z x))
      (inner ℝ ψ (relativeGradient d B (t • ψ+z t) b)) t := by
  have horth := orthogonal_curve_derivative hz hperp
  have hG := sub_eq_zero.mp hproj
  let line : ℝ →L[ℝ] LatticeL2 := (ContinuousLinearMap.id ℝ ℝ).smulRight ψ
  have hline : HasDerivAt (fun x : ℝ => x • ψ) ψ t := by
    convert (line.hasDerivAt (x:=t)) using 1 <;> (try funext x) <;>
      simp [line, ContinuousLinearMap.smulRight_apply]
  have hcurve : HasDerivAt (fun x : ℝ => x • ψ+z x) (ψ+z') t := by
    exact hline.add hz
  have hc := (relative_action_hasFDerivAt d b B (t • ψ+z t)).comp_hasDerivAt_of_eq
    t hcurve rfl
  have hvalue : inner ℝ (relativeGradient d B (t • ψ+z t) b) (ψ+z')=
      inner ℝ ψ (relativeGradient d B (t • ψ+z t) b) := by
    calc
      _=inner ℝ ((inner ℝ ψ (relativeGradient d B (t • ψ+z t) b)) • ψ) (ψ+z') :=
        congrArg (fun G : LatticeL2 => inner ℝ G (ψ+z')) hG
      _= _ := by simp [inner_add_right,real_inner_smul_left,hψ,horth]
  exact hc.congr_deriv hvalue

/-- A reduced critical point solves every original stationary lattice
    equation. The reference profile assumptions are exactly those of U19. -/
theorem reduced_relative_action_stationary {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (b : ℝ) {ψ z' : LatticeL2} {z : ℝ → LatticeL2} {t : ℝ}
    (hψ : ‖ψ‖=1) (hz : HasDerivAt z z' t)
    (hperp : ∀ᶠ x in nhds t, inner ℝ ψ (z x)=0)
    (hproj : relativeActionGradient hd s hs hsum (t • ψ+z t) b-
      (inner ℝ ψ (relativeActionGradient hd s hs hsum (t • ψ+z t) b)) • ψ=0)
    (hcritical : HasDerivAt (fun x : ℝ => relativeAction d b s (x • ψ+z x)) 0 t) :
    ∀ k, lineResidual b d (fun j => s j+(t • ψ+z t) j) k=0 := by
  let B := relativeActionBackground hd s hs hsum
  have hh := reduced_relative_action_derivative d b B hψ hz hperp hproj
  have hzscalar := hh.unique hcritical
  have hG := sub_eq_zero.mp hproj
  change relativeGradient d B (t • ψ+z t) b=
    (inner ℝ ψ (relativeGradient d B (t • ψ+z t) b)) • ψ at hG
  rw [hzscalar,zero_smul] at hG
  intro k
  have hval := congrArg (fun v : LatticeL2 => v k) hG
  change relativeGradient d B (t • ψ+z t) b k=0 at hval
  rw [relative_gradient_apply] at hval
  exact neg_eq_zero.mp hval

end
end Pinning.Lattice
