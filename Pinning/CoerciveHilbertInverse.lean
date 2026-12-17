import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- Lax--Milgram applied to the bilinear form of the supplied operator,
    with equality to the supplied operator checked by all inner products. -/
theorem coercive_hilbert_operator_invertible {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H) {c : ℝ}
    (hc : 0 < c) (hbound : ∀ x, c*‖x‖^2 ≤ inner ℝ (T x) x) : T.IsInvertible := by
  let B : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp T
  have hco : IsCoercive B := by
    refine ⟨c,hc,fun x => ?_⟩
    change c*‖x‖*‖x‖ ≤ inner ℝ (T x) x
    nlinarith [hbound x]
  let e : H ≃L[ℝ] H := hco.continuousLinearEquivOfBilin
  have he : e.toContinuousLinearMap=T := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    exact hco.continuousLinearEquivOfBilin_apply x y
  exact ⟨e,he⟩

end
end Pinning.Lattice
