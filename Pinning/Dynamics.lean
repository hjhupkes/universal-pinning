import Pinning.TimeComparison
import Pinning.EvolutionLimits
import Mathlib.Analysis.Calculus.Deriv.Shift

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem solution_below_supersolution {a d : ℝ} {u : ℝ → Vertex → ℝ} {U : Vertex → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hUr : ∀ x, 0 ≤ U x ∧ U x ≤ 1) (hU : IsSupersolution a d U)
    (hinit : ∀ x, u 0 x ≤ U x) : ∀ x t, 0 ≤ t → u t x ≤ U x := by
  intro x T hT
  exact classical_junction_comparison ha₀ ha₁ hd hT
    (u := u) (v := fun _ => U) (du := fun t x => residual a d (u t) x) (dv := fun _ _ => 0)
    (fun y => (hc y).mono (fun _ ht => ht.1)) (fun _ => continuous_const.continuousOn)
    (fun y t ht => hODE y t ht.1) (fun y t _ => hasDerivAt_const t (U y))
    (fun y t ht => hr y t ht.1) (fun y _ _ => hUr y)
    (fun _ _ _ => le_rfl) (fun y _ _ => hU y) hinit x T ⟨hT,le_rfl⟩

theorem solution_above_subsolution {a d : ℝ} {u : ℝ → Vertex → ℝ} {L : Vertex → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hLr : ∀ x, 0 ≤ L x ∧ L x ≤ 1) (hL : ∀ x, 0 ≤ residual a d L x)
    (hinit : ∀ x, L x ≤ u 0 x) : ∀ x t, 0 ≤ t → L x ≤ u t x := by
  intro x T hT
  exact classical_junction_comparison ha₀ ha₁ hd hT
    (u := fun _ => L) (v := u) (du := fun _ _ => 0) (dv := fun t x => residual a d (u t) x)
    (fun _ => continuous_const.continuousOn) (fun y => (hc y).mono (fun _ ht => ht.1))
    (fun y t _ => hasDerivAt_const t (L y)) (fun y t ht => hODE y t ht.1)
    (fun y _ _ => hLr y) (fun y t ht => hr y t ht.1)
    (fun y _ _ => hL y) (fun _ _ _ => le_rfl) hinit x T ⟨hT,le_rfl⟩

/-- Monotonicity follows from comparison with all nonnegative time shifts;
    it is no longer imported as a hypothesis about the supplied orbit. -/
theorem solution_from_subsolution_monotone {a d : ℝ} {u : ℝ → Vertex → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hsub : ∀ x, 0 ≤ residual a d (u 0) x) :
    ∀ x, MonotoneOn (fun t => u t x) (Set.Ici 0) := by
  have hlo := solution_above_subsolution ha₀ ha₁ hd hc hODE hr
    (fun x => hr x 0 le_rfl) hsub (fun _ => le_rfl)
  intro x s hs t ht hst
  let h := t-s
  have hh : 0 ≤ h := sub_nonneg.mpr hst
  have hsc : ∀ y, ContinuousOn (fun q => u (q+h) y) (Set.Ici 0) := by
    intro y
    exact (hc y).comp (continuous_id.add_const h).continuousOn (fun q hq => add_nonneg hq hh)
  have hsODE : ∀ y q, 0 < q → HasDerivAt (fun p => u (p+h) y)
      (residual a d (u (q+h)) y) q := by
    intro y q hq
    exact HasDerivAt.comp_add_const q h (hODE y (q+h) (by linarith))
  have hcmp := global_solution_comparison ha₀ ha₁ hd hc hsc hODE hsODE hr
    (fun y q hq => hr y (q+h) (add_nonneg hq hh)) (fun y => by simpa using hlo y h hh)
  have hres := hcmp x s hs
  have heq : s+h=t := by dsimp [h]; ring
  simpa only [heq] using hres

theorem stationary_limit_from_subsolution {a d : ℝ} {u : ℝ → Vertex → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hsub : ∀ x, 0 ≤ residual a d (u 0) x) :
    ∃ Q : Vertex → ℝ, (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) ∧
      (∀ x, residual a d Q x=0) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds (Q x))) :=
  monotone_solution_stationary_limit hr
    (solution_from_subsolution_monotone ha₀ ha₁ hd hc hODE hr hsub) hODE

/-- Stationary connections from a supplied classical orbit between ordered barriers.
    Every order and limit passage is proved; existence of that orbit remains explicit. -/
theorem stationary_connection_from_orbit {a d : ℝ} {u : ℝ → Vertex → ℝ} {U : Vertex → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hsub : ∀ x, 0 ≤ residual a d (u 0) x)
    (hU : IsConnectionBarrier a d U) (hinit : ∀ x, u 0 x ≤ U x)
    (hI : Filter.Tendsto (fun n => u 0 (.site .incoming n)) Filter.atTop (nhds 1)) :
    ∃ Q : Vertex → ℝ, (∀ x, residual a d Q x=0) ∧
      (∀ x, u 0 x ≤ Q x ∧ Q x ≤ U x) ∧ IsConnectionBarrier a d Q := by
  obtain ⟨Q, hQr, hQstat, hlim⟩ := stationary_limit_from_subsolution ha₀ ha₁ hd hc hODE hr hsub
  have hlo := solution_above_subsolution ha₀ ha₁ hd hc hODE hr
    (fun x => hr x 0 le_rfl) hsub (fun _ => le_rfl)
  have hhi := solution_below_supersolution ha₀ ha₁ hd hc hODE hr hU.2.1 hU.1 hinit
  have horder : ∀ x, u 0 x ≤ Q x ∧ Q x ≤ U x := by
    intro x
    constructor
    · exact ge_of_tendsto (hlim x) (Filter.eventually_atTop.2 ⟨0, fun t ht => hlo x t ht⟩)
    · exact le_of_tendsto (hlim x) (Filter.eventually_atTop.2 ⟨0, fun t ht => hhi x t ht⟩)
  refine ⟨Q, hQstat, horder, (fun x => (hQstat x).le), hQr, ?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hI tendsto_const_nhds
      (fun n => (horder _).1) (fun n => (hQr _).2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU.2.2.2.1
      (fun n => (hQr _).1) (fun n => (horder _).2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU.2.2.2.2
      (fun n => (hQr _).1) (fun n => (horder _).2)

end
end Pinning.Lattice
