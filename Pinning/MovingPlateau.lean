import Pinning.WeakEvolution
import Mathlib.Analysis.Calculus.Deriv.Shift

set_option autoImplicit false
open MeasureTheory
namespace Pinning.Lattice
noncomputable section

/-- Comparison with an actual weak subsolution: the a.e. existence of its
    derivative is derived from absolute continuity, rather than assumed. -/
theorem ac_subsolution_below_classical {a d : ℝ} {V u : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (hVac : ∀ T, 0 ≤ T → ∀ x, AbsolutelyContinuousOnInterval (fun t => V t x) 0 T)
    (hVsub : ∀ x, ∀ᵐ t ∂volume, 0 ≤ t →
      deriv (fun s => V s x) t ≤ residual a d (V t) x)
    (hVr : ∀ x t, 0 ≤ t → 0 ≤ V t x ∧ V t x ≤ 1)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hini : ∀ x, V 0 x ≤ u 0 x) :
    ∀ x t, 0 ≤ t → V t x ≤ u t x := by
  intro x T hT
  have hVd : ∀ y, ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt (fun s => V s y) (deriv (fun s => V s y) t) t ∧
        deriv (fun s => V s y) t ≤ residual a d (V t) y := by
    intro y
    filter_upwards [(hVac T hT y).ae_differentiableAt, hVsub y] with t hdiff hsub ht
    exact ⟨(hdiff (by simpa only [Set.uIcc_of_le hT] using ht)).hasDerivAt, hsub ht.1⟩
  have hud : ∀ y, ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt (fun s => u s y) (residual a d (u t) y) t ∧
        residual a d (u t) y ≤ residual a d (u t) y := by
    intro y
    exact (classical_orbit_ae_equation hODE y).mono (fun t h ht => ⟨h ht.1, le_rfl⟩)
  exact ac_junction_comparison ha hd hT (hVac T hT) (classical_orbit_ac ha hd hc hODE hr T hT)
    hVd hud (fun y t ht => hVr y t ht.1) (fun y t ht => hr y t ht.1) hini x T ⟨hT,le_rfl⟩

/-- Comparison with all nonnegative time shifts only needs the orbit to stay
    above its initial state; no stationary-subsolution condition is imported. -/
theorem solution_monotone_of_above_initial {a d : ℝ} {u : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hbase : ∀ x t, 0 ≤ t → u 0 x ≤ u t x) :
    ∀ x, MonotoneOn (fun t => u t x) (Set.Ici 0) := by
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
  have hcmp := global_solution_comparison ha.1 ha.2 hd hc hsc hODE hsODE hr
    (fun y q hq => hr y (q+h) (add_nonneg hq hh)) (fun y => by simpa using hbase y h hh)
  have hres := hcmp x s hs
  have heq : s+h=t := by dsimp [h]; ring
  simpa only [heq] using hres

/-- The moving-plateau lemma with absolute continuity on finite time intervals.
    Existence of the auxiliary orbit, its monotonicity, stationarity and the
    passage from the plateau H to the stable state one are all proved. -/
theorem ac_moving_plateau_invades {a d H : ℝ} {V u : ℝ → Vertex → ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hd : 0 ≤ d) (haH : a < H)
    (hVac : ∀ T, 0 ≤ T → ∀ x, AbsolutelyContinuousOnInterval (fun t => V t x) 0 T)
    (hVsub : ∀ x, ∀ᵐ t ∂volume, 0 ≤ t →
      deriv (fun s => V s x) t ≤ residual a d (V t) x)
    (hVr : ∀ x t, 0 ≤ t → 0 ≤ V t x ∧ V t x ≤ 1)
    (hVm : ∀ x, MonotoneOn (fun t => V t x) (Set.Ici 0))
    (hVlim : ∀ x, Filter.Tendsto (fun t => V t x) Filter.atTop (nhds H))
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hini : ∀ x, V 0 x ≤ u 0 x) :
    ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1) := by
  have ha : 0 ≤ a ∧ a ≤ 1 := ⟨ha₀.le,ha₁⟩
  obtain ⟨w, hwi, hwc, hwr, hwODE⟩ := exists_global_junction_orbit ha hd
    (fun x => hVr x 0 le_rfl)
  have hVw := ac_subsolution_below_classical ha hd hVac hVsub hVr hwc hwODE hwr
    (fun x => by rw [hwi])
  have hbase : ∀ x t, 0 ≤ t → w 0 x ≤ w t x := by
    intro x t ht
    rw [hwi]
    have hz : (0:ℝ) ∈ Set.Ici (0:ℝ) := by change (0:ℝ) ≤ 0; exact le_rfl
    exact (hVm x hz ht ht).trans (hVw x t ht)
  have hwm := solution_monotone_of_above_initial ha hd hwc hwODE hwr hbase
  obtain ⟨Q, hQr, hQstat, hwlim⟩ := monotone_solution_stationary_limit hwr hwm hwODE
  have hwQ : ∀ x t, 0 ≤ t → w t x ≤ Q x := by
    intro x t ht
    exact ge_of_tendsto (hwlim x) (Filter.eventually_atTop.2
      ⟨t, fun s hs => hwm x ht (ht.trans hs) hs⟩)
  have hHQ : ∀ x, H ≤ Q x := by
    intro x
    exact le_of_tendsto (hVlim x) (Filter.eventually_atTop.2
      ⟨0, fun t ht => (hVw x t ht).trans (hwQ x t ht)⟩)
  have hQone := stationary_above_unstable ha₀ haH hd (fun x => ⟨hHQ x,(hQr x).2⟩) hQstat
  have hwu := global_solution_comparison ha.1 ha.2 hd hwc hc hwODE hODE hwr hr
    (fun x => by simpa only [hwi] using hini x)
  intro x
  have hwone : Filter.Tendsto (fun t => w t x) Filter.atTop (nhds 1) := by
    simpa only [hQone x] using hwlim x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hwone tendsto_const_nhds
    (Filter.eventually_atTop.2 ⟨0,fun t ht => hwu x t ht⟩)
    (Filter.eventually_atTop.2 ⟨0,fun t ht => (hr x t ht).2⟩)

/-- Exactly the time regularity allowed in the manuscript's moving-plateau
    lemma. The derivative in the inequality is the actual scalar derivative. -/
theorem locally_lipschitz_moving_plateau_invades {a d H : ℝ} {V u : ℝ → Vertex → ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hd : 0 ≤ d) (haH : a < H)
    (hVl : ∀ T, 0 ≤ T → ∀ x, LocallyLipschitzOn (Set.Icc 0 T) (fun t => V t x))
    (hVsub : ∀ x, ∀ᵐ t ∂volume, 0 ≤ t →
      deriv (fun s => V s x) t ≤ residual a d (V t) x)
    (hVr : ∀ x t, 0 ≤ t → 0 ≤ V t x ∧ V t x ≤ 1)
    (hVm : ∀ x, MonotoneOn (fun t => V t x) (Set.Ici 0))
    (hVlim : ∀ x, Filter.Tendsto (fun t => V t x) Filter.atTop (nhds H))
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hini : ∀ x, V 0 x ≤ u 0 x) :
    ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1) := by
  apply ac_moving_plateau_invades ha₀ ha₁ hd haH
    (fun T hT x => locally_lipschitz_interval_ac
      (by simpa only [Set.uIcc_of_le hT] using hVl T hT x))
    hVsub hVr hVm hVlim hc hODE hr hini

/-- Existence as well as invasion for every admissible initial datum above
    the moving plateau. The plateau assumptions are exactly those in the lemma. -/
theorem moving_plateau_has_invading_orbit {a d H : ℝ} {V : ℝ → Vertex → ℝ} {U : Vertex → ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hd : 0 ≤ d) (haH : a < H)
    (hVl : ∀ T, 0 ≤ T → ∀ x, LocallyLipschitzOn (Set.Icc 0 T) (fun t => V t x))
    (hVsub : ∀ x, ∀ᵐ t ∂volume, 0 ≤ t →
      deriv (fun s => V s x) t ≤ residual a d (V t) x)
    (hVr : ∀ x t, 0 ≤ t → 0 ≤ V t x ∧ V t x ≤ 1)
    (hVm : ∀ x, MonotoneOn (fun t => V t x) (Set.Ici 0))
    (hVlim : ∀ x, Filter.Tendsto (fun t => V t x) Filter.atTop (nhds H))
    (hUr : ∀ x, 0 ≤ U x ∧ U x ≤ 1) (hini : ∀ x, V 0 x ≤ U x) :
    ∃ u : ℝ → Vertex → ℝ, u 0=U ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) := by
  obtain ⟨u,hui,hc,hr,hODE⟩ := exists_global_junction_orbit ⟨ha₀.le,ha₁⟩ hd hUr
  have hi : ∀ x, V 0 x ≤ u 0 x := by simpa only [hui] using hini
  exact ⟨u,hui,hc,hr,hODE,locally_lipschitz_moving_plateau_invades
    ha₀ ha₁ hd haH hVl hVsub hVr hVm hVlim hc hODE hr hi⟩

end
end Pinning.Lattice
