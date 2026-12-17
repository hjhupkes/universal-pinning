import Pinning.Comparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- A [0,1]-valued differentiable trajectory cannot have an eventually positive
    derivative limit. No convergence of the trajectory is needed for this step. -/
theorem bounded_derivative_limit_nonpos {u v : ℝ → ℝ} {L : ℝ}
    (hrange : ∀ t, 0 < t → 0 ≤ u t ∧ u t ≤ 1)
    (hderiv : ∀ t, 0 < t → HasDerivAt u (v t) t)
    (hlim : Filter.Tendsto v Filter.atTop (nhds L)) : L ≤ 0 := by
  by_contra hL
  have hL : 0 < L := lt_of_not_ge hL
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hlim.eventually (eventually_gt_nhds (show L/2 < L by linarith)))
  let x := max N 1
  let y := x+4/L
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hxy : x < y := by dsimp [y]; linarith [div_pos (by norm_num : (0:ℝ)<4) hL]
  have hcont : ContinuousOn u (Set.Icc x y) := by
    intro t ht
    exact (hderiv t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope u v hxy hcont
    (fun t ht => hderiv t (hx.trans ht.1))
  have hcN : N ≤ c := le_trans (le_max_left N 1) hc.1.le
  have hvc : L/2 ≤ v c := (hN c hcN).le
  have hslope : (L/2)*(y-x) ≤ u y-u x := by
    rw [heq] at hvc
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp hvc
  have htwo : (L/2)*(y-x)=2 := by
    dsimp [y]
    field_simp
    ring
  rw [htwo] at hslope
  linarith [(hrange y (hx.trans hxy)).2, (hrange x hx).1]

theorem bounded_derivative_limit_zero {u v : ℝ → ℝ} {L : ℝ}
    (hrange : ∀ t, 0 < t → 0 ≤ u t ∧ u t ≤ 1)
    (hderiv : ∀ t, 0 < t → HasDerivAt u (v t) t)
    (hlim : Filter.Tendsto v Filter.atTop (nhds L)) : L = 0 := by
  have hle := bounded_derivative_limit_nonpos hrange hderiv hlim
  have hge := bounded_derivative_limit_nonpos
    (u := fun t => 1-u t) (v := fun t => -v t) (L := -L)
    (by intro t ht; constructor <;> linarith [(hrange t ht).1, (hrange t ht).2])
    (by intro t ht; simpa using (hderiv t ht).const_sub 1) hlim.neg
  linarith

/-- Each residual uses only finitely many coordinates, even on the infinite graph. -/
theorem residual_tendsto {a d : ℝ} {u : ℝ → Vertex → ℝ} {Q : Vertex → ℝ}
    (hu : ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds (Q x))) :
    ∀ x, Filter.Tendsto (fun t => residual a d (u t) x) Filter.atTop
      (nhds (residual a d Q x)) := by
  have hf : ∀ x, Filter.Tendsto (fun t => f a (u t x)) Filter.atTop (nhds (f a (Q x))) :=
    fun x => (derivative_f a (Q x)).continuousAt.tendsto.comp (hu x)
  intro x
  cases x with
  | junction =>
    exact (((((hu (.site .incoming 0)).add (hu (.site .out₁ 0))).add
      (hu (.site .out₂ 0))).sub ((hu .junction).const_mul 3)).const_mul d).add (hf .junction)
  | site j n =>
    cases n with
    | zero =>
      exact ((((hu .junction).sub ((hu (.site j 0)).const_mul 2)).add
        (hu (.site j 1))).const_mul d).add (hf (.site j 0))
    | succ n =>
      exact ((((hu (.site j n)).sub ((hu (.site j (n+1))).const_mul 2)).add
        (hu (.site j (n+2)))).const_mul d).add (hf (.site j (n+1)))

/-- The actual stationarity passage used in Section 3. The trajectory, its range,
    differential equation and pointwise limit are explicit hypotheses. -/
theorem stationary_of_pointwise_limit {a d : ℝ} {u : ℝ → Vertex → ℝ} {Q : Vertex → ℝ}
    (hrange : ∀ x t, 0 < t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hlim : ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds (Q x))) :
    ∀ x, residual a d Q x = 0 := by
  intro x
  exact bounded_derivative_limit_zero (hrange x) (hODE x) (residual_tendsto hlim x)

/-- Bounded monotone trajectories have pointwise stationary limits. The hypotheses
    record exactly what must be supplied by well-posedness, invariance and comparison. -/
theorem monotone_solution_stationary_limit {a d : ℝ} {u : ℝ → Vertex → ℝ}
    (hrange : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hmono : ∀ x, MonotoneOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) :
    ∃ Q : Vertex → ℝ, (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) ∧
      (∀ x, residual a d Q x = 0) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds (Q x))) := by
  let Q : Vertex → ℝ := fun x => ⨆ t : ℝ, u (max 0 t) x
  have hlim : ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds (Q x)) := by
    intro x
    have hm : Monotone (fun t => u (max 0 t) x) := by
      intro s t hst
      exact hmono x (le_max_left 0 s) (le_max_left 0 t) (max_le_max_left 0 hst)
    have hb : BddAbove (Set.range (fun t => u (max 0 t) x)) := ⟨1, by
      rintro _ ⟨t, rfl⟩
      exact (hrange x _ (le_max_left 0 t)).2⟩
    have hv := tendsto_atTop_ciSup hm hb
    apply hv.congr'
    exact Filter.eventually_atTop.2 ⟨0, fun t ht => by simp only [max_eq_right ht]⟩
  refine ⟨Q, ?_, stationary_of_pointwise_limit (fun x t ht => hrange x t ht.le) hODE hlim, hlim⟩
  intro x
  constructor
  · exact ge_of_tendsto (hlim x) (Filter.eventually_atTop.2
      ⟨0, fun t ht => (hrange x t ht).1⟩)
  · exact le_of_tendsto (hlim x) (Filter.eventually_atTop.2
      ⟨0, fun t ht => (hrange x t ht).2⟩)

/-- The monotone-orbit part of the moving-plateau argument, with the orbit and
    its monotonicity explicit rather than imported as unproved dynamical facts. -/
theorem monotone_solution_converges_one {a d H : ℝ} {u : ℝ → Vertex → ℝ}
    (ha : 0 < a) (haH : a < H) (hd : 0 ≤ d)
    (hrange : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hinitial : ∀ x, H ≤ u 0 x)
    (hmono : ∀ x, MonotoneOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) :
    ∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1) := by
  obtain ⟨Q, hr, hstat, hlim⟩ := monotone_solution_stationary_limit hrange hmono hODE
  have hH : ∀ x, H ≤ Q x := by
    intro x
    exact ge_of_tendsto (hlim x) (Filter.eventually_atTop.2 ⟨0, fun t ht =>
      (hinitial x).trans (hmono x (show 0 ≤ (0:ℝ) by rfl) ht ht)⟩)
  have hQ := stationary_above_unstable ha haH hd (fun x => ⟨hH x, (hr x).2⟩) hstat
  intro x
  simpa [hQ x] using hlim x

end
end Pinning.Lattice
