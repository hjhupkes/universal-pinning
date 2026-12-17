import Pinning.Locality
import Pinning.SmallDiffusion

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem constant_residual (a d c : ℝ) (x : Vertex) :
    residual a d (fun _ => c) x=f a c := by
  cases x with
  | junction => dsimp [residual, hub]; ring
  | site j n => cases n <;> dsimp [residual, ray] <;> ring

/-- Convergence of the supplied scalar orbit is derived, not assumed from its
    initial value. Existence and the [0,1] range remain explicit hypotheses. -/
theorem scalar_above_unstable_converges_one {a : ℝ} {q : ℝ → ℝ}
    (ha : 0 < a) (hqa : a < q 0)
    (hc : ContinuousOn q (Set.Ici 0))
    (hODE : ∀ t, 0 < t → HasDerivAt q (f a (q t)) t)
    (hr : ∀ t, 0 ≤ t → 0 ≤ q t ∧ q t ≤ 1) :
    Filter.Tendsto q Filter.atTop (nhds 1) := by
  have ha₁ : a ≤ 1 := hqa.le.trans (hr 0 le_rfl).2
  have hstat : ∀ x, 0 ≤ residual a 0 (fun _ => q 0) x := by
    intro x
    rw [constant_residual]
    exact mul_nonneg (mul_nonneg (hr 0 le_rfl).1 (sub_nonneg.mpr (hr 0 le_rfl).2))
      (sub_nonneg.mpr hqa.le)
  have hqODE : ∀ x t, 0 < t → HasDerivAt (fun s => q s)
      (residual a 0 (fun _ => q t) x) t := by
    intro x t ht
    simpa only [constant_residual] using hODE t ht
  have hm := solution_from_subsolution_monotone ha.le ha₁ (le_rfl : (0:ℝ) ≤ 0)
    (fun _ => hc) hqODE (fun _ => hr) hstat
  exact monotone_solution_converges_one ha hqa (le_rfl : (0:ℝ) ≤ 0)
    (fun _ => hr) (fun _ => le_rfl) hm hqODE .junction

/-- A separate two-limit argument: no exchange of the time and spatial limits.
    Every finite-time ray is bounded by Q, and its scalar limit tends to one. -/
theorem far_field_of_scalar_limits {U : ℝ → ℕ → ℝ} {Q : ℕ → ℝ} {q : ℝ → ℝ}
    (hQ : ∀ n, Q n ≤ 1)
    (hbelow : ∀ t, 0 ≤ t → ∀ n, U t n ≤ Q n)
    (hspace : ∀ t, 0 ≤ t → Filter.Tendsto (U t) Filter.atTop (nhds (q t)))
    (htime : Filter.Tendsto q Filter.atTop (nhds 1)) :
    Filter.Tendsto Q Filter.atTop (nhds 1) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (htime.eventually (eventually_gt_nhds hb))
    let t := max N 0
    have ht : 0 ≤ t := le_max_right _ _
    have hbt : b < q t := hN t (le_max_left _ _)
    filter_upwards [(hspace t ht).eventually (eventually_gt_nhds hbt)] with n hn
    exact hn.trans_le (hbelow t ht n)
  · intro b hb
    exact Filter.Eventually.of_forall (fun n => (hQ n).trans_lt hb)

def smallLower (a : ℝ) : Vertex → ℝ :=
  starProfile 0 (fun _ => (1+a)/2) (fun _ => 0)

/-- The complete lower construction, including all vertices and its range. -/
theorem small_lower_profile {a d : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hd : 0 ≤ d) (hsmall : d ≤ (1-a)^2/4) :
    (∀ x, 0 ≤ smallLower a x ∧ smallLower a x ≤ 1) ∧
    (∀ x, 0 ≤ residual a d (smallLower a) x) := by
  have htheta : 0 ≤ (1+a)/2 ∧ (1+a)/2 ≤ 1 := by constructor <;> linarith
  have hf : 0 ≤ f a ((1+a)/2) :=
    mul_nonneg (mul_nonneg htheta.1 (sub_nonneg.mpr htheta.2))
      (by linarith)
  constructor
  · exact star_range ⟨le_rfl, zero_le_one⟩ (fun _ => htheta) (fun _ => ⟨le_rfl, zero_le_one⟩)
  · intro x
    cases x with
    | junction =>
      simpa [smallLower, starProfile, residual, hub, f] using mul_nonneg hd htheta.1
    | site j n =>
      cases j with
      | incoming =>
        cases n with
        | zero => exact small_lower_first_site ha₀ ha₁ hsmall
        | succ n =>
          convert hf using 1 <;> dsimp [smallLower, starProfile, residual, ray] <;> ring
      | out₁ => cases n <;> simp [smallLower, starProfile, residual, ray, f]
      | out₂ => cases n <;> simp [smallLower, starProfile, residual, ray, f]

/-- Proposition 4.1's stationary connection for the actual lower and upper
    profiles. Only existence/range of the two classical orbits is supplied;
    comparison, monotonicity, stationarity, locality and all end states are proved. -/
theorem small_diffusion_connection_from_orbits {a d : ℝ}
    {u : ℝ → Vertex → ℝ} {q : ℝ → ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (hd : 0 < d)
    (hdright : d ≤ a^2/4) (hdleft : d ≤ (1-a)^2/4)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hini : u 0=smallLower a)
    (hqc : ContinuousOn q (Set.Ici 0))
    (hqODE : ∀ t, 0 < t → HasDerivAt q (f a (q t)) t)
    (hqr : ∀ t, 0 ≤ t → 0 ≤ q t ∧ q t ≤ 1)
    (hqini : q 0=(1+a)/2) :
    ∃ Q : Vertex → ℝ, (∀ x, residual a d Q x=0) ∧ IsConnectionBarrier a d Q := by
  let Upper := starProfile (a/2) (fun _ => 1)
    (fun n => (a/2)*rho ((1-a/2)*(a-a/2)) d^(n+1))
  have hUpper : IsConnectionBarrier a d Upper := small_diffusion_barrier ha₀ ha₁ hd hdright
  obtain ⟨hLr, hL⟩ := small_lower_profile ha₀ ha₁ hd.le hdleft
  have hsub : ∀ x, 0 ≤ residual a d (u 0) x := by simpa only [hini] using hL
  have horder : ∀ x, u 0 x ≤ Upper x := by
    intro x
    rw [hini]
    cases x with
    | junction => change 0 ≤ a/2; linarith
    | site j n =>
      cases j with
      | incoming => change (1+a)/2 ≤ 1; linarith
      | out₁ => exact (hUpper.2.1 (.site .out₁ n)).1
      | out₂ => exact (hUpper.2.1 (.site .out₂ n)).1
  have hmono := solution_from_subsolution_monotone ha₀.le ha₁.le hd.le hc hODE hr hsub
  obtain ⟨Q, hQr, hQstat, hlim⟩ := monotone_solution_stationary_limit hr hmono hODE
  have hhi := solution_below_supersolution ha₀.le ha₁.le hd.le hc hODE hr
    hUpper.2.1 hUpper.1 horder
  have hQhi : ∀ x, Q x ≤ Upper x := by
    intro x
    exact le_of_tendsto (hlim x) (Filter.eventually_atTop.2 ⟨0, fun t ht => hhi x t ht⟩)
  have huQ : ∀ x t, 0 ≤ t → u t x ≤ Q x := by
    intro x t ht
    exact ge_of_tendsto (hlim x) (Filter.eventually_atTop.2
      ⟨t, fun s hs => hmono x ht (ht.trans hs) hs⟩)
  have hqone := scalar_above_unstable_converges_one ha₀
    (by rw [hqini]; linarith) hqc hqODE hqr
  have hspace : ∀ t, 0 ≤ t → Filter.Tendsto (fun n => u t (.site .incoming n))
      Filter.atTop (nhds (q t)) := by
    intro t ht
    apply ray_scalar_far_field ha₀.le ha₁.le hd.le ht
      (fun x => (hc x).mono (fun _ hs => hs.1)) (hqc.mono (fun _ hs => hs.1))
      (fun x s hs => hODE x s hs.1) (fun s hs => hqODE s hs.1)
      (fun x s hs => hr x s hs.1) (fun s hs => hqr s hs.1) .incoming
      (fun n => by simp [hini, smallLower, starProfile, hqini]) t ⟨ht,le_rfl⟩
  refine ⟨Q, hQstat, (fun x => (hQstat x).le), hQr, ?_, ?_, ?_⟩
  · exact far_field_of_scalar_limits (fun n => (hQr (.site .incoming n)).2)
      (fun t ht n => huQ (.site .incoming n) t ht) hspace hqone
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper.2.2.2.1
      (fun n => (hQr (.site .out₁ n)).1) (fun n => hQhi (.site .out₁ n))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper.2.2.2.2
      (fun n => (hQr (.site .out₂ n)).1) (fun n => hQhi (.site .out₂ n))

end
end Pinning.Lattice
