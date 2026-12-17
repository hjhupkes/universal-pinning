import Pinning.GlobalEvolution
import Pinning.FarField
import Pinning.ShiftedLayer
import Pinning.LeftBlocking
import Pinning.UniformBlocking

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem global_orbit_unique {a d : ℝ} {u v : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (huc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hvc : ∀ x, ContinuousOn (fun t => v t x) (Set.Ici 0))
    (huODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hvODE : ∀ x t, 0 < t → HasDerivAt (fun s => v s x) (residual a d (v t) x) t)
    (hur : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hvr : ∀ x t, 0 ≤ t → 0 ≤ v t x ∧ v t x ≤ 1)
    (hini : u 0=v 0) : ∀ x t, 0 ≤ t → u t x=v t x := by
  have hle := global_solution_comparison ha.1 ha.2 hd huc hvc huODE hvODE hur hvr
    (fun x => by rw [hini])
  have hge := global_solution_comparison ha.1 ha.2 hd hvc huc hvODE huODE hvr hur
    (fun x => by rw [hini])
  exact fun x t ht => le_antisymm (hle x t ht) (hge x t ht)

theorem exists_global_scalar_orbit {a θ : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hθ : 0 ≤ θ ∧ θ ≤ 1) :
    ∃ q : ℝ → ℝ, q 0=θ ∧ ContinuousOn q (Set.Ici 0) ∧
      (∀ t, 0 ≤ t → 0 ≤ q t ∧ q t ≤ 1) ∧
      (∀ t, 0 < t → HasDerivAt q (f a (q t)) t) := by
  obtain ⟨u, hini, hc, hr, hODE⟩ := exists_global_junction_orbit ha (le_rfl : (0:ℝ) ≤ 0)
    (U := fun _ => θ) (fun _ => hθ)
  refine ⟨fun t => u t .junction, congrFun hini .junction, hc .junction, hr .junction, ?_⟩
  intro t ht
  simpa [residual, hub] using hODE .junction t ht

/-- The full stationary-existence clause of Proposition 4.1, without imported
    solution orbits or invariant-range assumptions. -/
theorem small_diffusion_stationary_connection {a d : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (hd : 0 < d)
    (hdright : d ≤ a^2/4) (hdleft : d ≤ (1-a)^2/4) :
    ∃ Q : Vertex → ℝ, (∀ x, residual a d Q x=0) ∧ IsConnectionBarrier a d Q := by
  have ha : 0 ≤ a ∧ a ≤ 1 := ⟨ha₀.le,ha₁.le⟩
  obtain ⟨hLr, _⟩ := small_lower_profile ha₀ ha₁ hd.le hdleft
  obtain ⟨u, hui, huc, hur, huODE⟩ := exists_global_junction_orbit ha hd.le hLr
  obtain ⟨q, hqi, hqc, hqr, hqODE⟩ := exists_global_scalar_orbit ha
    (θ := (1+a)/2) (by constructor <;> linarith)
  exact small_diffusion_connection_from_orbits ha₀ ha₁ hd hdright hdleft
    huc huODE hur hui hqc hqODE hqr hqi

/-- Ordered stationary lower and upper profiles give an actual stationary
    connection; no trajectory or evolution existence is assumed. -/
theorem ordered_barriers_stationary_connection {a d : ℝ} {L U : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (hLr : ∀ x, 0 ≤ L x ∧ L x ≤ 1) (hL : ∀ x, 0 ≤ residual a d L x)
    (hU : IsConnectionBarrier a d U) (horder : ∀ x, L x ≤ U x)
    (hI : Filter.Tendsto (fun n => L (.site .incoming n)) Filter.atTop (nhds 1)) :
    ∃ Q : Vertex → ℝ, (∀ x, residual a d Q x=0) ∧
      (∀ x, L x ≤ Q x ∧ Q x ≤ U x) ∧ IsConnectionBarrier a d Q := by
  obtain ⟨u, hui, hc, hr, hODE⟩ := exists_global_junction_orbit ha hd hLr
  have hsub : ∀ x, 0 ≤ residual a d (u 0) x := by simpa only [hui] using hL
  have hi : ∀ x, u 0 x ≤ U x := by simpa only [hui] using horder
  have hI' : Filter.Tendsto (fun n => u 0 (.site .incoming n)) Filter.atTop (nhds 1) := by
    simpa only [hui] using hI
  simpa only [hui] using stationary_connection_from_orbit ha.1 ha.2 hd hc hODE hr hsub hU hi hI'

theorem ordered_layer_stationary_connection {a beta d C tau : ℝ} {U : Vertex → ℝ}
    (ha : 0 ≤ a) (hb₀ : 0 < beta) (hb₁ : beta < 1/2) (hd : 0 < d) (hab : a ≤ beta)
    (hU : IsConnectionBarrier a d U) (htau : 0 ≤ tau)
    (htr : tau ≤ rho (1-beta) d)
    (hupper : ∀ n, 1-U (.site .incoming n) ≤ C*tau^n) :
    ∃ Q : Vertex → ℝ, (∀ x, residual a d Q x=0) ∧ IsConnectionBarrier a d Q := by
  obtain ⟨L, hsub, hLr, horder, hI, _⟩ :=
    exists_ordered_junction_layer hb₀ hb₁ hd hab hU htau htr hupper
  obtain ⟨Q, hstat, _, hQ⟩ := ordered_barriers_stationary_connection
    ⟨ha,by linarith⟩ hd.le hLr hsub hU horder hI
  exact ⟨Q,hstat,hQ⟩

/-- Existence and the all-diffusion obstruction for the actual merging
    preparation. Uniqueness above identifies the constructed orbit with any
    [0,1]-valued classical solution with this preparation. -/
theorem left_preparation_has_blocked_orbit {a d : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1/2) (hd : 0 < d) (N1 N2 : ℕ) :
    ∃ u : ℝ → Vertex → ℝ, u 0=leftPreparation N1 N2 ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∃ eta : ℝ, 0 < eta ∧ ∀ t, 0 ≤ t → eta ≤ u t (.site .incoming 0)) ∧
      ¬(∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 0)) := by
  have hrange : ∀ x, 0 ≤ leftPreparation N1 N2 x ∧ leftPreparation N1 N2 x ≤ 1 := by
    intro x
    cases x with
    | junction => norm_num [leftPreparation]
    | site j n =>
      cases j with
      | incoming => norm_num [leftPreparation]
      | out₁ => simp only [leftPreparation]; split <;> norm_num
      | out₂ => simp only [leftPreparation]; split <;> norm_num
  obtain ⟨u, hui, hc, hr, hODE⟩ := exists_global_junction_orbit
    ⟨ha₀.le,by linarith⟩ hd.le hrange
  have hblock := leftward_classical_blocking ha₀ ha₁ hd hc hODE hr N1 N2 (congrFun hui)
  exact ⟨u,hui,hc,hr,hODE,hblock⟩

/-- The full uniform tail-supremum conclusion for the actual orbit from any
    admissible initial profile below a connection barrier. -/
theorem barrier_has_blocked_orbit {a d : ℝ} {V U : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (hVr : ∀ x, 0 ≤ V x ∧ V x ≤ 1) (hU : IsConnectionBarrier a d U)
    (horder : ∀ x, V x ≤ U x) :
    ∃ u : ℝ → Vertex → ℝ, u 0=V ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x t, 0 ≤ t → u t x ≤ U x) ∧
      Filter.Tendsto (tailEnvelope u .out₁) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (tailEnvelope u .out₂) Filter.atTop (nhds 0) := by
  obtain ⟨u, hui, hc, hr, hODE⟩ := exists_global_junction_orbit ha hd hVr
  have hi : ∀ x, u 0 x ≤ U x := by simpa only [hui] using horder
  exact ⟨u,hui,hc,hr,hODE,classical_uniform_blocking ha.1 ha.2 hd hc hODE hr hU hi⟩

/-- The first assertion of Proposition 4.1 for its exact initial step, including
    domination at the hub and every ray site. -/
theorem small_diffusion_blocks_incoming_step {a d : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (hd : 0 < d) (hsmall : d ≤ a^2/4) :
    ∃ u : ℝ → Vertex → ℝ, u 0=starProfile 0 (fun _ => 1) (fun _ => 0) ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      Filter.Tendsto (tailEnvelope u .out₁) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (tailEnvelope u .out₂) Filter.atTop (nhds 0) := by
  let U := starProfile (a/2) (fun _ => 1)
    (fun n => (a/2)*rho ((1-a/2)*(a-a/2)) d^(n+1))
  have hU : IsConnectionBarrier a d U := small_diffusion_barrier ha₀ ha₁ hd hsmall
  have horder : ∀ x, starProfile 0 (fun _ => 1) (fun _ => 0) x ≤ U x := by
    intro x
    cases x with
    | junction => exact (hU.2.1 .junction).1
    | site j n =>
      cases j with
      | incoming => exact le_rfl
      | out₁ => exact (hU.2.1 (.site .out₁ n)).1
      | out₂ => exact (hU.2.1 (.site .out₂ n)).1
  have hVr := star_range (z := (0:ℝ)) (i := fun _ => 1) (o := fun _ => 0)
    ⟨le_rfl,zero_le_one⟩ (fun _ => ⟨zero_le_one,le_rfl⟩) (fun _ => ⟨le_rfl,zero_le_one⟩)
  obtain ⟨u,hui,hc,hr,hODE,_,h₁,h₂⟩ := barrier_has_blocked_orbit
    ⟨ha₀.le,ha₁.le⟩ hd.le hVr hU horder
  exact ⟨u,hui,hc,hr,hODE,h₁,h₂⟩

end
end Pinning.Lattice
