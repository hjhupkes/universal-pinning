import Pinning.EvolutionApplications

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem stationary_zero_site_neighbours {a d : ℝ} {U : Vertex → ℝ}
    (hd : 0 < d) (hr : ∀ x, 0 ≤ U x)
    (hs : ∀ x, residual a d U x = 0) (j : Arm) (n : ℕ)
    (hz : U (.site j n) = 0) :
    (match n with | 0 => U .junction = 0 | k+1 => U (.site j k) = 0) ∧
      U (.site j (n+1)) = 0 := by
  have h := hs (.site j n)
  cases n with
  | zero =>
    simp only [residual, ray, hz, f, mul_zero, zero_mul, sub_zero, zero_sub] at h
    have hp := hr .junction
    have hn := hr (.site j 1)
    constructor <;> nlinarith
  | succ n =>
    simp only [residual, ray, hz, f, mul_zero, zero_mul, sub_zero, zero_sub] at h
    have hp := hr (.site j n)
    have hn := hr (.site j (n+2))
    constructor <;> nlinarith

theorem stationary_zero_spreads {a d : ℝ} {U : Vertex → ℝ}
    (hd : 0 < d) (hr : ∀ x, 0 ≤ U x)
    (hs : ∀ x, residual a d U x = 0) {x : Vertex} (hz : U x = 0) :
    ∀ y, U y = 0 := by
  have hdown : ∀ n j, U (.site j n) = 0 → U .junction = 0 := by
    intro n
    induction n with
    | zero => intro j h; exact (stationary_zero_site_neighbours hd hr hs j 0 h).1
    | succ n ih => intro j h; exact ih j (stationary_zero_site_neighbours hd hr hs j (n+1) h).1
  have hhub : U .junction = 0 := by
    cases x with
    | junction => exact hz
    | site j n => exact hdown n j hz
  have hfirst : ∀ j, U (.site j 0) = 0 := by
    have h := hs .junction
    simp only [residual, hub, hhub, f, mul_zero, zero_mul, sub_zero] at h
    have hI := hr (.site .incoming 0)
    have h1 := hr (.site .out₁ 0)
    have h2 := hr (.site .out₂ 0)
    intro j
    cases j <;> nlinarith
  intro y
  cases y with
  | junction => exact hhub
  | site j n =>
    induction n with
    | zero => exact hfirst j
    | succ n ih => exact (stationary_zero_site_neighbours hd hr hs j n ih).2

theorem stationary_nontrivial_positive {a d : ℝ} {U : Vertex → ℝ}
    (hd : 0 < d) (hr : ∀ x, 0 ≤ U x)
    (hs : ∀ x, residual a d U x = 0) (hne : ∃ y, 0 < U y) :
    ∀ x, 0 < U x := by
  intro x
  by_contra h
  have hz : U x = 0 := le_antisymm (le_of_not_gt h) (hr x)
  obtain ⟨y,hy⟩ := hne
  rw [stationary_zero_spreads hd hr hs hz y] at hy
  exact (lt_irrefl (0:ℝ)) hy

theorem stationary_nonconstant_strict {a d : ℝ} {U : Vertex → ℝ}
    (hd : 0 < d) (hr : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hs : ∀ x, residual a d U x = 0)
    (hpos : ∃ y, 0 < U y) (hlt : ∃ y, U y < 1) :
    ∀ x, 0 < U x ∧ U x < 1 := by
  have hp := stationary_nontrivial_positive hd (fun x => (hr x).1) hs hpos
  let V : Vertex → ℝ := fun x => 1-U x
  have hVs : ∀ x, residual (1-a) d V x = 0 := by
    intro x
    dsimp [V]
    rw [residual_reflection]
    have he : 1-(1-a)=a := by ring
    rw [he,hs x,neg_zero]
  have hVp : ∃ y, 0 < V y := by
    obtain ⟨y,hy⟩ := hlt
    exact ⟨y,by dsimp [V]; linarith⟩
  have hV := stationary_nontrivial_positive hd (fun x => sub_nonneg.mpr (hr x).2) hVs hVp
  intro x
  exact ⟨hp x,by have h := hV x; change 0 < 1-U x at h; linarith⟩

theorem stationary_connection_strict {a d : ℝ} {U : Vertex → ℝ}
    (hd : 0 < d) (hs : ∀ x, residual a d U x = 0)
    (hU : IsConnectionBarrier a d U) : ∀ x, 0 < U x ∧ U x < 1 := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (hU.2.2.1.eventually (eventually_gt_nhds (by norm_num : (1/2:ℝ)<1)))
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp
    (hU.2.2.2.1.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)))
  exact stationary_nonconstant_strict hd hU.2.1 hs
    ⟨.site .incoming N,by linarith [hN N le_rfl]⟩
    ⟨.site .out₁ M,by linarith [hM M le_rfl]⟩

theorem stationary_connection_lower_blocking {a d : ℝ} {u : ℝ → Vertex → ℝ}
    {U : Vertex → ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hs : ∀ x, residual a d U x = 0) (hU : IsConnectionBarrier a d U)
    (hi : ∀ x, U x ≤ u 0 x) :
    (∀ x t, 0 ≤ t → U x ≤ u t x) ∧
      Filter.Tendsto (tailEnvelope (fun t x => 1-u t x) .incoming) Filter.atTop (nhds 0) := by
  have hlo := solution_above_subsolution ha.1 ha.2 hd hc hODE hr hU.2.1
    (fun x => (hs x).ge) hi
  refine ⟨hlo,tailEnvelope_tendsto_zero (U:=fun x => 1-U x) ?_ ?_ ?_⟩
  · intro x t ht; constructor <;> linarith [(hr x t ht).1,(hr x t ht).2]
  · intro x t ht; exact sub_le_sub_left (hlo x t ht) 1
  · have hconst : Filter.Tendsto (fun _ : ℕ => (1:ℝ)) Filter.atTop (nhds 1) :=
      tendsto_const_nhds
    simpa using hconst.sub hU.2.2.1

end
end Pinning.Lattice
