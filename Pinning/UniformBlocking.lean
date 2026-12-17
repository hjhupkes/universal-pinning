import Pinning.Dynamics

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def tailValues (u : ℝ → Vertex → ℝ) (j : Arm) (N : ℕ) : Set ℝ :=
  {v | ∃ t : ℝ, ∃ n : ℕ, 0 ≤ t ∧ N ≤ n ∧ v=u t (.site j n)}

def tailEnvelope (u : ℝ → Vertex → ℝ) (j : Arm) (N : ℕ) : ℝ :=
  sSup (tailValues u j N)

theorem tailEnvelope_nonneg {u : ℝ → Vertex → ℝ}
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) (j : Arm) (N : ℕ) :
    0 ≤ tailEnvelope u j N := by
  have hb : BddAbove (tailValues u j N) := ⟨1, by
    rintro _ ⟨t,n,ht,_,rfl⟩
    exact (hr _ t ht).2⟩
  exact (hr (.site j N) 0 le_rfl).1.trans
    (le_csSup hb ⟨0,N,le_rfl,le_rfl,rfl⟩)

/-- The exact supremum over all nonnegative times and all sites beyond N tends
    to zero. No finite-time or finite-ray truncation is used. -/
theorem tailEnvelope_tendsto_zero {u : ℝ → Vertex → ℝ} {U : Vertex → ℝ} {j : Arm}
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hupper : ∀ x t, 0 ≤ t → u t x ≤ U x)
    (hlim : Filter.Tendsto (fun n => U (.site j n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (tailEnvelope u j) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (hlim.eventually (eventually_lt_nhds (half_pos heps)))
  refine ⟨N, fun R hR => ?_⟩
  have hne : (tailValues u j R).Nonempty := ⟨u 0 (.site j R),0,R,le_rfl,le_rfl,rfl⟩
  have hsup : tailEnvelope u j R ≤ eps/2 := csSup_le hne (by
    rintro _ ⟨t,n,ht,hn,rfl⟩
    exact (hupper _ t ht).trans (hN n (hR.trans hn)).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailEnvelope_nonneg hr j R)]
  linarith

/-- The manuscript's uniform-in-time outgoing blocking conclusion for every
    supplied classical [0,1]-valued solution initially below the actual barrier. -/
theorem classical_uniform_blocking {a d : ℝ} {u : ℝ → Vertex → ℝ} {U : Vertex → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hU : IsConnectionBarrier a d U) (hinit : ∀ x, u 0 x ≤ U x) :
    (∀ x t, 0 ≤ t → u t x ≤ U x) ∧
      Filter.Tendsto (tailEnvelope u .out₁) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (tailEnvelope u .out₂) Filter.atTop (nhds 0) := by
  have hbound := solution_below_supersolution ha₀ ha₁ hd hc hODE hr hU.2.1 hU.1 hinit
  exact ⟨hbound, tailEnvelope_tendsto_zero hr hbound hU.2.2.2.1,
    tailEnvelope_tendsto_zero hr hbound hU.2.2.2.2⟩

end
end Pinning.Lattice
