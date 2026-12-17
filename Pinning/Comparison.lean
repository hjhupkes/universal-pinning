import Pinning.Graph
import Mathlib.Topology.Order.IsLUB

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem residual_inf_bound {a d m : ℝ} {U : Vertex → ℝ}
    (hd : 0≤d) (hlower : ∀ x, m≤U x) (x : Vertex) :
    -3*d*(U x-m)+f a (U x)≤residual a d U x := by
  cases x with
  | junction =>
    have h := mul_nonneg hd (show 0≤U (.site .incoming 0)+U (.site .out₁ 0)+U (.site .out₂ 0)-3*m by
      linarith [hlower (.site .incoming 0), hlower (.site .out₁ 0), hlower (.site .out₂ 0)])
    dsimp [residual, hub]
    nlinarith
  | site j n =>
    cases n with
    | zero =>
      have h := mul_nonneg hd (show 0≤U .junction+U (.site j 1)+U (.site j 0)-3*m by
        linarith [hlower .junction, hlower (.site j 1), hlower (.site j 0)])
      dsimp [residual, ray]
      nlinarith
    | succ n =>
      have h := mul_nonneg hd (show 0≤U (.site j n)+U (.site j (n+2))+U (.site j (n+1))-3*m by
        linarith [hlower (.site j n), hlower (.site j (n+2)), hlower (.site j (n+1))])
      dsimp [residual, ray]
      nlinarith

/-- The full infinite-graph stationary rigidity argument in the moving-plateau proof. -/
theorem stationary_above_unstable {a d H : ℝ} {U : Vertex → ℝ}
    (ha : 0<a) (haH : a<H) (hd : 0≤d)
    (hrange : ∀ x, H≤U x ∧ U x≤1) (hstationary : ∀ x, residual a d U x=0) :
    ∀ x, U x=1 := by
  let m := sInf (Set.range U)
  have hne : (Set.range U).Nonempty := ⟨U .junction, Set.mem_range_self _⟩
  have hbdd : BddBelow (Set.range U) := ⟨H, by
    rintro _ ⟨x, rfl⟩
    exact (hrange x).1⟩
  have hHm : H≤m := le_csInf hne (by
    rintro _ ⟨x, rfl⟩
    exact (hrange x).1)
  have hmU : ∀ x, m≤U x := fun x => csInf_le hbdd (Set.mem_range_self x)
  obtain ⟨q, _, hq, hmem⟩ := exists_seq_tendsto_sInf hne hbdd
  have hineq : ∀ n : ℕ, f a (q n)-3*d*(q n-m)≤0 := by
    intro n
    obtain ⟨x, hx⟩ := hmem n
    have h := residual_inf_bound (a:=a) hd hmU x
    rw [hstationary x, hx] at h
    linarith
  have hf : Filter.Tendsto (fun n => f a (q n)) Filter.atTop (nhds (f a m)) :=
    ((derivative_f a m).continuousAt.tendsto).comp hq
  have hlim : Filter.Tendsto (fun n => f a (q n)-3*d*(q n-m)) Filter.atTop (nhds (f a m)) := by
    simpa [m] using hf.sub ((hq.sub_const m).const_mul (3*d))
  have hfm : f a m≤0 := le_of_tendsto hlim (Filter.Eventually.of_forall hineq)
  have hmone : 1≤m := by
    by_contra h
    have hp := f_pos (show 0<m by linarith) (lt_of_not_ge h) (show a<m by linarith)
    linarith
  intro x
  exact le_antisymm (hrange x).2 (hmone.trans (hmU x))

end
end Pinning.Lattice
