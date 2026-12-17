import Pinning.Dynamics
import Pinning.Layer

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- The zero state approaches from both outgoing rays. Ray index zero is
    manuscript site one, so N1,N2 correspond to distances N1+1,N2+1. -/
def leftPreparation (N1 N2 : ℕ) : Vertex → ℝ
  | .junction => 1
  | .site .incoming _ => 1
  | .site .out₁ n => if N1≤n then 0 else 1
  | .site .out₂ n => if N2≤n then 0 else 1

/-- The all-diffusion lower junction profile used to obstruct merging invasion.
    The layer is constructed, not assumed; its incoming first site is strictly positive. -/
theorem exists_left_lower_profile {a d : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1/2) (hd : 0 < d) :
    ∃ L : Vertex → ℝ, (∀ x, 0 ≤ residual a d L x) ∧
      (∀ x, 0 ≤ L x ∧ L x ≤ 1) ∧ L .junction=0 ∧
      (∀ n, L (.site .out₁ n)=0 ∧ L (.site .out₂ n)=0) ∧
      0 < L (.site .incoming 0) ∧
      Filter.Tendsto (fun n => L (.site .incoming n)) Filter.atTop (nhds 1) := by
  let beta := (a+1/2)/2
  have hb₀ : 0 < beta := by dsimp [beta]; linarith
  have hb₁ : beta < 1/2 := by dsimp [beta]; linarith
  have hab : a ≤ beta := by dsimp [beta]; linarith
  obtain ⟨Z,hzero,hstrict,heq,hlim,_⟩ := discrete_halfline_layer hb₀ hb₁ hd
  have hrange : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1 := by
    intro n
    cases n with
    | zero => simp [hzero]
    | succ n => exact ⟨(hstrict n).1.le,(hstrict n).2.le⟩
  obtain ⟨hsub,hr,hI,hO⟩ := halfline_junction_subsolution hab hd.le hzero hrange heq hlim
  exact ⟨_,hsub,hr,rfl,hO,(hstrict 0).1,hI⟩

theorem lower_profile_below_left_preparation {L : Vertex → ℝ}
    (hr : ∀ x, 0 ≤ L x ∧ L x ≤ 1) (hh : L .junction=0)
    (hO : ∀ n, L (.site .out₁ n)=0 ∧ L (.site .out₂ n)=0) (N1 N2 : ℕ) :
    ∀ x, L x ≤ leftPreparation N1 N2 x := by
  intro x
  cases x with
  | junction => simp [hh, leftPreparation]
  | site j n =>
    cases j with
    | incoming => exact (hr _).2
    | out₁ => simp only [leftPreparation, (hO n).1]; split <;> norm_num
    | out₂ => simp only [leftPreparation, (hO n).2]; split <;> norm_num

/-- The complete merging obstruction for supplied classical [0,1]-valued solutions,
    for all diffusion values and both incoming distances. The positive lower bound
    is uniform in time, so invasion of zero at every vertex is impossible. -/
theorem leftward_classical_blocking {a d : ℝ} {u : ℝ → Vertex → ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1/2) (hd : 0 < d)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (N1 N2 : ℕ) (hinit : ∀ x, u 0 x=leftPreparation N1 N2 x) :
    (∃ eta : ℝ, 0 < eta ∧ ∀ t, 0 ≤ t → eta ≤ u t (.site .incoming 0)) ∧
      ¬(∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 0)) := by
  obtain ⟨L,hsub,hLr,hh,hO,hpos,_⟩ := exists_left_lower_profile ha₀ ha₁ hd
  have hi : ∀ x, L x ≤ u 0 x := by
    intro x
    rw [hinit x]
    exact lower_profile_below_left_preparation hLr hh hO N1 N2 x
  have hbound := solution_above_subsolution ha₀.le (by linarith) hd.le hc hODE hr hLr hsub hi
  refine ⟨⟨L (.site .incoming 0),hpos,fun t ht => hbound _ t ht⟩, ?_⟩
  intro hprop
  have hle : L (.site .incoming 0) ≤ 0 := ge_of_tendsto (hprop (.site .incoming 0))
    (Filter.eventually_atTop.2 ⟨0,fun t ht => hbound _ t ht⟩)
  linarith

end
end Pinning.Lattice
