import Pinning.Tails
import Pinning.Lifting

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- Manuscript preparation with N+1 as its incoming distance (zero-based ray indices). -/
def incomingStep (N : ℕ) : Vertex → ℝ
  | .junction => 0
  | .site .incoming n => if N≤n then 1 else 0
  | .site .out₁ _ => 0
  | .site .out₂ _ => 0

theorem step_domination_from_saturation {U : Vertex → ℝ} {N : ℕ}
    (hrange : ∀ x, 0≤U x) (hsat : ∀ n≥N, U (.site .incoming n)=1) :
    ∀ M≥N, ∀ x, incomingStep M x≤U x := by
  intro M hM x
  cases x with
  | junction => exact hrange _
  | site j n =>
    cases j with
    | out₁ => exact hrange _
    | out₂ => exact hrange _
    | incoming =>
      by_cases h : M≤n
      · simp [incomingStep, h, hsat n (hM.trans h)]
      · simpa only [incomingStep, if_neg h] using hrange (.site .incoming n)

theorem matching_lifted_steps {a ap d z v w : ℝ}
    (ha₀ : 0<a) (ha₁ : a<1) (hd : 0<d) (hap : a<ap) (hap₁ : ap<1)
    (hz₀ : 0<z) (hz₁ : z<1) (hv₀ : 0<v) (hv₁ : v<1)
    (hw₀ : 0<w) (hw : w<cap (tailC a d))
    (hh : hub a d (high v) (low (tailC a d) w) (low (tailC a d) w) z≤0)
    (hi : ray a d z (high v) (high (rho (1-a) d*v))≤0)
    (ho : ray a d z (low (tailC a d) w) (low (tailC a d) (rho a d*w))≤0) :
    ∃ e₀ : ℝ, 0<e₀ ∧ ∀ e : ℝ, 0<e → e≤e₀ →
      ∃ V : Vertex → ℝ, IsSupersolution ap d V ∧ (∀ x, 0≤V x ∧ V x≤1) ∧
        (∃ N : ℕ, ∀ M≥N, ∀ x, incomingStep M x≤V x) ∧
        Filter.Tendsto (fun n => V (.site .out₁ n)) Filter.atTop (nhds e) ∧
        Filter.Tendsto (fun n => V (.site .out₂ n)) Filter.atTop (nhds e) := by
  have hB := matching_barrier ha₀ ha₁ hd hz₀ hz₁ hv₀ hv₁ hw₀ hw hh hi ho
  obtain ⟨e₀, he₀, h⟩ := lifting_lemma ha₀ hap hap₁ hd hB
  refine ⟨e₀, he₀, ?_⟩
  intro e he hemax
  obtain ⟨hsuper, hrange, ⟨N, hsat⟩, hO₁, hO₂⟩ := h e he hemax
  refine ⟨_, hsuper, hrange, ⟨N, ?_⟩, hO₁, hO₂⟩
  exact step_domination_from_saturation (fun x => (hrange x).1) hsat

end
end Pinning.Lattice
