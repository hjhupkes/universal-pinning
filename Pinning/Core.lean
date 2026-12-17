import Pinning.Tails

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem exact_tail_residual {a d : ℝ} {U : Vertex → ℝ} {j : Arm}
    {N : ℕ} {T : ℕ → ℝ} (hT : ∀ n, U (.site j (N+n))=T n) (n : ℕ) :
    residual a d U (.site j (N+n+1)) = ray a d (T n) (T (n+1)) (T (n+2)) := by
  change ray a d (U (.site j (N+n))) (U (.site j (N+n+1)))
    (U (.site j (N+n+2))) = _
  simpa only [Nat.add_assoc, hT]

theorem finite_core_supersolution {a d v w C r t : ℝ} {U : Vertex → ℝ} {NI NO : ℕ}
    (ha₀ : 0<a) (ha₁ : a<1) (hv₀ : 0<v) (hv₁ : v<1)
    (hw₀ : 0<w) (hw : w<cap C) (hC₀ : 0<C)
    (hr₀ : 0<r) (hr₁ : r<1) (ht₀ : 0<t) (ht₁ : t<1)
    (hr : d*(r+r⁻¹-2)=a) (ht : d*(t+t⁻¹-2)=1-a)
    (hC : C*(d*(r^2+r⁻¹^2-2)-a)=1+a)
    (hI : ∀ n, U (.site .incoming (NI+n))=high (v*t^n))
    (hO : ∀ n, U (.site .out₁ (NO+n))=low C (w*r^n))
    (hsym : ∀ n, U (.site .out₂ n)=U (.site .out₁ n))
    (hh : residual a d U .junction≤0)
    (hIc : ∀ n, n≤NI → residual a d U (.site .incoming n)≤0)
    (hOc : ∀ n, n≤NO → residual a d U (.site .out₁ n)≤0) :
    IsSupersolution a d U := by
  have hIall : ∀ n, residual a d U (.site .incoming n)≤0 := by
    intro n
    by_cases h : n≤NI
    · exact hIc n h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show NI+1≤n by omega)
      have heq : n=NI+k+1 := by omega
      rw [heq, exact_tail_residual hI]
      exact (high_geometric_stencil ha₁ ht₀ ht₁ hv₀ hv₁ ht k).le
  have hOall : ∀ n, residual a d U (.site .out₁ n)≤0 := by
    intro n
    by_cases h : n≤NO
    · exact hOc n h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show NO+1≤n by omega)
      have heq : n=NO+k+1 := by omega
      rw [heq, exact_tail_residual hO]
      exact (low_geometric_stencil ha₀ hr₀ hr₁ hC₀ hw₀ hw hr hC k).le
  intro x
  cases x with
  | junction => exact hh
  | site j n =>
    cases j with
    | incoming => exact hIall n
    | out₁ => exact hOall n
    | out₂ =>
      have heq : residual a d U (.site .out₂ n)=residual a d U (.site .out₁ n) := by
        cases n <;> simp only [residual, hsym]
      rw [heq]
      exact hOall n

theorem limit_of_exact_tail {U T : ℕ → ℝ} {N : ℕ} {L : ℝ}
    (h : ∀ n, U (N+n)=T n) (hT : Filter.Tendsto T Filter.atTop (nhds L)) :
    Filter.Tendsto U Filter.atTop (nhds L) := by
  apply (Filter.tendsto_add_atTop_iff_nat N).mp
  have heq : (fun n => U (n+N))=T := by
    funext n
    rw [Nat.add_comm]
    exact h n
  rw [heq]
  exact hT

theorem core_count (NI NO : ℕ) : 1+(NI+1)+(NO+1)=NI+NO+3 := by omega

theorem high_absorption (v t : ℝ) (n : ℕ) :
    high (v*t^(n+1))=high ((v*t)*t^n) := by unfold high; rw [pow_succ]; ring

theorem low_absorption (w r C : ℝ) (n : ℕ) :
    low C (w*r^(n+1))=low C ((w*r)*r^n) := by unfold low; rw [pow_succ]; ring

end
end Pinning.Lattice
