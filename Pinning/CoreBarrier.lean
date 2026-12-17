import Pinning.Core

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem prefix_tail_range {U T : ℕ → ℝ} {N : ℕ}
    (hprefix : ∀ n, n < N → 0 ≤ U n ∧ U n ≤ 1)
    (htail : ∀ n, U (N+n) = T n) (hrange : ∀ n, 0 ≤ T n ∧ T n ≤ 1) :
    ∀ n, 0 ≤ U n ∧ U n ≤ 1 := by
  intro n
  by_cases hn : n < N
  · exact hprefix n hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
    rw [htail]
    exact hrange k

/-- The complete finite-core corollary: residual, range, and all three limits.
    The free core values and finite residual checks are ordinary hypotheses;
    this theorem does not assert that numerical data satisfy those hypotheses. -/
theorem finite_core_barrier {a d v w C r t : ℝ} {U : Vertex → ℝ} {NI NO : ℕ}
    (ha₀ : 0<a) (ha₁ : a<1) (hv₀ : 0<v) (hv₁ : v<1)
    (hw₀ : 0<w) (hw : w<cap C) (hC₀ : 0<C)
    (hr₀ : 0<r) (hr₁ : r<1) (ht₀ : 0<t) (ht₁ : t<1)
    (hr : d*(r+r⁻¹-2)=a) (ht : d*(t+t⁻¹-2)=1-a)
    (hC : C*(d*(r^2+r⁻¹^2-2)-a)=1+a)
    (hI : ∀ n, U (.site .incoming (NI+n))=high (v*t^n))
    (hO : ∀ n, U (.site .out₁ (NO+n))=low C (w*r^n))
    (hsym : ∀ n, U (.site .out₂ n)=U (.site .out₁ n))
    (hz : 0 ≤ U .junction ∧ U .junction ≤ 1)
    (hIr : ∀ n, n<NI → 0 ≤ U (.site .incoming n) ∧ U (.site .incoming n) ≤ 1)
    (hOr : ∀ n, n<NO → 0 ≤ U (.site .out₁ n) ∧ U (.site .out₁ n) ≤ 1)
    (hh : residual a d U .junction≤0)
    (hIc : ∀ n, n≤NI → residual a d U (.site .incoming n)≤0)
    (hOc : ∀ n, n≤NO → residual a d U (.site .out₁ n)≤0) :
    IsConnectionBarrier a d U := by
  have hIrange : ∀ n, 0 ≤ high (v*t^n) ∧ high (v*t^n) ≤ 1 := by
    intro n
    have hp : 0 < v*t^n := mul_pos hv₀ (pow_pos ht₀ n)
    have hu : v*t^n < 1 := lt_of_le_of_lt
      (mul_le_of_le_one_right hv₀.le (pow_le_one₀ ht₀.le ht₁.le)) hv₁
    dsimp [high]
    constructor <;> linarith
  have hOrange : ∀ n, 0 ≤ low C (w*r^n) ∧ low C (w*r^n) ≤ 1 := by
    intro n
    have hp : 0 < w*r^n := mul_pos hw₀ (pow_pos hr₀ n)
    have hqle : w*r^n ≤ w := mul_le_of_le_one_right hw₀.le (pow_le_one₀ hr₀.le hr₁.le)
    have hadm := cap_admissible hC₀ hp (lt_of_le_of_lt hqle hw)
    exact ⟨hadm.1.le, hadm.2.1.le⟩
  have hIall := prefix_tail_range hIr hI hIrange
  have hOall := prefix_tail_range hOr hO hOrange
  have hIlim := limit_of_exact_tail (U := fun n => U (.site .incoming n))
    (N := NI) hI (high_tail_limit (v := v) ht₀.le ht₁)
  have hOlim := limit_of_exact_tail (U := fun n => U (.site .out₁ n))
    (N := NO) hO (low_tail_limit (w := w) (C := C) hr₀.le hr₁)
  refine ⟨finite_core_supersolution ha₀ ha₁ hv₀ hv₁ hw₀ hw hC₀ hr₀ hr₁ ht₀ ht₁
    hr ht hC hI hO hsym hh hIc hOc, ?_, hIlim, hOlim, ?_⟩
  · intro x
    cases x with
    | junction => exact hz
    | site j n =>
      cases j with
      | incoming => exact hIall n
      | out₁ => exact hOall n
      | out₂ => simpa only [hsym] using hOall n
  · simpa only [hsym] using hOlim

end
end Pinning.Lattice
