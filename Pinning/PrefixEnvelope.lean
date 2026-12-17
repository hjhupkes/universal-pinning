import Pinning.Layer

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def prefixEnvelope (Z : ℕ → ℝ) : ℕ → ℝ
  | 0 => Z 0
  | n+1 => max (prefixEnvelope Z n) (Z (n+1))

theorem prefix_envelope_ge (Z : ℕ → ℝ) (n : ℕ) : Z n ≤ prefixEnvelope Z n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

theorem prefix_envelope_monotone (Z : ℕ → ℝ) : Monotone (prefixEnvelope Z) :=
  monotone_nat_of_le_succ (fun _ => le_max_left _ _)

theorem prefix_envelope_dominates {Z : ℕ → ℝ} {k n : ℕ} (hkn : k ≤ n) :
    Z k ≤ prefixEnvelope Z n :=
  (prefix_envelope_ge Z k).trans (prefix_envelope_monotone Z hkn)

theorem prefix_envelope_bounds {Z : ℕ → ℝ} (hr : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1) :
    ∀ n, 0 ≤ prefixEnvelope Z n ∧ prefixEnvelope Z n ≤ 1 := by
  intro n
  induction n with
  | zero => exact hr 0
  | succ n ih => exact ⟨ih.1.trans (le_max_left _ _),max_le ih.2 (hr (n+1)).2⟩

theorem prefix_envelope_attained (Z : ℕ → ℝ) (n : ℕ) :
    ∃ k ≤ n, prefixEnvelope Z n=Z k := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases h : prefixEnvelope Z n ≤ Z (n+1)
    · exact ⟨n+1,le_rfl,max_eq_right h⟩
    · obtain ⟨k,hk,he⟩ := ih
      exact ⟨k,by omega,(max_eq_left (le_of_not_ge h)).trans he⟩

/-- The running maximum of a positive half-line stationary layer is a
    monotone subsolution on the entire half-line, with the same boundary. -/
theorem prefix_envelope_subsolution {beta d : ℝ} {Z : ℕ → ℝ}
    (hd : 0 ≤ d) (hz : Z 0=0) (hp : ∀ n, 0 < Z (n+1))
    (hs : ∀ n, ray beta d (Z n) (Z (n+1)) (Z (n+2))=0) :
    ∀ n, 0 ≤ ray beta d (prefixEnvelope Z n) (prefixEnvelope Z (n+1))
      (prefixEnvelope Z (n+2)) := by
  intro n
  obtain ⟨k,hkn,hk⟩ := prefix_envelope_attained Z (n+1)
  have hkpos : 0 < k := by
    by_contra h
    have hzero : k=0 := by omega
    have hle := prefix_envelope_ge Z (n+1)
    rw [hk,hzero,hz] at hle
    exact (not_lt_of_ge hle) (hp n)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  have hl : Z j ≤ prefixEnvelope Z n := prefix_envelope_dominates (by omega)
  have hr : Z (j+2) ≤ prefixEnvelope Z (n+2) := prefix_envelope_dominates (by omega)
  have hm := mul_nonneg hd (show 0 ≤ prefixEnvelope Z n-Z j+
    prefixEnvelope Z (n+2)-Z (j+2) by linarith)
  have he := hs j
  rw [hk]
  dsimp [ray] at *
  linarith

end
end Pinning.Lattice
