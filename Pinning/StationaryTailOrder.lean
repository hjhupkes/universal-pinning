import Pinning.StationaryLineRange

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- A stationary low-state tail is strictly decreasing. Boundedness
    and strict discrete convexity suffice; no stable-manifold theorem is used. -/
theorem stationary_low_tail_strict_step {a d : ℝ} {u : ℤ → ℝ} {N : ℤ}
    (hd : 0 < d) (hu : ∀ k, 0 < u k ∧ u k < 1)
    (hs : ∀ k, lineResidual a d u k=0) (ht : ∀ k ≥ N, u k < a)
    {k : ℤ} (hk : N ≤ k) : u (k+1) < u k := by
  have hf : ∀ j ≥ N, f a (u j) < 0 := by
    intro j hj
    exact mul_neg_of_pos_of_neg (weight_pos (hu j).1 (hu j).2) (sub_neg.mpr (ht j hj))
  have hm : Monotone (fun n : ℕ => 1-u (k+(n:ℤ))) := by
    apply concave_nat_sequence_monotone
    · intro n; exact (sub_pos.mpr (hu _).2).le
    · intro n
      have heq := hs (k+(n:ℤ)+1)
      have hn : N ≤ k+(n:ℤ)+1 := by omega
      have hsign := hf (k+(n:ℤ)+1) hn
      have hcurv : 0 < u (k+(n:ℤ))-2*u (k+(n:ℤ)+1)+u (k+(n:ℤ)+2) := by
        dsimp [lineResidual,ray] at heq
        rw [show k+(n:ℤ)+1-1=k+(n:ℤ) by omega,
          show k+(n:ℤ)+1+1=k+(n:ℤ)+2 by omega] at heq
        nlinarith
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      rw [show k+((n:ℤ)+2)=k+(n:ℤ)+2 by omega,
        show k+((n:ℤ)+1)=k+(n:ℤ)+1 by omega]
      linarith
  have h01 := hm (show (0:ℕ)≤1 by omega)
  have h12 := hm (show (1:ℕ)≤2 by omega)
  simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero] at h01 h12
  have heq := hs (k+1)
  dsimp [lineResidual,ray] at heq
  rw [show k+1-1=k by omega,show k+1+1=k+2 by omega] at heq
  have hsign := hf (k+1) (by omega)
  by_contra hnot
  have hh : u k ≤ u (k+1) := le_of_not_gt hnot
  nlinarith

theorem line_space_state_reflection (a d : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    lineResidual (1-a) d (fun j => 1-u (-j)) k= -lineResidual a d u (-k) := by
  rw [line_state_reflection]
  congr 1
  dsimp [lineResidual,ray]
  rw [show -(k-1)= -k+1 by omega,show -(k+1)= -k-1 by omega]
  ring

/-- Reflecting both state and space proves the high-state tail statement. -/
theorem stationary_high_tail_strict_step {a d : ℝ} {u : ℤ → ℝ} {N : ℤ}
    (hd : 0 < d) (hu : ∀ k, 0 < u k ∧ u k < 1)
    (hs : ∀ k, lineResidual a d u k=0) (ht : ∀ k ≤ N, a < u k)
    {k : ℤ} (hk : k < N) : u (k+1) < u k := by
  let w : ℤ → ℝ := fun j => 1-u (-j)
  have hw : ∀ j, 0 < w j ∧ w j < 1 := by
    intro j; dsimp [w]; constructor <;> linarith [(hu (-j)).1,(hu (-j)).2]
  have hws : ∀ j, lineResidual (1-a) d w j=0 := by
    intro j; rw [line_space_state_reflection,hs,neg_zero]
  have hwt : ∀ j ≥ -N, w j < 1-a := by
    intro j hj; dsimp [w]; linarith [ht (-j) (by omega)]
  have hh := stationary_low_tail_strict_step hd hw hws hwt
    (k:= -k-1) (by omega)
  dsimp [w] at hh
  rw [show -k-1+1= -k by omega,neg_neg,show -(-k-1)=k+1 by omega] at hh
  linarith

end
end Pinning.Lattice
