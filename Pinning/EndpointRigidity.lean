import Pinning.StationaryObstruction

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- A lower-bounded concave half-line sequence cannot have a negative
    forward increment. The argument uses all ray sites, without truncation. -/
theorem concave_nat_sequence_monotone {v : ℕ → ℝ}
    (hv : ∀ n, 0 ≤ v n)
    (hc : ∀ n, v (n+2)-v (n+1) ≤ v (n+1)-v n) : Monotone v := by
  have hinc : Antitone (fun n => v (n+1)-v n) :=
    antitone_nat_of_succ_le hc
  apply monotone_nat_of_le_succ
  intro n
  by_contra h
  have hd : 0 < v n-v (n+1) := sub_pos.mpr (lt_of_not_ge h)
  have hlin : ∀ m : ℕ, v (n+m) ≤ v n+(m:ℝ)*(v (n+1)-v n) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hs := hinc (show n ≤ n+m by omega)
      simp only [Nat.cast_add,Nat.cast_one]
      rw [show n+(m+1)=n+m+1 by omega]
      dsimp only at hs
      nlinarith
  obtain ⟨m,hm⟩ := exists_nat_gt (v n/(v n-v (n+1)))
  have hmul : v n < (m:ℝ)*(v n-v (n+1)) := (div_lt_iff₀ hd).mp hm
  have hlo := hv (n+m)
  have hhi := hlin m
  nlinarith

def extendedArm (U : Vertex → ℝ) (j : Arm) : ℕ → ℝ
  | 0 => U .junction
  | n+1 => U (.site j n)

theorem stationary_zero_detuning_arm_monotone {d : ℝ} {U : Vertex → ℝ}
    (hd : 0 < d) (hr : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hs : ∀ x, residual 0 d U x=0) (j : Arm) : Monotone (extendedArm U j) := by
  apply concave_nat_sequence_monotone
  · intro n; cases n <;> exact (hr _).1
  · intro n
    have h := hs (.site j n)
    have hf : 0 ≤ f 0 (U (.site j n)) := by
      unfold f
      exact mul_nonneg (mul_nonneg (hr _).1 (sub_nonneg.mpr (hr _).2))
        (by simpa using (hr (.site j n)).1)
    cases n <;> dsimp [extendedArm,residual,ray] at * <;> nlinarith

/-- At a=0 every [0,1]-valued stationary junction profile is constant
    zero or constant one. No spatial order assumption is needed. -/
theorem stationary_zero_detuning_constant {d : ℝ} {U : Vertex → ℝ}
    (hd : 0 < d) (hr : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hs : ∀ x, residual 0 d U x=0) :
    (∀ x, U x=0) ∨ (∀ x, U x=1) := by
  have hi (j : Arm) : U .junction ≤ U (.site j 0) :=
    stationary_zero_detuning_arm_monotone hd hr hs j (show 0 ≤ 1 by omega)
  have hf : 0 ≤ f 0 (U .junction) := by
    unfold f
    exact mul_nonneg (mul_nonneg (hr _).1 (sub_nonneg.mpr (hr _).2))
      (by simpa using (hr Vertex.junction).1)
  have hh := hs .junction
  have hdiff := mul_nonneg hd.le
    (show 0 ≤ U (.site .incoming 0)+U (.site .out₁ 0)+U (.site .out₂ 0)-3*U .junction
      by linarith [hi .incoming,hi .out₁,hi .out₂])
  have hfzero : f 0 (U .junction)=0 := by dsimp [residual,hub] at hh; linarith
  have hu : U .junction=0 ∨ U .junction=1 := by
    simp only [f,sub_zero,mul_eq_zero] at hfzero
    rcases hfzero with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  rcases hu with hzero | hone
  · exact Or.inl (stationary_zero_spreads hd (fun x => (hr x).1) hs hzero)
  · right
    have hVs : ∀ x, residual 1 d (fun y => 1-U y) x=0 := by
      intro x
      rw [residual_reflection]
      norm_num
      exact hs x
    have hV := stationary_zero_spreads hd
      (U:=fun x => 1-U x) (fun x => sub_nonneg.mpr (hr x).2) hVs
      (show 1-U .junction=0 by rw [hone]; ring)
    intro x
    have hx := hV x
    linarith

theorem stationary_one_detuning_constant {d : ℝ} {U : Vertex → ℝ}
    (hd : 0 < d) (hr : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hs : ∀ x, residual 1 d U x=0) :
    (∀ x, U x=0) ∨ (∀ x, U x=1) := by
  have hVs : ∀ x, residual 0 d (fun y => 1-U y) x=0 := by
    intro x
    rw [residual_reflection]
    norm_num
    exact hs x
  have hVr : ∀ x, 0 ≤ 1-U x ∧ 1-U x ≤ 1 := by
    intro x; constructor <;> linarith [(hr x).1,(hr x).2]
  rcases stationary_zero_detuning_constant hd hVr hVs with h | h
  · right; intro x; have hx := h x; linarith
  · left; intro x; have hx := h x; linarith

theorem no_stationary_endpoint_connections {d : ℝ} (hd : 0 < d) :
    ¬ HasStationaryConnection 0 d ∧ ¬ HasStationaryConnection 1 d := by
  have hnonconstant {a : ℝ} {W : Vertex → ℝ} (hW : IsStationaryConnection a d W) :
      ¬ ((∀ x, W x=0) ∨ (∀ x, W x=1)) := by
    intro h
    have hstrict := stationary_connection_strict hd hW.1 hW.2 .junction
    rcases h with h | h
    · linarith [h .junction]
    · linarith [h .junction]
  constructor
  · rintro ⟨W,hW⟩
    exact hnonconstant hW (stationary_zero_detuning_constant hd hW.2.2.1 hW.1)
  · rintro ⟨W,hW⟩
    exact hnonconstant hW (stationary_one_detuning_constant hd hW.2.2.1 hW.1)

def lineResidual (a d : ℝ) (U : ℤ → ℝ) (k : ℤ) : ℝ :=
  ray a d (U (k-1)) (U k) (U (k+1))

theorem concave_int_sequence_constant {v : ℤ → ℝ}
    (hv : ∀ k, 0 ≤ v k) (hc : ∀ k, v (k+1)-v k ≤ v k-v (k-1)) :
    ∀ k, v k=v 0 := by
  have hf (k : ℤ) : v k ≤ v (k+1) := by
    have hm := concave_nat_sequence_monotone (v:=fun n => v (k+(n:ℤ)))
      (fun n => hv _) (fun n => by
        convert hc (k+(n:ℤ)+1) using 1 <;> congr 2 <;> omega)
    simpa using hm (show (0:ℕ) ≤ 1 by omega)
  have hb (k : ℤ) : v k ≤ v (k-1) := by
    have hm := concave_nat_sequence_monotone (v:=fun n => v (k-(n:ℤ)))
      (fun n => hv _) (fun n => by
        have hh := hc (k-(n:ℤ)-1)
        have he1 : k-(n:ℤ)-1+1=k-(n:ℤ) := by omega
        have he2 : k-(n:ℤ)-1-1=k-((n+2:ℕ):ℤ) := by omega
        rw [he1,he2] at hh
        have he3 : k-((n+1:ℕ):ℤ)=k-(n:ℤ)-1 := by omega
        rw [he3]
        linarith)
    simpa using hm (show (0:ℕ) ≤ 1 by omega)
  have he (k : ℤ) : v (k+1)=v k := by
    have hh := hb (k+1)
    simp only [add_sub_cancel_right] at hh
    exact le_antisymm hh (hf k)
  intro k
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => exact (he k).trans ih
  | pred k ih =>
    have hh := he (-(k:ℤ)-1)
    simp only [sub_add_cancel] at hh
    convert hh.symm.trans ih using 1

theorem stationary_line_zero_detuning_constant {d : ℝ} {U : ℤ → ℝ}
    (hd : 0 < d) (hr : ∀ k, 0 ≤ U k ∧ U k ≤ 1)
    (hs : ∀ k, lineResidual 0 d U k=0) :
    (∀ k, U k=0) ∨ (∀ k, U k=1) := by
  have he : ∀ k, U k=U 0 := by
    apply concave_int_sequence_constant (fun k => (hr k).1)
    intro k
    have h := hs k
    have hf : 0 ≤ f 0 (U k) := by
      unfold f
      exact mul_nonneg (mul_nonneg (hr k).1 (sub_nonneg.mpr (hr k).2))
        (by simpa using (hr k).1)
    dsimp [lineResidual,ray] at h
    nlinarith
  have hf := hs 0
  simp only [lineResidual,ray,he] at hf
  have hz : f 0 (U 0)=0 := by linarith
  simp only [f,sub_zero,mul_eq_zero] at hz
  rcases hz with (h | h) | h
  · exact Or.inl (fun k => (he k).trans h)
  · exact Or.inr (fun k => by rw [he k]; linarith)
  · exact Or.inl (fun k => (he k).trans h)

theorem stationary_line_one_detuning_constant {d : ℝ} {U : ℤ → ℝ}
    (hd : 0 < d) (hr : ∀ k, 0 ≤ U k ∧ U k ≤ 1)
    (hs : ∀ k, lineResidual 1 d U k=0) :
    (∀ k, U k=0) ∨ (∀ k, U k=1) := by
  have hVs : ∀ k, lineResidual 0 d (fun j => 1-U j) k=0 := by
    intro k
    dsimp [lineResidual]
    rw [ray_reflection]
    norm_num
    exact hs k
  have hVr : ∀ k, 0 ≤ 1-U k ∧ 1-U k ≤ 1 := by
    intro k; constructor <;> linarith [(hr k).1,(hr k).2]
  rcases stationary_line_zero_detuning_constant hd hVr hVs with h | h
  · right; intro k; have hh := h k; linarith
  · left; intro k; have hh := h k; linarith

end
end Pinning.Lattice
