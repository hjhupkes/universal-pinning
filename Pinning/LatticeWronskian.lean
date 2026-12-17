import Pinning.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def linearizedLine (a d : ℝ) (s x : ℤ → ℝ) (k : ℤ) : ℝ :=
  d*(x (k-1)-2*x k+x (k+1))+f' a (s k)*x k

def latticeWronskian (x y : ℤ → ℝ) (k : ℤ) : ℝ :=
  x k*y (k+1)-x (k+1)*y k

theorem linearized_wronskian_step {a d : ℝ} {s x y : ℤ → ℝ}
    (hd : d ≠ 0) (hx : ∀ k, linearizedLine a d s x k=0)
    (hy : ∀ k, linearizedLine a d s y k=0) (k : ℤ) :
    latticeWronskian x y (k+1)=latticeWronskian x y k := by
  have h : d*(latticeWronskian x y (k+1)-latticeWronskian x y k)=0 := by
    have hx' := hx (k+1)
    have hy' := hy (k+1)
    simp only [linearizedLine,show k+1-1=k by omega] at hx' hy'
    dsimp [latticeWronskian]
    linear_combination x (k+1)*hy'-y (k+1)*hx'
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)

theorem linearized_wronskian_constant {a d : ℝ} {s x y : ℤ → ℝ}
    (hd : d ≠ 0) (hx : ∀ k, linearizedLine a d s x k=0)
    (hy : ∀ k, linearizedLine a d s y k=0) (k : ℤ) :
    latticeWronskian x y k=latticeWronskian x y 0 := by
  have he := linearized_wronskian_step hd hx hy
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => exact (he k).trans ih
  | pred k ih =>
    have h := he (-(k:ℤ)-1)
    simp only [sub_add_cancel] at h
    exact h.symm.trans ih

theorem real_l2_sequence_tendsto_zero {x : ℤ → ℝ} (hx : Memℓp x 2) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  have hs : Summable (fun k => (x k)^2) := by
    have h := hx.summable (by norm_num : 0 < (2:ENNReal).toReal)
    simpa [Real.norm_eq_abs,Real.rpow_two,ENNReal.toReal_ofNat] using h
  have hl := hs.tendsto_cofinite_zero.mono_left Filter.atTop_le_cofinite
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (hl.eventually (eventually_lt_nhds (sq_pos_of_pos heps)))
  refine ⟨N,fun k hk => ?_⟩
  rw [Real.dist_eq,sub_zero]
  have h := hN k hk
  exact (sq_lt_sq₀ (abs_nonneg (x k)) heps.le).mp (by simpa using h)

theorem decaying_linearized_wronskian_zero {a d : ℝ} {s x y : ℤ → ℝ}
    (hd : d ≠ 0) (hx : ∀ k, linearizedLine a d s x k=0)
    (hy : ∀ k, linearizedLine a d s y k=0)
    (hx0 : Filter.Tendsto x Filter.atTop (nhds 0))
    (hy0 : Filter.Tendsto y Filter.atTop (nhds 0)) :
    ∀ k, latticeWronskian x y k=0 := by
  have hi : Filter.Tendsto (fun k : ℤ => k+1) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    exact Filter.eventually_atTop.mpr ⟨b-1,fun k hk => by omega⟩
  have hl : Filter.Tendsto (latticeWronskian x y) Filter.atTop (nhds 0) := by
    change Filter.Tendsto (fun k => x k*y (k+1)-x (k+1)*y k) Filter.atTop (nhds 0)
    simpa only [Function.comp_def,mul_zero,sub_zero] using
      (hx0.mul (hy0.comp hi)).sub ((hx0.comp hi).mul hy0)
  have he := linearized_wronskian_constant hd hx hy
  have hc : Filter.Tendsto (fun _ : ℤ => latticeWronskian x y 0) Filter.atTop (nhds 0) := by
    have hf : latticeWronskian x y=(fun _ : ℤ => latticeWronskian x y 0) := funext he
    rwa [hf] at hl
  have hz : latticeWronskian x y 0=0 := tendsto_nhds_unique tendsto_const_nhds hc
  intro k
  exact (he k).trans hz

/-- Two consecutive zero coordinates determine the whole two-sided
    solution; no sign or boundedness assumption on the coefficient is used. -/
theorem linearized_zero_pair {a d : ℝ} {s x : ℤ → ℝ} (hd : d ≠ 0)
    (hx : ∀ k, linearizedLine a d s x k=0) (j : ℤ)
    (hj : x j=0) (hj1 : x (j+1)=0) : ∀ k, x k=0 := by
  have hf : ∀ n : ℕ, x (j+(n:ℤ))=0 ∧ x (j+(n:ℤ)+1)=0 := by
    intro n
    induction n with
    | zero => simpa using And.intro hj hj1
    | succ n ih =>
      have h := hx (j+(n:ℤ)+1)
      simp only [linearizedLine,show j+(n:ℤ)+1-1=j+(n:ℤ) by omega,ih.1,ih.2,
        mul_zero,zero_sub,zero_add,neg_zero,add_zero] at h
      have hz := (mul_eq_zero.mp h).resolve_left hd
      constructor
      · convert ih.2 using 1; congr 1; omega
      · convert hz using 1; congr 1; omega
  have hb : ∀ n : ℕ, x (j-(n:ℤ))=0 ∧ x (j-(n:ℤ)+1)=0 := by
    intro n
    induction n with
    | zero => simpa using And.intro hj hj1
    | succ n ih =>
      have h := hx (j-(n:ℤ))
      simp only [linearizedLine,ih.1,ih.2,mul_zero,sub_zero,add_zero] at h
      have hz := (mul_eq_zero.mp h).resolve_left hd
      constructor
      · convert hz using 1; congr 1; omega
      · convert ih.1 using 1; congr 1; omega
  intro k
  by_cases hk : j ≤ k
  · have he : j+((k-j).toNat:ℤ)=k := by omega
    simpa only [he] using (hf (k-j).toNat).1
  · have he : j-((j-k).toNat:ℤ)=k := by omega
    simpa only [he] using (hb (j-k).toNat).1

/-- The actual cubic lattice linearization has at most one independent
    square-summable kernel sequence, for every supplied background profile. -/
theorem l2_linearized_kernel_proportional {a d : ℝ} {s x y : ℤ → ℝ}
    (hd : d ≠ 0) (hx : ∀ k, linearizedLine a d s x k=0)
    (hy : ∀ k, linearizedLine a d s y k=0) (hx2 : Memℓp x 2) (hy2 : Memℓp y 2)
    (hnonzero : ∃ j, x j ≠ 0) : ∃ c : ℝ, ∀ k, y k=c*x k := by
  obtain ⟨j,hj⟩ := hnonzero
  have hw := decaying_linearized_wronskian_zero hd hx hy
    (real_l2_sequence_tendsto_zero hx2) (real_l2_sequence_tendsto_zero hy2)
  let c := y j/x j
  let z : ℤ → ℝ := fun k => y k-c*x k
  have hz : ∀ k, linearizedLine a d s z k=0 := by
    intro k
    dsimp [linearizedLine,z]
    have hx' := hx k
    have hy' := hy k
    dsimp [linearizedLine] at hx' hy'
    linear_combination hy'-c*hx'
  have hz0 : z j=0 := by dsimp [z,c]; field_simp [hj]; ring
  have hz1 : z (j+1)=0 := by
    have h := hw j
    dsimp [latticeWronskian] at h
    dsimp [z,c]
    field_simp [hj]
    nlinarith
  refine ⟨c,fun k => ?_⟩
  have h := linearized_zero_pair hd hz j hz0 hz1 k
  change y k-c*x k=0 at h
  linarith

end
end Pinning.Lattice
