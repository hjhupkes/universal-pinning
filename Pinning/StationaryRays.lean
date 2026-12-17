import Pinning.EndpointRigidity

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem stationary_ray_limit_root {a d ell : ℝ} {v : ℕ → ℝ}
    (hs : ∀ n, ray a d (v n) (v (n+1)) (v (n+2))=0)
    (hl : Filter.Tendsto v Filter.atTop (nhds ell)) : f a ell=0 := by
  have h1 := hl.comp (Filter.tendsto_add_atTop_nat 1)
  have h2 := hl.comp (Filter.tendsto_add_atTop_nat 2)
  have hf := (derivative_f a ell).continuousAt.tendsto.comp h1
  have hr : Filter.Tendsto (fun n => ray a d (v n) (v (n+1)) (v (n+2)))
      Filter.atTop (nhds (f a ell)) := by
    simpa only [ray,Function.comp_def,show ell-2*ell+ell=0 by ring,mul_zero,zero_add] using
      (((hl.sub (h1.const_mul 2)).add h2).const_mul d).add hf
  have hz : Filter.Tendsto (fun n => ray a d (v n) (v (n+1)) (v (n+2)))
      Filter.atTop (nhds (0:ℝ)) := by
    simpa only [hs] using (tendsto_const_nhds :
      Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0))
  exact tendsto_nhds_unique hr hz

theorem monotone_stationary_ray_end {a d : ℝ} {v : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (hm : Monotone v)
    (hs : ∀ n, ray a d (v n) (v (n+1)) (v (n+2))=0) :
    ∃ ell : ℝ, 0 ≤ ell ∧ ell ≤ 1 ∧ (∀ n, v n ≤ ell) ∧ f a ell=0 ∧
      Filter.Tendsto v Filter.atTop (nhds ell) := by
  have hb : BddAbove (Set.range v) := ⟨1,by rintro _ ⟨n,rfl⟩; exact (hr n).2⟩
  have hl := tendsto_atTop_ciSup hm hb
  exact ⟨_,ge_of_tendsto hl (Filter.Eventually.of_forall (fun n => (hr n).1)),
    le_of_tendsto hl (Filter.Eventually.of_forall (fun n => (hr n).2)),
    fun n => le_ciSup hb n,stationary_ray_limit_root hs hl,hl⟩

theorem antitone_stationary_ray_end {a d : ℝ} {v : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (hm : Antitone v)
    (hs : ∀ n, ray a d (v n) (v (n+1)) (v (n+2))=0) :
    ∃ ell : ℝ, 0 ≤ ell ∧ ell ≤ 1 ∧ (∀ n, ell ≤ v n) ∧ f a ell=0 ∧
      Filter.Tendsto v Filter.atTop (nhds ell) := by
  have hb : BddBelow (Set.range v) := ⟨0,by rintro _ ⟨n,rfl⟩; exact (hr n).1⟩
  have hl := tendsto_atTop_ciInf hm hb
  exact ⟨_,ge_of_tendsto hl (Filter.Eventually.of_forall (fun n => (hr n).1)),
    le_of_tendsto hl (Filter.Eventually.of_forall (fun n => (hr n).2)),
    fun n => ciInf_le hb n,stationary_ray_limit_root hs hl,hl⟩

theorem increasing_ray_below_unstable_constant {a d : ℝ} {v : ℕ → ℝ}
    (hd : 0 < d) (hr : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (hm : Monotone v)
    (ha : ∀ n, v n ≤ a) (hs : ∀ n, ray a d (v n) (v (n+1)) (v (n+2))=0) :
    ∀ n, v n=v 0 := by
  have hcomp : Monotone (fun n => 1-v n) := by
    apply concave_nat_sequence_monotone (fun n => sub_nonneg.mpr (hr n).2)
    intro n
    have hf : f a (v (n+1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hr (n+1)).1 (sub_nonneg.mpr (hr (n+1)).2)) (sub_nonpos.mpr (ha (n+1)))
    have h := hs n
    dsimp [ray] at h
    nlinarith
  intro n
  have h1 := hm (show 0 ≤ n by omega)
  have h2 := hcomp (show 0 ≤ n by omega)
  linarith

theorem decreasing_ray_above_unstable_constant {a d : ℝ} {v : ℕ → ℝ}
    (hd : 0 < d) (hr : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (hm : Antitone v)
    (ha : ∀ n, a ≤ v n) (hs : ∀ n, ray a d (v n) (v (n+1)) (v (n+2))=0) :
    ∀ n, v n=v 0 := by
  have hinc : Monotone v := by
    apply concave_nat_sequence_monotone (fun n => (hr n).1)
    intro n
    have hf : 0 ≤ f a (v (n+1)) :=
      mul_nonneg (mul_nonneg (hr (n+1)).1 (sub_nonneg.mpr (hr (n+1)).2))
        (sub_nonneg.mpr (ha (n+1)))
    have h := hs n
    dsimp [ray] at h
    nlinarith
  intro n
  exact le_antisymm (hm (show 0 ≤ n by omega)) (hinc (show 0 ≤ n by omega))

theorem stationary_ray_constant_of_first_two {a d r : ℝ} {v : ℕ → ℝ}
    (hd : 0 < d) (hf : f a r=0)
    (hs : ∀ n, ray a d (v n) (v (n+1)) (v (n+2))=0)
    (h0 : v 0=r) (h1 : v 1=r) : ∀ n, v n=r := by
  have hp : ∀ n, v n=r ∧ v (n+1)=r := by
    intro n
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have h := hs n
      rw [ih.1,ih.2] at h
      dsimp [ray] at h
      rw [hf] at h
      nlinarith
  exact fun n => (hp n).1

/-- One weighted hub covers both the symmetric junction (m=2) and
    the ordinary integer lattice (m=1). -/
theorem stationary_monotone_fork_classification {a d m : ℝ} {v w : ℕ → ℝ}
    (hd : 0 < d) (hm : 0 < m)
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1)
    (hvm : Monotone v) (hwm : Antitone w) (h0 : v 0=w 0)
    (hvs : ∀ n, ray a d (v n) (v (n+1)) (v (n+2))=0)
    (hws : ∀ n, ray a d (w n) (w (n+1)) (w (n+2))=0)
    (hh : d*(v 1+m*w 1-(1+m)*v 0)+f a (v 0)=0) :
    (∃ r : ℝ, ∀ n, v n=r ∧ w n=r) ∨
      (Filter.Tendsto v Filter.atTop (nhds 1) ∧ Filter.Tendsto w Filter.atTop (nhds 0)) := by
  obtain ⟨li,_,_,hvi,hfi,hli⟩ := monotone_stationary_ray_end hv hvm hvs
  obtain ⟨lo,_,_,hwo,hfo,hlo⟩ := antitone_stationary_ray_end hw hwm hws
  have roots (r : ℝ) (h : f a r=0) : r=0 ∨ r=1 ∨ r=a := by
    simp only [f,mul_eq_zero,sub_eq_zero] at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr h)
  have hvc : (∀ n, v n=v 0) → ∃ r : ℝ, ∀ n, v n=r ∧ w n=r := by
    intro he
    have hf : f a (v 0)=0 := by
      have hs := hvs 0
      simp only [he,ray] at hs
      nlinarith
    have hw1 : w 1=v 0 := by
      rw [he 1,hf] at hh
      have hdm := mul_pos hd hm
      nlinarith
    have hwc := stationary_ray_constant_of_first_two hd hf hws h0.symm hw1
    exact ⟨v 0,fun n => ⟨he n,hwc n⟩⟩
  have hwc : (∀ n, w n=w 0) → ∃ r : ℝ, ∀ n, v n=r ∧ w n=r := by
    intro he
    have hf : f a (w 0)=0 := by
      have hs := hws 0
      simp only [he,ray] at hs
      nlinarith
    have hv1 : v 1=w 0 := by
      rw [he 1,h0,hf] at hh
      nlinarith
    have hvc' := stationary_ray_constant_of_first_two hd hf hvs h0 hv1
    exact ⟨w 0,fun n => ⟨hvc' n,he n⟩⟩
  rcases roots li hfi with hi0 | hi1 | hia
  · left
    apply hvc
    intro n
    have hzn : v n=0 := le_antisymm (by simpa [hi0] using hvi n) (hv n).1
    have hz0 : v 0=0 := le_antisymm (by simpa [hi0] using hvi 0) (hv 0).1
    rw [hzn,hz0]
  · rcases roots lo hfo with ho0 | ho1 | hoa
    · right; simpa [hi1,ho0] using And.intro hli hlo
    · left
      apply hwc
      intro n
      have hzn : w n=1 := le_antisymm (hw n).2 (by simpa [ho1] using hwo n)
      have hz0 : w 0=1 := le_antisymm (hw 0).2 (by simpa [ho1] using hwo 0)
      rw [hzn,hz0]
    · left
      apply hwc
      exact decreasing_ray_above_unstable_constant hd hw hwm (fun n => by simpa [hoa] using hwo n) hws
  · left
    apply hvc
    exact increasing_ray_below_unstable_constant hd hv hvm (fun n => by simpa [hia] using hvi n) hvs

end
end Pinning.Lattice
