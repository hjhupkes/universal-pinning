import Pinning.TailMaximum

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- A value strictly below both far-field limits forces an attained
    global minimum on the entire integer lattice. -/
theorem int_two_end_argmin {u : ℤ → ℝ} {l r : ℝ}
    (hl : Filter.Tendsto u Filter.atBot (nhds l))
    (hr : Filter.Tendsto u Filter.atTop (nhds r)) {k : ℤ}
    (hkl : u k < l) (hkr : u k < r) :
    ∃ j : ℤ, ∀ i : ℤ, u j ≤ u i := by
  classical
  obtain ⟨L,hL⟩ := Filter.eventually_atBot.mp (hl.eventually (eventually_gt_nhds hkl))
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp (hr.eventually (eventually_gt_nhds hkr))
  let F := Finset.Icc (min L k) (max R k)
  have hk : k ∈ F := Finset.mem_Icc.mpr ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image F u ⟨k,hk⟩
  refine ⟨j,fun i => ?_⟩
  by_cases hiL : min L k ≤ i
  · by_cases hiR : i ≤ max R k
    · exact hm i (Finset.mem_Icc.mpr ⟨hiL,hiR⟩)
    · exact (hm k hk).trans (hR i (by omega)).le
  · exact (hm k hk).trans (hL i (by omega)).le

theorem stationary_line_nonnegative {a d l r : ℝ} {u : ℤ → ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (hl0 : 0 ≤ l) (hr0 : 0 ≤ r)
    (hl : Filter.Tendsto u Filter.atBot (nhds l))
    (hr : Filter.Tendsto u Filter.atTop (nhds r))
    (hs : ∀ k, lineResidual a d u k=0) : ∀ k, 0 ≤ u k := by
  intro k
  by_contra hk
  have hk0 : u k < 0 := lt_of_not_ge hk
  obtain ⟨j,hm⟩ := int_two_end_argmin hl hr (hk0.trans_le hl0) (hk0.trans_le hr0)
  have hj0 : u j < 0 := (hm k).trans_lt hk0
  have hf : 0 < f a (u j) := by
    unfold f
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hj0 (by linarith)) (by linarith)
  have hdiff : 0 ≤ d*(u (j-1)-2*u j+u (j+1)) :=
    mul_nonneg hd.le (by linarith [hm (j-1),hm (j+1)])
  have heq := hs j
  dsimp [lineResidual,ray] at heq
  linarith

theorem stationary_nonnegative_line_zero_spreads {a d : ℝ} {u : ℤ → ℝ}
    (hd : 0 < d) (hu : ∀ k, 0 ≤ u k) (hs : ∀ k, lineResidual a d u k=0)
    {k : ℤ} (hk : u k=0) : ∀ j, u j=0 := by
  have hstep : ∀ j, u j=0 → u (j-1)=0 ∧ u (j+1)=0 := by
    intro j hj
    have heq := hs j
    simp only [lineResidual,ray,hj,f,mul_zero,zero_mul,sub_zero,add_zero] at heq
    constructor <;> nlinarith [hu (j-1),hu (j+1)]
  have hboth : ∀ n : ℕ, u (k+(n:ℤ))=0 ∧ u (k-(n:ℤ))=0 := by
    intro n
    induction n with
    | zero => simpa using (show u k=0 ∧ u k=0 from ⟨hk,hk⟩)
    | succ n ih =>
      constructor
      · convert (hstep (k+(n:ℤ)) ih.1).2 using 1
        congr 1
        omega
      · convert (hstep (k-(n:ℤ)) ih.2).1 using 1
        congr 1
        omega
  intro j
  by_cases hkj : k ≤ j
  · have he : k+((j-k).toNat:ℤ)=j := by omega
    exact he ▸ (hboth (j-k).toNat).1
  · have he : k-((k-j).toNat:ℤ)=j := by omega
    exact he ▸ (hboth (k-j).toNat).2

theorem stationary_nonnegative_line_positive {a d : ℝ} {u : ℤ → ℝ}
    (hd : 0 < d) (hu : ∀ k, 0 ≤ u k) (hs : ∀ k, lineResidual a d u k=0)
    (hn : ∃ j, 0 < u j) : ∀ k, 0 < u k := by
  intro k
  apply lt_of_le_of_ne (hu k)
  intro hk
  obtain ⟨j,hj⟩ := hn
  have hz := stationary_nonnegative_line_zero_spreads hd hu hs hk.symm j
  linarith

theorem line_state_reflection (a d : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    lineResidual (1-a) d (fun j => 1-u j) k= -lineResidual a d u k := by
  unfold lineResidual
  rw [ray_reflection]
  congr 2
  ring

/-- Range and strict range follow from the actual equations and far
    fields; no a priori range bound or spatial monotonicity is assumed. -/
theorem stationary_line_strict_range {a d : ℝ} {u : ℤ → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d)
    (hl : Filter.Tendsto u Filter.atBot (nhds 1))
    (hr : Filter.Tendsto u Filter.atTop (nhds 0))
    (hs : ∀ k, lineResidual a d u k=0) : ∀ k, 0 < u k ∧ u k < 1 := by
  have hu := stationary_line_nonnegative ha.le hd (by norm_num) le_rfl hl hr hs
  have hvL : Filter.Tendsto (fun j => 1-u j) Filter.atBot (nhds 0) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hl
  have hvR : Filter.Tendsto (fun j => 1-u j) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hr
  have hvS : ∀ k, lineResidual (1-a) d (fun j => 1-u j) k=0 := by
    intro k
    rw [line_state_reflection,hs,neg_zero]
  have hv := stationary_line_nonnegative (by linarith : 0 ≤ 1-a) hd le_rfl
    (by norm_num) hvL hvR hvS
  obtain ⟨L,hL⟩ := Filter.eventually_atBot.mp
    (hl.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<1)))
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp
    (hvR.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<1)))
  have hp := stationary_nonnegative_line_positive hd hu hs ⟨L,hL L le_rfl⟩
  have hq := stationary_nonnegative_line_positive hd hv hvS ⟨R,hR R le_rfl⟩
  intro k
  exact ⟨hp k,by linarith [hq k]⟩

end
end Pinning.Lattice
