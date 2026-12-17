import Pinning.BalancedFinitePath
import Pinning.BalancedClamp
import Pinning.BalancedStationaryFront

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem ordered_balanced_minimum_finite_path {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hmin : ∀ v : ℤ → ℝ, (∀ k, 0 ≤ v k ∧ v k ≤ 1) → Antitone v →
      Filter.Tendsto v Filter.atBot (nhds 1) → Filter.Tendsto v Filter.atTop (nhds 0) →
      Summable (balancedActionTerm d v) →
      (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d v k)
    (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    (∑' k, balancedActionTerm d s k) ≤ finiteBalancedAction d 1 0 xs := by
  obtain ⟨ys,hp,hm,he⟩ := finite_balanced_action_rearrangement hd xs (by norm_num) hx
  have hy : ∀ y ∈ ys, 0 ≤ y ∧ y ≤ 1 := fun y hy => hx y (hp.mem_iff.mp hy)
  obtain ⟨hsum,henergy⟩ := finite_balanced_profile_action d ys
  obtain ⟨hl,hr⟩ := finite_balanced_profile_end_states ys
  have h := hmin _ (finite_balanced_profile_range hy) (finite_balanced_profile_antitone hy hm) hl hr hsum
  rw [henergy] at h
  exact h.trans he

/-- Exact jump accounting for a consecutive finite segment. -/
theorem path_squared_jumps_segment (u : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    pathSquaredJumps a ((List.range (n+1)).map u) b =
      (a-u 0)^2 + (∑ i ∈ Finset.range n, (u i-u (i+1))^2) + (u n-b)^2 := by
  induction n generalizing b with
  | zero => simp [pathSquaredJumps]
  | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_singleton,path_squared_jumps_append,ih]
      simp only [pathSquaredJumps,Finset.sum_range_succ]
      ring

theorem finite_balanced_segment_bound {d : ℝ} (hd : 0 ≤ d) (v : ℤ → ℝ) (L : ℤ) (n : ℕ) :
    finiteBalancedAction d 1 0 ((List.range (n+1)).map (fun i : ℕ => v (L+(i:ℤ)))) ≤
      d/2*(1-v L)^2 + d/2*(v (L+n))^2 +
        ∑ i ∈ Finset.range (n+1), balancedActionTerm d v (L+i) := by
  have hpot : (((List.range (n+1)).map (fun i : ℕ => v (L+(i:ℤ)))).map balancedWell).sum =
      ∑ i ∈ Finset.range (n+1), balancedWell (v (L+i)) := by
    have hs (f : ℕ → ℝ) (m : ℕ) : ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
          simp
    rw [List.map_map]
    exact hs _ _
  unfold finiteBalancedAction
  rw [path_squared_jumps_segment,hpot]
  have hsum : (∑ i ∈ Finset.range n, balancedActionTerm d v (L+i)) =
      d/2*(∑ i ∈ Finset.range n, (v (L+i)-v (L+(i+1)))^2)+
        ∑ i ∈ Finset.range n, balancedWell (v (L+i)) := by
    simp only [balancedActionTerm,Finset.sum_add_distrib,Finset.mul_sum,add_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [Finset.sum_range_succ,Finset.sum_range_succ,hsum]
  simp only [Nat.cast_zero,add_zero,sub_zero,Nat.cast_add,Nat.cast_one] at *
  have hp : 0 ≤ d/2*(v (L+n+1)-v (L+n))^2 := by positivity
  dsimp [balancedActionTerm]
  nlinarith

/-- Unrestricted minimality follows from finite sorting and end-state
    truncation. No tail rate, stationary equation or compactness is assumed. -/
theorem ordered_balanced_minimum_unrestricted {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hmin : ∀ v : ℤ → ℝ, (∀ k, 0 ≤ v k ∧ v k ≤ 1) → Antitone v →
      Filter.Tendsto v Filter.atBot (nhds 1) → Filter.Tendsto v Filter.atTop (nhds 0) →
      Summable (balancedActionTerm d v) →
      (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d v k)
    {v : ℤ → ℝ} (hvl : Filter.Tendsto v Filter.atBot (nhds 1))
    (hvr : Filter.Tendsto v Filter.atTop (nhds 0))
    (hvsum : Summable (balancedActionTerm d v)) :
    (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d v k := by
  let w : ℤ → ℝ := fun k => balancedClamp (v k)
  have hwbound : ∀ k, 0 ≤ w k ∧ w k ≤ 1 := fun k => balanced_clamp_range _
  obtain ⟨hwl,hwr⟩ := balanced_clamp_end_states hvl hvr
  have hwsum : Summable (balancedActionTerm d w) := balanced_clamp_summable hd hvsum
  have hwle : (∑' k, balancedActionTerm d w k) ≤ ∑' k, balancedActionTerm d v k :=
    hwsum.tsum_le_tsum (balanced_clamp_action_term hd v) hvsum
  suffices hs : (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d w k from hs.trans hwle
  apply le_of_forall_pos_le_add
  intro ε hε
  have hl : Filter.Tendsto (fun k => d/2*(1-w k)^2) Filter.atBot (nhds 0) := by
    convert (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hwl).pow 2)) using 1; norm_num
  have hr : Filter.Tendsto (fun k => d/2*(w k)^2) Filter.atTop (nhds 0) := by
    convert (tendsto_const_nhds.mul (hwr.pow 2)) using 1; norm_num

  obtain ⟨L,hL⟩ := Filter.eventually_atBot.mp (hl.eventually (eventually_lt_nhds (by linarith : (0:ℝ)<ε/2)))
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp (hr.eventually (eventually_lt_nhds (by linarith : (0:ℝ)<ε/2)))
  let R : ℤ := max L J
  let n : ℕ := (R-L).toNat
  have hR : L+(n:ℤ)=R := by dsimp [n,R]; omega
  have hleft := hL L le_rfl
  have hright := hJ R (le_max_right _ _)
  have hfinite := ordered_balanced_minimum_finite_path hd hmin
    ((List.range (n+1)).map (fun i : ℕ => w (L+(i:ℤ)))) (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact hwbound _)
  have hsegment := finite_balanced_segment_bound hd w L n
  have hsum : (∑ i ∈ Finset.range (n+1), balancedActionTerm d w (L+i)) ≤
      ∑' k, balancedActionTerm d w k := by
    have hh := hwsum.sum_le_tsum
      ((Finset.range (n+1)).image (fun i : ℕ => L+(i:ℤ)))
      (fun k _ => balanced_action_term_nonneg hd w k)
    have he : (∑ k ∈ (Finset.range (n+1)).image (fun i : ℕ => L+(i:ℤ)),
          balancedActionTerm d w k) =
        ∑ i ∈ Finset.range (n+1), balancedActionTerm d w (L+i) := by
      apply Finset.sum_image
      intro i hi j hj hij
      exact Int.ofNat_inj.mp (add_left_cancel hij)
    rw [he] at hh
    exact hh
  rw [hR] at hsegment
  linarith

/-- The balanced stationary front minimizes against all real finite-action
    connections, without any range or monotonicity assumption on competitors. -/
theorem exists_unrestricted_balanced_stationary_front {d : ℝ} (hd : 0 < d) :
    ∃ s : ℤ → ℝ, (∀ k, 0 < s k ∧ s k < 1) ∧ Antitone s ∧
      (∀ k, s (k+1) < s k) ∧ (∀ k, lineResidual (1/2) d s k=0) ∧
      Summable (balancedActionTerm d s) ∧ (∑' k, balancedActionTerm d s k) ≤ d/2 ∧
      Filter.Tendsto s Filter.atBot (nhds 1) ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
      (∀ v : ℤ → ℝ, Filter.Tendsto v Filter.atBot (nhds 1) →
        Filter.Tendsto v Filter.atTop (nhds 0) → Summable (balancedActionTerm d v) →
        (∑' k, balancedActionTerm d s k) ≤ ∑' k, balancedActionTerm d v k) := by
  obtain ⟨s,hr,hm,hstep,hstat,hsum,hbound,hl,hrgt,hmin⟩ := exists_balanced_stationary_front hd
  exact ⟨s,hr,hm,hstep,hstat,hsum,hbound,hl,hrgt,
    fun _ hvl hvr hvsum => ordered_balanced_minimum_unrestricted hd.le hmin hvl hvr hvsum⟩

end
end Pinning.Lattice
