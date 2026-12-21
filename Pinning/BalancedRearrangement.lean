import Pinning.BalancedAction
import Mathlib.Data.List.GetD
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sort

set_option autoImplicit false
noncomputable section
namespace Pinning.Lattice

theorem balanced_coordinate_energy_difference {d : ℝ} {u : ℤ → ℝ}
    (hsum : Summable (balancedActionTerm d u)) (k : ℤ) (t : ℝ) :
    Summable (balancedActionTerm d (Function.update u k t)) ∧
    (∑' j, balancedActionTerm d (Function.update u k t) j)-(∑' j, balancedActionTerm d u j)=
      coordinateEnergy (1/2) d (u (k-1)) (u (k+1)) t-
        coordinateEnergy (1/2) d (u (k-1)) (u (k+1)) (u k) := by
  have hsame : ∀ j : ℤ, j ≠ k-1 → j ≠ k →
      balancedActionTerm d (Function.update u k t) j=balancedActionTerm d u j := by
    intro j hj hk
    simp only [balancedActionTerm,Function.update_of_ne hk,
      Function.update_of_ne (show j+1 ≠ k by omega)]
  have hdiff : Summable (fun j => balancedActionTerm d (Function.update u k t) j-balancedActionTerm d u j) := by
    apply summable_of_ne_finset_zero (s:={k-1,k})
    intro j hj
    have h1 : j ≠ k-1 := by simpa using fun h => hj (by simp [h])
    have h2 : j ≠ k := by simpa using fun h => hj (by simp [h])
    rw [hsame j h1 h2,sub_self]
  have hu : Summable (balancedActionTerm d (Function.update u k t)) := by
    convert hdiff.add hsum using 1
    funext j
    ring
  refine ⟨hu,?_⟩
  rw [← hu.tsum_sub hsum]
  rw [tsum_eq_sum (s:={k-1,k}) (fun j hj => by
    have h1 : j ≠ k-1 := by intro h; apply hj; simp [h]
    have h2 : j ≠ k := by intro h; apply hj; simp [h]
    rw [hsame j h1 h2,sub_self])]
  rw [Finset.sum_pair (show k-1 ≠ k by omega)]
  simp only [balancedActionTerm,balanced_well_potential_identity,coordinateEnergy,
    show k-1+1=k by omega,Function.update_self,
    Function.update_of_ne (show k-1 ≠ k by omega),Function.update_of_ne (show k+1 ≠ k by omega)]
  ring

/-- Squared jumps along a finite path, including the two endpoint edges. -/
def pathSquaredJumps (a : ℝ) : List ℝ → ℝ → ℝ
  | [], b => (a-b)^2
  | x::xs, b => (a-x)^2+pathSquaredJumps x xs b

theorem path_squared_jumps_append (a b x : ℝ) (xs ys : List ℝ) :
    pathSquaredJumps a (xs ++ x::ys) b =
      pathSquaredJumps a xs x + pathSquaredJumps x ys b := by
  induction xs generalizing a with
  | nil => simp [pathSquaredJumps]
  | cons y xs ih => simp only [List.cons_append, pathSquaredJumps, ih]; ring

theorem path_squared_jumps_reverse (a b : ℝ) (xs : List ℝ) :
    pathSquaredJumps a xs.reverse b = pathSquaredJumps b xs a := by
  induction xs generalizing a b with
  | nil => simp only [List.reverse_nil, pathSquaredJumps]; ring
  | cons x xs ih =>
      simp only [List.reverse_cons, path_squared_jumps_append, pathSquaredJumps, ih]
      ring

/-- Reversing a prefix ending at its minimum decreases the jump cost.
    The inequality is the exact two-boundary-edge calculation. -/
theorem path_squared_jumps_prefix_reverse (a b x m : ℝ) (xs ys : List ℝ)
    (hxm : m ≤ x) (hay : a ≤ ys.headD b) :
    pathSquaredJumps a (m::(xs.reverse ++ x::ys)) b ≤
      pathSquaredJumps a (x::(xs ++ m::ys)) b := by
  cases ys with
  | nil =>
      simp only [List.headD_nil] at hay
      simp only [pathSquaredJumps, path_squared_jumps_append,
        path_squared_jumps_reverse]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxm) (sub_nonneg.mpr hay)]
  | cons y ys =>
      simp only [List.headD_cons] at hay
      simp only [pathSquaredJumps, path_squared_jumps_append,
        path_squared_jumps_reverse]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxm) (sub_nonneg.mpr hay)]

/-- A finite path whose endpoints bound its entries can be sorted without
    increasing the squared-jump cost and without changing its multiset. -/
theorem finite_path_monotone_rearrangement (xs : List ℝ) (a b : ℝ)
    (hab : a ≤ b) (hbound : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    ∃ ys : List ℝ, ys.Perm xs ∧ ys.Pairwise (· ≤ ·) ∧
      pathSquaredJumps a ys b ≤ pathSquaredJumps a xs b := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs a b with
  | h n ih =>
      cases xs with
      | nil => exact ⟨[], List.Perm.refl _, List.Pairwise.nil, le_rfl⟩
      | cons x tail =>
          let m := (x::tail).minimum_of_length_pos (by simp)
          have hm : m ∈ x::tail := List.minimum_of_length_pos_mem (by simp)
          have hmin : ∀ y ∈ x::tail, m ≤ y := fun y hy =>
            List.minimum_of_length_pos_le_of_mem hy (by simp)
          obtain ⟨pre,post,hsplit⟩ := List.mem_iff_append.mp hm
          have hlen : (pre.reverse ++ post).length < n := by
            have he := congrArg List.length hsplit
            simp only [List.length_append, List.length_cons, List.length_reverse] at *
            omega
          have hp : (m::(pre.reverse ++ post)).Perm (x::tail) := by
            rw [hsplit]
            exact (List.perm_middle).symm.trans
              ((List.reverse_perm pre).append_right _)
          have hb : m ≤ b := (hbound m hm).2
          have hrest : ∀ y ∈ pre.reverse ++ post, m ≤ y ∧ y ≤ b := by
            intro y hy
            have hmem : y ∈ x::tail := hp.mem_iff.mp (List.mem_cons_of_mem _ hy)
            exact ⟨hmin y hmem,(hbound y hmem).2⟩
          obtain ⟨zs,hzp,hzm,hze⟩ := ih _ hlen (pre.reverse ++ post) m b hb hrest rfl
          refine ⟨m::zs,(hzp.cons m).trans hp,?_,?_⟩
          · exact List.pairwise_cons.mpr ⟨fun y hy => (hrest y (hzp.mem_iff.mp hy)).1,hzm⟩
          · calc
              pathSquaredJumps a (m::zs) b ≤
                  pathSquaredJumps a (m::(pre.reverse ++ post)) b := by
                    simp only [pathSquaredJumps]
                    linarith
              _ ≤ pathSquaredJumps a (x::tail) b := by
                rw [hsplit]
                cases pre with
                | nil => simp
                | cons y pre =>
                    have hym : m ≤ y := hmin y (by simp [hsplit])
                    have hhead : a ≤ post.headD b := by
                      cases post with
                      | nil => exact hab
                      | cons z post => exact (hbound z (by simp [hsplit])).1
                    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
                      List.cons_append, List.nil_append]
                      using path_squared_jumps_prefix_reverse a b y m pre post hym hhead

/-- The finite balanced action uses precisely the manuscript's potential
    and Dirichlet coefficients; it excludes only the fixed endpoint wells. -/
def finiteBalancedAction (d a b : ℝ) (xs : List ℝ) : ℝ :=
  d/2*pathSquaredJumps a xs b + (xs.map balancedWell).sum

theorem finite_balanced_action_rearrangement {d a b : ℝ} (hd : 0 ≤ d)
    (xs : List ℝ) (hab : a ≤ b) (hbound : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    ∃ ys : List ℝ, ys.Perm xs ∧ ys.Pairwise (· ≤ ·) ∧
      finiteBalancedAction d a b ys ≤ finiteBalancedAction d a b xs := by
  obtain ⟨ys,hp,hm,he⟩ := finite_path_monotone_rearrangement xs a b hab hbound
  refine ⟨ys,hp,hm,?_⟩
  unfold finiteBalancedAction
  rw [(hp.map balancedWell).sum_eq]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ d/2 by positivity)
  linarith

/-- A finite path embedded in the integer lattice with exact constant tails. -/
def finiteBalancedProfile (xs : List ℝ) (k : ℤ) : ℝ :=
  if k < 0 then 0 else xs.getD k.toNat 1

theorem finite_balanced_profile_cons (x : ℝ) (xs : List ℝ) :
    finiteBalancedProfile (x::xs) =
      Function.update (fun k => finiteBalancedProfile xs (k-1)) 0 x := by
  funext k
  by_cases hk : k=0
  · subst k; simp [finiteBalancedProfile]
  · rw [Function.update_of_ne hk]
    by_cases hn : k<0
    · simp [finiteBalancedProfile,hn,show k-1<0 by omega]
    · have hpos : 0 < k := by omega
      simp only [finiteBalancedProfile,ite_eq_right hn,ite_eq_right (show ¬k-1<0 by omega)]
      have he : k.toNat=(k-1).toNat+1 := by omega
      rw [he,List.getD_cons_succ]

theorem finite_balanced_profile_action (d : ℝ) (xs : List ℝ) :
    Summable (balancedActionTerm d (finiteBalancedProfile xs)) ∧
      (∑' k, balancedActionTerm d (finiteBalancedProfile xs) k)=finiteBalancedAction d 0 1 xs := by
  induction xs with
  | nil =>
      have ht : ∀ k : ℤ, balancedActionTerm d (finiteBalancedProfile []) k=
          if k=(-1) then d/2 else 0 := by
        intro k
        by_cases hk : k=(-1)
        · subst k; norm_num [balancedActionTerm,finiteBalancedProfile,balancedWell]
        · by_cases hn : k<0
          · simp [balancedActionTerm,finiteBalancedProfile,balancedWell,hn,
              show k+1<0 by omega,hk]
          · simp [balancedActionTerm,finiteBalancedProfile,balancedWell,hn,
              show ¬k+1<0 by omega,hk]
      constructor
      · rw [show balancedActionTerm d (finiteBalancedProfile []) =
            (fun k => if k=(-1) then d/2 else 0) from funext ht]
        apply summable_of_ne_finset_zero (s:={(-1:ℤ)})
        intro k hk
        simp only [Finset.mem_singleton] at hk
        simp [hk]
      · simp_rw [ht]; simp [finiteBalancedAction,pathSquaredJumps]
  | cons x xs ih =>
      have ht : ∀ k : ℤ,
          balancedActionTerm d (fun j => finiteBalancedProfile xs (j-1)) k=
            balancedActionTerm d (finiteBalancedProfile xs) (k-1) := by
        intro k
        simp only [balancedActionTerm,show k+1-1=k-1+1 by omega]
      have hsum : Summable (balancedActionTerm d (fun j => finiteBalancedProfile xs (j-1))) := by
        rw [show balancedActionTerm d (fun j => finiteBalancedProfile xs (j-1)) =
            (fun k => balancedActionTerm d (finiteBalancedProfile xs) (k-1)) from funext ht]
        exact ih.1.comp_injective (fun i j hij => by omega)
      have htsum : (∑' k, balancedActionTerm d (fun j => finiteBalancedProfile xs (j-1)) k)=
          finiteBalancedAction d 0 1 xs := by
        simp_rw [ht]
        have he := (Equiv.addRight (-1:ℤ)).tsum_eq (balancedActionTerm d (finiteBalancedProfile xs))
        change (∑' k, balancedActionTerm d (finiteBalancedProfile xs) (k+(-1))) = _ at he
        simpa only [sub_eq_add_neg,ih.2] using he
      obtain ⟨hnew,hdiff⟩ := balanced_coordinate_energy_difference hsum 0 x
      rw [← finite_balanced_profile_cons] at hnew hdiff
      refine ⟨hnew,?_⟩
      rw [htsum] at hdiff
      simp only [coordinateEnergy] at hdiff
      have hp (t : ℝ) : potential (1/2) t = -balancedWell t := by
        linarith [balanced_well_potential_identity t]
      simp_rw [hp] at hdiff
      cases xs with
      | nil =>
          simp [finiteBalancedAction,pathSquaredJumps,finiteBalancedProfile,balancedWell] at *
          linarith
      | cons y ys =>
          simp [finiteBalancedProfile,balancedWell] at hdiff
          simp only [finiteBalancedAction,pathSquaredJumps,List.map_cons,List.sum_cons] at hdiff ⊢
          unfold balancedWell at hdiff ⊢
          nlinarith

theorem finite_balanced_profile_range {xs : List ℝ}
    (hbound : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    ∀ k, 0 ≤ finiteBalancedProfile xs k ∧ finiteBalancedProfile xs k ≤ 1 := by
  intro k
  by_cases hk : k<0
  · simp [finiteBalancedProfile,hk]
  · simp only [finiteBalancedProfile,ite_eq_right hk]
    by_cases hn : k.toNat<xs.length
    · rw [List.getD_eq_getElem xs 1 hn]
      exact hbound _ (List.getElem_mem _)
    · rw [List.getD_eq_default xs 1 (by omega)]; norm_num

theorem finite_balanced_profile_end_states (xs : List ℝ) :
    Filter.Tendsto (finiteBalancedProfile xs) Filter.atBot (nhds 0) ∧
      Filter.Tendsto (finiteBalancedProfile xs) Filter.atTop (nhds 1) := by
  constructor
  · apply Filter.tendsto_congr' (f₁:=fun _ : ℤ => (0:ℝ)) _ |>.mp tendsto_const_nhds
    exact Filter.eventually_atBot.mpr ⟨-1,fun k hk => by simp [finiteBalancedProfile,show k<0 by omega]⟩
  · apply Filter.tendsto_congr' (f₁:=fun _ : ℤ => (1:ℝ)) _ |>.mp tendsto_const_nhds
    exact Filter.eventually_atTop.mpr ⟨xs.length,fun k hk => by
      simp only [finiteBalancedProfile,ite_eq_right (show ¬k<0 by omega)]
      exact (List.getD_eq_default xs 1 (by omega)).symm⟩

theorem finite_balanced_profile_monotone {xs : List ℝ}
    (hbound : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (hm : xs.Pairwise (· ≤ ·)) :
    Monotone (finiteBalancedProfile xs) := by
  intro i j hij
  obtain ⟨hir0,hir1⟩ := finite_balanced_profile_range hbound i
  obtain ⟨hjr0,hjr1⟩ := finite_balanced_profile_range hbound j
  by_cases hi : i<0
  · simpa [finiteBalancedProfile,hi] using hjr0
  · by_cases hj : j<0
    · omega
    · simp only [finiteBalancedProfile,ite_eq_right hi,ite_eq_right hj]
      by_cases hjn : j.toNat<xs.length
      · have hin : i.toNat<xs.length := by omega
        rw [List.getD_eq_getElem xs 1 hjn,List.getD_eq_getElem xs 1 hin]
        by_cases he : i.toNat=j.toNat
        · simp [he]
        · exact (List.pairwise_iff_getElem.mp hm) i.toNat j.toNat hin hjn (by omega)
      · rw [List.getD_eq_default xs 1 (show xs.length ≤ j.toNat by omega)]
        simpa only [finiteBalancedProfile,ite_eq_right hi] using hir1

end Pinning.Lattice
