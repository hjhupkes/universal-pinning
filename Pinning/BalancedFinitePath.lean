import Pinning.BalancedRearrangement
import Pinning.BalancedVariations
import Mathlib.Data.List.GetD

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- A finite path embedded in the integer lattice with exact constant tails. -/
def finiteBalancedProfile (xs : List ℝ) (k : ℤ) : ℝ :=
  if k < 0 then 1 else xs.getD k.toNat 0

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
      (∑' k, balancedActionTerm d (finiteBalancedProfile xs) k)=finiteBalancedAction d 1 0 xs := by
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
          finiteBalancedAction d 1 0 xs := by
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
    · rw [List.getD_eq_getElem xs 0 hn]
      exact hbound _ (List.getElem_mem _)
    · rw [List.getD_eq_default xs 0 (by omega)]; norm_num

theorem finite_balanced_profile_end_states (xs : List ℝ) :
    Filter.Tendsto (finiteBalancedProfile xs) Filter.atBot (nhds 1) ∧
      Filter.Tendsto (finiteBalancedProfile xs) Filter.atTop (nhds 0) := by
  constructor
  · apply Filter.tendsto_congr' (f₁:=fun _ : ℤ => (1:ℝ)) _ |>.mp tendsto_const_nhds
    exact Filter.eventually_atBot.mpr ⟨-1,fun k hk => by simp [finiteBalancedProfile,show k<0 by omega]⟩
  · apply Filter.tendsto_congr' (f₁:=fun _ : ℤ => (0:ℝ)) _ |>.mp tendsto_const_nhds
    exact Filter.eventually_atTop.mpr ⟨xs.length,fun k hk => by
      simp only [finiteBalancedProfile,ite_eq_right (show ¬k<0 by omega)]
      exact (List.getD_eq_default xs 0 (by omega)).symm⟩

theorem finite_balanced_profile_antitone {xs : List ℝ}
    (hbound : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (hm : xs.Pairwise (· ≥ ·)) :
    Antitone (finiteBalancedProfile xs) := by
  intro i j hij
  obtain ⟨hir0,hir1⟩ := finite_balanced_profile_range hbound i
  obtain ⟨hjr0,hjr1⟩ := finite_balanced_profile_range hbound j
  by_cases hi : i<0
  · simpa [finiteBalancedProfile,hi] using hjr1
  · by_cases hj : j<0
    · omega
    · simp only [finiteBalancedProfile,ite_eq_right hi,ite_eq_right hj]
      by_cases hjn : j.toNat<xs.length
      · have hin : i.toNat<xs.length := by omega
        rw [List.getD_eq_getElem xs 0 hjn,List.getD_eq_getElem xs 0 hin]
        by_cases he : i.toNat=j.toNat
        · simp [he]
        · exact (List.pairwise_iff_getElem.mp hm) i.toNat j.toNat hin hjn (by omega)
      · rw [List.getD_eq_default xs 0 (by omega)]
        simpa only [finiteBalancedProfile,ite_eq_right hi] using hir0

end
end Pinning.Lattice
