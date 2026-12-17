import Pinning.SignedLineGeometry
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def tailMaximum (w : ℤ → ℝ) (k : ℤ) : ℝ := sSup (w '' Set.Ici k)

theorem positive_decaying_tail_argmax {w : ℤ → ℝ}
    (hp : ∀ k, 0 < w k) (hl : Filter.Tendsto w Filter.atTop (nhds 0)) (k : ℤ) :
    ∃ j : ℤ, k ≤ j ∧ ∀ i : ℤ, k ≤ i → w i ≤ w j := by
  classical
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hl.eventually (eventually_lt_nhds (hp k)))
  let F := Finset.Icc k (max k N)
  have hk : k ∈ F := Finset.mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image F w ⟨k,hk⟩
  refine ⟨j,(Finset.mem_Icc.mp hj).1,fun i hi => ?_⟩
  by_cases hcut : i ≤ max k N
  · exact hm i (Finset.mem_Icc.mpr ⟨hi,hcut⟩)
  · exact (hN i (by omega)).le.trans (hm k hk)

theorem tail_maximum_attained {w : ℤ → ℝ}
    (hp : ∀ k, 0 < w k) (hl : Filter.Tendsto w Filter.atTop (nhds 0)) (k : ℤ) :
    ∃ j : ℤ, k ≤ j ∧ tailMaximum w k=w j ∧ ∀ i : ℤ, k ≤ i → w i ≤ w j := by
  obtain ⟨j,hj,hm⟩ := positive_decaying_tail_argmax hp hl k
  have hne : (w '' Set.Ici k).Nonempty := ⟨w k,k,Set.mem_Ici.mpr le_rfl,rfl⟩
  have hb : BddAbove (w '' Set.Ici k) := ⟨w j,by rintro _ ⟨i,hi,rfl⟩; exact hm i hi⟩
  refine ⟨j,hj,le_antisymm ?_ ?_,hm⟩
  · exact csSup_le hne (by rintro _ ⟨i,hi,rfl⟩; exact hm i hi)
  · exact le_csSup hb ⟨j,hj,rfl⟩

theorem tail_maximum_dominates {w : ℤ → ℝ}
    (hp : ∀ k, 0 < w k) (hl : Filter.Tendsto w Filter.atTop (nhds 0))
    {k i : ℤ} (hi : k ≤ i) : w i ≤ tailMaximum w k := by
  obtain ⟨j,_,he,hm⟩ := tail_maximum_attained hp hl k
  rw [he]
  exact hm i hi

theorem tail_maximum_antitone {w : ℤ → ℝ}
    (hp : ∀ k, 0 < w k) (hl : Filter.Tendsto w Filter.atTop (nhds 0)) :
    Antitone (tailMaximum w) := by
  intro k l hkl
  obtain ⟨j,hj,he,_⟩ := tail_maximum_attained hp hl l
  rw [he]
  exact tail_maximum_dominates hp hl (hkl.trans hj)

theorem tail_maximum_strict_range {w : ℤ → ℝ}
    (hr : ∀ k, 0 < w k ∧ w k < 1) (hl : Filter.Tendsto w Filter.atTop (nhds 0)) :
    ∀ k, 0 < tailMaximum w k ∧ tailMaximum w k < 1 := by
  intro k
  obtain ⟨j,_,he,_⟩ := tail_maximum_attained (fun k => (hr k).1) hl k
  rw [he]
  exact hr j

theorem tail_maximum_right_limit {w : ℤ → ℝ}
    (hp : ∀ k, 0 < w k) (hl : Filter.Tendsto w Filter.atTop (nhds 0)) :
    Filter.Tendsto (tailMaximum w) Filter.atTop (nhds 0) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Filter.Eventually.of_forall (fun k => hr.trans
      ((tail_maximum_dominates hp hl (le_rfl : k ≤ k)).trans_lt' (hp k)))
  · intro r hr
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hl.eventually (eventually_lt_nhds hr))
    refine Filter.eventually_atTop.mpr ⟨N,fun k hk => ?_⟩
    obtain ⟨j,hj,he,_⟩ := tail_maximum_attained hp hl k
    rw [he]
    exact hN j (hk.trans hj)

theorem tail_maximum_left_limit {w : ℤ → ℝ}
    (hr : ∀ k, 0 < w k ∧ w k < 1)
    (hl : Filter.Tendsto w Filter.atTop (nhds 0))
    (hi : Filter.Tendsto w Filter.atBot (nhds 1)) :
    Filter.Tendsto (tailMaximum w) Filter.atBot (nhds 1) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hi tendsto_const_nhds
    (fun k => tail_maximum_dominates (fun k => (hr k).1) hl le_rfl)
    (fun k => (tail_maximum_strict_range hr hl k).2.le)

end
end Pinning.Lattice
