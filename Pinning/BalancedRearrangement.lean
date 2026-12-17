import Pinning.BalancedAction
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sort

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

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

/-- Reversing a prefix ending at its maximum decreases the jump cost.
    The inequality is the exact two-boundary-edge calculation. -/
theorem path_squared_jumps_prefix_reverse (a b x m : ℝ) (xs ys : List ℝ)
    (hxm : x ≤ m) (hay : ys.headD b ≤ a) :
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
    (hab : b ≤ a) (hbound : ∀ x ∈ xs, b ≤ x ∧ x ≤ a) :
    ∃ ys : List ℝ, ys.Perm xs ∧ ys.Pairwise (· ≥ ·) ∧
      pathSquaredJumps a ys b ≤ pathSquaredJumps a xs b := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs a b with
  | h n ih =>
      cases xs with
      | nil => exact ⟨[], List.Perm.refl _, List.Pairwise.nil, le_rfl⟩
      | cons x tail =>
          let m := (x::tail).maximum_of_length_pos (by simp)
          have hm : m ∈ x::tail := List.maximum_of_length_pos_mem (by simp)
          have hmax : ∀ y ∈ x::tail, y ≤ m := fun y hy =>
            List.le_maximum_of_length_pos_of_mem hy (by simp)
          obtain ⟨pre,post,hsplit⟩ := List.mem_iff_append.mp hm
          have hlen : (pre.reverse ++ post).length < n := by
            have he := congrArg List.length hsplit
            simp only [List.length_append, List.length_cons, List.length_reverse] at *
            omega
          have hp : (m::(pre.reverse ++ post)).Perm (x::tail) := by
            rw [hsplit]
            exact (List.perm_middle).symm.trans
              ((List.reverse_perm pre).append_right _)
          have hb : b ≤ m := (hbound m hm).1
          have hrest : ∀ y ∈ pre.reverse ++ post, b ≤ y ∧ y ≤ m := by
            intro y hy
            have hmem : y ∈ x::tail := hp.mem_iff.mp (List.mem_cons_of_mem _ hy)
            exact ⟨(hbound y hmem).1,hmax y hmem⟩
          obtain ⟨zs,hzp,hzm,hze⟩ := ih _ hlen (pre.reverse ++ post) m b hb hrest rfl
          refine ⟨m::zs,(hzp.cons m).trans hp,?_,?_⟩
          · exact List.pairwise_cons.mpr ⟨fun y hy => (hrest y (hzp.mem_iff.mp hy)).2,hzm⟩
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
                    have hym : y ≤ m := hmax y (by simp [hsplit])
                    have hhead : post.headD b ≤ a := by
                      cases post with
                      | nil => exact hab
                      | cons z post => exact (hbound z (by simp [hsplit])).2
                    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
                      List.cons_append, List.nil_append]
                      using path_squared_jumps_prefix_reverse a b y m pre post hym hhead

/-- The finite balanced action uses precisely the manuscript's potential
    and Dirichlet coefficients; it excludes only the fixed endpoint wells. -/
def finiteBalancedAction (d a b : ℝ) (xs : List ℝ) : ℝ :=
  d/2*pathSquaredJumps a xs b + (xs.map balancedWell).sum

theorem finite_balanced_action_rearrangement {d a b : ℝ} (hd : 0 ≤ d)
    (xs : List ℝ) (hab : b ≤ a) (hbound : ∀ x ∈ xs, b ≤ x ∧ x ≤ a) :
    ∃ ys : List ℝ, ys.Perm xs ∧ ys.Pairwise (· ≥ ·) ∧
      finiteBalancedAction d a b ys ≤ finiteBalancedAction d a b xs := by
  obtain ⟨ys,hp,hm,he⟩ := finite_path_monotone_rearrangement xs a b hab hbound
  refine ⟨ys,hp,hm,?_⟩
  unfold finiteBalancedAction
  rw [(hp.map balancedWell).sum_eq]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ d/2 by positivity)
  linarith

end
end Pinning.Lattice
