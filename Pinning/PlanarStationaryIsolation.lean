import Pinning.CubicSpatialMap

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- The nonlinear cubic recurrence is determined in both directions by
    two consecutive coordinates, with no range or tail assumptions. -/
theorem stationary_two_coordinate_unique {b d : ℝ} (hd : d ≠ 0)
    {u s : ℤ → ℝ} (hu : ∀ k, lineResidual b d u k=0)
    (hs : ∀ k, lineResidual b d s k=0) (j : ℤ)
    (hj : u j=s j) (hj1 : u (j+1)=s (j+1)) : u=s := by
  have hnext : ∀ k, u k=s k → u (k+1)=s (k+1) → u (k+2)=s (k+2) := by
    intro k h0 h1
    have hU := hu (k+1)
    have hS := hs (k+1)
    dsimp only [lineResidual,ray] at hU hS
    rw [show k+1-1=k by omega,show k+1+1=k+2 by omega] at hU hS
    rw [h0,h1] at hU
    have hm : d*(u (k+2)-s (k+2))=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hd)
  have hprev : ∀ k, u k=s k → u (k+1)=s (k+1) → u (k-1)=s (k-1) := by
    intro k h0 h1
    have hU := hu k
    have hS := hs k
    dsimp only [lineResidual,ray] at hU hS
    rw [h0,h1] at hU
    have hm : d*(u (k-1)-s (k-1))=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hd)
  have hf : ∀ n : ℕ, u (j+(n:ℤ))=s (j+(n:ℤ)) ∧
      u (j+(n:ℤ)+1)=s (j+(n:ℤ)+1) := by
    intro n
    induction n with
    | zero => simpa using And.intro hj hj1
    | succ n ih =>
      have hn := hnext (j+(n:ℤ)) ih.1 ih.2
      constructor
      · convert ih.2 using 1 <;> congr 1 <;> omega
      · convert hn using 1 <;> congr 1 <;> omega
  have hb : ∀ n : ℕ, u (j-(n:ℤ))=s (j-(n:ℤ)) ∧
      u (j-(n:ℤ)+1)=s (j-(n:ℤ)+1) := by
    intro n
    induction n with
    | zero => simpa using And.intro hj hj1
    | succ n ih =>
      have hn := hprev (j-(n:ℤ)) ih.1 ih.2
      constructor
      · convert hn using 1 <;> congr 1 <;> omega
      · convert ih.1 using 1 <;> congr 1 <;> omega
  funext k
  by_cases hk : j ≤ k
  · have he : j+((k-j).toNat:ℤ)=k := by omega
    simpa only [he] using (hf (k-j).toNat).1
  · have he : j-((j-k).toNat:ℤ)=k := by omega
    simpa only [he] using (hb (j-k).toNat).1

/-- A planar isolated intersection containing all sufficiently nearby
    stationary initial pairs gives the actual norm isolation needed by U28.
    Membership in the planar set and its isolated point are explicit inputs. -/
theorem planar_isolation_gives_l2_stationary_isolation {b d : ℝ} (hd : d ≠ 0)
    {s : ℤ → ℝ} (hs : ∀ k, lineResidual b d s k=0) (j : ℤ)
    (S : Set (ℝ × ℝ)) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hcover : ∀ v : LatticeL2, ‖v‖ < ρ →
      (∀ k, lineResidual b d (fun i => s i+v i) k=0) →
      (s j+v j,s (j+1)+v (j+1)) ∈ S)
    (hisol : ∀ p ∈ S, dist p (s j,s (j+1)) < r → p=(s j,s (j+1))) :
    0 < min ρ r ∧ ∀ v : LatticeL2, ‖v‖ < min ρ r →
      (∀ k, lineResidual b d (fun i => s i+v i) k=0) → v=0 := by
  refine ⟨lt_min hρ hr,fun v hv hstat => ?_⟩
  have hpair := hcover v (hv.trans_le (min_le_left _ _)) hstat
  have hbound : dist (s j+v j,s (j+1)+v (j+1)) (s j,s (j+1)) < r := by
    have h0 := (lp.norm_apply_le_norm (by norm_num : (2:ENNReal)≠0) v j).trans_lt
      (hv.trans_le (min_le_right _ _))
    have h1 := (lp.norm_apply_le_norm (by norm_num : (2:ENNReal)≠0) v (j+1)).trans_lt
      (hv.trans_le (min_le_right _ _))
    simpa only [Prod.dist_eq,Real.dist_eq,add_sub_cancel_left,Real.norm_eq_abs,max_lt_iff]
      using And.intro h0 h1
  have hp := hisol _ hpair hbound
  have hu := stationary_two_coordinate_unique hd hstat hs j
    (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  apply Subtype.ext
  funext k
  have hk := congrFun hu k
  change v k=0
  change s k+v k=s k at hk
  linarith

end
end Pinning.Lattice
