import Pinning.SignedLineGeometry

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem stationary_antitone_flat_neighbours {a d : ℝ} {v : ℤ → ℝ}
    (hd : 0 < d) (hs : ∀ k, lineResidual a d v k=0) (hm : Antitone v)
    {k : ℤ} (he : v (k+1)=v k) :
    f a (v k)=0 ∧ v (k-1)=v k ∧ v (k+2)=v k := by
  have hl := hm (show k-1 ≤ k by omega)
  have hr := hm (show k+1 ≤ k+2 by omega)
  have h1 := hs k
  have h2 := hs (k+1)
  dsimp [lineResidual,ray] at h1 h2
  rw [he] at h1 hr
  rw [show k+1-1=k by omega,show k+1+1=k+2 by omega,he] at h2
  have hf : f a (v k)=0 := by nlinarith
  exact ⟨hf,by nlinarith,by nlinarith⟩

theorem stationary_positive_antitone_strict_step {a d : ℝ} {v : ℤ → ℝ}
    (hd : 0 < d) (hs : ∀ k, lineResidual a d v k=0) (hm : Antitone v)
    (hp : ∀ k, 0 < v k) (hl : Filter.Tendsto v Filter.atTop (nhds 0)) (k : ℤ) :
    v (k+1) < v k := by
  apply lt_of_le_of_ne (hm (show k ≤ k+1 by omega))
  intro he
  have hpair : ∀ n : ℕ, v (k+(n:ℤ))=v k ∧ v (k+(n:ℤ)+1)=v k := by
    intro n
    induction n with
    | zero => simpa using (show v k=v k ∧ v (k+1)=v k from ⟨rfl,he⟩)
    | succ n ih =>
      have hnext := (stationary_antitone_flat_neighbours hd hs hm (ih.2.trans ih.1.symm)).2.2
      constructor
      · simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using ih.2
      · simpa only [Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℤ)+1=2 by norm_num] using hnext.trans ih.1
  have hconst : Filter.Tendsto (fun _ : ℤ => v k) Filter.atTop (nhds 0) := by
    apply hl.congr'
    refine Filter.eventually_atTop.mpr ⟨k,fun j hj => ?_⟩
    have heq : k+((j-k).toNat:ℤ)=j := by omega
    rw [← heq]
    exact (hpair (j-k).toNat).1
  have hz : v k=0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact (ne_of_gt (hp k)) hz

end
end Pinning.Lattice
