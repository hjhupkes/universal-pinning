import Pinning.FiniteEvolution
import Pinning.TimeComparison
import Mathlib.Topology.Algebra.Order.Floor

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def IsFiniteOrbit (a d T : ℝ) (U : Vertex → ℝ) (u : ℝ → Vertex → ℝ) : Prop :=
  u 0=U ∧
  (∀ x, ContinuousOn (fun t => u t x) (Set.Icc 0 T)) ∧
  (∀ x t, t ∈ Set.Icc 0 T → 0 ≤ u t x ∧ u t x ≤ 1) ∧
  (∀ x t, t ∈ Set.Ioo 0 T →
    HasDerivAt (fun s => u s x) (residual a d (u t) x) t)

/-- Uniqueness on the overlap of two finite-horizon solutions. -/
theorem finite_orbit_unique {a d T S : ℝ} {U : Vertex → ℝ} {u v : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (hu : IsFiniteOrbit a d T U u) (hv : IsFiniteOrbit a d S U v)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (htS : t ≤ S) : ∀ x, u t x=v t x := by
  have hle : ∀ x, u t x ≤ v t x := by
    apply fun x => classical_junction_comparison ha.1 ha.2 hd ht
      (fun y => (hu.2.1 y).mono (fun s hs => ⟨hs.1, hs.2.trans htT⟩))
      (fun y => (hv.2.1 y).mono (fun s hs => ⟨hs.1, hs.2.trans htS⟩))
      (fun y s hs => hu.2.2.2 y s ⟨hs.1, hs.2.trans_le htT⟩)
      (fun y s hs => hv.2.2.2 y s ⟨hs.1, hs.2.trans_le htS⟩)
      (fun y s hs => hu.2.2.1 y s ⟨hs.1, hs.2.trans htT⟩)
      (fun y s hs => hv.2.2.1 y s ⟨hs.1, hs.2.trans htS⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun y => by rw [hu.1, hv.1]) x t ⟨ht,le_rfl⟩
  have hge : ∀ x, v t x ≤ u t x := by
    apply fun x => classical_junction_comparison ha.1 ha.2 hd ht
      (fun y => (hv.2.1 y).mono (fun s hs => ⟨hs.1, hs.2.trans htS⟩))
      (fun y => (hu.2.1 y).mono (fun s hs => ⟨hs.1, hs.2.trans htT⟩))
      (fun y s hs => hv.2.2.2 y s ⟨hs.1, hs.2.trans_le htS⟩)
      (fun y s hs => hu.2.2.2 y s ⟨hs.1, hs.2.trans_le htT⟩)
      (fun y s hs => hv.2.2.1 y s ⟨hs.1, hs.2.trans htS⟩)
      (fun y s hs => hu.2.2.1 y s ⟨hs.1, hs.2.trans htT⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun y => by rw [hu.1, hv.1]) x t ⟨ht,le_rfl⟩
  exact fun x => le_antisymm (hle x) (hge x)

/-- A genuine global [0,1]-valued classical orbit for every [0,1] initial
    profile. Consistency on overlapping intervals is proved before gluing. -/
theorem exists_global_junction_orbit {a d : ℝ} {U : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hr : ∀ x, 0 ≤ U x ∧ U x ≤ 1) :
    ∃ u : ℝ → Vertex → ℝ, u 0=U ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) := by
  have hex : ∀ N : ℕ, ∃ v, IsFiniteOrbit a d ((N:ℝ)+1) U v :=
    fun N => exists_finite_junction_orbit ha hd (by positivity) hr
  choose v hv using hex
  let index : ℝ → ℕ := fun t => Nat.ceil (max 0 t)
  have hindex : ∀ t, t ≤ (index t:ℝ)+1 := by
    intro t
    have h := Nat.le_ceil (max 0 t)
    have h' := le_max_right (0:ℝ) t
    change t ≤ (Nat.ceil (max 0 t):ℝ)+1
    linarith
  let u : ℝ → Vertex → ℝ := fun t x => v (index t) t x
  have hpatch : ∀ N : ℕ, ∀ t ∈ Set.Icc 0 ((N:ℝ)+1), u t=v N t := by
    intro N t ht
    exact funext (finite_orbit_unique ha hd (hv (index t)) (hv N) ht.1 (hindex t) ht.2)
  have huc : ∀ N : ℕ, ∀ x, ContinuousOn (fun t => u t x) (Set.Icc 0 ((N:ℝ)+1)) := by
    intro N x
    apply (hv N).2.1 x |>.congr
    intro t ht
    exact congrFun (hpatch N t ht) x
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · exact (hpatch 0 0 ⟨le_rfl, by norm_num⟩).trans (hv 0).1
  · intro x t ht
    let N := Nat.ceil (max 0 t)
    have hlt : t < (N:ℝ)+1 := by
      have h := Nat.le_ceil (max 0 t)
      have h' := le_max_right (0:ℝ) t
      dsimp [N]; linarith
    have hmem : Set.Icc 0 ((N:ℝ)+1) ∈ nhdsWithin t (Set.Ici 0) := by
      apply Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds hlt)))
      intro s hs
      exact ⟨hs.1,hs.2.le⟩
    exact (huc N x t ⟨ht,hlt.le⟩).mono_of_mem_nhdsWithin hmem
  · intro x t ht
    exact (hv (index t)).2.2.1 x t ⟨ht,hindex t⟩
  · intro x t ht
    let N := Nat.ceil (max 0 t)
    have hlt : t < (N:ℝ)+1 := by
      have h := Nat.le_ceil (max 0 t)
      have h' := le_max_right (0:ℝ) t
      dsimp [N]; linarith
    have heq : (fun s => v N s x) =ᶠ[nhds t] (fun s => u s x) := by
      filter_upwards [Icc_mem_nhds ht hlt] with s hs
      exact (congrFun (hpatch N s hs) x).symm
    have hdv := (hv N).2.2.2 x t ⟨ht,hlt⟩
    rw [← hpatch N t ⟨ht.le,hlt.le⟩] at hdv
    exact hdv.congr_of_eventuallyEq heq.symm

end
end Pinning.Lattice
