import Pinning.BalancedOrthogonalInverse

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def positiveLattice : Submodule ℝ LatticeL2 where
  carrier := {v | ∀ k : ℤ, k ≤ 0 → v k=0}
  zero_mem' := by intro k hk; rfl
  add_mem' := by intro x y hx hy k hk; change x k+y k=0; rw [hx k hk,hy k hk,add_zero]
  smul_mem' := by intro c x hx k hk; change c*x k=0; rw [hx k hk,mul_zero]

theorem positive_lattice_closed : IsClosed (positiveLattice : Set LatticeL2) := by
  change IsClosed {v : LatticeL2 | ∀ k : ℤ, k ≤ 0 → v k=0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun k => isClosed_iInter (fun _ =>
    isClosed_eq (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 k).continuous continuous_const))

instance positiveLatticeComplete : CompleteSpace positiveLattice :=
  positive_lattice_closed.completeSpace_coe

theorem positive_single_mem {k : ℤ} (hk : 0 < k) (a : ℝ) :
    (lp.single 2 k a : LatticeL2) ∈ positiveLattice := by
  intro j hj
  change (Pi.single k a : ℤ → ℝ) j=0
  simp [show j ≠ k by omega]

theorem positive_projection_coordinate (x : LatticeL2) {k : ℤ} (hk : 0 < k) :
    (positiveLattice.orthogonalProjectionOnto x:LatticeL2) k=x k := by
  let e : positiveLattice := ⟨lp.single 2 k (1:ℝ),positive_single_mem hk 1⟩
  have h := positiveLattice.inner_orthogonalProjectionOnto_eq_of_mem_left e x
  change inner ℝ (lp.single 2 k (1:ℝ) : LatticeL2)
    (positiveLattice.orthogonalProjectionOnto x:LatticeL2)=
    inner ℝ (lp.single 2 k (1:ℝ) : LatticeL2) x at h
  simpa only [lp.inner_single_left,Real.inner_apply,one_mul] using h

theorem positive_projection_zero_iff (x : LatticeL2) :
    positiveLattice.orthogonalProjectionOnto x=0 ↔ ∀ k : ℤ, 0 < k → x k=0 := by
  constructor
  · intro h k hk
    have hc := positive_projection_coordinate x hk
    rw [h] at hc
    exact hc.symm
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    funext k
    by_cases hk : 0 < k
    · rw [positive_projection_coordinate x hk,h k hk]
      rfl
    · exact (positiveLattice.orthogonalProjectionOnto x).property k (by omega)

def dirichletBaseOperator (d : ℝ) : positiveLattice →L[ℝ] positiveLattice :=
  positiveLattice.orthogonalProjectionOnto ∘L (balancedBaseOperator d ∘L positiveLattice.subtypeL)

theorem dirichlet_base_coercive {d : ℝ} (hd : 0 ≤ d) (x : positiveLattice) :
    (1/2)*‖x‖^2 ≤ inner ℝ (dirichletBaseOperator d x) x := by
  change (1/2)*‖x‖^2 ≤ inner ℝ
    (positiveLattice.orthogonalProjectionOnto (balancedBaseOperator d (x:LatticeL2))) x
  rw [positiveLattice.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact balanced_base_coercive hd (x:LatticeL2)

theorem dirichlet_base_invertible {d : ℝ} (hd : 0 ≤ d) :
    (dirichletBaseOperator d).IsInvertible :=
  coercive_hilbert_operator_invertible _ (by norm_num : (0:ℝ)<1/2)
    (dirichlet_base_coercive hd)

end
end Pinning.Lattice
