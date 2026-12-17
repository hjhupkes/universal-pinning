import Pinning.BalancedFredholm

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- If the range is the orthogonal complement of the kernel, the actual
    restriction is a continuous linear equivalence. Its inverse is bounded. -/
theorem hilbert_orthogonal_restriction_inverse {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hrange : T.range=T.kerᗮ) :
    ∃ e : T.kerᗮ ≃L[ℝ] T.kerᗮ, ∀ x : T.kerᗮ, (e x:H)=T (x:H) := by
  let N := T.ker
  let K := Nᗮ
  have hmem : ∀ x, T x ∈ K := by
    intro x
    change T x ∈ T.kerᗮ
    rw [← hrange]
    exact ⟨x,rfl⟩
  let R : K →L[ℝ] K := (T.codRestrict K hmem).domRestrict K
  have hinj : Function.Injective R := by
    intro x y heq
    have hxy : T (x:H)=T (y:H) := congrArg Subtype.val heq
    have hn : (x:H)-(y:H) ∈ N := by
      change T ((x:H)-(y:H))=0
      rw [map_sub,hxy,sub_self]
    have hk : (x:H)-(y:H) ∈ K := K.sub_mem x.property y.property
    have hz : (x:H)-(y:H)=0 := N.isCompl_orthogonal.disjoint.le_bot ⟨hn,hk⟩
    exact Subtype.ext (sub_eq_zero.mp hz)
  have hsurj : Function.Surjective R := by
    intro y
    have hy : (y:H) ∈ T.range := by rw [hrange]; exact y.property
    obtain ⟨x,hx⟩ := hy
    change T x=(y:H) at hx
    obtain ⟨n,hn,z,hz,hxz⟩ := N.exists_add_mem_mem_orthogonal x
    have hzero : T n=0 := hn
    refine ⟨⟨z,hz⟩,?_⟩
    apply Subtype.ext
    change T z=(y:H)
    calc
      T z=T n+T z := by rw [hzero,zero_add]
      _=T (n+z) := (T.map_add n z).symm
      _=T x := congrArg T hxz.symm
      _=(y:H) := hx
  let e := ContinuousLinearEquiv.ofBijective R (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨e,fun _ => rfl⟩

theorem balanced_hessian_orthogonal_inverse {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    ∃ e : (balancedHessianOperator d s hs).kerᗮ ≃L[ℝ] (balancedHessianOperator d s hs).kerᗮ,
      ∀ x : (balancedHessianOperator d s hs).kerᗮ,
        (e x:LatticeL2)=balancedHessianOperator d s hs (x:LatticeL2) :=
  hilbert_orthogonal_restriction_inverse _ (balanced_hessian_range_eq_orthogonal_kernel hd hs hsum)

/-- Complete compactness/Fredholm/inverse conclusions for the exact
    operator, with only the already certified range and finite action. -/
theorem balanced_hessian_fredholm_package {d : ℝ} (hd : 0 ≤ d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s)) :
    IsCompactOperator (balancedHessianOperator d s hs-balancedBaseOperator d) ∧
      (balancedBaseOperator d).IsInvertible ∧ (balancedHessianOperator d s hs).IsFredholm ∧
      (balancedHessianOperator d s hs).range=(balancedHessianOperator d s hs).kerᗮ ∧
      ∃ e : (balancedHessianOperator d s hs).kerᗮ ≃L[ℝ] (balancedHessianOperator d s hs).kerᗮ,
        ∀ x : (balancedHessianOperator d s hs).kerᗮ,
          (e x:LatticeL2)=balancedHessianOperator d s hs (x:LatticeL2) := by
  exact ⟨balanced_hessian_compact_perturbation hd hs hsum,balanced_base_invertible hd,
    balanced_hessian_fredholm hd hs hsum,balanced_hessian_range_eq_orthogonal_kernel hd hs hsum,
    balanced_hessian_orthogonal_inverse hd hs hsum⟩

end
end Pinning.Lattice
