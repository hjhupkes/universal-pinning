import Pinning.SpatialEdges

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- The full spatial order cone is invariant for actual global junction
    orbits. No supremum attainment or differential inequality for a supremum
    is assumed; bounded iterated scalar comparison handles all edges. -/
theorem junction_spatial_cone_preserved {a d : ℝ} {Q : Vertex → ℝ} {u : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hu : IsGlobalJunctionOrbit a d Q u)
    (hQ : InSpatialCone Q) : ∀ t, 0 ≤ t → InSpatialCone (u t) := by
  have hsym := outgoing_symmetry_preserved ha hd hu hQ.1
  intro T hT
  refine ⟨hsym T hT,fun x => ?_⟩
  let K := 3*d+1
  let M := 4*d+2
  let w : ℝ → Vertex → ℝ := fun t y => Real.exp (K*t)*reverseEdgeGap (u t) y
  let dw : ℝ → Vertex → ℝ := fun t y => Real.exp (K*t)*
    (residual a d (u t) (edgeLow y)-residual a d (u t) (edgeHigh y)+K*reverseEdgeGap (u t) y)
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hwc : ∀ y, ContinuousOn (fun t => w t y) (Set.Icc 0 T) := by
    intro y
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((hu.2.1 (edgeLow y)).mono (fun t (ht : t ∈ Set.Icc (0:ℝ) T) => ht.1)).sub
        ((hu.2.1 (edgeHigh y)).mono (fun t (ht : t ∈ Set.Icc (0:ℝ) T) => ht.1)))
  have hwd : ∀ y t, t ∈ Set.Ioo 0 T → HasDerivAt (fun s => w s y) (dw t y) t := by
    intro y t ht
    have he := (Real.hasDerivAt_exp (K*t)).comp t ((hasDerivAt_id t).const_mul K)
    convert he.mul ((hu.2.2.2 (edgeLow y) t ht.1).sub
      (hu.2.2.2 (edgeHigh y) t ht.1)) using 1 <;>
      (try funext s) <;> (try dsimp [w,dw,reverseEdgeGap,id]); ring
  have hbound : ∀ y t, t ∈ Set.Icc 0 T → w t y ≤ Real.exp (K*T) := by
    intro y t ht
    have hgap : reverseEdgeGap (u t) y ≤ 1 := by
      dsimp [reverseEdgeGap]
      linarith [(hu.2.2.1 (edgeLow y) t ht.1).2,(hu.2.2.1 (edgeHigh y) t ht.1).1]
    have hm := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (K*t)).le
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)
    dsimp [w]
    linarith
  have hstep : ∀ B : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, 0 ≤ B t) →
      (∀ y t, t ∈ Set.Icc 0 T → w t y ≤ B t) →
      ∀ y t, t ∈ Set.Ioo 0 T → dw t y ≤ M*B t := by
    intro B hB hw y t ht
    have ht' : t ∈ Set.Icc 0 T := ⟨ht.1.le,ht.2.le⟩
    have he : 0 < Real.exp (K*t) := Real.exp_pos _
    have hg : ∀ z, reverseEdgeGap (u t) z ≤ B t/Real.exp (K*t) := by
      intro z
      apply (le_div_iff₀ he).mpr
      simpa only [w,mul_comm] using hw z t ht'
    have hb := spatial_cooperative_bound ha hd (div_nonneg (hB t ht') he.le)
      (fun z => hu.2.2.1 z t ht'.1) (hsym t ht'.1) hg y
    have hm := mul_le_mul_of_nonneg_left hb he.le
    have hi : Real.exp (K*t)*((4*d+2)*(B t/Real.exp (K*t)))=M*B t := by
      dsimp [M]; field_simp
    exact hm.trans_eq hi
  have hzero := iterated_comparison_zero (Real.exp_pos (K*T)).le hM hT hwc hwd
    (by intro y; simpa [w,hu.1] using hQ.2 y) hbound hstep
  have hw0 := hzero x T ⟨hT,le_rfl⟩
  dsimp [w] at hw0
  by_contra h
  exact (not_lt_of_ge hw0) (mul_pos (Real.exp_pos _) (lt_of_not_ge h))

end
end Pinning.Lattice
