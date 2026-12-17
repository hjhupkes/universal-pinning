import Pinning.IteratedComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- Classical sub/supersolution comparison on the entire infinite junction graph.
    Continuity at the time endpoints, the range, and the differential inequalities
    on the open time interval are explicit; no solution existence is asserted. -/
theorem classical_junction_comparison {a d T : ℝ} {u v du dv : ℝ → Vertex → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (huc : ∀ x, ContinuousOn (fun t => u t x) (Set.Icc 0 T))
    (hvc : ∀ x, ContinuousOn (fun t => v t x) (Set.Icc 0 T))
    (hdu : ∀ x t, t ∈ Set.Ioo 0 T → HasDerivAt (fun s => u s x) (du t x) t)
    (hdv : ∀ x t, t ∈ Set.Ioo 0 T → HasDerivAt (fun s => v s x) (dv t x) t)
    (hur : ∀ x t, t ∈ Set.Icc 0 T → 0 ≤ u t x ∧ u t x ≤ 1)
    (hvr : ∀ x t, t ∈ Set.Icc 0 T → 0 ≤ v t x ∧ v t x ≤ 1)
    (hsub : ∀ x t, t ∈ Set.Ioo 0 T → du t x ≤ residual a d (u t) x)
    (hsuper : ∀ x t, t ∈ Set.Ioo 0 T → residual a d (v t) x ≤ dv t x)
    (hinitial : ∀ x, u 0 x ≤ v 0 x) :
    ∀ x t, t ∈ Set.Icc 0 T → u t x ≤ v t x := by
  let K := 3*d+1
  let M := 3*d+2
  let z : ℝ → Vertex → ℝ := fun t x => Real.exp (K*t)*(u t x-v t x)
  let dz : ℝ → Vertex → ℝ := fun t x => Real.exp (K*t)*
    (du t x-dv t x+K*(u t x-v t x))
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hzc : ∀ x, ContinuousOn (fun t => z t x) (Set.Icc 0 T) := by
    intro x
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((huc x).sub (hvc x))
  have hzd : ∀ x t, t ∈ Set.Ioo 0 T → HasDerivAt (fun s => z s x) (dz t x) t := by
    intro x t ht
    have he := (Real.hasDerivAt_exp (K*t)).comp t ((hasDerivAt_id t).const_mul K)
    convert he.mul ((hdu x t ht).sub (hdv x t ht)) using 1 <;>
      (try funext s) <;> (try dsimp [z, dz, id]) <;> ring
  have hzb : ∀ x t, t ∈ Set.Icc 0 T → z t x ≤ Real.exp (K*T) := by
    intro x t ht
    have hw : u t x-v t x ≤ 1 := by linarith [(hur x t ht).2, (hvr x t ht).1]
    have he := mul_le_mul_of_nonneg_left hw (Real.exp_pos (K*t)).le
    have hm : Real.exp (K*t) ≤ Real.exp (K*T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)
    dsimp [z]
    linarith
  have hstep : ∀ B : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, 0 ≤ B t) →
      (∀ x t, t ∈ Set.Icc 0 T → z t x ≤ B t) →
      ∀ x t, t ∈ Set.Ioo 0 T → dz t x ≤ M*B t := by
    intro B hB hz x t ht
    have ht' : t ∈ Set.Icc 0 T := ⟨ht.1.le,ht.2.le⟩
    have he : 0 < Real.exp (K*t) := Real.exp_pos _
    have hdiff : ∀ y, u t y-v t y ≤ B t/Real.exp (K*t) := by
      intro y
      apply (le_div_iff₀ he).mpr
      simpa only [z, mul_comm] using hz y t ht'
    have hr := cooperative_residual_bound ha₀ ha₁ hd (div_nonneg (hB t ht') he.le)
      (fun y => hur y t ht') (fun y => hvr y t ht') hdiff x
    have hle : du t x-dv t x+K*(u t x-v t x) ≤ M*(B t/Real.exp (K*t)) := by
      dsimp [K, M]
      linarith [hsub x t ht, hsuper x t ht]
    have hm := mul_le_mul_of_nonneg_left hle he.le
    have hid : Real.exp (K*t)*(M*(B t/Real.exp (K*t)))=M*B t := by
      field_simp
    exact hm.trans_eq hid
  have hz := iterated_comparison_zero (Real.exp_pos (K*T)).le hM hT hzc hzd
    (by intro x; simpa [z] using sub_nonpos.mpr (hinitial x)) hzb hstep
  intro x t ht
  by_contra h
  have hp := mul_pos (Real.exp_pos (K*t)) (sub_pos.mpr (lt_of_not_ge h))
  exact (not_lt_of_ge (hz x t ht)) hp

/-- The displayed stationary-barrier comparison in Section 3, for a supplied
    classical solution in [0,1]. Existence and invariance are not hidden hypotheses. -/
theorem classical_barrier_bounds {a d T : ℝ} {u : ℝ → Vertex → ℝ} {L U : Vertex → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hcont : ∀ x, ContinuousOn (fun t => u t x) (Set.Icc 0 T))
    (hODE : ∀ x t, t ∈ Set.Ioo 0 T →
      HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hrange : ∀ x t, t ∈ Set.Icc 0 T → 0 ≤ u t x ∧ u t x ≤ 1)
    (hLr : ∀ x, 0 ≤ L x ∧ L x ≤ 1) (hUr : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hL : ∀ x, 0 ≤ residual a d L x) (hU : IsSupersolution a d U)
    (hinitial : ∀ x, L x ≤ u 0 x ∧ u 0 x ≤ U x) :
    ∀ x t, t ∈ Set.Icc 0 T → L x ≤ u t x ∧ u t x ≤ U x := by
  have hlo := classical_junction_comparison ha₀ ha₁ hd hT
    (u := fun _ => L) (v := u) (du := fun _ _ => 0)
    (dv := fun t x => residual a d (u t) x)
    (fun _ => continuous_const.continuousOn) hcont
    (fun x t _ => hasDerivAt_const t (L x)) hODE
    (fun x _ _ => hLr x) hrange (fun x _ _ => hL x) (fun _ _ _ => le_rfl)
    (fun x => (hinitial x).1)
  have hhi := classical_junction_comparison ha₀ ha₁ hd hT
    (u := u) (v := fun _ => U) (du := fun t x => residual a d (u t) x)
    (dv := fun _ _ => 0) hcont (fun _ => continuous_const.continuousOn)
    hODE (fun x t _ => hasDerivAt_const t (U x))
    hrange (fun x _ _ => hUr x) (fun _ _ _ => le_rfl) (fun x _ _ => hU x)
    (fun x => (hinitial x).2)
  exact fun x t ht => ⟨hlo x t ht, hhi x t ht⟩

theorem global_solution_comparison {a d : ℝ} {u v : ℝ → Vertex → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d)
    (huc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hvc : ∀ x, ContinuousOn (fun t => v t x) (Set.Ici 0))
    (huODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hvODE : ∀ x t, 0 < t → HasDerivAt (fun s => v s x) (residual a d (v t) x) t)
    (hur : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hvr : ∀ x t, 0 ≤ t → 0 ≤ v t x ∧ v t x ≤ 1)
    (hinitial : ∀ x, u 0 x ≤ v 0 x) :
    ∀ x t, 0 ≤ t → u t x ≤ v t x := by
  intro x T hT
  exact classical_junction_comparison ha₀ ha₁ hd hT
    (fun y => (huc y).mono (fun _ ht => ht.1))
    (fun y => (hvc y).mono (fun _ ht => ht.1))
    (fun y t ht => huODE y t ht.1) (fun y t ht => hvODE y t ht.1)
    (fun y t ht => hur y t ht.1) (fun y t ht => hvr y t ht.1)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) hinitial x T ⟨hT,le_rfl⟩

end
end Pinning.Lattice
