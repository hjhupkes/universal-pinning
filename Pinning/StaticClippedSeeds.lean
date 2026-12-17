import Pinning.LowerClipping
import Pinning.ShiftedMonotoneSeeds

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem static_lower_clip_subsolution {a b d e : ℝ} {L : Vertex → ℝ}
    (ha : 0 < a) (hab : a < b) (ha1 : a < 1) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hemax : e ≤ clippingAllowance a b)
    (hr : ∀ x, 0 ≤ L x ∧ L x ≤ 1) (hs : ∀ x, 0 ≤ residual b d L x) :
    ∀ x, 0 ≤ residual a d (lowerClip L e) x := by
  obtain ⟨_,hg,heA,heOne,_⟩ := clipping_allowance_properties ha hab ha1
  have hg' := (mul_le_mul_of_nonneg_left hemax (by norm_num : (0:ℝ) ≤ 3)).trans hg
  have hA' := (mul_le_mul_of_nonneg_left hemax (by norm_num : (0:ℝ) ≤ 4)).trans heA
  have hOne' := (mul_le_mul_of_nonneg_left hemax (by norm_num : (0:ℝ) ≤ 4)).trans heOne
  intro x
  by_cases hx : e ≤ L x
  · exact (hs x).trans (lower_clipped_residual ha.le hd he hg' hA' hOne' hr x hx)
  · exact nonnegative_residual_at_zero hd (fun _ => le_max_left _ _) x
      (max_eq_left (by linarith))

theorem static_lower_clip_bounds {e : ℝ} {L : Vertex → ℝ}
    (he : e ≤ 1) (hr : ∀ x, 0 ≤ L x ∧ L x ≤ 1) :
    ∀ x, 0 ≤ lowerClip L e x ∧ lowerClip L e x ≤ 1-e := by
  intro x
  exact ⟨le_max_left _ _,max_le (by linarith) (by linarith [(hr x).2])⟩

theorem spatial_cone_mono_map {L : Vertex → ℝ} {g : ℝ → ℝ}
    (hc : InSpatialCone L) (hg : Monotone g) : InSpatialCone (fun x => g (L x)) := by
  refine ⟨fun n => congrArg g (hc.1 n),fun x => ?_⟩
  exact sub_nonpos.mpr (hg (sub_nonpos.mp (hc.2 x)))

theorem lower_clip_spatial_cone {e : ℝ} {L : Vertex → ℝ}
    (hc : InSpatialCone L) : InSpatialCone (lowerClip L e) := by
  apply spatial_cone_mono_map (g:=fun s => max 0 (s-e)) hc
  intro x y hxy
  exact max_le_max le_rfl (sub_le_sub_right hxy e)

theorem reflected_lower_clip_spatial_cone {e : ℝ} {L : Vertex → ℝ}
    (hc : InSpatialCone (fun x => 1-L x)) :
    InSpatialCone (fun x => 1-lowerClip L e x) := by
  have hm : Monotone (fun s : ℝ => 1-max 0 (1-s-e)) := by
    intro x y hxy
    have h := max_le_max (le_rfl : (0:ℝ) ≤ 0) (show 1-y-e ≤ 1-x-e by linarith)
    linarith
  simpa only [sub_sub_cancel,lowerClip] using spatial_cone_mono_map hc hm

theorem lower_clip_arm_limit {e : ℝ} {L : Vertex → ℝ} {j : Arm}
    (he : e ≤ 1)
    (hl : Filter.Tendsto (fun n => L (.site j n)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => lowerClip L e (.site j n)) Filter.atTop (nhds (1-e)) := by
  have hz : Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
  simpa only [lowerClip,max_eq_right (sub_nonneg.mpr he)] using hz.max (hl.sub_const e)

theorem lower_clip_le_binary_cap {e : ℝ} {L P : Vertex → ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hr : ∀ x, L x ≤ 1)
    (ho : ∀ x, L x ≤ P x) (hp : ∀ x, P x=0 ∨ P x=1) :
    ∀ x, lowerClip L e x ≤ (1-e)*P x := by
  intro x
  rcases hp x with h | h
  · have hz : lowerClip L e x=0 := max_eq_left (by linarith [ho x])
    simp [h,hz]
  · simp only [h,mul_one,lowerClip]
    exact max_le (by linarith) (by linarith [hr x])

theorem incoming_step_binary (N : ℕ) (x : Vertex) :
    incomingStep N x=0 ∨ incomingStep N x=1 := by
  cases x with
  | junction => exact Or.inl rfl
  | site j n =>
    cases j with
    | incoming => by_cases h : N ≤ n <;> simp [incomingStep,h]
    | out₁ => exact Or.inl rfl
    | out₂ => exact Or.inl rfl

theorem reflected_left_preparation_binary (N1 N2 : ℕ) (x : Vertex) :
    1-leftPreparation N1 N2 x=0 ∨ 1-leftPreparation N1 N2 x=1 := by
  cases x with
  | junction => norm_num [leftPreparation]
  | site j n =>
    cases j with
    | incoming => norm_num [leftPreparation]
    | out₁ => by_cases h : N1 ≤ n <;> simp [leftPreparation,h]
    | out₂ => by_cases h : N2 ≤ n <;> simp [leftPreparation,h]

end
end Pinning.Lattice
