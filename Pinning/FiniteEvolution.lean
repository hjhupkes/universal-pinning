import Pinning.ClippedField
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- Scalar invariance with a right derivative, including at the initial time.
    The strictly increasing auxiliary fences avoid assuming a strict inward sign. -/
theorem scalar_inward_upper {T : ℝ} {u du : ℝ → ℝ}
    (hc : ContinuousOn u (Set.Icc 0 T))
    (hder : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u (du t) (Set.Ici t) t)
    (hini : u 0 ≤ 1) (hinward : ∀ t ∈ Set.Ico 0 T, 1 ≤ u t → du t ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, u t ≤ 1 := by
  intro t ht
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε/(t+1)
  have hδ : 0 < δ := div_pos hε (by linarith [ht.1])
  have hf : ∀ s ∈ Set.Icc 0 T, u s ≤ 1+δ*(s+1) := by
    apply image_le_of_deriv_right_lt_deriv_boundary hc hder
      (B := fun s => 1+δ*(s+1)) (B' := fun _ => δ)
    · simp only [zero_add, mul_one]; linarith
    · intro s
      convert (((hasDerivAt_id s).add_const 1).const_mul δ).const_add 1 using 1 <;> simp
    · intro s hs heq
      have hge : 1 ≤ u s := by rw [heq]; nlinarith [hs.1]
      exact (hinward s hs hge).trans_lt hδ
  have h := hf t ht
  have heq : δ*(t+1)=ε := div_mul_cancel₀ ε (by linarith [ht.1] : t+1 ≠ 0)
  simpa only [heq] using h

theorem clipped_orbit_invariant {a d T : ℝ} {u : ℝ → Vertex → ℝ}
    (hd : 0 ≤ d)
    (hder : ∀ x t, t ∈ Set.Icc 0 T → HasDerivWithinAt (fun s => u s x)
      (residual a d (fun y => clip (u t y)) x) (Set.Icc 0 T) t)
    (hini : ∀ x, 0 ≤ u 0 x ∧ u 0 x ≤ 1) :
    ∀ x t, t ∈ Set.Icc 0 T → 0 ≤ u t x ∧ u t x ≤ 1 := by
  have hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Icc 0 T) :=
    fun x t ht => (hder x t ht).continuousWithinAt
  have hdr : ∀ x t, t ∈ Set.Ico 0 T → HasDerivWithinAt (fun s => u s x)
      (residual a d (fun y => clip (u t y)) x) (Set.Ici t) t := by
    intro x t ht
    exact (hder x t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  intro x t ht
  have hhi := scalar_inward_upper (hc x) (hdr x) (hini x).2
    (fun s _ hs => (clipped_residual_inward hd x).2 hs) t ht
  have hlo := scalar_inward_upper (u := fun s => 1-u s x)
    (du := fun s => -residual a d (fun y => clip (u s y)) x)
    (continuousOn_const.sub (hc x))
    (fun s hs => by simpa using (hdr x s hs).const_sub 1)
    (by linarith [(hini x).1])
    (fun s _ hs => neg_nonpos.mpr ((clipped_residual_inward hd x).1 (by linarith))) t ht
  exact ⟨by linarith, hhi⟩

def stateOfRange (U : Vertex → ℝ) (hr : ∀ x, 0 ≤ U x ∧ U x ≤ 1) : State :=
  ⟨U, memℓp_infty ⟨1, by
    rintro _ ⟨x, rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (hr x).1] using (hr x).2⟩⟩

/-- Existence on an arbitrary finite horizon, followed by invariance and removal
    of clipping. The initial profile is any actual graph profile in [0,1]. -/
theorem exists_finite_junction_orbit {a d T : ℝ} {U : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hr : ∀ x, 0 ≤ U x ∧ U x ≤ 1) :
    ∃ u : ℝ → Vertex → ℝ, u 0=U ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Icc 0 T)) ∧
      (∀ x t, t ∈ Set.Icc 0 T → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, t ∈ Set.Ioo 0 T →
        HasDerivAt (fun s => u s x) (residual a d (u t) x) t) := by
  let L : NNReal := ⟨3*d+1, by linarith⟩
  let K : NNReal := ⟨6*d+3, by linarith⟩
  let radius : NNReal := ⟨(3*d+1)*T+1, by nlinarith⟩
  let t₀ : Set.Icc 0 T := ⟨0, ⟨le_rfl, hT⟩⟩
  have hPL : IsPicardLindelof (fun _ => clippedField a d ha hd)
      t₀ (stateOfRange U hr) radius 0 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro V _; exact clippedField_norm ha hd V
    · exact (clippedField_lipschitz ha hd).lipschitzOnWith
    · change (3*d+1)*max (T-0) (0-0) ≤ ((3*d+1)*T+1)-0
      simp only [sub_zero, sub_self, max_eq_left hT]
      linarith
  obtain ⟨α, hinit, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let u : ℝ → Vertex → ℝ := fun t x => α t x
  have hder : ∀ x t, t ∈ Set.Icc 0 T → HasDerivWithinAt (fun s => u s x)
      (residual a d (fun y => clip (u t y)) x) (Set.Icc 0 T) t := by
    intro x t ht
    exact ((lp.evalCLM ℝ (fun _ : Vertex => ℝ) (⊤ : ENNReal) x).hasFDerivAt).comp_hasDerivWithinAt t (hα t ht)
  have hini : u 0=U := congrArg (fun V : State => (fun x => V x)) hinit
  have hinv := clipped_orbit_invariant hd hder (by simpa only [hini] using hr)
  refine ⟨u, hini, (fun x t ht => (hder x t ht).continuousWithinAt), hinv, ?_⟩
  intro x t ht
  have ht' : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have heq : (fun y => clip (u t y))=u t := funext (fun y => clip_eq (hinv y t ht'))
  have hdt := hder x t ht'
  rw [heq] at hdt
  exact hdt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end
end Pinning.Lattice
