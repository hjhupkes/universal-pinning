import Pinning.WeakComparison
import Pinning.EvolutionApplications

set_option autoImplicit false
open MeasureTheory
namespace Pinning.Lattice
noncomputable section

/-- The endpoint-continuous classical solution is Lipschitz on the whole
    closed interval when its interior derivative has a uniform bound. -/
theorem classical_interval_lipschitz {T : ℝ} {q dq : ℝ → ℝ} (C : NNReal)
    (hc : ContinuousOn q (Set.Icc 0 T))
    (hder : ∀ t ∈ Set.Ioo 0 T, HasDerivAt q (dq t) t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, |dq t| ≤ C) :
    LipschitzOnWith C q (Set.Icc 0 T) := by
  have hord : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, s ≤ t →
      |q t-q s| ≤ C*|t-s| := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with heq | hlt
    · subst t; simp
    · obtain ⟨r, hr, heq⟩ := exists_hasDerivAt_eq_slope q dq hlt
        (hc.mono (fun x hx => ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩))
        (fun x hx => hder x ⟨hs.1.trans_lt hx.1, hx.2.trans_le ht.2⟩)
      have hr' : r ∈ Set.Ioo 0 T := ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩
      have hid : dq r*(t-s)=q t-q s :=
        (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp heq
      rw [← hid, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound r hr') (abs_nonneg _)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (q s) (q t), abs_sub_comm s t]
    exact hord s hs t ht hst
  · rw [Real.dist_eq, Real.dist_eq]
    exact hord t ht s hs hts

theorem classical_orbit_ac {a d : ℝ} {u : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (hc : ∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0))
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t)
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) :
    ∀ T, 0 ≤ T → ∀ x, AbsolutelyContinuousOnInterval (fun t => u t x) 0 T := by
  intro T hT x
  have hl := classical_interval_lipschitz (T := T) (q := fun t => u t x)
    (dq := fun t => residual a d (u t) x) ⟨3*d+1,by linarith⟩
    ((hc x).mono (fun _ ht => ht.1)) (fun t ht => hODE x t ht.1)
    (fun t ht => residual_abs_bound ha hd (fun y => hr y t ht.1.le) x)
  exact (show LipschitzOnWith _ _ (Set.uIcc 0 T) from
    by simpa only [Set.uIcc_of_le hT] using hl).absolutelyContinuousOnInterval

theorem global_ac_junction_comparison {a d : ℝ} {u v du dv : ℝ → Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (huc : ∀ T, 0 ≤ T → ∀ x, AbsolutelyContinuousOnInterval (fun t => u t x) 0 T)
    (hvc : ∀ T, 0 ≤ T → ∀ x, AbsolutelyContinuousOnInterval (fun t => v t x) 0 T)
    (hu : ∀ x, ∀ᵐ t ∂volume, 0 ≤ t →
      HasDerivAt (fun s => u s x) (du t x) t ∧ du t x ≤ residual a d (u t) x)
    (hv : ∀ x, ∀ᵐ t ∂volume, 0 ≤ t →
      HasDerivAt (fun s => v s x) (dv t x) t ∧ residual a d (v t) x ≤ dv t x)
    (hur : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hvr : ∀ x t, 0 ≤ t → 0 ≤ v t x ∧ v t x ≤ 1)
    (hini : ∀ x, u 0 x ≤ v 0 x) :
    ∀ x t, 0 ≤ t → u t x ≤ v t x := by
  intro x T hT
  apply ac_junction_comparison ha hd hT (huc T hT) (hvc T hT)
    (fun y => (hu y).mono (fun t ht hs => ht hs.1))
    (fun y => (hv y).mono (fun t ht hs => ht hs.1))
    (fun y t ht => hur y t ht.1) (fun y t ht => hvr y t ht.1) hini x T ⟨hT,le_rfl⟩

theorem classical_orbit_ae_equation {a d : ℝ} {u : ℝ → Vertex → ℝ}
    (hODE : ∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) :
    ∀ x, ∀ᵐ t ∂volume, 0 ≤ t →
      HasDerivAt (fun s => u s x) (residual a d (u t) x) t := by
  intro x
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht hnonneg
  exact hODE x t (lt_of_le_of_ne hnonneg ht.symm)

end
end Pinning.Lattice
