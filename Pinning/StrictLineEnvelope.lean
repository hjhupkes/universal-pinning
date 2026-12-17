import Pinning.TailMaximum
import Pinning.MergedConnectionLine
import Pinning.LatticeStrictOrder

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- An attaining index can only use the exceptional equation if its
    right neighbour does not exceed its value. -/
theorem tail_maximum_subsolution {a d : ℝ} {w : ℤ → ℝ}
    (hd : 0 ≤ d) (hp : ∀ k, 0 < w k)
    (hl : Filter.Tendsto w Filter.atTop (nhds 0))
    (hs : ∀ k, k ≠ 0 → 0 ≤ lineResidual a d w k)
    (hh : w 1 ≤ w 0 → 0 ≤ lineResidual a d w 0) :
    ∀ k, 0 ≤ lineResidual a d (tailMaximum w) k := by
  intro k
  obtain ⟨j,hj,he,hmax⟩ := tail_maximum_attained hp hl k
  have hsource : 0 ≤ lineResidual a d w j := by
    by_cases hz : j=0
    · subst j
      exact hh (hmax 1 (by omega))
    · exact hs j hz
  have hleft : w (j-1) ≤ tailMaximum w (k-1) := tail_maximum_dominates hp hl (by omega)
  have hright : w (j+1) ≤ tailMaximum w (k+1) := tail_maximum_dominates hp hl (by omega)
  have hdiff := mul_nonneg hd (show 0 ≤ tailMaximum w (k-1)-w (j-1)+
      tailMaximum w (k+1)-w (j+1) by linarith)
  rw [lineResidual,he]
  dsimp [lineResidual,ray] at *
  linarith

theorem merged_tail_maximum_subsolution {a d : ℝ} {W : Vertex → ℝ}
    (hd : 0 < d) (hW : IsStationaryConnection a d W) :
    ∀ k, 0 ≤ lineResidual a d (tailMaximum (mergedLine W)) k := by
  apply tail_maximum_subsolution hd.le (fun k => (merged_line_strict_range hd hW k).1)
    (merged_line_right_limit hd hW) (fun k hk => merged_line_off_hub_subsolution hd.le hW.1 hk)
  intro hh
  rw [merged_line_hub_residual (hW.1 .junction)]
  change max (W (.site .out₁ 0)) (W (.site .out₂ 0)) ≤ W .junction at hh
  have hm : min (W (.site .out₁ 0)) (W (.site .out₂ 0)) ≤
      max (W (.site .out₁ 0)) (W (.site .out₂ 0)) := (min_le_left _ _).trans (le_max_left _ _)
  exact mul_nonneg hd.le (sub_nonneg.mpr (hm.trans hh))

theorem merged_tail_maximum_strict_somewhere {a d : ℝ} {W : Vertex → ℝ}
    (hd : 0 < d) (hW : IsStationaryConnection a d W) :
    ∃ k, 0 < lineResidual a d (tailMaximum (mergedLine W)) k := by
  let w := mergedLine W
  let s := tailMaximum w
  have hr : ∀ k, 0 < w k ∧ w k < 1 := merged_line_strict_range hd hW
  have hright : Filter.Tendsto w Filter.atTop (nhds 0) := merged_line_right_limit hd hW
  have hsr := tail_maximum_strict_range hr hright
  have hsm := tail_maximum_antitone (fun k => (hr k).1) hright
  have hsl := tail_maximum_right_limit (fun k => (hr k).1) hright
  by_contra hn
  push Not at hn
  have hstat : ∀ k, lineResidual a d s k=0 := fun k =>
    le_antisymm (hn k) (merged_tail_maximum_subsolution hd hW k)
  have hdec := stationary_positive_antitone_strict_step hd hstat hsm (fun k => (hsr k).1) hsl
  have heq : ∀ k, s k=w k := by
    intro k
    obtain ⟨j,hj,he,_⟩ := tail_maximum_attained (fun k => (hr k).1) hright k
    have hjk : j=k := by
      by_contra hne
      have hkj : k+1 ≤ j := by omega
      have hbad : s k ≤ s (k+1) := by
        rw [show s k=w j from he]
        exact tail_maximum_dominates (fun k => (hr k).1) hright hkj
      exact (not_le_of_gt (hdec k)) hbad
    simpa only [hjk] using he
  have hgap := hdec 0
  rw [heq,heq] at hgap
  change max (W (.site .out₁ 0)) (W (.site .out₂ 0)) < W .junction at hgap
  have hm : min (W (.site .out₁ 0)) (W (.site .out₂ 0)) ≤
      max (W (.site .out₁ 0)) (W (.site .out₂ 0)) := (min_le_left _ _).trans (le_max_left _ _)
  have hpos := mul_pos hd (sub_pos.mpr (hm.trans_lt hgap))
  have hh : lineResidual a d (mergedLine W) 0=0 := by simpa only [lineResidual,heq] using hstat 0
  rw [merged_line_hub_residual (hW.1 .junction)] at hh
  linarith

/-- Entire manuscript strict-envelope lemma, with no symmetry or spatial
    monotonicity assumption on the supplied junction connection. -/
theorem strict_ordinary_lattice_envelope {a d : ℝ} {W : Vertex → ℝ}
    (hd : 0 < d) (hW : IsStationaryConnection a d W) :
    ∃ s : ℤ → ℝ, (∀ k, 0 < s k ∧ s k < 1) ∧ Antitone s ∧
      (∀ k, 0 ≤ lineResidual a d s k) ∧
      Filter.Tendsto s Filter.atBot (nhds 1) ∧
      Filter.Tendsto s Filter.atTop (nhds 0) ∧ ∃ k, 0 < lineResidual a d s k := by
  have hr := merged_line_strict_range hd hW
  have hl := merged_line_right_limit hd hW
  exact ⟨tailMaximum (mergedLine W),tail_maximum_strict_range hr hl,
    tail_maximum_antitone (fun k => (hr k).1) hl,
    merged_tail_maximum_subsolution hd hW,
    tail_maximum_left_limit hr hl (merged_line_left_limit hd hW),
    tail_maximum_right_limit (fun k => (hr k).1) hl,
    merged_tail_maximum_strict_somewhere hd hW⟩

end
end Pinning.Lattice
