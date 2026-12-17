import Pinning.Potential
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- Anchoring by 0 implements the manuscript's empty-set convention. -/
def rightThreshold (P : ℝ → Prop) := sSup (insert 0 {a : ℝ | 0<a ∧ a<1 ∧ P a})
/-- Anchoring by 1 implements the manuscript's empty-set convention. -/
def leftThreshold (P : ℝ → Prop) := sInf (insert 1 {a : ℝ | 0<a ∧ a<1 ∧ P a})

theorem rightThreshold_empty {P : ℝ → Prop}
    (h : {a : ℝ | 0<a ∧ a<1 ∧ P a}=∅) : rightThreshold P=0 := by
  unfold rightThreshold
  rw [h]
  simp

theorem leftThreshold_empty {P : ℝ → Prop}
    (h : {a : ℝ | 0<a ∧ a<1 ∧ P a}=∅) : leftThreshold P=1 := by
  unfold leftThreshold
  rw [h]
  simp

theorem rightThreshold_nonempty {P : ℝ → Prop}
    (hne : {a : ℝ | 0<a ∧ a<1 ∧ P a}.Nonempty) :
    rightThreshold P=sSup {a : ℝ | 0<a ∧ a<1 ∧ P a} := by
  let S := {a : ℝ | 0<a ∧ a<1 ∧ P a}
  have hbdd : BddAbove S := ⟨1, fun _ h => h.2.1.le⟩
  have hibdd : BddAbove (insert 0 S) := ⟨1, by
    intro x hx
    rcases hx with rfl | hx
    · norm_num
    · exact hx.2.1.le⟩
  obtain ⟨x, hx⟩ := hne
  have hs₀ : 0≤sSup S := hx.1.le.trans (le_csSup hbdd hx)
  apply le_antisymm
  · apply csSup_le (Set.insert_nonempty _ _)
    intro y hy
    rcases hy with rfl | hy
    · exact hs₀
    · exact le_csSup hbdd hy
  · apply csSup_le ⟨x, hx⟩
    intro y hy
    exact le_csSup hibdd (Set.mem_insert_of_mem 0 hy)

theorem leftThreshold_nonempty {P : ℝ → Prop}
    (hne : {a : ℝ | 0<a ∧ a<1 ∧ P a}.Nonempty) :
    leftThreshold P=sInf {a : ℝ | 0<a ∧ a<1 ∧ P a} := by
  let S := {a : ℝ | 0<a ∧ a<1 ∧ P a}
  have hbdd : BddBelow S := ⟨0, fun _ h => h.1.le⟩
  have hibdd : BddBelow (insert 1 S) := ⟨0, by
    intro x hx
    rcases hx with rfl | hx
    · norm_num
    · exact hx.1.le⟩
  obtain ⟨x, hx⟩ := hne
  have hs₁ : sInf S≤1 := (csInf_le hbdd hx).trans hx.2.1.le
  apply le_antisymm
  · apply le_csInf ⟨x, hx⟩
    intro y hy
    exact csInf_le hibdd (Set.mem_insert_of_mem 1 hy)
  · apply le_csInf (Set.insert_nonempty _ _)
    intro y hy
    rcases hy with rfl | hy
    · exact hs₁
    · exact csInf_le hbdd hy

theorem rightThreshold_le {P : ℝ → Prop} {A : ℝ} (hA : 0 ≤ A)
    (hblock : ∀ a : ℝ, 0<a → a<1 → A<a → ¬P a) : rightThreshold P ≤ A := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro a ha
  rcases ha with rfl | ha
  · exact hA
  · by_contra h
    exact hblock a ha.1 ha.2.1 (lt_of_not_ge h) ha.2.2

theorem le_leftThreshold {P : ℝ → Prop} {A : ℝ} (hA : A ≤ 1)
    (hblock : ∀ a : ℝ, 0<a → a<1 → a<A → ¬P a) : A ≤ leftThreshold P := by
  apply le_csInf (Set.insert_nonempty _ _)
  intro a ha
  rcases ha with rfl | ha
  · exact hA
  · by_contra h
    exact hblock a ha.1 ha.2.1 (lt_of_not_ge h) ha.2.2

/-- Exact conclusion of the uniform-width corollary, conditional on its two blocking inputs. -/
theorem uniform_gap {Pr Pl : ℝ → Prop}
    (hr : ∀ a : ℝ, 0<a → a<1 → (2/5:ℝ)<a → ¬Pr a)
    (hl : ∀ a : ℝ, 0<a → a<1 → a<(1/2:ℝ) → ¬Pl a) :
    rightThreshold Pr ≤ 2/5 ∧ 1/2 ≤ leftThreshold Pl ∧
      1/10 ≤ leftThreshold Pl-rightThreshold Pr := by
  have h₁ := rightThreshold_le (by norm_num : (0:ℝ) ≤ 2/5) hr
  have h₂ := le_leftThreshold (by norm_num : (1/2:ℝ) ≤ 1) hl
  exact ⟨h₁, h₂, by linarith⟩

theorem small_corner_square {a d : ℝ} (hd : 0 ≤ d) (ha : 2*Real.sqrt d ≤ a) :
    d ≤ a^2/4 := by
  have hs := Real.sq_sqrt hd
  have hs₀ := Real.sqrt_nonneg d
  have hprod := mul_nonneg (show 0 ≤ a-2*Real.sqrt d by linarith)
    (show 0 ≤ a+2*Real.sqrt d by linarith)
  nlinarith

theorem small_corner_gap {r l d : ℝ} (hr : r ≤ 2*Real.sqrt d)
    (hl : 1-2*Real.sqrt d ≤ l) (huniform : 1/10 ≤ l-r) :
    max (1/10) (1-4*Real.sqrt d) ≤ l-r := by
  exact max_le huniform (by linarith)

theorem width_limit {r l : ℝ → ℝ} {astar : ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhds astar))
    (hl : Filter.Tendsto l Filter.atTop (nhds (1/2))) :
    Filter.Tendsto (fun d => l d-r d) Filter.atTop (nhds (1/2-astar)) := hl.sub hr

/-- Infimum envelope conclusion; the function's lower bound and limit are explicit inputs. -/
theorem optimal_width_envelope {delta : ℝ → ℝ} {L : ℝ}
    (hlower : ∀ d : ℝ, 0<d → (1/10:ℝ) ≤ delta d)
    (hlim : Filter.Tendsto delta Filter.atTop (nhds L)) :
    1/10 ≤ sInf (delta '' Set.Ioi 0) ∧ sInf (delta '' Set.Ioi 0) ≤ L := by
  have hne : (delta '' Set.Ioi 0).Nonempty := ⟨delta 1, 1, by norm_num, rfl⟩
  have hbdd : BddBelow (delta '' Set.Ioi 0) := ⟨1/10, by
    rintro _ ⟨d, hd, rfl⟩
    exact hlower d hd⟩
  constructor
  · apply le_csInf hne
    rintro _ ⟨d, hd, rfl⟩
    exact hlower d hd
  · apply ge_of_tendsto hlim
    exact Filter.eventually_atTop.mpr ⟨1, fun d hd =>
      csInf_le hbdd ⟨d, lt_of_lt_of_le zero_lt_one hd, rfl⟩⟩

end
end Pinning.Lattice
