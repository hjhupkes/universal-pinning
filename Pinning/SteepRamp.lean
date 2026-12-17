import Pinning.ClippedField
import Pinning.Steep
import Pinning.WeakEvolution
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def smoothStep (q : ℝ) : ℝ := 3*q^2-2*q^3

theorem smoothStep_derivative (q : ℝ) :
    HasDerivAt smoothStep (6*q*(1-q)) q := by
  convert (((hasDerivAt_id q).pow 2).const_mul 3).sub
    (((hasDerivAt_id q).pow 3).const_mul 2) using 1 <;>
    (try funext s) <;> (try dsimp [smoothStep,id]) <;> ring

theorem smoothStep_monotone : MonotoneOn smoothStep (Set.Icc 0 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1)
    (fun q _ => (smoothStep_derivative q).continuousAt.continuousWithinAt)
    (f' := fun q => 6*q*(1-q))
  · intro q _; exact (smoothStep_derivative q).hasDerivWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    exact mul_nonneg (by linarith [hq.1]) (by linarith [hq.2])

theorem smoothStep_lipschitz : LipschitzOnWith (3/2) smoothStep (Set.Icc 0 1) := by
  apply (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun q _ => (smoothStep_derivative q).hasDerivWithinAt)
  intro q hq
  apply NNReal.coe_le_coe.mp
  change |6*q*(1-q)| ≤ (3/2:ℝ)
  rw [abs_of_nonneg (mul_nonneg (by linarith [hq.1]) (by linarith [hq.2]))]
  nlinarith [sq_nonneg (q-1/2)]

def steepRamp (A ell s : ℝ) : ℝ := A*smoothStep (clip (s/ell))

theorem steepRamp_zero {A ell s : ℝ} (hell : 0 < ell) (hs : s ≤ 0) :
    steepRamp A ell s=0 := by
  have hq : s/ell ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hell.le
  simp [steepRamp, clip, min_eq_right (hq.trans zero_le_one), max_eq_left hq, smoothStep]

theorem steepRamp_plateau {A ell s : ℝ} (hell : 0 < ell) (hs : ell ≤ s) :
    steepRamp A ell s=A := by
  have hq : 1 ≤ s/ell := (le_div_iff₀ hell).mpr (by simpa using hs)
  norm_num [steepRamp, clip, min_eq_left hq, smoothStep]

theorem steepRamp_monotone {A ell : ℝ} (hA : 0 ≤ A) (hell : 0 < ell) :
    Monotone (steepRamp A ell) := by
  intro s t hst
  have hq : clip (s/ell) ≤ clip (t/ell) :=
    max_le_max_left 0 (min_le_min_left 1 (div_le_div_of_nonneg_right hst hell.le))
  exact mul_le_mul_of_nonneg_left
    (smoothStep_monotone (clip_range _) (clip_range _) hq) hA

theorem steepRamp_range {A ell : ℝ} (hA : 0 ≤ A) (hell : 0 < ell) (s : ℝ) :
    0 ≤ steepRamp A ell s ∧ steepRamp A ell s ≤ A := by
  have hq := clip_range (s/ell)
  have hlo := smoothStep_monotone (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    hq hq.1
  have hhi := smoothStep_monotone hq (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    hq.2
  have hr : 0 ≤ smoothStep (clip (s/ell)) ∧ smoothStep (clip (s/ell)) ≤ 1 := by
    norm_num [smoothStep] at hlo hhi
    dsimp [smoothStep]
    constructor <;> linarith
  exact ⟨mul_nonneg hA hr.1, (mul_le_mul_of_nonneg_left hr.2 hA).trans_eq (mul_one A)⟩

theorem steepRamp_lipschitz {A ell : ℝ} (hA : 0 ≤ A) (hell : 0 < ell) :
    LipschitzWith ⟨3*A/(2*ell),by positivity⟩ (steepRamp A ell) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have hpoly := smoothStep_lipschitz.dist_le_mul _ (clip_range (s/ell)) _ (clip_range (t/ell))
  have hclip := clip_lipschitz.dist_le_mul (s/ell) (t/ell)
  have h₁ : |smoothStep (clip (s/ell))-smoothStep (clip (t/ell))| ≤
      (3/2:ℝ)*|s/ell-t/ell| := by
    have hp : |smoothStep (clip (s/ell))-smoothStep (clip (t/ell))| ≤
        (3/2:ℝ)*|clip (s/ell)-clip (t/ell)| := by simpa [Real.dist_eq] using hpoly
    have hc : |clip (s/ell)-clip (t/ell)| ≤ |s/ell-t/ell| := by simpa [Real.dist_eq] using hclip
    exact hp.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have h₂ := mul_le_mul_of_nonneg_left h₁ hA
  have heq : A*((3/2:ℝ)*|s/ell-t/ell|)=(3*A/(2*ell))*|s-t| := by
    rw [← sub_div, abs_div, abs_of_pos hell]
    ring
  rw [heq] at h₂
  change |A*smoothStep (clip (s/ell))-A*smoothStep (clip (t/ell))| ≤
    (3*A/(2*ell))*|s-t|
  rw [← mul_sub, abs_mul, abs_of_nonneg hA]
  exact h₂

/-- Values at both joins and throughout the tails are included. Fermat's
    result gives zero derivative at a saturated value, even at a join. -/
theorem steepRamp_saturated_derivative {A ell c b t : ℝ}
    (hA : 0 ≤ A) (hell : 0 < ell)
    (hsat : steepRamp A ell (c*t+b)=0 ∨ steepRamp A ell (c*t+b)=A) :
    deriv (fun s => steepRamp A ell (c*s+b)) t=0 := by
  rcases hsat with hzero | htop
  · apply IsLocalMin.deriv_eq_zero
    exact Filter.Eventually.of_forall (fun s => by
      change steepRamp A ell (c*t+b) ≤ steepRamp A ell (c*s+b)
      rw [hzero]; exact (steepRamp_range hA hell _).1)
  · apply IsLocalMax.deriv_eq_zero
    exact Filter.Eventually.of_forall (fun s => by
      change steepRamp A ell (c*s+b) ≤ steepRamp A ell (c*t+b)
      rw [htop]; exact (steepRamp_range hA hell _).2)

end
end Pinning.Lattice
