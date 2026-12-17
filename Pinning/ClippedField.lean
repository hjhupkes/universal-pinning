import Pinning.Cooperative
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.Lipschitz

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def clip (s : ℝ) : ℝ := max 0 (min 1 s)

theorem clip_range (s : ℝ) : 0 ≤ clip s ∧ clip s ≤ 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_eq {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) : clip s=s := by
  simp [clip, min_eq_right hs.2, max_eq_right hs.1]

theorem clip_lipschitz : LipschitzWith 1 clip := by
  change LipschitzWith 1 (fun s : ℝ => max 0 (min 1 s))
  exact (LipschitzWith.id.const_min (1:ℝ)).const_max (0:ℝ)

theorem cubic_abs_le_one {a s : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) :
    |f a s| ≤ 1 := by
  have h₁ : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hs.2⟩
  have h₂ : |1-s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |s-a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa [f, abs_mul] using mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)) h₃
    (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1*1)

theorem residual_abs_bound {a d : ℝ} {U : Vertex → ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (hr : ∀ x, 0 ≤ U x ∧ U x ≤ 1) (x : Vertex) :
    |residual a d U x| ≤ 3*d+1 := by
  have hf := abs_le.mp (cubic_abs_le_one ha (hr x))
  apply abs_le.mpr
  cases x with
  | junction =>
    have hn : -3 ≤ U (.site .incoming 0)+U (.site .out₁ 0)+U (.site .out₂ 0)-3*U .junction ∧
        U (.site .incoming 0)+U (.site .out₁ 0)+U (.site .out₂ 0)-3*U .junction ≤ 3 := by
      constructor <;> linarith [(hr (.site .incoming 0)).1, (hr (.site .incoming 0)).2,
        (hr (.site .out₁ 0)).1, (hr (.site .out₁ 0)).2,
        (hr (.site .out₂ 0)).1, (hr (.site .out₂ 0)).2, (hr .junction).1, (hr .junction).2]
    dsimp [residual, hub] at *
    constructor <;> nlinarith
  | site j n =>
    cases n with
    | zero =>
      have hn : -3 ≤ U .junction-2*U (.site j 0)+U (.site j 1) ∧
          U .junction-2*U (.site j 0)+U (.site j 1) ≤ 3 := by
        constructor <;> linarith [(hr .junction).1, (hr .junction).2,
          (hr (.site j 0)).1, (hr (.site j 0)).2, (hr (.site j 1)).1, (hr (.site j 1)).2]
      dsimp [residual, ray] at *
      constructor <;> nlinarith
    | succ n =>
      have hn : -3 ≤ U (.site j n)-2*U (.site j (n+1))+U (.site j (n+2)) ∧
          U (.site j n)-2*U (.site j (n+1))+U (.site j (n+2)) ≤ 3 := by
        constructor <;> linarith [(hr (.site j n)).1, (hr (.site j n)).2,
          (hr (.site j (n+1))).1, (hr (.site j (n+1))).2,
          (hr (.site j (n+2))).1, (hr (.site j (n+2))).2]
      dsimp [residual, ray] at *
      constructor <;> nlinarith

theorem clipped_residual_inward {a d : ℝ} {U : Vertex → ℝ} (hd : 0 ≤ d) (x : Vertex) :
    (U x ≤ 0 → 0 ≤ residual a d (fun y => clip (U y)) x) ∧
    (1 ≤ U x → residual a d (fun y => clip (U y)) x ≤ 0) := by
  have hc₀ : U x ≤ 0 → clip (U x)=0 := by
    intro h; simp [clip, min_eq_right (h.trans zero_le_one), max_eq_left h]
  have hc₁ : 1 ≤ U x → clip (U x)=1 := by
    intro h; simp [clip, min_eq_left h]
  have h := fun y => clip_range (U y)
  cases x with
  | junction =>
    constructor
    · intro hx
      simp only [residual, hub, hc₀ hx, f, mul_zero, zero_mul, sub_zero, add_zero]
      exact mul_nonneg hd (by linarith [(h (.site .incoming 0)).1,
        (h (.site .out₁ 0)).1, (h (.site .out₂ 0)).1])
    · intro hx
      simp only [residual, hub, hc₁ hx, f, sub_self, mul_zero, zero_mul, add_zero, mul_one]
      exact mul_nonpos_of_nonneg_of_nonpos hd (by linarith [(h (.site .incoming 0)).2,
        (h (.site .out₁ 0)).2, (h (.site .out₂ 0)).2])
  | site j n =>
    cases n with
    | zero =>
      constructor
      · intro hx
        simp only [residual, ray, hc₀ hx, f, mul_zero, zero_mul, sub_zero, add_zero]
        exact mul_nonneg hd (add_nonneg (h .junction).1 (h (.site j 1)).1)
      · intro hx
        simp only [residual, ray, hc₁ hx, f, sub_self, mul_zero, zero_mul, add_zero, mul_one]
        exact mul_nonpos_of_nonneg_of_nonpos hd (by linarith [(h .junction).2, (h (.site j 1)).2])
    | succ n =>
      constructor
      · intro hx
        simp only [residual, ray, hc₀ hx, f, mul_zero, zero_mul, sub_zero, add_zero]
        exact mul_nonneg hd (add_nonneg (h (.site j n)).1 (h (.site j (n+2))).1)
      · intro hx
        simp only [residual, ray, hc₁ hx, f, sub_self, mul_zero, zero_mul, add_zero, mul_one]
        exact mul_nonpos_of_nonneg_of_nonpos hd (by linarith [(h (.site j n)).2, (h (.site j (n+2))).2])

abbrev State := lp (fun _ : Vertex => ℝ) (⊤ : ENNReal)

def clippedField (a d : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (U : State) : State :=
  ⟨(fun x => residual a d (fun y => clip (U y)) x), memℓp_infty ⟨3*d+1, by
    rintro _ ⟨x, rfl⟩
    exact residual_abs_bound ha hd (fun y => clip_range (U y)) x⟩⟩

theorem clippedField_norm {a d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) (U : State) :
    ‖clippedField a d ha hd U‖ ≤ 3*d+1 := by
  exact lp.norm_le_of_forall_le (by linarith) (fun x =>
    residual_abs_bound ha hd (fun y => clip_range (U y)) x)

theorem clippedField_lipschitz {a d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d) :
    LipschitzWith ⟨6*d+3, by linarith⟩ (clippedField a d ha hd) := by
  apply LipschitzWith.of_dist_le_mul
  intro U V
  rw [dist_eq_norm]
  apply lp.norm_le_of_forall_le (show 0 ≤ (6*d+3)*dist U V from
    mul_nonneg (by linarith) dist_nonneg)
  intro x
  let B := ‖U-V‖
  have hB : 0 ≤ B := norm_nonneg _
  have hdiff : ∀ y, |clip (U y)-clip (V y)| ≤ B := by
    intro y
    have h := clip_lipschitz.dist_le_mul (U y) (V y)
    have he := lp.norm_apply_le_norm (by simp : (⊤:ENNReal) ≠ 0) (U-V) y
    have h' : |clip (U y)-clip (V y)| ≤ |U y-V y| := by simpa [Real.dist_eq] using h
    exact h'.trans (by simpa [B] using he)
  have h₁ := cooperative_residual_bound ha.1 ha.2 hd hB
    (fun y => clip_range (U y)) (fun y => clip_range (V y))
    (fun y => (abs_le.mp (hdiff y)).2) x
  have h₂ := cooperative_residual_bound ha.1 ha.2 hd hB
    (fun y => clip_range (V y)) (fun y => clip_range (U y))
    (fun y => by linarith [(abs_le.mp (hdiff y)).1]) x
  have hcentral := abs_le.mp (hdiff x)
  have hshift₁ := mul_le_mul_of_nonneg_left hcentral.1 (show 0 ≤ 3*d+1 by linarith)
  have hshift₂ := mul_le_mul_of_nonneg_left hcentral.2 (show 0 ≤ 3*d+1 by linarith)
  change |residual a d (fun y => clip (U y)) x-residual a d (fun y => clip (V y)) x| ≤
    (6*d+3)*dist U V
  rw [dist_eq_norm]
  apply abs_le.mpr
  constructor <;> nlinarith

end
end Pinning.Lattice
