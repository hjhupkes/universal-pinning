import Pinning.MergingHub
import Pinning.LeftBlocking

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def mergingVertex : Vertex → Vertex
  | .junction => .junction
  | .site .incoming n => .site .out₁ n
  | .site .out₁ n => .site .incoming n
  | .site .out₂ n => .site .incoming n
def mergingMoving (b d v shift t : ℝ) (x : Vertex) :=
  broadMoving b 1 d v shift t (mergingVertex x)
def mergingClipped (b d v shift e t : ℝ) (x : Vertex) :=
  broadClipped b 1 d v shift e t (mergingVertex x)
def mergingPreparation (N1 N2 : ℕ) (x : Vertex) := 1-leftPreparation N1 N2 x

theorem merging_site_residual (a d : ℝ) (U : Vertex → ℝ) (j : Arm) (n : ℕ) :
    residual a d (fun x => U (mergingVertex x)) (.site j n) =
      residual a d U (mergingVertex (.site j n)) := by
  cases j <;> cases n <;> rfl

theorem merging_moving_hasDerivAt {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (d v shift t : ℝ) (x : Vertex) :
    HasDerivAt (fun s => mergingMoving b d v shift s x)
      (v*broadVelocity b (v*t-shift+broadOffset 1 d (mergingVertex x))) t :=
  broad_moving_hasDerivAt hb₀ hbhalf 1 d v shift t (mergingVertex x)

theorem merging_moving_subsolution {alpha b d : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (halpha₀ : 0 ≤ alpha) (halpha : alpha < b) (hD : mergingD alpha b ≤ d)
    (shift : ℝ) (x : Vertex) (t : ℝ) :
    deriv (fun s => mergingMoving b d (broadSpeed alpha b) shift s x) t ≤
      residual alpha d (mergingMoving b d (broadSpeed alpha b) shift t) x := by
  have hc := merging_D_constraints hD
  have hv : 0 ≤ broadSpeed alpha b := by
    unfold broadSpeed
    exact div_nonneg (sub_nonneg.mpr halpha.le) (by have := (broad_constants_pos hb₀ hbhalf).1; positivity)
  have hR := (scaleRatio_above_one hb₀ hbhalf).le
  have hRayD : (1:ℝ)^4*broadK b*Real.exp (broadM b)/(3*(b-alpha)) ≤ d := by
    simpa only [one_pow,one_mul] using hc.2.2.1
  have hsite (j : Arm) (n : ℕ) :
      broadSpeed alpha b*broadVelocity b (broadSpeed alpha b*t-shift+broadOffset 1 d (.site j n)) ≤
        residual alpha d (broadMoving b 1 d (broadSpeed alpha b) shift t) (.site j n) := by
    rw [broad_moving_site_residual]
    have h := broad_ray_strict_subsolution (s:=broadSpeed alpha b*t-shift+broadOffset 1 d (.site j n))
      hb₀ hbhalf halpha hc.1 (lambda:=1) le_rfl hR (by simpa using hc.2.1) hRayD
    cases j <;> simpa only [broadArmScale,broadMoving,broadSpeed] using h.le
  rw [(merging_moving_hasDerivAt hb₀ hbhalf d (broadSpeed alpha b) shift t x).deriv]
  cases x with
  | junction =>
    have h := merging_hub_square_subsolution (s:=broadSpeed alpha b*t-shift) hb₀ hbhalf
      halpha₀ hc.1 hv hc.2.1 hc.2.2.2
    simpa [residual,mergingMoving,mergingVertex,broadMoving,broadOffset,sub_eq_add_neg] using h
  | site j n =>
    change _ ≤ residual alpha d (fun x => broadMoving b 1 d (broadSpeed alpha b) shift t (mergingVertex x)) (.site j n)
    rw [merging_site_residual]
    cases j <;> first | exact hsite .out₁ n | exact hsite .incoming n

theorem mapped_step_below_merging_preparation (N1 N2 : ℕ) (x : Vertex) :
    incomingStep (max N1 N2) (mergingVertex x) ≤ mergingPreparation N1 N2 x := by
  cases x with
  | junction => norm_num [mergingVertex,incomingStep,mergingPreparation,leftPreparation]
  | site j n =>
    cases j with
    | incoming => norm_num [mergingVertex,incomingStep,mergingPreparation,leftPreparation]
    | out₁ =>
      by_cases hmax : max N1 N2 ≤ n
      · have hN : N1 ≤ n := (le_max_left _ _).trans hmax
        simp [mergingVertex,incomingStep,mergingPreparation,leftPreparation,hmax,hN]
      · simp only [mergingVertex,incomingStep,if_neg hmax,mergingPreparation,leftPreparation]
        split <;> norm_num
    | out₂ =>
      by_cases hmax : max N1 N2 ≤ n
      · have hN : N2 ≤ n := (le_max_right _ _).trans hmax
        simp [mergingVertex,incomingStep,mergingPreparation,leftPreparation,hmax,hN]
      · simp only [mergingVertex,incomingStep,if_neg hmax,mergingPreparation,leftPreparation]
        split <;> norm_num

theorem merging_clipped_below_preparation {b d e : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hd : 0 < d) (he : 0 < e) (heone : e ≤ 1) (v : ℝ) (N1 N2 : ℕ) :
    ∃ shift : ℝ, 0 ≤ shift ∧ ∀ x, mergingClipped b d v shift e 0 x ≤ mergingPreparation N1 N2 x := by
  obtain ⟨shift,hs,hi⟩ := broad_clipped_below_step (r:=1) hb₀ hbhalf (by norm_num) hd he heone v (max N1 N2)
  exact ⟨shift,hs,fun x => (hi (mergingVertex x)).trans (mapped_step_below_merging_preparation N1 N2 x)⟩

theorem merging_preparation_range (N1 N2 : ℕ) (x : Vertex) :
    0 ≤ mergingPreparation N1 N2 x ∧ mergingPreparation N1 N2 x ≤ 1 := by
  cases x with
  | junction => norm_num [mergingPreparation,leftPreparation]
  | site j n =>
    cases j with
    | incoming => norm_num [mergingPreparation,leftPreparation]
    | out₁ => simp only [mergingPreparation,leftPreparation]; split <;> norm_num
    | out₂ => simp only [mergingPreparation,leftPreparation]; split <;> norm_num

end
end Pinning.Lattice
