import Pinning.Graph
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem cubic_secant_bounds {a u v : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    -(v-u) ≤ f a v-f a u ∧ f a v-f a u ≤ v-u := by
  rcases eq_or_lt_of_le huv with heq | hlt
  · subst v; simp
  · obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (f a) (f' a) hlt
      (fun x _ => (derivative_f a x).continuousAt.continuousWithinAt)
      (fun x _ => derivative_f a x)
    have hbound := abs_le.mp (derivative_bounds ha₀ ha₁
      (hu.trans hc.1.le) (hc.2.le.trans hv)).1
    have hid : f' a c*(v-u)=f a v-f a u :=
      (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp heq
    have hl := mul_le_mul_of_nonneg_right hbound.1 (sub_nonneg.mpr huv)
    have hr := mul_le_mul_of_nonneg_right hbound.2 (sub_nonneg.mpr huv)
    constructor <;> nlinarith

theorem reaction_shift_bound {a u v B : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hB : 0 ≤ B) (hdiff : u-v ≤ B) : f a u-f a v+(u-v) ≤ 2*B := by
  by_cases h : v ≤ u
  · have hs := cubic_secant_bounds ha₀ ha₁ hv.1 hu.2 h
    linarith
  · have hs := cubic_secant_bounds ha₀ ha₁ hu.1 hv.2 (le_of_not_ge h)
    linarith

/-- Cooperative upper-difference bound on the entire graph. The common shift
    3d+1 covers both degree-two sites and the degree-three hub. -/
theorem cooperative_residual_bound {a d B : ℝ} {U V : Vertex → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hU : ∀ x, 0 ≤ U x ∧ U x ≤ 1) (hV : ∀ x, 0 ≤ V x ∧ V x ≤ 1)
    (hdiff : ∀ x, U x-V x ≤ B) (x : Vertex) :
    residual a d U x-residual a d V x+(3*d+1)*(U x-V x) ≤ (3*d+2)*B := by
  have hr := reaction_shift_bound ha₀ ha₁ (hU x) (hV x) hB (hdiff x)
  cases x with
  | junction =>
    have h := mul_nonneg hd (show 0 ≤ 3*B-
      (U (.site .incoming 0)-V (.site .incoming 0))-
      (U (.site .out₁ 0)-V (.site .out₁ 0))-
      (U (.site .out₂ 0)-V (.site .out₂ 0)) by
        linarith [hdiff (.site .incoming 0), hdiff (.site .out₁ 0), hdiff (.site .out₂ 0)])
    dsimp [residual, hub]
    nlinarith
  | site j n =>
    cases n with
    | zero =>
      have h := mul_nonneg hd (show 0 ≤ 3*B-(U .junction-V .junction)-
        (U (.site j 0)-V (.site j 0))-(U (.site j 1)-V (.site j 1)) by
          linarith [hdiff .junction, hdiff (.site j 0), hdiff (.site j 1)])
      dsimp [residual, ray]
      nlinarith
    | succ n =>
      have h := mul_nonneg hd (show 0 ≤ 3*B-(U (.site j n)-V (.site j n))-
        (U (.site j (n+1))-V (.site j (n+1)))-(U (.site j (n+2))-V (.site j (n+2))) by
          linarith [hdiff (.site j n), hdiff (.site j (n+1)), hdiff (.site j (n+2))])
      dsimp [residual, ray]
      nlinarith

end
end Pinning.Lattice
