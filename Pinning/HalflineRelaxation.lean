import Pinning.Cooperative
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- An order-preserving fixed-point map for the stationary half-line
    equation. The boundary coordinate remains exactly zero. -/
def halflineRelax (beta d : ℝ) (Z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (d*(Z n+Z (n+2))+Z (n+1)+f beta (Z (n+1)))/(2*d+1)

theorem shifted_reaction_monotone {beta u v : ℝ}
    (hb : 0 ≤ beta ∧ beta ≤ 1) (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    u+f beta u ≤ v+f beta v := by
  have h := (cubic_secant_bounds hb.1 hb.2 hu hv huv).1
  linarith

theorem halfline_relax_order {beta d : ℝ} {U V : ℕ → ℝ}
    (hb : 0 ≤ beta ∧ beta ≤ 1) (hd : 0 ≤ d)
    (hU : ∀ n, 0 ≤ U n ∧ U n ≤ 1) (hV : ∀ n, 0 ≤ V n ∧ V n ≤ 1)
    (ho : ∀ n, U n ≤ V n) : ∀ n, halflineRelax beta d U n ≤ halflineRelax beta d V n := by
  intro n
  cases n with
  | zero => exact le_rfl
  | succ n =>
    apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ 2*d+1)
    have hr := shifted_reaction_monotone hb (hU (n+1)).1 (hV (n+1)).2 (ho (n+1))
    have hlap := mul_le_mul_of_nonneg_left (add_le_add (ho n) (ho (n+2))) hd
    linarith

theorem halfline_relax_bounds {beta d : ℝ} {Z : ℕ → ℝ}
    (hb : 0 ≤ beta ∧ beta ≤ 1) (hd : 0 ≤ d)
    (hr : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1) :
    ∀ n, 0 ≤ halflineRelax beta d Z n ∧ halflineRelax beta d Z n ≤ 1 := by
  intro n
  cases n with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ n =>
    have hg0 := shifted_reaction_monotone hb (u:=0) (by norm_num) (hr (n+1)).2 (hr (n+1)).1
    have hg1 := shifted_reaction_monotone hb (hr (n+1)).1 (v:=1) le_rfl (hr (n+1)).2
    norm_num [f] at hg0 hg1
    change 0 ≤ Z (n+1)+f beta (Z (n+1)) at hg0
    change Z (n+1)+f beta (Z (n+1)) ≤ 1 at hg1
    have hl0 := mul_nonneg hd (add_nonneg (hr n).1 (hr (n+2)).1)
    have hl1 := mul_le_mul_of_nonneg_left (add_le_add (hr n).2 (hr (n+2)).2) hd
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · apply (div_le_iff₀ (show 0 < 2*d+1 by linarith)).mpr
      linarith

theorem halfline_relax_spatial_monotone {beta d : ℝ} {Z : ℕ → ℝ}
    (hb : 0 ≤ beta ∧ beta ≤ 1) (hd : 0 ≤ d)
    (hr : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1) (hm : Monotone Z) :
    Monotone (halflineRelax beta d Z) := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact (halfline_relax_bounds hb hd hr 1).1
  | succ n =>
    have hg := shifted_reaction_monotone hb (hr (n+1)).1 (hr (n+2)).2 (hm (by omega))
    have hl := mul_le_mul_of_nonneg_left
      (add_le_add (hm (show n ≤ n+1 by omega)) (hm (show n+2 ≤ n+3 by omega))) hd
    apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ 2*d+1)
    linarith

theorem halfline_subsolution_below_relax {beta d : ℝ} {Z : ℕ → ℝ}
    (hd : 0 ≤ d) (hz : Z 0=0)
    (hs : ∀ n, 0 ≤ ray beta d (Z n) (Z (n+1)) (Z (n+2))) :
    ∀ n, Z n ≤ halflineRelax beta d Z n := by
  intro n
  cases n with
  | zero => exact hz.le
  | succ n =>
    apply (le_div_iff₀ (show 0 < 2*d+1 by linarith)).mpr
    have h := hs n
    dsimp [ray] at h
    nlinarith

theorem halfline_relax_tendsto {beta d : ℝ} {U : ℕ → ℕ → ℝ} {W : ℕ → ℝ}
    (hu : ∀ n, Filter.Tendsto (fun k => U k n) Filter.atTop (nhds (W n))) :
    ∀ n, Filter.Tendsto (fun k => halflineRelax beta d (U k) n) Filter.atTop
      (nhds (halflineRelax beta d W n)) := by
  intro n
  cases n with
  | zero => exact tendsto_const_nhds
  | succ n =>
    have hf := (derivative_f beta (W (n+1))).continuousAt.tendsto.comp (hu (n+1))
    exact ((((hu n).add (hu (n+2))).const_mul d).add (hu (n+1))).add hf |>.div_const (2*d+1)

end
end Pinning.Lattice
