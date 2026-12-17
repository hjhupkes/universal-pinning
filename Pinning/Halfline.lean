import Pinning.Uniform
import Mathlib.Data.Set.Finite.Lemmas

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- A negative value of a sequence tending to zero forces an attained global minimum. -/
theorem negative_minimum_of_tendsto_zero {v : ℕ → ℝ}
    (hv : Filter.Tendsto v Filter.atTop (nhds 0)) {k : ℕ} (hk : v k < 0) :
    ∃ m, v m < 0 ∧ ∀ n, v m ≤ v n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hv.eventually (eventually_gt_nhds hk))
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image (Set.Iic (max N k)) v
    (Set.finite_Iic _) ⟨k, show k ≤ max N k from le_max_right N k⟩
  have hmk : v m ≤ v k := hmin k (show k ≤ max N k from le_max_right N k)
  refine ⟨m, lt_of_le_of_lt hmk hk, fun n => ?_⟩
  by_cases hn : n ≤ max N k
  · exact hmin n hn
  · exact hmk.trans (hN n (le_trans (le_max_left _ _) (le_of_not_ge hn))).le

/-- The infinite-domain maximum principle; no minimum-attainment assumption is imported. -/
theorem halfline_maximum_principle {v : ℕ → ℝ} {d mu : ℝ}
    (hd : 0 ≤ d) (hmu : 0 < mu) (hzero : 0 ≤ v 0)
    (hlim : Filter.Tendsto v Filter.atTop (nhds 0))
    (hineq : ∀ n, d*(v n-2*v (n+1)+v (n+2))-mu*v (n+1) ≤ 0) :
    ∀ n, 0 ≤ v n := by
  intro k
  by_contra hk
  obtain ⟨m, hm, hmin⟩ := negative_minimum_of_tendsto_zero hlim (lt_of_not_ge hk)
  cases m with
  | zero => linarith
  | succ n =>
    have hlap : 0 ≤ d*(v n-2*v (n+1)+v (n+2)) :=
      mul_nonneg hd (by linarith [hmin n, hmin (n+2)])
    have hmass : mu*v (n+1) < 0 := mul_neg_of_pos_of_neg hmu hm
    linarith [hineq n]

/-- The manuscript deficit estimate for any actual half-line layer with the stated
    range, boundary, recurrence, and limit. Existence of such a layer is not assumed
    as a declaration: it is an explicit hypothesis of this theorem. -/
theorem halfline_layer_deficit {beta d : ℝ} {Z : ℕ → ℝ}
    (hb₀ : 0 ≤ beta) (hb₁ : beta < 1/2) (hd : 0 < d)
    (hzero : Z 0 = 0) (hrange : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1)
    (heq : ∀ n, ray beta d (Z n) (Z (n+1)) (Z (n+2)) = 0)
    (hlim : Filter.Tendsto Z Filter.atTop (nhds 1)) :
    ∀ n, rho (1-beta) d ^ n ≤ 1-Z n := by
  have hmu : 0 < 1-beta := by linarith
  let r := rho (1-beta) d
  have hr := rho_spec hmu hd
  have hp := characteristic_polynomial (ne_of_gt hr.1) hr.2.2
  have hrec : ∀ n : ℕ,
      d*(r^n-2*r^(n+1)+r^(n+2))-(1-beta)*r^(n+1)=0 := by
    intro n
    have h := congrArg (fun x : ℝ => x*r^n) hp
    dsimp [r]
    simp only [pow_add, pow_one, pow_two] at *
    nlinarith [h]
  have hq : ∀ n,
      d*((1-Z n)-2*(1-Z (n+1))+(1-Z (n+2))) ≤ (1-beta)*(1-Z (n+1)) := by
    intro n
    rw [halfline_deficit_equation (heq n)]
    have h := halfline_deficit_bound hb₀ hb₁.le
      (sub_nonneg.mpr (hrange (n+1)).2) (show 1-Z (n+1) ≤ 1 by linarith [(hrange (n+1)).1])
    nlinarith [h]
  have hvlim : Filter.Tendsto (fun n => (1-Z n)-r^n) Filter.atTop (nhds 0) := by
    simpa [r] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).sub (rho_tendsto hmu hd)
  have hv := halfline_maximum_principle hd.le hmu
    (v := fun n => (1-Z n)-r^n) (by simp [hzero]) hvlim (by
      intro n
      linarith [hq n, hrec n])
  intro n
  linarith [hv n]

/-- Once a half-line layer is supplied, it gives a lower profile on the complete
    junction, including the exceptional first site, the hub, range, and far fields. -/
theorem halfline_junction_subsolution {a beta d : ℝ} {Z : ℕ → ℝ}
    (hab : a ≤ beta) (hd : 0 ≤ d) (hzero : Z 0 = 0)
    (hrange : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1)
    (heq : ∀ n, ray beta d (Z n) (Z (n+1)) (Z (n+2)) = 0)
    (hlim : Filter.Tendsto Z Filter.atTop (nhds 1)) :
    let U := starProfile 0 (fun n => Z (n+1)) (fun _ => 0)
    (∀ x, 0 ≤ residual a d U x) ∧ (∀ x, 0 ≤ U x ∧ U x ≤ 1) ∧
      Filter.Tendsto (fun n => U (.site .incoming n)) Filter.atTop (nhds 1) ∧
      (∀ n, U (.site .out₁ n) = 0 ∧ U (.site .out₂ n) = 0) := by
  dsimp only
  have hsite : ∀ n, 0 ≤ ray a d (Z n) (Z (n+1)) (Z (n+2)) := by
    intro n
    have hw := mul_nonneg (sub_nonneg.mpr hab)
      (weight_nonneg (hrange (n+1)).1 (hrange (n+1)).2)
    have hf := detuning a beta (Z (n+1))
    unfold ray at *
    linarith [heq n]
  refine ⟨?_, star_range (by norm_num) (fun n => hrange (n+1)) (by intro n; norm_num), ?_, ?_⟩
  · intro x
    cases x with
    | junction =>
      simpa [residual, starProfile, hub, f] using mul_nonneg hd (hrange 1).1
    | site j n =>
      cases j <;> cases n with
      | zero => first | simpa [residual, starProfile, hzero] using hsite 0
                      | simp [residual, starProfile, ray, f]
      | succ n => first | exact hsite (n+1)
                        | simp [residual, starProfile, ray, f]
  · exact hlim.comp (Filter.tendsto_add_atTop_nat 1)
  · intro n; exact ⟨rfl, rfl⟩

end
end Pinning.Lattice
