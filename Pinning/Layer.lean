import Pinning.Euler

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem coordinate_endpoint_contacts {beta d left right z : ℝ} (hd : 0 < d)
    (hl : 0 ≤ left ∧ left ≤ 1) (hr : 0 ≤ right ∧ right ≤ 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hmin : IsMinOn (coordinateEnergy beta d left right) (Set.Icc 0 1) z) :
    (z=0 → left=0 ∧ right=0) ∧ (z=1 → left=1 ∧ right=1) := by
  have he₀ := coordinate_euler_inequality hz hmin (s := 0) (by norm_num)
  have he₁ := coordinate_euler_inequality hz hmin (s := 1) (by norm_num)
  constructor
  · intro h
    rw [h] at he₁
    simp only [ray, f, zero_mul, mul_zero, sub_zero] at he₁
    have hlp := mul_nonneg hd.le hl.1
    have hrp := mul_nonneg hd.le hr.1
    constructor <;> nlinarith
  · intro h
    rw [h] at he₀
    simp only [ray, f, sub_self, mul_zero, zero_mul, zero_sub, mul_one] at he₀
    have hlp := mul_nonneg hd.le (sub_nonneg.mpr hl.2)
    have hrp := mul_nonneg hd.le (sub_nonneg.mpr hr.2)
    constructor <;> nlinarith

/-- Endpoint contacts propagate to the boundary or to the far field and are impossible. -/
theorem halfline_strict_range {Z : ℕ → ℝ} (hzero : Z 0=0)
    (hrange : ∀ n, 0 ≤ Z n ∧ Z n ≤ 1)
    (hlim : Filter.Tendsto Z Filter.atTop (nhds 1))
    (hcontact₀ : ∀ n, Z (n+1)=0 → Z n=0 ∧ Z (n+2)=0)
    (hcontact₁ : ∀ n, Z (n+1)=1 → Z n=1 ∧ Z (n+2)=1) :
    ∀ n, 0 < Z (n+1) ∧ Z (n+1) < 1 := by
  have hfirst : ∀ n, Z (n+1)=0 → Z 1=0 := by
    intro n
    induction n with
    | zero => exact fun h => h
    | succ n ih => exact fun h => ih (hcontact₀ (n+1) h).1
  have hfirst_ne : Z 1≠0 := by
    intro hfirstzero
    have hall : ∀ n, Z (n+1)=0 := by
      intro n
      induction n with
      | zero => exact hfirstzero
      | succ n ih => exact (hcontact₀ n ih).2
    have hlim₀ : Filter.Tendsto (fun n => Z (n+1)) Filter.atTop (nhds 0) := by
      simpa only [hall] using (tendsto_const_nhds :
        Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0))
    have heq : (0:ℝ)=1 := tendsto_nhds_unique hlim₀
      (hlim.comp (Filter.tendsto_add_atTop_nat 1))
    norm_num at heq
  have hnotone : ∀ n, Z n≠1 := by
    intro n
    induction n with
    | zero => rw [hzero]; norm_num
    | succ n ih => exact fun h => ih (hcontact₁ n h).1
  intro n
  constructor
  · by_contra h
    have heq : Z (n+1)=0 := le_antisymm (le_of_not_gt h) (hrange (n+1)).1
    exact hfirst_ne (hfirst n heq)
  · by_contra h
    exact hnotone (n+1) (le_antisymm (hrange (n+1)).2 (le_of_not_gt h))

theorem coordinate_interior_stationary {beta d left right z : ℝ}
    (hz₀ : 0 < z) (hz₁ : z < 1)
    (hmin : IsMinOn (coordinateEnergy beta d left right) (Set.Icc 0 1) z) :
    ray beta d left z right = 0 := by
  have he₀ := coordinate_euler_inequality ⟨hz₀.le,hz₁.le⟩ hmin (s := 0) (by norm_num)
  have he₁ := coordinate_euler_inequality ⟨hz₀.le,hz₁.le⟩ hmin (s := 1) (by norm_num)
  have hnonneg : 0 ≤ ray beta d left z right := by
    by_contra h
    have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge h) hz₀
    nlinarith
  have hnonpos : ray beta d left z right ≤ 0 := by
    by_contra h
    have hpos := mul_pos (lt_of_not_ge h) (sub_pos.mpr hz₁)
    nlinarith
  exact le_antisymm hnonpos hnonneg

/-- The entire discrete half-line boundary-layer lemma, including existence,
    strict range, equations, far-field limit, and the deficit estimate. -/
theorem discrete_halfline_layer {beta d : ℝ} (hb₀ : 0 < beta) (hb₁ : beta < 1/2)
    (hd : 0 < d) :
    ∃ Z : ℕ → ℝ, Z 0=0 ∧ (∀ n, 0 < Z (n+1) ∧ Z (n+1) < 1) ∧
      (∀ n, ray beta d (Z n) (Z (n+1)) (Z (n+2))=0) ∧
      Filter.Tendsto Z Filter.atTop (nhds 1) ∧
      (∀ n, rho (1-beta) d ^ n ≤ 1-Z n) := by
  obtain ⟨Z, hZ, hsum, hmin, _, hlim⟩ := exists_finite_energy_minimizer hb₁ hd.le
  have hc := minimizer_coordinate_minimum hb₁ hd.le hZ hsum hmin
  have hcontacts : ∀ n,
      (Z (n+1)=0 → Z n=0 ∧ Z (n+2)=0) ∧ (Z (n+1)=1 → Z n=1 ∧ Z (n+2)=1) :=
    fun n => coordinate_endpoint_contacts hd (hZ.1 n) (hZ.1 (n+2)) (hZ.1 (n+1)) (hc n)
  have hstrict := halfline_strict_range hZ.2 hZ.1 hlim
    (fun n => (hcontacts n).1) (fun n => (hcontacts n).2)
  have heq : ∀ n, ray beta d (Z n) (Z (n+1)) (Z (n+2))=0 :=
    fun n => coordinate_interior_stationary (hstrict n).1 (hstrict n).2 (hc n)
  exact ⟨Z, hZ.2, hstrict, heq, hlim, halfline_layer_deficit hb₀.le hb₁ hd hZ.2 hZ.1 heq hlim⟩

end
end Pinning.Lattice
