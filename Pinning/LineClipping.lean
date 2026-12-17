import Pinning.SignedLineGeometry
import Pinning.LowerClipping
import Pinning.Core

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def clippedLine (v : ℤ → ℝ) (e : ℝ) (k : ℤ) : ℝ := max 0 (v k-e)

theorem clipped_line_bounds {v : ℤ → ℝ} {e : ℝ}
    (hr : ∀ k, 0 ≤ v k ∧ v k ≤ 1) (he1 : e ≤ 1) :
    ∀ k, 0 ≤ clippedLine v e k ∧ clippedLine v e k ≤ 1-e := by
  intro k
  exact ⟨le_max_left _ _,max_le (by linarith) (by linarith [(hr k).2])⟩

theorem clipped_line_antitone {v : ℤ → ℝ} {e : ℝ} (hm : Antitone v) :
    Antitone (clippedLine v e) := by
  intro k l hkl
  exact max_le_max le_rfl (sub_le_sub_right (hm hkl) e)

theorem clipped_line_subsolution {a b d e : ℝ} {v : ℤ → ℝ}
    (ha : 0 < a) (hab : a < b) (ha1 : a < 1) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hemax : e ≤ clippingAllowance a b)
    (hr : ∀ k, 0 ≤ v k ∧ v k ≤ 1) (hs : ∀ k, 0 ≤ lineResidual b d v k) :
    ∀ k, 0 ≤ lineResidual a d (clippedLine v e) k := by
  obtain ⟨_,hg,hea,heone,_⟩ := clipping_allowance_properties ha hab ha1
  have hgap : 3*e ≤ b-a := (mul_le_mul_of_nonneg_left hemax (by norm_num)).trans hg
  have hA : 4*e ≤ a := (mul_le_mul_of_nonneg_left hemax (by norm_num)).trans hea
  have hOne : 4*e ≤ 1-a := (mul_le_mul_of_nonneg_left hemax (by norm_num)).trans heone
  intro k
  by_cases hp : e ≤ v k
  · exact (hs k).trans (lower_clipped_ray hd
      (lower_shift_reaction ha.le (hr k) he hgap hA hOne) hp)
  · have hz : clippedLine v e k=0 := max_eq_left (by linarith)
    change 0 ≤ ray a d (clippedLine v e (k-1)) (clippedLine v e k) (clippedLine v e (k+1))
    rw [ray,hz]
    simp only [f,mul_zero,sub_zero,zero_mul,add_zero]
    exact mul_nonneg hd
      (add_nonneg (le_max_left 0 (v (k-1)-e)) (le_max_left 0 (v (k+1)-e)))

theorem clipped_signed_incoming_limit {U : Vertex → ℝ} {e : ℝ} (he : e ≤ 1)
    (hl : Filter.Tendsto (fun n => U (.site .incoming n)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => clippedLine (signedProfile U) e (-((n+1:ℕ):ℤ)))
      Filter.atTop (nhds (1-e)) := by
  have hz : Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
  simpa only [clippedLine,signed_profile_negative,max_eq_right (sub_nonneg.mpr he)] using
    hz.max (hl.sub_const e)

theorem clipped_signed_zero_right {U : Vertex → ℝ} {e : ℝ} (he : 0 < e)
    (hm : Antitone (signedProfile U))
    (hl : Filter.Tendsto (fun n => U (.site .out₁ n)) Filter.atTop (nhds 0)) :
    ∃ J : ℕ, ∀ k : ℤ, (J:ℤ) ≤ k → clippedLine (signedProfile U) e k=0 := by
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (hl.eventually (eventually_lt_nhds he))
  refine ⟨M+1,fun k hk => ?_⟩
  have hlow := hm hk
  rw [signed_profile_positive] at hlow
  exact max_eq_left (by linarith [hM M le_rfl])

end
end Pinning.Lattice
