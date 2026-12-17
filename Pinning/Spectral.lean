import Pinning.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def rho (mu d : ℝ) : ℝ := 2 / (2 + mu/d + Real.sqrt ((mu/d)*(4+mu/d)))

theorem rho_spec {mu d : ℝ} (hmu : 0 < mu) (hd : 0 < d) :
    0 < rho mu d ∧ rho mu d < 1 ∧ d * (rho mu d + (rho mu d)⁻¹ - 2) = mu := by
  let x := mu/d
  let s := Real.sqrt (x*(4+x))
  have hx : 0 < x := div_pos hmu hd
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hx (by linarith))
  have hs2 : s^2 = x*(4+x) := Real.sq_sqrt (by positivity)
  have hden : 0 < 2+x+s := by linarith
  have heq : rho mu d = 2/(2+x+s) := rfl
  rw [heq]
  refine ⟨div_pos (by norm_num) hden, (div_lt_one hden).mpr (by linarith), ?_⟩
  have hrec : 2/(2+x+s) + (2/(2+x+s))⁻¹ - 2 = x := by
    rw [inv_div]
    field_simp [ne_of_gt hden]
    nlinarith [hs2]
  rw [hrec]
  exact mul_div_cancel₀ mu (ne_of_gt hd)

theorem rho_tendsto {mu d : ℝ} (hmu : 0 < mu) (hd : 0 < d) :
    Filter.Tendsto (fun n : ℕ => rho mu d ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (rho_spec hmu hd).1.le (rho_spec hmu hd).2.1

theorem characteristic_polynomial {mu d r : ℝ} (hr : r ≠ 0)
    (h : d*(r+r⁻¹-2)=mu) : d*(r^2+1)=(mu+2*d)*r := by
  field_simp [hr] at h
  nlinarith [h]

theorem second_characteristic {a d r : ℝ} (hd : d ≠ 0) (hr : r ≠ 0)
    (h : d*(r+r⁻¹-2)=a) : d*(r^2+r⁻¹^2-2)=4*a+a^2/d := by
  have hp := characteristic_polynomial hr h
  field_simp [hd, hr]
  linear_combination (d*(r^2+1)+(a+2*d)*r)*hp

end
end Pinning.Lattice
