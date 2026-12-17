import Pinning.Basic

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

/-- The singular cubic subtracted at the positive third-derivative jump. -/
def jumpCubic (s : ℝ) := (max 0 s)^3/6

theorem jumpCubic_remainder (s q : ℝ) (hq : 0≤q) :
    0≤jumpCubic (s-q)-2*jumpCubic s+jumpCubic (s+q)-q^2*max 0 s := by
  by_cases hleft : 0≤s-q
  · have hs : 0≤s := by linarith
    have hright : 0≤s+q := by linarith
    simp only [jumpCubic, max_eq_right hleft, max_eq_right hs, max_eq_right hright]
    ring_nf
    norm_num
  · by_cases hs : s≤0
    · have hl : s-q≤0 := by linarith
      simp only [jumpCubic, max_eq_left hl, max_eq_left hs, zero_pow, mul_zero, zero_div,
        zero_sub, sub_zero, zero_mul, zero_add]
      positivity
    · have hs₀ : 0≤s := le_of_not_ge hs
      have hl : s-q≤0 := by linarith
      have hr : 0≤s+q := by linarith
      simp only [jumpCubic, max_eq_left hl, max_eq_right hs₀, max_eq_right hr, zero_pow,
        zero_div, zero_sub]
      have hcube : 0≤(q-s)^3 := pow_nonneg (by linarith) 3
      nlinarith

/-- The 1/12 centered-difference constant, conditional on the two fourth-order Taylor bounds. -/
theorem centered_fourth_remainder {zm z zp p p₂ p₃ q K : ℝ}
    (hq : 0<q)
    (hm : |zm-(z-q*p+q^2*p₂/2-q^3*p₃/6)|≤K*q^4/24)
    (hp : |zp-(z+q*p+q^2*p₂/2+q^3*p₃/6)|≤K*q^4/24) :
    |(zm-2*z+zp)/q^2-p₂|≤K*q^2/12 := by
  rw [abs_le] at hm hp ⊢
  have hq₂ : 0<q^2 := sq_pos_of_pos hq
  have hid : ((zm-2*z+zp)/q^2-p₂)*q^2=zm-2*z+zp-p₂*q^2 := by
    field_simp
  constructor
  · have hsum : -(K*q^4/12)≤zm-2*z+zp-p₂*q^2 := by linarith [hm.1, hp.1]
    nlinarith
  · have hsum : zm-2*z+zp-p₂*q^2≤K*q^4/12 := by linarith [hm.2, hp.2]
    nlinarith

/-- The junction's third-order remainder coefficient (r^3+2)/6. -/
theorem hub_third_remainder {z zi zo p p₂ r h K : ℝ}
    (hi : |zi-(z+r*h*p+(r*h)^2*p₂/2)|≤K*(r*h)^3/6)
    (ho : |zo-(z-h*p+h^2*p₂/2)|≤K*h^3/6) :
    zi+2*zo-3*z ≥ (r-2)*h*p+(r^2+2)*h^2*p₂/2-(r^3+2)*K*h^3/6 := by
  have hi' := (abs_le.mp hi).1
  have ho' := (abs_le.mp ho).1
  nlinarith

theorem scaled_fourth_coefficient {d lambda q K : ℝ} (hd : d≠0)
    (hs : q^2=lambda^2/d) : d*K*q^4/12=lambda^4*K/(12*d) := by
  rw [show q^4=(q^2)^2 by ring, hs]
  field_simp [hd]

end
end Pinning.Lattice
