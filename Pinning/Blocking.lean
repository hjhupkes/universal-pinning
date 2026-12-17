import Pinning.Potential

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem strict_flux_balance {g₁ gh : ℝ} (hlow : gh≤0) (hhigh : 0≤g₁-gh) :
    0<2*Real.sqrt (-2*gh)-Real.sqrt (2*(g₁-gh)) ↔ g₁+3*gh<0 := by
  have h₁ := Real.sqrt_nonneg (-2*gh)
  have h₂ := Real.sqrt_nonneg (2*(g₁-gh))
  have h₁sq := Real.sq_sqrt (show 0≤-2*gh by linarith)
  have h₂sq := Real.sq_sqrt (show 0≤2*(g₁-gh) by linarith)
  constructor
  · intro h
    have hp := mul_pos (show 0<2*Real.sqrt (-2*gh)-Real.sqrt (2*(g₁-gh)) by exact h)
      (show 0<2*Real.sqrt (-2*gh)+Real.sqrt (2*(g₁-gh)) by linarith)
    nlinarith
  · intro h; nlinarith

theorem sampled_ray_nonpositive {b c d l u r z₂ error : ℝ}
    (hu₀ : 0≤u) (hu₁ : u≤1)
    (hode : z₂+f b u=0)
    (herror : |d*(l-2*u+r)-z₂|≤error*weight u)
    (hreserve : error≤c-b) : ray c d l u r≤0 := by
  have h := (abs_le.mp herror).2
  have hw := weight_nonneg hu₀ hu₁
  have hmargin := mul_le_mul_of_nonneg_right hreserve hw
  unfold ray
  rw [detuning c b u]
  linarith

theorem junction_blocking_coefficient {kappa d s reaction : ℝ}
    (hk : 0<kappa) (hd : 0<d) (hs : 0<s) (hs₂ : s^2=d)
    (hD : 1/(2*kappa)≤d) (hf : reaction≤0) :
    -kappa*s+1/(2*s)+reaction≤0 := by
  have h₁ := (div_le_iff₀ (show 0<2*kappa by positivity)).mp hD
  have hdivide : 1/(2*s)≤kappa*s := by
    apply (div_le_iff₀ (show 0<2*s by positivity)).mpr
    nlinarith
  linarith

end
end Pinning.Lattice
