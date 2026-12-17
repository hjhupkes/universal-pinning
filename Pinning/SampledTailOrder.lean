import Pinning.SampledBlocking
import Pinning.EvolutionApplications

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem tailW_exponential_lower {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hx : 0 ≤ x) :
    (tailB p/2)*Real.exp (Real.sqrt p*x) ≤ tailW p x := by
  obtain ⟨hA,hB,hE,_,_⟩ := tail_coefficients hp₀ hp₁
  have hs : 0 ≤ Real.sinh (Real.sqrt p*x) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hc : Real.exp (Real.sqrt p*x)/2 ≤ Real.cosh (Real.sqrt p*x) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.sqrt p*x))]
  have hBc := mul_le_mul_of_nonneg_left hc hB.le
  have hEs := mul_nonneg hE.le hs
  unfold tailW
  nlinarith

theorem cubicTail_exponential_upper {p x : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hx : 0 ≤ x) :
    cubicTail p x ≤ (2/tailB p)*Real.exp (-(Real.sqrt p*x)) := by
  have hB := (tail_coefficients hp₀ hp₁).2.1
  have hw : 0 < tailW p x := (one_div_pos.mpr hp₀).trans_le (tailW_bounds hp₀ hp₁ hx).1
  have he := tailW_exponential_lower hp₀ hp₁ hx
  unfold cubicTail
  rw [Real.exp_neg]
  apply (le_div_iff₀ (Real.exp_pos (Real.sqrt p*x))).mpr
  apply (le_div_iff₀ hB).mpr
  rw [show (tailW p x)⁻¹*Real.exp (Real.sqrt p*x)*tailB p =
    (Real.exp (Real.sqrt p*x)*tailB p)/tailW p x by ring]
  apply (div_le_iff₀ hw).mpr
  nlinarith

theorem cosh_quadratic_lower {x : ℝ} (hx : 0 ≤ x) : 1+x^2/2 ≤ Real.cosh x := by
  have hd (t : ℝ) : HasDerivAt (fun s => Real.cosh s-1-s^2/2) (Real.sinh t-t) t := by
    convert ((Real.hasDerivAt_cosh t).sub_const 1).sub
      (((hasDerivAt_id t).pow 2).div_const 2) using 1 <;>
        (try funext s) <;> (try dsimp [id]) <;> ring
  have hm : MonotoneOn (fun s => Real.cosh s-1-s^2/2) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (f':=fun t => Real.sinh t-t)
    · intro t _; exact (hd t).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht₀ : 0 ≤ t := ht.le
      exact sub_nonneg.mpr (Real.self_le_sinh_iff.mpr ht₀)
  have h := hm Set.self_mem_Ici hx hx
  norm_num at h
  linarith

theorem le_rho_of_characteristic_polynomial {mu d t : ℝ}
    (hmu : 0 < mu) (hd : 0 < d) (ht₀ : 0 < t) (ht₁ : t ≤ 1)
    (hpoly : (mu+2*d)*t ≤ d*(t^2+1)) : t ≤ rho mu d := by
  obtain ⟨hr₀,hr₁,hr⟩ := rho_spec hmu hd
  have hp := characteristic_polynomial hr₀.ne' hr
  by_contra hnot
  have htr : rho mu d < t := lt_of_not_ge hnot
  have hrt : rho mu d*t < 1 :=
    (mul_le_mul_of_nonneg_left ht₁ hr₀.le).trans_lt (by simpa using hr₁)
  have hid : rho mu d*(d*(t^2+1)-(mu+2*d)*t) =
      d*(t-rho mu d)*(rho mu d*t-1) := by
    linear_combination t*hp
  have hleft := mul_nonneg hr₀.le (sub_nonneg.mpr hpoly)
  have hright := mul_neg_of_pos_of_neg (mul_pos hd (sub_pos.mpr htr))
    (sub_neg.mpr hrt)
  linarith

theorem exponential_le_characteristic_root {mu nu d : ℝ}
    (hnu : 0 < nu) (hmu : nu ≤ mu) (hd : 0 < d) :
    Real.exp (-(Real.sqrt mu/Real.sqrt d)) ≤ rho nu d := by
  have hmu₀ : 0 < mu := hnu.trans_le hmu
  let z := Real.sqrt mu/Real.sqrt d
  let t := Real.exp (-z)
  have hz : 0 < z := div_pos (Real.sqrt_pos.mpr hmu₀) (Real.sqrt_pos.mpr hd)
  have ht₀ : 0 < t := Real.exp_pos _
  have ht₁ : t ≤ 1 := by simpa [t] using Real.exp_le_exp.mpr (show -z ≤ 0 by linarith)
  have he : 2+z^2 ≤ Real.exp z+t := by
    have h := cosh_quadratic_lower hz.le
    rw [Real.cosh_eq] at h
    dsimp [t]; linarith
  have hs : d*z^2=mu := by
    dsimp [z]
    rw [div_pow,Real.sq_sqrt hmu₀.le,Real.sq_sqrt hd.le]
    field_simp
  have hmul : Real.exp z*t=1 := by dsimp [t]; rw [← Real.exp_add]; simp
  have hmul' : d*Real.exp z*t=d := by rw [mul_assoc,hmul,mul_one]
  have hs' := congrArg (fun w : ℝ => w*t) hs
  have hscaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hd.le) ht₀.le
  apply le_rho_of_characteristic_polynomial hnu hd ht₀ ht₁
  nlinarith [mul_le_mul_of_nonneg_right hmu ht₀.le]

theorem sampled_incoming_geometric_bound {b d : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hd : 0 < d) (n : ℕ) :
    1-sampledProfile b (1/Real.sqrt d) (.site .incoming n) ≤
      (2/tailB (1-b))*(Real.exp (-(Real.sqrt (1-b)/Real.sqrt d)))^n := by
  have hp₀ : 0 < 1-b := by linarith
  have hp₁ : 1-b < 1 := by linarith
  have hx : 0 ≤ ((n:ℝ)+1)*(1/Real.sqrt d) := by positivity
  have h := cubicTail_exponential_upper hp₀ hp₁ hx
  have hB := (tail_coefficients hp₀ hp₁).2.1
  let t := Real.exp (-(Real.sqrt (1-b)/Real.sqrt d))
  have ht : t ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (by positivity)
  have heq : Real.exp (-(Real.sqrt (1-b)*(((n:ℝ)+1)*(1/Real.sqrt d))))=t^(n+1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  change 1-(1-cubicTail (1-b) (((n:ℝ)+1)*(1/Real.sqrt d))) ≤ _
  rw [sub_sub_cancel]
  rw [heq] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (by simpa [pow_succ] using mul_le_mul_of_nonneg_left ht (pow_nonneg (Real.exp_pos _).le n))
    (by positivity))

theorem sampled_stationary_connection {astar b a beta d : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0)
    (hb : astar < b) (hba : b < a) (hab : a ≤ beta) (hbeta : beta < 1/2)
    (hD : sampleD b a ≤ d) :
    ∃ Q : Vertex → ℝ, (∀ x, residual a d Q x=0) ∧ IsConnectionBarrier a d Q := by
  have hb₀ : 0 < b := hastar.1.trans_lt hb
  have hb₁ : b < 1 := by linarith
  have hbeta₀ : 0 < beta := by linarith
  have hd : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    ((le_max_left _ _).trans hD)
  have hU := sampled_barrier_from_critical_root hastar hroot hb (by linarith) hba hD
  exact ordered_layer_stationary_connection (by linarith) hbeta₀ hbeta hd hab hU
    (Real.exp_pos _).le
    (exponential_le_characteristic_root (by linarith) (by linarith) hd)
    (sampled_incoming_geometric_bound hb₀ hb₁ hd)

theorem connection_barrier_larger_detuning {a c d : ℝ} {U : Vertex → ℝ}
    (hca : c ≤ a) (hU : IsConnectionBarrier c d U) : IsConnectionBarrier a d U :=
  ⟨supersolution_larger_detuning hca hU.1 hU.2.1,hU.2⟩

theorem sampled_stationary_connection_between {astar b c a beta d : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0)
    (hb : astar < b) (hbc : b < c) (hca : c ≤ a) (hab : a ≤ beta) (hbeta : beta < 1/2)
    (hD : sampleD b c ≤ d) :
    ∃ Q : Vertex → ℝ, (∀ x, residual a d Q x=0) ∧ IsConnectionBarrier a d Q := by
  have hb₀ : 0 < b := hastar.1.trans_lt hb
  have hb₁ : b < 1 := by linarith
  have hd : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    ((le_max_left _ _).trans hD)
  have hUc := sampled_barrier_from_critical_root hastar hroot hb (by linarith) hbc hD
  have hUa := connection_barrier_larger_detuning hca hUc
  exact ordered_layer_stationary_connection (by linarith) (by linarith) hbeta hd hab hUa
    (Real.exp_pos _).le
    (exponential_le_characteristic_root (by linarith) (by linarith) hd)
    (sampled_incoming_geometric_bound hb₀ hb₁ hd)

theorem sampled_stationary_uniform_interval {astar A B : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0)
    (hA : astar < A) (hAB : A ≤ B) (hB : B < 1/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ d ≥ D, ∀ a ∈ Set.Icc A B,
      ∃ Q : Vertex → ℝ, (∀ x, residual a d Q x=0) ∧ IsConnectionBarrier a d Q := by
  let b := (2*astar+A)/3
  let c := (astar+2*A)/3
  let beta := (B+1/2)/2
  have hb : astar < b := by dsimp [b]; linarith
  have hbc : b < c := by dsimp [b,c]; linarith
  have hcA : c < A := by dsimp [c]; linarith
  have hBbeta : B < beta := by dsimp [beta]; linarith
  have hbeta : beta < 1/2 := by dsimp [beta]; linarith
  refine ⟨sampleD b c,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro d hd a ha
  exact sampled_stationary_connection_between hastar hroot hb hbc
    (hcA.le.trans ha.1) (ha.2.trans hBbeta.le) hbeta hd

end
end Pinning.Lattice
