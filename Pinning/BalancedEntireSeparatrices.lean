import Pinning.NagumoFunctionalEquation
import Pinning.SpatialDynamics
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

set_option autoImplicit false
noncomputable section
namespace Pinning

open Complex Filter
open scoped Topology
open Pinning.Lattice Pinning.Series

def canonicalQ (h : ℝ) : ℂ → ℂ := generating (coefficients (characteristicExponent h))

def balancedRho (h : ℝ) : ℂ := (Real.exp (-characteristicExponent h) : ℂ)

def stableOne (h : ℝ) (z : ℂ) : ℂ × ℂ :=
  (1-canonicalQ h z,1-canonicalQ h (balancedRho h*z))

def unstableZero (h : ℝ) (z : ℂ) : ℂ × ℂ :=
  (canonicalQ h (balancedRho h*z),canonicalQ h z)

theorem balanced_rho_bounds {h : ℝ} (hh : 0 < h) :
    balancedRho h ≠ 0 ∧ 0 < ‖balancedRho h‖ ∧ ‖balancedRho h‖ < 1 := by
  have hp := Real.exp_pos (-characteristicExponent h)
  have hl := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (characteristic_exponent_pos hh))
  have hn : ‖balancedRho h‖ = Real.exp (-characteristicExponent h) := by
    change ‖((Real.exp (-characteristicExponent h):ℝ):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [hn]
  exact ⟨by change ((Real.exp (-characteristicExponent h):ℝ):ℂ) ≠ 0
            exact_mod_cast (ne_of_gt hp),hp,hl⟩

theorem canonical_q_entire {h : ℝ} (hh : 0 < h) :
    Differentiable ℂ (canonicalQ h) :=
  generating_entire (characteristic_exponent_pos hh) (coefficients_satisfy_recurrence (characteristic_exponent_pos hh))

theorem canonical_q_zero {h : ℝ} (hh : 0 < h) : canonicalQ h 0 = 0 := by
  have ha := coefficients_satisfy_recurrence (characteristic_exponent_pos hh)
  unfold canonicalQ generating
  rw [tsum_eq_single 0]
  · simp [ha.zero]
  · intro k hk; simp [hk]

theorem canonical_q_derivative_series {h : ℝ} (hh : 0 < h) (z : ℂ) :
    HasSum (fun k : ℕ => (-1:ℂ)^(k-1)*(coefficients (characteristicExponent h) k:ℂ)*
      ((k:ℂ)*z^(k-1))) (deriv (canonicalQ h) z) := by
  have hd := characteristic_exponent_pos hh
  have ha := coefficients_satisfy_recurrence hd
  let a := coefficients (characteristicExponent h)
  let R := ‖z‖+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hb (k : ℕ) (w : ℂ) (hw : w ∈ Metric.ball 0 R) :
      ‖(-1:ℂ)^(k-1)*(a k:ℂ)*w^k‖ ≤ a k*R^k := by
    rw [norm_generating_term hd ha]
    apply mul_le_mul_of_nonneg_left _ (coefficient_bounds hd ha k).1
    exact pow_le_pow_left₀ (norm_nonneg w)
      (by simpa only [Metric.mem_ball,dist_zero_right] using hw : ‖w‖ < R).le k
  have hz : z ∈ Metric.ball 0 R := by simp [R,Metric.mem_ball,dist_zero_right]
  have hs := Complex.hasSum_deriv_of_summable_norm (summable_coeff_mul_pow hd ha hR)
    (fun k w _ => ((differentiable_const _).mul
      (differentiable_id.pow k)).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball hb hz
  have hder (k : ℕ) (w : ℂ) : HasDerivAt
      (fun u : ℂ => (-1:ℂ)^(k-1)*(a k:ℂ)*u^k)
      ((-1:ℂ)^(k-1)*(a k:ℂ)*((k:ℂ)*w^(k-1))) w :=
    (hasDerivAt_pow k w).const_mul _
  change HasSum _ (deriv (canonicalQ h) z) at hs
  simpa only [(hder _ _).deriv] using hs

theorem canonical_q_deriv_zero {h : ℝ} (hh : 0 < h) :
    HasDerivAt (canonicalQ h) 1 0 := by
  have ha := coefficients_satisfy_recurrence (characteristic_exponent_pos hh)
  have hs := canonical_q_derivative_series hh (0:ℂ)
  have he : deriv (canonicalQ h) 0 = 1 := by
    rw [← hs.tsum_eq]
    rw [tsum_eq_single 1]
    · simp [ha.one]
    · intro k hk
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hk2 : 2 ≤ k := by omega
        simp [zero_pow (by omega : k-1 ≠ 0)]
  simpa only [he] using (canonical_q_entire hh 0).hasDerivAt

theorem stable_one_entire {h : ℝ} (hh : 0 < h) :
    Differentiable ℂ (stableOne h) := by
  have hq := canonical_q_entire hh
  exact ((differentiable_const _).sub hq).prodMk
    ((differentiable_const _).sub (hq.comp ((differentiable_const _).mul differentiable_id)))

theorem unstable_zero_entire {h : ℝ} (hh : 0 < h) :
    Differentiable ℂ (unstableZero h) := by
  have hq := canonical_q_entire hh
  exact (hq.comp ((differentiable_const _).mul differentiable_id)).prodMk hq

theorem separatrix_endpoints {h : ℝ} (hh : 0 < h) :
    stableOne h 0 = (1,1) ∧ unstableZero h 0 = (0,0) := by
  simp [stableOne,unstableZero,canonical_q_zero hh]

theorem canonical_q_recurrence {h : ℝ} (hh : 0 < h) (z : ℂ) :
    canonicalQ h (z / balancedRho h) =
      2*canonicalQ h z-canonicalQ h (balancedRho h*z)-
        (h:ℂ)^2*complexCubic (1/2) (canonicalQ h z) := by
  have ha := coefficients_satisfy_recurrence (characteristic_exponent_pos hh)
  have hs := generating_nagumo (characteristic_exponent_pos hh) ha z
  have he : z / balancedRho h = z * (Real.exp (characteristicExponent h):ℂ) := by
    simp [balancedRho,Real.exp_neg,div_eq_mul_inv]
  have ht : (h:ℂ)^2 = 4*((Real.cosh (characteristicExponent h):ℂ)-1) := by
    exact_mod_cast (mesh_characteristic_identity (h:=h))
  rw [he]
  change generating _ _ = _
  simp only [canonicalQ,balancedRho,complexCubic,nagumo] at *
  rw [mul_comm (Real.exp (-characteristicExponent h):ℂ) z]
  rw [ht]
  linear_combination hs

theorem unstable_zero_equivariance {h : ℝ} (hh : 0 < h) (z : ℂ) :
    spatialMap (1/2) (h:ℂ) (unstableZero h z) =
      unstableZero h (z / balancedRho h) := by
  have hn := (balanced_rho_bounds hh).1
  have hc : balancedRho h*(z/balancedRho h) = z := by field_simp
  simp only [spatialMap,unstableZero,hc]
  rw [canonical_q_recurrence hh z]

theorem stable_one_equivariance {h : ℝ} (hh : 0 < h) (z : ℂ) :
    spatialMap (1/2) (h:ℂ) (stableOne h z) =
      stableOne h (balancedRho h*z) := by
  have hn := (balanced_rho_bounds hh).1
  have hs := canonical_q_recurrence hh (balancedRho h*z)
  have hc : balancedRho h*z / balancedRho h = z := by field_simp
  rw [hc] at hs
  apply Prod.ext
  · rfl
  · simp only [spatialMap,stableOne,complexCubic] at *
    linear_combination hs

theorem unstable_zero_inverse_equivariance {h : ℝ} (hh : 0 < h) (z : ℂ) :
    spatialInverse (1/2) (h:ℂ) (unstableZero h z) =
      unstableZero h (balancedRho h*z) := by
  have hn := (balanced_rho_bounds hh).1
  have he := unstable_zero_equivariance hh (balancedRho h*z)
  have hc : balancedRho h*z / balancedRho h = z := by field_simp
  rw [hc] at he
  have hinv := (spatial_map_biholomorphic (1/2) (h:ℂ)).1
  rw [← he,hinv]

theorem stable_one_derivative_zero {h : ℝ} (hh : 0 < h) :
    HasDerivAt (stableOne h) (-1,-balancedRho h) 0 := by
  change HasDerivAt (fun z : ℂ =>
    (1-canonicalQ h z,1-canonicalQ h (balancedRho h*z))) (-1,-balancedRho h) 0
  have hq := canonical_q_deriv_zero hh
  have hq' : HasDerivAt (canonicalQ h) 1 (balancedRho h*(0:ℂ)) := by simpa using hq
  have hc := hq'.comp 0 ((hasDerivAt_id (0:ℂ)).const_mul (balancedRho h))
  convert (hq.const_sub 1).prodMk (hc.const_sub 1) using 1 <;> simp

theorem unstable_zero_derivative_zero {h : ℝ} (hh : 0 < h) :
    HasDerivAt (unstableZero h) (balancedRho h,1) 0 := by
  change HasDerivAt (fun z : ℂ =>
    (canonicalQ h (balancedRho h*z),canonicalQ h z)) (balancedRho h,1) 0
  have hq := canonical_q_deriv_zero hh
  have hq' : HasDerivAt (canonicalQ h) 1 (balancedRho h*(0:ℂ)) := by simpa using hq
  have hc := hq'.comp 0 ((hasDerivAt_id (0:ℂ)).const_mul (balancedRho h))
  convert hc.prodMk hq using 1 <;> simp

theorem canonical_q_real (h t : ℝ) :
    canonicalQ h (t:ℂ) =
      ((∑' k : ℕ, (-1:ℝ)^(k-1)*coefficients (characteristicExponent h) k*t^k):ℝ) := by
  simp only [canonicalQ,generating,Complex.ofReal_tsum,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]

theorem canonical_q_local_inverse {h : ℝ} (hh : 0 < h) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
      ∀ᶠ z in nhds 0, R (canonicalQ h z) = z := by
  have ha := (canonical_q_entire hh).analyticAt (0:ℂ)
  have hn : deriv (canonicalQ h) 0 ≠ 0 := by rw [(canonical_q_deriv_zero hh).deriv]; norm_num
  refine ⟨ha.hasStrictDerivAt.localInverse (canonicalQ h) _ _ hn,?_,
    ha.hasStrictDerivAt.eventually_left_inverse hn⟩
  simpa [canonical_q_zero hh] using ha.analyticAt_localInverse hn

theorem canonical_q_locally_injective {h : ℝ} (hh : 0 < h) :
    ∃ U : Set ℂ, U ∈ nhds 0 ∧ Set.InjOn (canonicalQ h) U := by
  obtain ⟨R,_,hR⟩ := canonical_q_local_inverse hh
  obtain ⟨U,hU,hleft⟩ := Filter.eventually_iff_exists_mem.mp hR
  refine ⟨U,hU,?_⟩
  intro z hz w hw he
  have hi := congrArg R he
  simpa [hleft z hz,hleft w hw] using hi

theorem contraction_equivariant_injective {ρ : ℂ}
    (hn : ρ ≠ 0) (hρ : ‖ρ‖ < 1)
    (Φ : ℂ → ℂ × ℂ) (F : ℂ × ℂ → ℂ × ℂ)
    (he : ∀ z, F (Φ z) = Φ (ρ*z))
    (hlocal : ∃ U : Set ℂ, U ∈ nhds 0 ∧ Set.InjOn Φ U) :
    Function.Injective Φ := by
  obtain ⟨U,hU,hI⟩ := hlocal
  intro z w hzw
  have hprop (n : ℕ) : Φ (ρ^n*z) = Φ (ρ^n*w) := by
    induction n with
    | zero => simpa using hzw
    | succ n ih =>
      have hi := congrArg F ih
      rw [he,he] at hi
      convert hi using 1 <;> congr 1 <;> ring
  have hz : Tendsto (fun n : ℕ => ρ^n*z) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hρ).mul_const z
  have hw : Tendsto (fun n : ℕ => ρ^n*w) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hρ).mul_const w
  obtain ⟨n,hzn,hwn⟩ := ((hz.eventually hU).and (hw.eventually hU)).exists
  exact mul_left_cancel₀ (pow_ne_zero n hn) (hI hzn hwn (hprop n))

theorem stable_one_injective {h : ℝ} (hh : 0 < h) :
    Function.Injective (stableOne h) := by
  apply contraction_equivariant_injective (balanced_rho_bounds hh).1
    (balanced_rho_bounds hh).2.2 (stableOne h) (spatialMap (1/2) (h:ℂ))
    (stable_one_equivariance hh)
  obtain ⟨U,hU,hI⟩ := canonical_q_locally_injective hh
  refine ⟨U,hU,?_⟩
  intro z hz w hw he
  apply hI hz hw
  have hf := congrArg Prod.fst he
  change 1-canonicalQ h z = 1-canonicalQ h w at hf
  linear_combination -hf

theorem unstable_zero_injective {h : ℝ} (hh : 0 < h) :
    Function.Injective (unstableZero h) := by
  apply contraction_equivariant_injective (balanced_rho_bounds hh).1
    (balanced_rho_bounds hh).2.2 (unstableZero h) (spatialInverse (1/2) (h:ℂ))
    (unstable_zero_inverse_equivariance hh)
  obtain ⟨U,hU,hI⟩ := canonical_q_locally_injective hh
  refine ⟨U,hU,?_⟩
  intro z hz w hw he
  exact hI hz hw (congrArg Prod.snd he)

theorem canonical_q_real_coe (h x : ℝ) :
    canonicalQ h (x:ℂ) = (((canonicalQ h (x:ℂ)).re:ℝ):ℂ) := by
  rw [canonical_q_real h x]
  simp

theorem canonical_q_real_derivative_zero {h : ℝ} (hh : 0 < h) :
    HasDerivAt (fun x : ℝ => (canonicalQ h (x:ℂ)).re) 1 0 := by
  simpa using (canonical_q_deriv_zero hh).real_of_complex

theorem canonical_q_real_analytic {h : ℝ} (hh : 0 < h) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => (canonicalQ h (t:ℂ)).re) x := by
  have hq : AnalyticAt ℝ (canonicalQ h) (x:ℂ) :=
    ((canonical_q_entire hh).analyticAt (x:ℂ)).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (hq.comp (Complex.ofRealCLM.analyticAt x))

theorem contraction_equivariant_immersion {ρ : ℂ}
    (hn : ρ ≠ 0) (hρ : ‖ρ‖ < 1)
    (Φ : ℂ → ℂ × ℂ) (F : ℂ × ℂ → ℂ × ℂ)
    (hΦ : Differentiable ℂ Φ) (hF : Differentiable ℂ F)
    (he : ∀ z, F (Φ z) = Φ (ρ*z)) (hnz : deriv Φ 0 ≠ 0) :
    ∀ z, deriv Φ z ≠ 0 := by
  have hstep {z : ℂ} (hz : deriv Φ z = 0) : deriv Φ (ρ*z) = 0 := by
    have hp := (hF (Φ z)).hasFDerivAt.comp_hasDerivAt z (hΦ z).hasDerivAt
    have hp' : HasDerivAt (fun w : ℂ => Φ (ρ*w)) 0 z := by
      convert hp using 1
      · funext w; exact (he w).symm
      · simp [hz]
    have hs := (hΦ (ρ*z)).hasDerivAt.scomp z ((hasDerivAt_id z).const_mul ρ)
    have hd := hp'.unique hs
    have hez : ρ • deriv Φ (ρ*z) = 0 := by simpa using hd.symm
    exact (smul_eq_zero.mp hez).resolve_left hn
  intro z hz
  have hprop (n : ℕ) : deriv Φ (ρ^n*z) = 0 := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      convert hstep ih using 1 <;> congr 1 <;> ring
  have ht : Tendsto (fun n : ℕ => ρ^n*z) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hρ).mul_const z
  have hc : ContinuousAt (deriv Φ) 0 := (hΦ.analyticAt 0).deriv.continuousAt
  have hl := hc.tendsto.comp ht
  have hf : (fun n : ℕ => deriv Φ (ρ^n*z)) = fun _ => 0 := funext hprop
  change Tendsto (fun n : ℕ => deriv Φ (ρ^n*z)) atTop (nhds (deriv Φ 0)) at hl
  rw [hf] at hl
  exact hnz (tendsto_nhds_unique hl tendsto_const_nhds)

theorem stable_one_immersion {h : ℝ} (hh : 0 < h) (z : ℂ) :
    deriv (stableOne h) z ≠ 0 := by
  apply contraction_equivariant_immersion (balanced_rho_bounds hh).1
    (balanced_rho_bounds hh).2.2 (stableOne h) (spatialMap (1/2) (h:ℂ))
    (stable_one_entire hh) (fun p =>
      ((spatial_map_biholomorphic (1/2) (h:ℂ)).2.2.2.1 p).differentiableAt)
    (stable_one_equivariance hh) ?_ z
  rw [(stable_one_derivative_zero hh).deriv]
  intro he
  have hf := congrArg Prod.fst he
  norm_num at hf

theorem unstable_zero_immersion {h : ℝ} (hh : 0 < h) (z : ℂ) :
    deriv (unstableZero h) z ≠ 0 := by
  apply contraction_equivariant_immersion (balanced_rho_bounds hh).1
    (balanced_rho_bounds hh).2.2 (unstableZero h) (spatialInverse (1/2) (h:ℂ))
    (unstable_zero_entire hh) (fun p =>
      ((spatial_map_biholomorphic (1/2) (h:ℂ)).2.2.2.2 p).differentiableAt)
    (unstable_zero_inverse_equivariance hh) ?_ z
  rw [(unstable_zero_derivative_zero hh).deriv]
  intro he
  have hf := congrArg Prod.snd he
  norm_num at hf

theorem stable_one_avoids_zero {h : ℝ} (hh : 0 < h) (z : ℂ) :
    stableOne h z ≠ (0,0) := by
  intro hz
  have hr : balancedRho h ≠ 1 := by
    intro he
    have hb := (balanced_rho_bounds hh).2.2
    rw [he,norm_one] at hb
    exact (lt_irrefl 1) hb
  have he := congrArg (spatialMap (1/2) (h:ℂ)) hz
  rw [stable_one_equivariance hh,(spatial_fixed_points (1/2) (h:ℂ)).1] at he
  have hp := stable_one_injective hh (he.trans hz.symm)
  have hm : (balancedRho h-1)*z=0 := by linear_combination hp
  have hz0 : z=0 := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hr)
  rw [hz0,(separatrix_endpoints hh).1] at hz
  have hf := congrArg Prod.fst hz
  norm_num at hf

theorem unstable_zero_avoids_one {h : ℝ} (hh : 0 < h) (z : ℂ) :
    unstableZero h z ≠ (1,1) := by
  intro hz
  have hr : balancedRho h ≠ 1 := by
    intro he
    have hb := (balanced_rho_bounds hh).2.2
    rw [he,norm_one] at hb
    exact (lt_irrefl 1) hb
  have he := congrArg (spatialInverse (1/2) (h:ℂ)) hz
  rw [unstable_zero_inverse_equivariance hh] at he
  have hf : spatialInverse (1/2) (h:ℂ) (1,1)=(1,1) := by
    norm_num [spatialInverse,complexCubic]
  rw [hf] at he
  have hp := unstable_zero_injective hh (he.trans hz.symm)
  have hm : (balancedRho h-1)*z=0 := by linear_combination hp
  have hz0 : z=0 := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hr)
  rw [hz0,(separatrix_endpoints hh).2] at hz
  have hf' := congrArg Prod.fst hz
  norm_num at hf'

theorem separatrix_opposite_endpoints {h : ℝ} (hh : 0 < h) :
    (∀ z, stableOne h z ≠ unstableZero h 0) ∧
      (∀ w, stableOne h 0 ≠ unstableZero h w) := by
  rw [(separatrix_endpoints hh).1,(separatrix_endpoints hh).2]
  exact ⟨stable_one_avoids_zero hh,fun w => (unstable_zero_avoids_one hh w).symm⟩

end Pinning
