import Pinning.NagumoEquation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Arsinh

set_option autoImplicit false
noncomputable section
namespace Pinning.Series

open Real

def characteristicExponent (h : ℝ) : ℝ := 2 * Real.arsinh (h / (2 * Real.sqrt 2))

theorem characteristic_exponent_pos {h : ℝ} (hh : 0 < h) : 0 < characteristicExponent h := by
  dsimp [characteristicExponent]
  exact mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by positivity))

theorem mesh_characteristic_identity {h : ℝ} : h^2 = 4 * (Real.cosh (characteristicExponent h) - 1) := by
  let x := Real.arsinh (h / (2 * Real.sqrt 2))
  have hs : Real.sinh x = h / (2 * Real.sqrt 2) := Real.sinh_arsinh _
  have hc := Real.cosh_sq_sub_sinh_sq x
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have ht : Real.cosh (characteristicExponent h) = Real.cosh x ^ 2 + Real.sinh x ^ 2 := by
    change Real.cosh (2 * x) = _
    rw [two_mul, Real.cosh_add]
    ring
  rw [ht]
  have hss : Real.sinh x ^ 2 = h^2 / 8 := by
    rw [hs]
    field_simp
    nlinarith
  nlinarith

end Pinning.Series

namespace Pinning.Lattice

def complexCubic (b u : ℂ) : ℂ := u*(1-u)*(u-b)

theorem complex_cubic_real (b u : ℝ) : complexCubic (b:ℂ) (u:ℂ)=(f b u:ℂ) := by
  simp only [complexCubic,f,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]

end Pinning.Lattice

namespace Pinning

open Complex
open Pinning.Lattice Pinning.Series

def spatialMap (a h : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2,2*p.2-p.1-h^2*complexCubic a p.2)

def spatialInverse (a h : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (2*p.1-p.2-h^2*complexCubic a p.1,p.1)

theorem spatial_map_biholomorphic (a h : ℂ) :
    Function.LeftInverse (spatialInverse a h) (spatialMap a h) ∧
    Function.RightInverse (spatialInverse a h) (spatialMap a h) ∧
    Function.Bijective (spatialMap a h) ∧
    (∀ p, AnalyticAt ℂ (spatialMap a h) p) ∧
    (∀ p, AnalyticAt ℂ (spatialInverse a h) p) := by
  have hl : Function.LeftInverse (spatialInverse a h) (spatialMap a h) := by
    intro p
    apply Prod.ext
    · dsimp [spatialInverse, spatialMap]
      ring
    · rfl
  have hr : Function.RightInverse (spatialInverse a h) (spatialMap a h) := by
    intro p
    apply Prod.ext
    · rfl
    · dsimp [spatialInverse, spatialMap]
      ring
  refine ⟨hl, hr, ⟨hl.injective, hr.surjective⟩, ?_, ?_⟩
  · intro p
    have hc : AnalyticAt ℂ (fun q : ℂ × ℂ => complexCubic a q.2) p :=
      (analyticAt_snd.mul (analyticAt_const.sub analyticAt_snd)).mul
        (analyticAt_snd.sub analyticAt_const)
    exact analyticAt_snd.prod
      (((analyticAt_const.mul analyticAt_snd).sub analyticAt_fst).sub (analyticAt_const.mul hc))
  · intro p
    have hc : AnalyticAt ℂ (fun q : ℂ × ℂ => complexCubic a q.1) p :=
      (analyticAt_fst.mul (analyticAt_const.sub analyticAt_fst)).mul
        (analyticAt_fst.sub analyticAt_const)
    exact (((analyticAt_const.mul analyticAt_fst).sub analyticAt_snd).sub
      (analyticAt_const.mul hc)).prod analyticAt_fst

theorem spatial_fixed_points (a h : ℂ) :
    spatialMap a h (0,0)=(0,0) ∧ spatialMap a h (1,1)=(1,1) := by
  norm_num [spatialMap,complexCubic]

theorem stationary_spatial_mesh_encoding {a d h : ℝ} (hd : d ≠ 0)
    (hscale : h^2*d=1) (w : ℤ → ℝ) (n : ℤ) :
    spatialMap (a:ℂ) (h:ℂ) ((w (n-1):ℂ),(w n:ℂ))=
      ((w n:ℂ),(w (n+1):ℂ)) ↔ lineResidual a d w n=0 := by
  have hf : h^2 * f a (w n) = f a (w n) / d := by
    rw [eq_div_iff hd, mul_right_comm, hscale, one_mul]
  simp only [spatialMap, Prod.mk.injEq, true_and, complex_cubic_real]
  norm_cast
  rw [hf]
  dsimp only [lineResidual, stationaryResidual]
  constructor
  · intro he
    have hm := (div_eq_iff hd).mp
      (show f a (w n)/d = 2*w n-w (n-1)-w (n+1) by linarith)
    nlinarith
  · intro he
    have hm : f a (w n) = (2*w n-w (n-1)-w (n+1))*d := by nlinarith
    rw [(div_eq_iff hd).mpr hm]
    ring

theorem balanced_characteristic_roots {h : ℝ} (hh : 0 < h) :
    1 < Real.exp (characteristicExponent h) ∧
    0 < Real.exp (-characteristicExponent h) ∧ Real.exp (-characteristicExponent h) < 1 ∧
    Real.exp (characteristicExponent h) * Real.exp (-characteristicExponent h)=1 ∧
    (Real.exp (characteristicExponent h))^2-(2+h^2/2)*Real.exp (characteristicExponent h)+1=0 ∧
    (Real.exp (-characteristicExponent h))^2-(2+h^2/2)*Real.exp (-characteristicExponent h)+1=0 := by
  have hp := characteristic_exponent_pos hh
  have hr : Real.exp (characteristicExponent h)*Real.exp (-characteristicExponent h)=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hs : 2+h^2/2=Real.exp (characteristicExponent h)+Real.exp (-characteristicExponent h) := by
    have he := mesh_characteristic_identity (h:=h)
    rw [Real.cosh_eq] at he
    linarith
  refine ⟨Real.one_lt_exp_iff.mpr hp,Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith),hr,?_,?_⟩ <;> rw [hs] <;> nlinarith [hr]

open Filter

/-- Two full orbits of an injective map that meet at index zero agree at every index. -/
theorem orbit_unique {X : Type*} {F : X → X} (hinj : Function.Injective F)
    {p q : ℤ → X} (hp : ∀ i, F (p i) = p (i+1)) (hq : ∀ i, F (q i) = q (i+1))
    (h0 : p 0 = q 0) : p = q := by
  funext i
  induction i using Int.induction_on with
  | zero => exact h0
  | succ i ih => exact (hp _).symm.trans ((congrArg F ih).trans (hq _))
  | pred i ih =>
    apply hinj
    rw [hp,hq]
    simpa using ih

/-- Iteration of either contracting parametrization converges to its own equilibrium. -/
theorem curve_iterates_limit {X : Type*} [TopologicalSpace X] {C : ℝ → X} {F : X → X}
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) (hc : ContinuousAt C 0)
    (he : ∀ s, F (C s)=C (ρ*s)) (s : ℝ) :
    Tendsto (fun n : ℕ => F^[n] (C s)) atTop (nhds (C 0)) := by
  have h (n : ℕ) : F^[n] (C s)=C (ρ^n*s) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,he,pow_succ]; congr 1; ring
  simp_rw [h]
  apply hc.tendsto.comp
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hr).mul_const s

theorem curve_intersection_dynamics {ρ d : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) (hd : d ≠ 0)
    {S T : ℝ → ℝ × ℝ} (hc : Continuous S) (ht : Continuous T)
    (hs0 : S 0 = (1,1)) (ht0 : T 0 = (0,0))
    (hS : ∀ s, ( (S s).2, 2*(S s).2-(S s).1-f (1/2) (S s).2/d ) = S (ρ*s))
    (hT : ∀ t, ( (T t).2, 2*(T t).2-(T t).1-f (1/2) (T t).2/d ) = T (t/ρ))
    {s t : ℝ} (hmeet : S s = T t) :
    ∃! u : ℤ → ℝ, (∀ i, lineResidual (1/2) d u i=0) ∧
      Tendsto u atBot (nhds 0) ∧ Tendsto u atTop (nhds 1) ∧
      (∀ i : ℤ, (u (i-1),u i) = S (ρ^i*s) ∧ (u (i-1),u i) = T (ρ^(-i)*t)) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.2,2*p.2-p.1-f (1/2) p.2/d)
  have hinj : Function.Injective F := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    obtain ⟨rfl,h₂⟩ := Prod.mk.inj h
    congr 1
    dsimp at h₂
    linarith
  let p := fun i : ℤ => S (ρ^i*s)
  let q := fun i : ℤ => T (ρ^(-i)*t)
  have hp (i : ℤ) : F (p i) = p (i+1) := by
    dsimp [p,F]; rw [hS,zpow_add_one₀ hρ.ne']; congr 1; ring
  have hq (i : ℤ) : F (q i) = q (i+1) := by
    dsimp [q,F]; rw [hT,neg_add,zpow_add₀ hρ.ne']; simp; congr 1; ring
  have he : p=q := orbit_unique hinj hp hq (by simpa [p,q] using hmeet)
  have pair (i : ℤ) : ((p (i-1)).2,(p i).2) = p i := by
    have e := congrArg Prod.fst (hp (i-1))
    simpa [F] using (Prod.ext (by simpa [F] using e) rfl : ((p (i-1)).2,(p i).2) = p i)
  have decay (x : ℝ) : Tendsto (fun n : ℕ => ρ^n*x) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hr).mul_const x
  have decayZ (x : ℝ) : Tendsto (fun i : ℤ => ρ^i*x) atTop (nhds 0) := by
    have ht : Tendsto Int.toNat atTop atTop := by
      apply tendsto_atTop.2
      intro n
      filter_upwards [eventually_ge_atTop (n:ℤ)] with i hi
      omega
    apply ((decay x).comp ht).congr'
    filter_upwards [eventually_ge_atTop (0:ℤ)] with i hi
    simp [← zpow_natCast,Int.toNat_of_nonneg hi]
  refine ⟨fun i => (p i).2, ⟨?_,?_,?_,fun i => ⟨pair i,(pair i).trans (congrFun he i)⟩⟩,?_⟩
  · intro i
    have e := congrArg Prod.snd (hp i)
    have hfirst := congrArg Prod.fst (pair i)
    change (p (i-1)).2=(p i).1 at hfirst
    change 2*(p i).2-(p i).1-f (1/2) (p i).2/d=(p (i+1)).2 at e
    dsimp [lineResidual,stationaryResidual]
    field_simp [hd] at e
    rw [hfirst]; linarith
  · rw [he]
    simpa [q,Function.comp_def,ht0] using
      ((ht.snd.continuousAt.tendsto.comp ((decayZ t).comp tendsto_neg_atBot_atTop)) :
        Tendsto _ atBot (nhds (T 0).2))
  · simpa [p,Function.comp_def,hs0] using hc.snd.continuousAt.tendsto.comp (decayZ s)
  · intro v hv; funext i; exact congrArg Prod.snd (hv.2.2.2 i).1

end Pinning
