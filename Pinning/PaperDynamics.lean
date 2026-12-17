import Pinning.PinningNoteSpatial

open Pinning.Lattice Filter
namespace Pinning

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
    simp [Function.comp_def,← zpow_natCast,Int.toNat_of_nonneg hi]
  refine ⟨fun i => (p i).2, ⟨?_,?_,?_,fun i => ⟨pair i,(pair i).trans (congrFun he i)⟩⟩,?_⟩
  · intro i
    have e := congrArg Prod.snd (hp i)
    have hfirst := congrArg Prod.fst (pair i)
    change (p (i-1)).2=(p i).1 at hfirst
    change 2*(p i).2-(p i).1-f (1/2) (p i).2/d=(p (i+1)).2 at e
    dsimp [lineResidual,ray]
    field_simp [hd] at e
    rw [hfirst]; linarith
  · rw [he]
    simpa [q,Function.comp_def,ht0] using
      ((ht.snd.continuousAt.tendsto.comp ((decayZ t).comp tendsto_neg_atBot_atTop)) :
        Tendsto _ atBot (nhds (T 0).2))
  · simpa [p,Function.comp_def,hs0] using hc.snd.continuousAt.tendsto.comp (decayZ s)
  · intro v hv; funext i; exact congrArg Prod.snd (hv.2.2.2 i).1

end Pinning
