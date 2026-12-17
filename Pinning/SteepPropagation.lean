import Pinning.SteepMotion
import Pinning.SteepMargin

set_option autoImplicit false
open MeasureTheory
namespace Pinning.Lattice
noncomputable section

/-- Exact finite test for positivity of the actual minimum, with both
    endpoints, the discriminant, and admissibility of the displayed roots. -/
theorem steepMargin_finite_test {a d A : ℝ} (hA : 0 < A) :
    0 < steepMargin a d A ↔
      0 < steepPoly a d A 0 ∧ 0 < steepPoly a d A A ∧
      (0 ≤ (1+a)^2-3*(a+3*d) →
        (((1+a+Real.sqrt ((1+a)^2-3*(a+3*d)))/3 ∈ Set.Ioo 0 A →
          0 < steepPoly a d A ((1+a+Real.sqrt ((1+a)^2-3*(a+3*d)))/3)) ∧
        ((1+a-Real.sqrt ((1+a)^2-3*(a+3*d)))/3 ∈ Set.Ioo 0 A →
          0 < steepPoly a d A ((1+a-Real.sqrt ((1+a)^2-3*(a+3*d)))/3)))) := by
  constructor
  · intro h
    have hp := (steepMargin_positive_iff hA.le).mp h
    refine ⟨hp 0 ⟨le_rfl,hA.le⟩,hp A ⟨hA.le,le_rfl⟩,fun _ => ⟨?_,?_⟩⟩
    · intro hq; exact hp _ ⟨hq.1.le,hq.2.le⟩
    · intro hq; exact hp _ ⟨hq.1.le,hq.2.le⟩
  · rintro ⟨hzero,htop,hroots⟩
    apply steepMargin_positive_of_candidates hA hzero htop
    intro q hq hder
    obtain ⟨hD,hqroot⟩ := (steep_critical_points a d q).mp hder
    rcases hqroot with rfl | rfl
    · exact (hroots hD).1 hq
    · exact (hroots hD).2 hq

/-- Complete steep-ramp invasion and the stated plateau arrival bound on both
    outgoing rays. N is the manuscript preparation distance minus one. -/
theorem steep_ramp_propagation {a d A ell : ℝ}
    (ha : 0 < a) (haA : a < A) (hA₁ : A < 1) (hd : 0 ≤ d)
    (hell : 0 < ell) (hell₁ : ell < 1) (heta : 0 < steepMargin a d A) (N : ℕ) :
    ∃ u : ℝ → Vertex → ℝ, u 0=incomingStep N ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) ∧
      (∀ (n : ℕ) (t : ℝ), 0 ≤ t → ell ≤ steepSpeed (steepMargin a d A) ell A*t-(N:ℝ)-((n:ℝ)+1) →
        A ≤ u t (.site .out₁ n) ∧ A ≤ u t (.site .out₂ n)) := by
  let c := steepSpeed (steepMargin a d A) ell A
  let V := steepMoving A ell c (N:ℝ)
  have hA : 0 < A := ha.trans haA
  have hcpos : 0 < c := by dsimp [c,steepSpeed]; positivity
  have ha' : 0 ≤ a ∧ a ≤ 1 := ⟨ha.le,by linarith⟩
  have hVr : ∀ x t, 0 ≤ t → 0 ≤ V t x ∧ V t x ≤ 1 := by
    intro x t _
    exact ⟨(steepMoving_range hA.le hell t x).1, (steepMoving_range hA.le hell t x).2.trans hA₁.le⟩
  have hVac : ∀ T, 0 ≤ T → ∀ x, AbsolutelyContinuousOnInterval (fun t => V t x) 0 T := by
    intro T _ x
    exact (steepMoving_lipschitz hA.le hell hcpos.le x).lipschitzOnWith.absolutelyContinuousOnInterval
  have hVsub : ∀ x, ∀ᵐ t ∂volume, 0 ≤ t → deriv (fun s => V s x) t ≤ residual a d (V t) x := by
    intro x
    exact Filter.Eventually.of_forall (fun t _ => steepMoving_subsolution hd hA hell hell₁ heta
      (steepMargin_bound hA.le) x t)
  have hVmono : ∀ x, MonotoneOn (fun t => V t x) (Set.Ici 0) :=
    fun x => (steepMoving_monotone hA.le hell hcpos.le x).monotoneOn _
  have hVlim : ∀ x, Filter.Tendsto (fun t => V t x) Filter.atTop (nhds A) :=
    fun x => steepMoving_limit hell hcpos x
  have hinit : ∀ x, V 0 x ≤ incomingStep N x := steepMoving_below_step hA.le hA₁.le hell N le_rfl
  have hUr : ∀ x, 0 ≤ incomingStep N x ∧ incomingStep N x ≤ 1 := by
    intro x
    cases x with
    | junction => norm_num [incomingStep]
    | site j n =>
      cases j with
      | incoming => simp only [incomingStep]; split <;> norm_num
      | out₁ => norm_num [incomingStep]
      | out₂ => norm_num [incomingStep]
  obtain ⟨u,hui,huc,hur,huODE⟩ := exists_global_junction_orbit ha' hd hUr
  have hi : ∀ x, V 0 x ≤ u 0 x := by simpa only [hui] using hinit
  have hinv := ac_moving_plateau_invades ha ha'.2 hd haA hVac hVsub hVr hVmono hVlim huc huODE hur hi
  have hcmp := ac_subsolution_below_classical ha' hd hVac hVsub hVr huc huODE hur hi
  refine ⟨u,hui,huc,hur,huODE,hinv,?_⟩
  intro n t ht hphase
  have hp : ell ≤ c*t-(N:ℝ)+-((n:ℝ)+1) := by dsimp [c]; linarith
  have hv₁ : V t (.site .out₁ n)=A := steepRamp_plateau hell hp
  have hv₂ : V t (.site .out₂ n)=A := steepRamp_plateau hell hp
  exact ⟨hv₁ ▸ hcmp (.site .out₁ n) t ht, hv₂ ▸ hcmp (.site .out₂ n) t ht⟩

/-- The closed wedge uses the entire scalar interval and an attained positive
    minimum, then the full moving construction, for every preparation distance. -/
theorem steep_wedge_propagation {a d : ℝ}
    (ha : 0 < a) (hacorner : a < 3/(4*(3+Real.sqrt 2)))
    (hdlo : a^2/(12*(1/4-a)) < d) (hdhi : d < (3/8)*(1/4-a)) (N : ℕ) :
    ∃ u : ℝ → Vertex → ℝ, u 0=incomingStep N ∧
      (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
      (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
      (∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) := by
  have haquarter := steep_corner_restriction ha hacorner
  have hd : 0 < d := (div_nonneg (sq_nonneg a) (by linarith)).trans_lt hdlo
  have hmargin : 0 < steepMargin a d (3/4) :=
    (steepMargin_positive_iff (by norm_num : (0:ℝ) ≤ 3/4)).mpr
      (fun q hq => steep_wedge_scalar ha haquarter hd hdlo hdhi q hq.1 hq.2)
  obtain ⟨u,hui,hc,hr,hODE,hlim,_⟩ := steep_ramp_propagation ha (by linarith)
    (by norm_num : (3/4:ℝ) < 1) hd.le (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) < 1) hmargin N
  exact ⟨u,hui,hc,hr,hODE,hlim⟩

end
end Pinning.Lattice
