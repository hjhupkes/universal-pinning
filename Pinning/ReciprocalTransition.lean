import Pinning.AnalyticCurveCharts
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Piecewise

set_option autoImplicit false
noncomputable section
namespace Pinning

open Complex Filter Set
open scoped Topology

/-- Finite pairs on the chosen common-germ transition. Closedness of this
graph is an additional geometric obligation, not a consequence of merely
having two continuous entire parametrizations. -/
def finiteTransitionGraph (U : Set ℂ) (H : ℂ → ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ U ∧ H p.1 = p.2}

/-- The reciprocal of the transition on the overlap, extended by zero. -/
def reciprocalExtension (U : Set ℂ) (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  by
    classical
    exact if z ∈ U then (H z)⁻¹ else 0

theorem transition_unique {S T : ℂ → ℂ × ℂ} {H K : ℂ → ℂ} {U : Set ℂ}
    (hT : Function.Injective T)
    (hH : ∀ z ∈ U, S z = T (H z))
    (hK : ∀ z ∈ U, S z = T (K z)) : Set.EqOn H K U := by
  intro z hz
  exact hT ((hH z hz).symm.trans (hK z hz))

/-- Opposite contraction dynamics force inverse scaling of the transition.
Only forward invariance of the common-germ domain is used in this lemma. -/
theorem transition_scaling {S T : ℂ → ℂ × ℂ} {F : (ℂ × ℂ) → ℂ × ℂ}
    {H : ℂ → ℂ} {U : Set ℂ} {ρ : ℂ}
    (hT : Function.Injective T)
    (hSdyn : ∀ z, F (S z) = S (ρ * z))
    (hTdyn : ∀ z, F (T z) = T (z / ρ))
    (hmatch : ∀ z ∈ U, S z = T (H z))
    (hU : ∀ z ∈ U, ρ * z ∈ U) :
    ∀ z ∈ U, H (ρ * z) = H z / ρ := by
  intro z hz
  apply hT
  calc
    T (H (ρ * z)) = S (ρ * z) := (hmatch _ (hU z hz)).symm
    _ = F (S z) := (hSdyn z).symm
    _ = F (T (H z)) := congrArg F (hmatch z hz)
    _ = T (H z / ρ) := hTdyn (H z)

theorem reciprocal_extension_nonzero_iff {U : Set ℂ} {H : ℂ → ℂ}
    (hH : ∀ z ∈ U, H z ≠ 0) (z : ℂ) :
    reciprocalExtension U H z ≠ 0 ↔ z ∈ U := by
  classical
  by_cases hz : z ∈ U
  · simp [reciprocalExtension, hz, hH z hz]
  · simp [reciprocalExtension, hz]

theorem reciprocal_extension_zero {U : Set ℂ} {H : ℂ → ℂ}
    (hzero : (0 : ℂ) ∉ U) : reciprocalExtension U H 0 = 0 := by
  classical
  simp [reciprocalExtension, hzero]

theorem reciprocal_extension_nontrivial {U : Set ℂ} {H : ℂ → ℂ}
    (hU : U.Nonempty) (hH : ∀ z ∈ U, H z ≠ 0) :
    ∃ z, reciprocalExtension U H z ≠ 0 := by
  obtain ⟨z, hz⟩ := hU
  exact ⟨z, (reciprocal_extension_nonzero_iff hH z).mpr hz⟩

/-- Domain invariance in both directions is essential: a single overlap
disk does not provide global homogeneity of its extension by zero. -/
theorem reciprocal_extension_scaling {U : Set ℂ} {H : ℂ → ℂ} {ρ : ℂ}
    (hU : ∀ z, ρ * z ∈ U ↔ z ∈ U)
    (hH : ∀ z ∈ U, H (ρ * z) = H z / ρ) :
    ∀ z, reciprocalExtension U H (ρ * z) = ρ * reciprocalExtension U H z := by
  classical
  intro z
  by_cases hz : z ∈ U
  · simp [reciprocalExtension, hz, (hU z).mpr hz, hH z hz, div_eq_mul_inv]
  · simp [reciprocalExtension, hz, mt (hU z).mp hz]

theorem reciprocal_extension_matching {S T : ℂ → ℂ × ℂ}
    {U : Set ℂ} {H : ℂ → ℂ}
    (hH : ∀ z ∈ U, H z ≠ 0)
    (hmatch : ∀ z ∈ U, S z = T (H z)) :
    ∀ z, reciprocalExtension U H z ≠ 0 →
      S z = T ((reciprocalExtension U H z)⁻¹) := by
  classical
  intro z hz
  have hzU := (reciprocal_extension_nonzero_iff hH z).mp hz
  simpa [reciprocalExtension, hzU] using hmatch z hzU

/-- Closedness at finite transition pairs forces the transition to escape
every compact set at each point outside its domain. This is the precise
compactness step needed at the boundary, and requires no proper embedding
of either entire curve. -/
theorem transition_escape_of_closed_graph {U : Set ℂ} {H : ℂ → ℂ}
    (hgraph : IsClosed (finiteTransitionGraph U H)) {z : ℂ} (hz : z ∉ U) :
    Tendsto H (nhdsWithin z U) (cocompact ℂ) := by
  apply Filter.hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : Set (ℂ × K) := {p | p.1 ∈ U ∧ H p.1 = (p.2 : ℂ)}
  have hA : IsClosed A := by
    exact hgraph.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hP : IsClosed (Prod.fst '' A) := isClosedMap_fst_of_compactSpace A hA
  have hzP : z ∉ Prod.fst '' A := by
    rintro ⟨p, hp, rfl⟩
    exact hz hp.1
  have havoid : ∀ᶠ x in nhdsWithin z U, x ∉ Prod.fst '' A :=
    mem_nhdsWithin_of_mem_nhds (hP.isOpen_compl.mem_nhds hzP)
  filter_upwards [havoid, self_mem_nhdsWithin] with x hx hxU
  change H x ∉ K
  intro hxK
  exact hx ⟨(x, ⟨H x, hxK⟩), ⟨hxU, rfl⟩, rfl⟩

/-- Full continuity of the reciprocal extension follows from ordinary
continuity inside the open overlap and closedness of its finite graph.
Closedness remains the geometric hypothesis to establish from regular
analytic curves. -/
theorem reciprocal_extension_continuous {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hH : ContinuousOn H U)
    (hne : ∀ z ∈ U, H z ≠ 0)
    (hgraph : IsClosed (finiteTransitionGraph U H)) :
    Continuous (reciprocalExtension U H) := by
  classical
  apply continuous_if'
  · intro z hz
    have hzU : z ∉ U := by
      have h := hz.2
      change z ∉ interior U at h
      simpa only [hU.interior_eq] using h
    simp only [hzU, ↓reduceIte]
    have hi : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (nhds 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact Filter.tendsto_inv₀_cobounded
    exact hi.comp (transition_escape_of_closed_graph hgraph hzU)
  · intro z hz
    have hzU : z ∉ U := by
      have h := hz.2
      change z ∉ interior U at h
      simpa only [hU.interior_eq] using h
    simp only [hzU, ↓reduceIte]
    exact tendsto_const_nhds
  · exact hH.inv₀ hne
  · exact continuousOn_const

theorem reciprocal_extension_differentiable_on_nonzero
    {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hH : AnalyticOnNhd ℂ H U)
    (hne : ∀ z ∈ U, H z ≠ 0) :
    ∀ z, reciprocalExtension U H z ≠ 0 →
      DifferentiableAt ℂ (reciprocalExtension U H) z := by
  classical
  intro z hz
  have hzU := (reciprocal_extension_nonzero_iff hne z).mp hz
  have hdiff := (hH z hzU).differentiableAt.inv (hne z hzU)
  apply hdiff.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hzU] with w hw
  simp [reciprocalExtension, hw]

/-- A local analytic reparametrization witnessing coincidence of curve
germs. No global embedding or properness is built into this definition. -/
def curveGermCoincidence (S T : ℂ → ℂ × ℂ) (z w : ℂ) : Prop :=
  ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ z ∧ φ z = w ∧
    ∀ᶠ q in nhds z, S q = T (φ q)

theorem curve_germ_coincidence_value {S T : ℂ → ℂ × ℂ} {z w : ℂ}
    (h : curveGermCoincidence S T z w) : S z = T w := by
  obtain ⟨φ, _, hφ, hmatch⟩ := h
  simpa [hφ] using hmatch.self_of_nhds

/-- The local analytic core of finite-graph closedness. A regular
projection chart supplies `ψ`, with the uniqueness property `hchart`.
One common germ anywhere in the connected chart then propagates to
the limiting pair by the identity theorem. -/
theorem curve_germ_from_local_chart
    {S T : ℂ → ℂ × ℂ} {z w : ℂ} {V W : Set ℂ} {ψ : ℂ → ℂ}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hz : z ∈ V)
    (hW : IsOpen W)
    (hS : AnalyticOnNhd ℂ S V)
    (hcomp : AnalyticOnNhd ℂ (fun q => T (ψ q)) V)
    (hψ : AnalyticOnNhd ℂ ψ V) (hψz : ψ z = w)
    (hchart : ∀ q ∈ V, ∀ r ∈ W, S q = T r → r = ψ q)
    (hnear : ∃ q ∈ V, ∃ r ∈ W, curveGermCoincidence S T q r) :
    curveGermCoincidence S T z w := by
  obtain ⟨q, hqV, r, hrW, φ, hφan, hφr, hφeq⟩ := hnear
  have hφW : ∀ᶠ u in nhds q, φ u ∈ W := by
    apply hφan.continuousAt.eventually
    exact hW.mem_nhds (by simpa [hφr] using hrW)
  have heq : S =ᶠ[nhds q] (fun u => T (ψ u)) := by
    filter_upwards [hφeq, hφW, hV.mem_nhds hqV] with u hu huW huV
    rw [hu, hchart u huV (φ u) huW hu]
  have heqV : Set.EqOn S (fun u => T (ψ u)) V :=
    hS.eqOn_of_preconnected_of_eventuallyEq hcomp hVc hqV heq
  refine ⟨ψ, hψ z hz, hψz, ?_⟩
  filter_upwards [hV.mem_nhds hz] with u hu
  exact heqV hu

def curveOverlapDomain (S T : ℂ → ℂ × ℂ) : Set ℂ :=
  {z | ∃ w, curveGermCoincidence S T z w}

def curveOverlapTransition (S T : ℂ → ℂ × ℂ) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ curveOverlapDomain S T then Classical.choose hz else 0

theorem curve_overlap_transition_spec {S T : ℂ → ℂ × ℂ} {z : ℂ}
    (hz : z ∈ curveOverlapDomain S T) :
    curveGermCoincidence S T z (curveOverlapTransition S T z) := by
  classical
  simpa [curveOverlapTransition, hz] using Classical.choose_spec hz

theorem curve_overlap_domain_open (S T : ℂ → ℂ × ℂ) :
    IsOpen (curveOverlapDomain S T) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨w, φ, hφan, _, hφeq⟩ := hz
  filter_upwards [hφan.eventually_analyticAt, hφeq.eventually_nhds] with q hqan hqeq
  exact ⟨φ q, φ, hqan, rfl, hqeq⟩

theorem curve_overlap_transition_graph {S T : ℂ → ℂ × ℂ}
    (hT : Function.Injective T) :
    finiteTransitionGraph (curveOverlapDomain S T) (curveOverlapTransition S T) =
      {p | curveGermCoincidence S T p.1 p.2} := by
  ext p
  constructor
  · rintro ⟨hp, heq⟩
    have hspec := curve_overlap_transition_spec hp
    rw [heq] at hspec
    exact hspec
  · intro hp
    have hpU : p.1 ∈ curveOverlapDomain S T := ⟨p.2, hp⟩
    refine ⟨hpU, ?_⟩
    apply hT
    exact (curve_germ_coincidence_value (curve_overlap_transition_spec hpU)).symm.trans
      (curve_germ_coincidence_value hp)

/-- A local regular-projection chart contract. Its construction from
nonvanishing derivatives is separate from the identity-theorem argument. -/
def HasRegularCurveCharts (S T : ℂ → ℂ × ℂ) : Prop :=
  ∀ z w, S z = T w → ∃ (V W : Set ℂ) (ψ : ℂ → ℂ),
    IsOpen V ∧ IsPreconnected V ∧ z ∈ V ∧ IsOpen W ∧ w ∈ W ∧
    AnalyticOnNhd ℂ ψ V ∧ AnalyticOnNhd ℂ (fun q => T (ψ q)) V ∧
    ψ z = w ∧ ∀ q ∈ V, ∀ r ∈ W, S q = T r → r = ψ q

theorem regular_curve_charts_of_immersion {S T : ℂ → ℂ × ℂ}
    (hS : AnalyticOnNhd ℂ S Set.univ)
    (hT : AnalyticOnNhd ℂ T Set.univ)
    (himm : ∀ w, deriv T w ≠ 0) : HasRegularCurveCharts S T := by
  intro z w heq
  obtain ⟨ψ, V, W, hV, hVc, hzV, hW, hwW, hψ, hcomp, hψz, hchart⟩ :=
    immersed_analytic_curve_local_chart (hS z (mem_univ z)) (fun r => hT r (mem_univ r))
      ((hT w (mem_univ w)).differentiableAt.hasDerivAt) (himm w) heq
  exact ⟨V, W, ψ, hV, hVc, hzV, hW, hwW, hψ, hcomp, hψz, hchart⟩

theorem curve_germ_relation_closed {S T : ℂ → ℂ × ℂ}
    (hS : AnalyticOnNhd ℂ S Set.univ)
    (hT : AnalyticOnNhd ℂ T Set.univ)
    (hcharts : HasRegularCurveCharts S T) :
    IsClosed {p : ℂ × ℂ | curveGermCoincidence S T p.1 p.2} := by
  apply isClosed_of_closure_subset
  intro p hp
  have hclosedValue : IsClosed {r : ℂ × ℂ | S r.1 = T r.2} := by
    apply isClosed_eq
    · exact (hS.continuous).comp continuous_fst
    · exact (hT.continuous).comp continuous_snd
  have hvalue : S p.1 = T p.2 := by
    apply hclosedValue.closure_subset
    exact closure_mono (fun _ h => curve_germ_coincidence_value h) hp
  obtain ⟨V, W, ψ, hV, hVc, hpV, hW, hpW, hψ, hcomp, hψp, hchart⟩ :=
    hcharts p.1 p.2 hvalue
  have hnear := mem_closure_iff.mp hp (V ×ˢ W) (hV.prod hW) ⟨hpV, hpW⟩
  obtain ⟨q, hqVW, hqgerm⟩ := hnear
  exact curve_germ_from_local_chart hV hVc hpV hW (hS.mono (Set.subset_univ V))
    hcomp hψ hψp hchart ⟨q.1, hqVW.1, q.2, hqVW.2, hqgerm⟩

theorem curve_overlap_graph_closed {S T : ℂ → ℂ × ℂ}
    (hS : AnalyticOnNhd ℂ S Set.univ)
    (hT : AnalyticOnNhd ℂ T Set.univ)
    (hTinj : Function.Injective T) (hcharts : HasRegularCurveCharts S T) :
    IsClosed (finiteTransitionGraph (curveOverlapDomain S T) (curveOverlapTransition S T)) := by
  rw [curve_overlap_transition_graph hTinj]
  exact curve_germ_relation_closed hS hT hcharts

theorem curve_overlap_transition_analytic {S T : ℂ → ℂ × ℂ}
    (hT : Function.Injective T) :
    AnalyticOnNhd ℂ (curveOverlapTransition S T) (curveOverlapDomain S T) := by
  intro z hz
  obtain ⟨φ, hφan, _, hφeq⟩ := curve_overlap_transition_spec hz
  apply hφan.congr
  filter_upwards [hφeq, (curve_overlap_domain_open S T).mem_nhds hz] with q hq hqU
  apply hT
  exact hq.symm.trans (curve_germ_coincidence_value (curve_overlap_transition_spec hqU))

/-- Equivariance transports a common germ by a scalar change of parameter.
The transformation on the ambient plane need not be analytic here:
analyticity of the new parameter change follows from the old germ. -/
theorem curve_germ_scaling {S T : ℂ → ℂ × ℂ}
    {F : (ℂ × ℂ) → ℂ × ℂ} {b c z w : ℂ}
    (hb : b ≠ 0)
    (hS : ∀ q, F (S q) = S (b * q))
    (hT : ∀ q, F (T q) = T (c * q))
    (h : curveGermCoincidence S T z w) :
    curveGermCoincidence S T (b * z) (c * w) := by
  obtain ⟨φ, hφan, hφz, hφeq⟩ := h
  have hdiv : AnalyticAt ℂ (fun q : ℂ => q / b) (b * z) := by fun_prop
  have hφbase : AnalyticAt ℂ φ ((b * z) / b) := by
    simpa [mul_div_cancel_left₀ z hb] using hφan
  have hcomp : AnalyticAt ℂ (fun q : ℂ => φ (q / b)) (b * z) := by
    exact hφbase.comp (f := fun q : ℂ => q / b) hdiv
  refine ⟨fun q => c * φ (q / b), analyticAt_const.mul hcomp, ?_, ?_⟩
  · simp [mul_div_cancel_left₀ z hb, hφz]
  · have ht : Tendsto (fun q : ℂ => q / b) (nhds (b * z)) (nhds z) := by
      simpa [mul_div_cancel_left₀ z hb] using hdiv.continuousAt.tendsto
    filter_upwards [ht.eventually hφeq] with q hq
    calc
      S q = F (S (q / b)) := by rw [hS]; congr 1; field_simp
      _ = F (T (φ (q / b))) := congrArg F hq
      _ = T (c * φ (q / b)) := hT _

theorem curve_overlap_domain_scaling {S T : ℂ → ℂ × ℂ}
    {F G : (ℂ × ℂ) → ℂ × ℂ} {ρ : ℂ}
    (hρ : ρ ≠ 0)
    (hSF : ∀ q, F (S q) = S (ρ * q))
    (hTF : ∀ q, F (T q) = T (ρ⁻¹ * q))
    (hSG : ∀ q, G (S q) = S (ρ⁻¹ * q))
    (hTG : ∀ q, G (T q) = T (ρ * q)) :
    ∀ z, ρ * z ∈ curveOverlapDomain S T ↔ z ∈ curveOverlapDomain S T := by
  intro z
  constructor
  · rintro ⟨w, hw⟩
    have hback := curve_germ_scaling (inv_ne_zero hρ) hSG hTG hw
    exact ⟨ρ * w, by simpa [← mul_assoc, hρ] using hback⟩
  · rintro ⟨w, hw⟩
    exact ⟨ρ⁻¹ * w, curve_germ_scaling hρ hSF hTF hw⟩

theorem curve_overlap_transition_nonzero {S T : ℂ → ℂ × ℂ}
    (hends : ∀ z, S z ≠ T 0) :
    ∀ z ∈ curveOverlapDomain S T, curveOverlapTransition S T z ≠ 0 := by
  intro z hz hzero
  have hval := curve_germ_coincidence_value (curve_overlap_transition_spec hz)
  rw [hzero] at hval
  exact hends z hval

theorem curve_overlap_excludes_zero {S T : ℂ → ℂ × ℂ}
    (hends : ∀ w, S 0 ≠ T w) : (0 : ℂ) ∉ curveOverlapDomain S T := by
  rintro ⟨w, hw⟩
  exact hends w (curve_germ_coincidence_value hw)

/-- Noncoincident regular analytic branches have an isolated intersection
within their fixed local parameter neighborhoods. -/
theorem curve_intersection_locally_isolated {S T : ℂ → ℂ × ℂ} {z w : ℂ}
    (hS : AnalyticOnNhd ℂ S Set.univ)
    (hcharts : HasRegularCurveCharts S T)
    (hvalue : S z = T w) (hno : ¬curveGermCoincidence S T z w) :
    ∃ (A B : Set ℂ), IsOpen A ∧ z ∈ A ∧ IsOpen B ∧ w ∈ B ∧
      ∀ q ∈ A, ∀ r ∈ B, S q = T r → q = z := by
  obtain ⟨V, W, ψ, hV, _, hzV, hW, hwW, hψ, hcomp, hψz, hchart⟩ :=
    hcharts z w hvalue
  rcases (hS z (mem_univ z)).eventually_eq_or_eventually_ne (hcomp z hzV) with
      heq | hneq
  · exact (hno ⟨ψ, hψ z hzV, hψz, heq⟩).elim
  · rw [eventually_nhdsWithin_iff] at hneq
    obtain ⟨A, hAprop, hA, hzA⟩ := eventually_nhds_iff.mp (hneq.and (hV.mem_nhds hzV))
    refine ⟨A, W, hA, hzA, hW, hwW, ?_⟩
    intro q hqA r hrW hqr
    by_contra hqne
    obtain ⟨hqn, hqV⟩ := hAprop q hqA
    have hrψ := hchart q hqV r hrW hqr
    apply hqn (by simpa using hqne)
    simpa [← hrψ] using hqr

end Pinning
