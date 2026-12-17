import Pinning.SampledBarrier
import Pinning.EvolutionApplications
import Pinning.Matching

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem sample_centered_diffusion_remainder {b d x : ℝ} {Z : ℝ → ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hZ : IsSampleProfile b Z)
    (hd : 0 < d) (hx : 1/Real.sqrt d ≤ x) :
    |d*(Z (x-1/Real.sqrt d)-2*Z x+Z (x+1/Real.sqrt d))-iteratedDeriv 2 Z x| ≤
      (sampleK b*Real.exp (sampleL b/Real.sqrt d)/(12*d))*weight (Z x) := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have h := sample_centered_remainder hb₀ hb₁ hZ (one_div_pos.mpr hs) hx
  have heq : (Real.sqrt d)^2=d := Real.sq_sqrt hd.le
  convert h using 1 <;> field_simp <;> simp only [heq] <;> ring

theorem sampled_hub_sqrt_bound {b c d : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) (hd : 0 < d) :
    hub c d (continuumHigh b (1/Real.sqrt d)) (continuumLow b (1/Real.sqrt d))
      (continuumLow b (1/Real.sqrt d)) b ≤
        -sampleKappa b*Real.sqrt d+1/(2*Real.sqrt d)+f c b := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have h := mul_le_mul_of_nonneg_left
    (sampled_junction_difference hb₀ hb₁ (one_div_pos.mpr hs)) hd.le
  have hid : d*(-sampleKappa b*(1/Real.sqrt d)+(1/Real.sqrt d)^3/2)=
      -sampleKappa b*Real.sqrt d+1/(2*Real.sqrt d) := by
    set r := Real.sqrt d
    have heq : r^2=d := Real.sq_sqrt hd.le
    rw [← heq]
    field_simp
  rw [hid] at h
  dsimp [hub]; linarith

theorem sampled_barrier_from_critical_root {astar b c d : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0)
    (hb : astar < b) (hb₁ : b < 1/2) (hbc : b < c) (hD : sampleD b c ≤ d) :
    IsConnectionBarrier c d (sampledProfile b (1/Real.sqrt d)) := by
  have hb₀ : 0 < b := hastar.1.trans_lt hb
  have hQ : thresholdQ b < 0 := by
    have h := thresholdQ_strictAnti hastar ⟨hb₀.le,hb₁.le⟩ hb
    simpa [hroot] using h
  exact sampled_connection_barrier hb₀ hb₁ hbc hQ hD

theorem sampled_strip_lift {astar b c A d : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0)
    (hb : astar < b) (hbc : b < c) (hcA : c < A) (hA : A < 1/2)
    (hD : sampleD b c ≤ d) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1/2 ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∃ V : Vertex → ℝ, (∀ x, 0 ≤ V x ∧ V x ≤ 1) ∧
        (∀ a ∈ Set.Icc A (1/2), IsSupersolution a d V) ∧
        (∃ N : ℕ, ∀ M ≥ N, ∀ x, incomingStep M x ≤ V x) ∧
        Filter.Tendsto (fun n => V (.site .out₁ n)) Filter.atTop (nhds e) ∧
        Filter.Tendsto (fun n => V (.site .out₂ n)) Filter.atTop (nhds e) := by
  have hb₀ : 0 < b := hastar.1.trans_lt hb
  have hb₁ : b < 1/2 := by linarith
  have hd : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    ((le_max_left _ _).trans hD)
  have hU := sampled_barrier_from_critical_root hastar hroot hb hb₁ hbc hD
  obtain ⟨e₀,he₀,hLift⟩ := lifting_lemma (lt_trans hb₀ hbc) hcA (by linarith) hd hU
  refine ⟨min e₀ (1/2),by positivity,min_le_right _ _,?_⟩
  intro e he hemax
  obtain ⟨hVA,hVr,⟨N,hsat⟩,hO₁,hO₂⟩ := hLift e he (hemax.trans (min_le_left _ _))
  refine ⟨_,hVr,?_,⟨N,?_⟩,hO₁,hO₂⟩
  · intro a ha
    exact supersolution_larger_detuning ha.1 hVA hVr
  · exact step_domination_from_saturation (fun x => (hVr x).1) hsat

theorem tailEnvelope_eventual_upper {u : ℝ → Vertex → ℝ} {V : Vertex → ℝ} {e : ℝ}
    (hupper : ∀ x t, 0 ≤ t → u t x ≤ V x)
    (h₁ : Filter.Tendsto (fun n => V (.site .out₁ n)) Filter.atTop (nhds e))
    (h₂ : Filter.Tendsto (fun n => V (.site .out₂ n)) Filter.atTop (nhds e)) :
    ∀ delta : ℝ, 0 < delta → ∃ R : ℕ, ∀ N ≥ R,
      tailEnvelope u .out₁ N ≤ e+delta ∧ tailEnvelope u .out₂ N ≤ e+delta := by
  intro delta hdelta
  obtain ⟨R₁,hR₁⟩ := Filter.eventually_atTop.1
    (h₁.eventually (eventually_lt_nhds (show e < e+delta by linarith)))
  obtain ⟨R₂,hR₂⟩ := Filter.eventually_atTop.1
    (h₂.eventually (eventually_lt_nhds (show e < e+delta by linarith)))
  refine ⟨max R₁ R₂,?_⟩
  intro N hN
  have hbound (j : Arm) (hj : ∀ n ≥ N, V (.site j n) ≤ e+delta) :
      tailEnvelope u j N ≤ e+delta := by
    have hne : (tailValues u j N).Nonempty := ⟨u 0 (.site j N),0,N,le_rfl,le_rfl,rfl⟩
    apply csSup_le hne
    rintro _ ⟨t,n,ht,hn,rfl⟩
    exact (hupper _ t ht).trans (hj n hn)
  exact ⟨hbound .out₁ (fun n hn => (hR₁ n ((le_max_left _ _).trans (hN.trans hn))).le),
    hbound .out₂ (fun n hn => (hR₂ n ((le_max_right _ _).trans (hN.trans hn))).le)⟩

theorem upper_tail_excludes_invasion {u : ℝ → Vertex → ℝ} {V : Vertex → ℝ} {e : ℝ}
    (he : e < 1) (hupper : ∀ x t, 0 ≤ t → u t x ≤ V x)
    (hlim : Filter.Tendsto (fun n => V (.site .out₁ n)) Filter.atTop (nhds e)) :
    ¬(∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (hlim.eventually (eventually_lt_nhds he))
  intro hprop
  have hle : (1:ℝ) ≤ V (.site .out₁ N) :=
    le_of_tendsto (hprop (.site .out₁ N))
      (Filter.eventually_atTop.2 ⟨0,fun t ht => hupper _ t ht⟩)
  linarith [hN N le_rfl]

theorem sampled_strip_blocking {astar b c A d : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0)
    (hb : astar < b) (hbc : b < c) (hcA : c < A) (hA : A < 1/2)
    (hD : sampleD b c ≤ d) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∃ N : ℕ, ∀ a ∈ Set.Icc A (1/2), ∀ M ≥ N,
        ∃ u : ℝ → Vertex → ℝ, u 0=incomingStep M ∧
          (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
          (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
          (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
          (∀ delta : ℝ, 0 < delta → ∃ R : ℕ, ∀ K ≥ R,
            tailEnvelope u .out₁ K ≤ e+delta ∧ tailEnvelope u .out₂ K ≤ e+delta) ∧
          ¬(∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) := by
  obtain ⟨e₀,he₀,hehalf,hV⟩ := sampled_strip_lift hastar hroot hb hbc hcA hA hD
  have hd : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    ((le_max_left _ _).trans hD)
  refine ⟨e₀,he₀,?_⟩
  intro e he hemax
  obtain ⟨V,hVr,hVa,⟨N,hinit⟩,hO₁,hO₂⟩ := hV e he hemax
  refine ⟨N,?_⟩
  intro a ha M hM
  have ha₀ : 0 < a := by linarith [hastar.1,ha.1]
  have har : 0 ≤ a ∧ a ≤ 1 := ⟨ha₀.le,by linarith [ha.2]⟩
  have hUr : ∀ x, 0 ≤ incomingStep M x ∧ incomingStep M x ≤ 1 := by
    intro x
    cases x with
    | junction => norm_num [incomingStep]
    | site j n =>
      cases j with
      | incoming => simp only [incomingStep]; split <;> norm_num
      | out₁ => norm_num [incomingStep]
      | out₂ => norm_num [incomingStep]
  obtain ⟨u,hui,hc,hr,hODE⟩ := exists_global_junction_orbit har hd.le hUr
  have hi : ∀ x, u 0 x ≤ V x := by rw [hui]; exact hinit M hM
  have hbound := solution_below_supersolution har.1 har.2 hd.le hc hODE hr hVr (hVa a ha) hi
  exact ⟨u,hui,hc,hr,hODE,tailEnvelope_eventual_upper hbound hO₁ hO₂,
    upper_tail_excludes_invasion (by linarith) hbound hO₁⟩

def StripBlocked (A B d : ℝ) : Prop :=
  ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∃ N : ℕ, ∀ a ∈ Set.Icc A B, ∀ M ≥ N,
      ∃ u : ℝ → Vertex → ℝ, u 0=incomingStep M ∧
        (∀ x, ContinuousOn (fun t => u t x) (Set.Ici 0)) ∧
        (∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1) ∧
        (∀ x t, 0 < t → HasDerivAt (fun s => u s x) (residual a d (u t) x) t) ∧
        (∀ delta : ℝ, 0 < delta → ∃ R : ℕ, ∀ K ≥ R,
          tailEnvelope u .out₁ K ≤ e+delta ∧ tailEnvelope u .out₂ K ≤ e+delta) ∧
        ¬(∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1))

theorem stripBlocked_restrict {A B B' d : ℝ} (hB : B ≤ B') (h : StripBlocked A B' d) :
    StripBlocked A B d := by
  obtain ⟨e₀,he₀,h⟩ := h
  refine ⟨e₀,he₀,?_⟩
  intro e he hemax
  obtain ⟨N,hN⟩ := h e he hemax
  exact ⟨N,fun a ha M hM => hN a ⟨ha.1,ha.2.trans hB⟩ M hM⟩

theorem sampled_vertical_halfstrip {astar A B : ℝ}
    (hastar : astar ∈ Set.Icc 0 (1/2)) (hroot : thresholdQ astar=0)
    (hA : astar < A) (hAB : A < B) (hB : B < 1/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ d ≥ D, StripBlocked A B d := by
  let b := (2*astar+A)/3
  let c := (astar+2*A)/3
  have hb : astar < b := by dsimp [b]; linarith
  have hbc : b < c := by dsimp [b,c]; linarith
  have hcA : c < A := by dsimp [c]; linarith
  refine ⟨sampleD b c,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro d hd
  have hfull : StripBlocked A (1/2) d :=
    sampled_strip_blocking hastar hroot hb hbc hcA (hAB.trans hB) hd
  exact stripBlocked_restrict hB.le hfull

end
end Pinning.Lattice
