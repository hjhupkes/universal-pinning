import Pinning.WaveData

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem lifted_barrier_dominates_low_prefix {U Q : Vertex → ℝ} {e : ℝ} {N : ℕ}
    (he : e ≤ 1) (hU : ∀ x, 0 ≤ U x) (hQ : ∀ x, Q x ≤ 1)
    (hsat : ∀ n ≥ N, lift U e (.site .incoming n)=1)
    (hprefix : ∀ x, incomingStep N x=0 → Q x ≤ e) :
    ∀ x, Q x ≤ lift U e x := by
  have low (x : Vertex) (hz : incomingStep N x=0) : Q x ≤ lift U e x := by
    exact (hprefix x hz).trans (le_min he (by linarith [hU x]))
  intro x
  cases x with
  | junction => exact low _ rfl
  | site j n =>
    cases j with
    | incoming =>
      by_cases hn : N ≤ n
      · rw [hsat n hn]; exact hQ _
      · exact low _ (by simp [incomingStep,hn])
    | out₁ => exact low _ rfl
    | out₂ => exact low _ rfl

theorem outgoing_limit_uniform_upper_bound {u : ℝ → Vertex → ℝ} {B : Vertex → ℝ}
    {e : ℝ} (hb : ∀ x t, 0 ≤ t → u t x ≤ B x)
    (h1 : Filter.Tendsto (fun n => B (.site .out₁ n)) Filter.atTop (nhds e))
    (h2 : Filter.Tendsto (fun n => B (.site .out₂ n)) Filter.atTop (nhds e)) :
    ∀ delta : ℝ, 0 < delta → ∃ R : ℕ, ∀ t, 0 ≤ t → ∀ n ≥ R,
      u t (.site .out₁ n) ≤ e+delta ∧ u t (.site .out₂ n) ≤ e+delta := by
  intro delta hd
  obtain ⟨R1,hR1⟩ := Filter.eventually_atTop.mp
    (h1.eventually (eventually_lt_nhds (show e < e+delta by linarith)))
  obtain ⟨R2,hR2⟩ := Filter.eventually_atTop.mp
    (h2.eventually (eventually_lt_nhds (show e < e+delta by linarith)))
  refine ⟨max R1 R2,fun t ht n hn => ?_⟩
  exact ⟨(hb _ t ht).trans (hR1 n ((le_max_left _ _).trans hn)).le,
    (hb _ t ht).trans (hR2 n ((le_max_right _ _).trans hn)).le⟩

theorem tailEnvelope_limit_bounded_by_barrier_limit {u : ℝ → Vertex → ℝ}
    {B : Vertex → ℝ} {j : Arm} {e : ℝ}
    (hr : ∀ x t, 0 ≤ t → 0 ≤ u t x ∧ u t x ≤ 1)
    (hb : ∀ x t, 0 ≤ t → u t x ≤ B x)
    (hlim : Filter.Tendsto (fun n => B (.site j n)) Filter.atTop (nhds e)) :
    ∃ L : ℝ, L ≤ e ∧ Filter.Tendsto (tailEnvelope u j) Filter.atTop (nhds L) := by
  have hbounded (N : ℕ) : BddAbove (tailValues u j N) := ⟨1,by
    rintro _ ⟨t,n,ht,_,rfl⟩; exact (hr _ t ht).2⟩
  have hanti : Antitone (tailEnvelope u j) := by
    intro N M hNM
    change sSup (tailValues u j M) ≤ sSup (tailValues u j N)
    have hne : (tailValues u j M).Nonempty := ⟨u 0 (.site j M),0,M,le_rfl,le_rfl,rfl⟩
    apply csSup_le hne
    rintro _ ⟨t,n,ht,hn,rfl⟩
    exact le_csSup (hbounded N) ⟨t,n,ht,hNM.trans hn,rfl⟩
  have hbelow : BddBelow (Set.range (tailEnvelope u j)) := ⟨0,by
    rintro _ ⟨N,rfl⟩; exact tailEnvelope_nonneg hr j N⟩
  have hconv := tendsto_atTop_ciInf hanti hbelow
  refine ⟨_,?_,hconv⟩
  apply le_of_forall_pos_le_add
  intro delta hd
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (eventually_lt_nhds (show e < e+delta by linarith)))
  apply le_of_tendsto hconv
  refine Filter.eventually_atTop.mpr ⟨R,fun N hN => ?_⟩
  change sSup (tailValues u j N) ≤ e+delta
  have hne : (tailValues u j N).Nonempty := ⟨u 0 (.site j N),0,N,le_rfl,le_rfl,rfl⟩
  apply csSup_le hne
  rintro _ ⟨t,n,ht,hn,rfl⟩
  exact (hb _ t ht).trans (hR n (hN.trans hn)).le

/-- Full dynamical blocking for a class admitting exactly pure incoming tails
    and nonzero perturbations at the junction and on the other rays. -/
theorem lifted_barrier_blocks_general_data {a c d : ℝ} {U : Vertex → ℝ}
    (hc : 0 < c) (hca : c < a) (ha : a < 1) (hd : 0 < d)
    (hU : IsConnectionBarrier c d U) :
    ∃ e0 : ℝ, 0 < e0 ∧ e0 ≤ 1/4 ∧ ∀ e : ℝ, 0 < e → e ≤ e0 →
      ∃ N : ℕ, (∀ n ≥ N, lift U e (.site .incoming n)=1) ∧
        (∀ x, e ≤ lift U e x) ∧
        Filter.Tendsto (fun n => lift U e (.site .out₁ n)) Filter.atTop (nhds e) ∧
        Filter.Tendsto (fun n => lift U e (.site .out₂ n)) Filter.atTop (nhds e) ∧
        ∀ Q : Vertex → ℝ, (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) →
          (∀ x, incomingStep N x=0 → Q x ≤ e) →
          ∃ u, IsGlobalJunctionOrbit a d Q u ∧
            (∀ x t, 0 ≤ t → u t x ≤ lift U e x) ∧
            (∀ delta : ℝ, 0 < delta → ∃ R : ℕ, ∀ t, 0 ≤ t → ∀ n ≥ R,
              u t (.site .out₁ n) ≤ e+delta ∧ u t (.site .out₂ n) ≤ e+delta) ∧
            ¬(∀ x, Filter.Tendsto (fun t => u t x) Filter.atTop (nhds 1)) := by
  obtain ⟨e0,he0,hLift⟩ := lifting_lemma hc hca ha hd hU
  refine ⟨min e0 (1/4),lt_min he0 (by norm_num),min_le_right _ _,?_⟩
  intro e he hem
  have hemax := hem.trans (min_le_left _ _)
  have heone : e < 1 := (hem.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨hSup,hRange,⟨N,hSat⟩,h1,h2⟩ := hLift e he hemax
  refine ⟨N,hSat,fun x => le_min heone.le (by linarith [(hU.2.1 x).1]),h1,h2,?_⟩
  intro Q hQ hPrefix
  obtain ⟨u,hui,hcU,hrU,hODE⟩ := exists_global_junction_orbit
    ⟨(hc.trans hca).le,ha.le⟩ hd.le hQ
  have hi : ∀ x, u 0 x ≤ lift U e x := by
    rw [hui]
    exact lifted_barrier_dominates_low_prefix heone.le (fun x => (hU.2.1 x).1)
      (fun x => (hQ x).2) hSat hPrefix
  have hb := solution_below_supersolution (hc.trans hca).le ha.le hd.le
    hcU hODE hrU hRange hSup hi
  exact ⟨u,⟨hui,hcU,hrU,hODE⟩,hb,outgoing_limit_uniform_upper_bound hb h1 h2,
    fun hInv => upper_tail_excludes_invasion heone hb h1 hInv⟩

end
end Pinning.Lattice
