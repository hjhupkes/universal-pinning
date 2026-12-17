import Pinning.ContinuationClipping
import Pinning.StrictLineEnvelope
import Pinning.ConnectionInterpolation

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem clipped_reserve_survives_detuning {a b d e eta : ℝ} {p : ℤ → ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (he1 : e ≤ 1) (heta : 0 < eta)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hreserve : ∀ k, 0 < clippedLine p e k →
      eta ≤ lineResidual a d (clippedLine p e) k)
    (hab : a ≤ b) (hgap : b-a < 4*eta) :
    ∀ k, 0 ≤ lineResidual b d (clippedLine p e) k := by
  intro k
  let v := clippedLine p e
  have hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1 := fun k =>
    ⟨(clipped_line_bounds hp he1 k).1,(clipped_line_bounds hp he1 k).2.trans (by linarith)⟩
  by_cases hpos : 0 < v k
  · have hr := hreserve k hpos
    have hw : weight (v k) ≤ 1/4 := by
      dsimp [weight]
      nlinarith [sq_nonneg (v k-1/2)]
    have hmul := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hab)
    have hid : lineResidual b d v k=lineResidual a d v k-(b-a)*weight (v k) := by
      dsimp [lineResidual,ray]
      rw [detuning a b]
      ring
    rw [hid]
    linarith
  · have hz : v k=0 := le_antisymm (le_of_not_gt hpos) (hv k).1
    change 0 ≤ ray b d (v (k-1)) (v k) (v (k+1))
    rw [hz]
    simpa [ray,f] using mul_nonneg hd (add_nonneg (hv (k-1)).1 (hv (k+1)).1)

theorem clipped_general_line_zero_right {p : ℤ → ℝ} {e : ℝ}
    (he : 0 < e) (hl : Filter.Tendsto p Filter.atTop (nhds 0)) :
    ∃ J : ℕ, ∀ k : ℤ, (J:ℤ) ≤ k → clippedLine p e k=0 := by
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (hl.eventually (eventually_lt_nhds he))
  refine ⟨M.toNat,fun k hk => max_eq_left ?_⟩
  have h := hM k (by omega)
  linarith

theorem clipped_general_line_incoming_limit {p : ℤ → ℝ} {e : ℝ}
    (he1 : e ≤ 1) (hl : Filter.Tendsto p Filter.atBot (nhds 1)) :
    Filter.Tendsto (fun n => clippedLine p e (-((n+1:ℕ):ℤ))) Filter.atTop (nhds (1-e)) := by
  have hi : Filter.Tendsto (fun n : ℕ => -((n+1:ℕ):ℤ)) Filter.atTop Filter.atBot := by
    apply Filter.tendsto_atBot.mpr
    intro b
    exact Filter.eventually_atTop.mpr ⟨(-b).toNat,fun n hn => by omega⟩
  have hz : Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
  simpa only [clippedLine,Function.comp_def,max_eq_right (sub_nonneg.mpr he1)] using
    hz.max ((hl.comp hi).sub_const e)

/-- Full continuation to larger detuning for an arbitrary supplied junction
    connection; the constructed connections have the spatial cone symmetry. -/
theorem stationary_connection_right_continuation {a d : ℝ}
    (ha : 0 < a ∧ a < 1) (hd : 0 < d) (hconn : HasStationaryConnection a d) :
    ∃ delta : ℝ, 0 < delta ∧ a+delta < 1 ∧
      ∀ b : ℝ, a < b → b < a+delta → HasOrderedStationaryConnection b d := by
  obtain ⟨W,hW⟩ := hconn
  obtain ⟨s,hsr,hsm,hs,hsl,hsrgt,hstrict⟩ := strict_ordinary_lattice_envelope hd hW
  obtain ⟨p,e,eta,he,hea,heta,hpr,hpm,hpl,hprgt,hreserve,_⟩ :=
    exists_uniform_clipped_reserve ha hd (fun k => ⟨(hsr k).1.le,(hsr k).2.le⟩)
      hs hsm hsl hsrgt hstrict
  let delta : ℝ := min ((1-e-a)/2) (2*eta)
  have hdelta : 0 < delta := lt_min (by linarith) (by positivity)
  have hsmall : delta ≤ (1-e-a)/2 := min_le_left _ _
  have hres : delta ≤ 2*eta := min_le_right _ _
  have he1 : e < 1 := by linarith [ha.1]
  refine ⟨delta,hdelta,by linarith,?_⟩
  intro b hab hb
  have hb0 : 0 < b := ha.1.trans hab
  have hbH : b < 1-e := by linarith
  have hb1 : b < 1 := by linarith
  have hgap : b-a < 4*eta := by linarith
  have hvs := clipped_reserve_survives_detuning hd.le he.le he1.le heta
    hpr hreserve hab.le hgap
  have hvr := clipped_line_bounds hpr he1.le
  have hvm := clipped_line_antitone (e:=e) hpm
  have hvz := clipped_general_line_zero_right (e:=e) he hprgt
  have hvI := clipped_general_line_incoming_limit he1.le hpl
  obtain ⟨L,hLs,hLr,hLc,hLW,hLI⟩ := translated_line_seed hd.le
    (show 1-e < 1 by linarith) hvr hvm hvs hvz hvI
    (fun x => (hW.2.2.1 x).1) hW.2.2.2.1
  exact ordered_seed_below_connection (H:=1-e) ⟨hb0.le,hb1.le⟩ hd (by linarith)
    (fun x => ⟨(hLr x).1,(hLr x).2.trans (by linarith)⟩) hLc hLs
    (connection_barrier_larger_detuning hab.le hW.2) hLW hLI

end
end Pinning.Lattice
