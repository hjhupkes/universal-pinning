import Pinning.BroadGraph
import Pinning.LowerClipping
import Pinning.MovingPlateau
import Pinning.Matching

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def broadClipped (b r d v shift e t : ℝ) := lowerClip (broadMoving b r d v shift t) e

theorem broad_profile_lipschitz {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) :
    LipschitzWith ⟨broadM b,(broad_constants_pos hb₀ hbhalf).1.le⟩ (broadProfile b) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (broad_profile_calculus hb₀ hbhalf t).1.differentiableAt)
  intro t
  apply NNReal.coe_le_coe.mp
  change |deriv (broadProfile b) t| ≤ broadM b
  have hu := broad_profile_range (s:=t) hb₀ hbhalf
  have hw : weight (broadProfile b t) ≤ 1 := by unfold weight; nlinarith [sq_nonneg (broadProfile b t)]
  exact (broad_profile_weighted_slope hb₀ hbhalf).2.trans
    (by simpa using mul_le_mul_of_nonneg_left hw (broad_constants_pos hb₀ hbhalf).1.le)

theorem broad_moving_lipschitz {b v : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) (hv : 0 ≤ v)
    (r d shift : ℝ) (x : Vertex) :
    LipschitzWith ⟨v*broadM b,mul_nonneg hv (broad_constants_pos hb₀ hbhalf).1.le⟩
      (fun t => broadMoving b r d v shift t x) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h := (broad_profile_lipschitz hb₀ hbhalf).dist_le_mul
    (v*s-shift+broadOffset r d x) (v*t-shift+broadOffset r d x)
  change |broadMoving b r d v shift s x-broadMoving b r d v shift t x| ≤
    broadM b*|(v*s-shift+broadOffset r d x)-(v*t-shift+broadOffset r d x)| at h
  rw [show (v*s-shift+broadOffset r d x)-(v*t-shift+broadOffset r d x)=v*(s-t) by ring,
    abs_mul,abs_of_nonneg hv] at h
  change |broadMoving b r d v shift s x-broadMoving b r d v shift t x| ≤ (v*broadM b)*|s-t|
  nlinarith

theorem broad_clipped_lipschitz {b v : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) (hv : 0 ≤ v)
    (r d shift e : ℝ) (x : Vertex) :
    LipschitzWith ⟨v*broadM b,mul_nonneg hv (broad_constants_pos hb₀ hbhalf).1.le⟩
      (fun t => broadClipped b r d v shift e t x) := by
  have hsub : LipschitzWith ⟨v*broadM b,mul_nonneg hv (broad_constants_pos hb₀ hbhalf).1.le⟩
      (fun t => broadMoving b r d v shift t x-e) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa only [Real.dist_eq,sub_sub_sub_cancel_right] using
      (broad_moving_lipschitz hb₀ hbhalf hv r d shift x).dist_le_mul s t
  exact hsub.const_max 0

theorem broad_clipped_monotone {b v : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) (hv : 0 ≤ v)
    (r d shift e : ℝ) (x : Vertex) : Monotone (fun t => broadClipped b r d v shift e t x) := by
  intro s t hst
  apply max_le_max le_rfl
  apply sub_le_sub_right
  apply (broad_profile_strictMono hb₀ hbhalf).monotone
  nlinarith

theorem broad_clipped_range {b : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    {e : ℝ} (he : 0 ≤ e) (heone : e ≤ 1) (r d v shift t : ℝ) (x : Vertex) :
    0 ≤ broadClipped b r d v shift e t x ∧ broadClipped b r d v shift e t x ≤ 1-e := by
  have h := broad_moving_range hb₀ hbhalf r d v shift t x
  exact ⟨le_max_left _ _,max_le (by linarith) (by linarith [h.2])⟩

theorem broad_clipped_limit {b v e : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2) (hv : 0 < v)
    (heone : e ≤ 1) (r d shift : ℝ) (x : Vertex) :
    Filter.Tendsto (fun t => broadClipped b r d v shift e t x) Filter.atTop (nhds (1-e)) := by
  have ht : Filter.Tendsto (fun t => v*t-shift+broadOffset r d x) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro B
    filter_upwards [Filter.eventually_ge_atTop ((B+shift-broadOffset r d x)/v)] with t hbound
    have h := (div_le_iff₀ hv).mp hbound
    linarith
  have h := (tendsto_const_nhds (x:=(0:ℝ))).max (((broad_profile_limits hb₀ hbhalf).2.comp ht).sub_const e)
  simpa only [broadClipped,lowerClip,broadMoving,Function.comp,max_eq_right (show 0 ≤ 1-e by linarith)] using h

theorem broad_clipped_below_step {b r d e : ℝ} (hb₀ : 0 < b) (hbhalf : b < 1/2)
    (hr : 0 ≤ r) (hd : 0 < d) (he : 0 < e) (heone : e ≤ 1) (v : ℝ) (N : ℕ) :
    ∃ shift : ℝ, 0 ≤ shift ∧ ∀ x, broadClipped b r d v shift e 0 x ≤ incomingStep N x := by
  have hsmall := (tendsto_order.mp (broad_profile_limits hb₀ hbhalf).1).2 e he
  obtain ⟨p,hpe,hp⟩ := (hsmall.and (Filter.eventually_le_atBot (0:ℝ))).exists
  let shift := r*(N:ℝ)/Real.sqrt d-p
  have hroot := Real.sqrt_pos.mpr hd
  have hbase : 0 ≤ r*(N:ℝ)/Real.sqrt d := div_nonneg (mul_nonneg hr (Nat.cast_nonneg N)) hroot.le
  have hs : 0 ≤ shift := by dsimp [shift]; linarith
  have hzero (x : Vertex) (hx : broadOffset r d x ≤ r*(N:ℝ)/Real.sqrt d) :
      broadClipped b r d v shift e 0 x = 0 := by
    have harg : v*0-shift+broadOffset r d x ≤ p := by dsimp [shift]; linarith
    have hval := ((broad_profile_strictMono hb₀ hbhalf).monotone harg).trans hpe.le
    exact max_eq_left (sub_nonpos.mpr hval)
  refine ⟨shift,hs,?_⟩
  intro x
  cases x with
  | junction => rw [hzero .junction hbase]; rfl
  | site j n =>
    cases j with
    | incoming =>
      by_cases hn : N ≤ n
      · have h := (broad_clipped_range hb₀ hbhalf he.le heone r d v shift 0 (.site .incoming n)).2
        simpa only [incomingStep,if_pos hn] using h.trans (by linarith)
      · have hnat : n+1 ≤ N := by omega
        have hreal : (n:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast hnat
        have hoff : broadOffset r d (.site .incoming n) ≤ r*(N:ℝ)/Real.sqrt d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hreal hr) hroot.le
        rw [hzero _ hoff]; simp [incomingStep,hn]
    | out₁ =>
      have hoff : broadOffset r d (.site .out₁ n) ≤ r*(N:ℝ)/Real.sqrt d := by
        dsimp [broadOffset]
        have hnon : 0 ≤ ((n:ℝ)+1)/Real.sqrt d := by positivity
        linarith
      rw [hzero _ hoff]; rfl
    | out₂ =>
      have hoff : broadOffset r d (.site .out₂ n) ≤ r*(N:ℝ)/Real.sqrt d := by
        dsimp [broadOffset]
        have hnon : 0 ≤ ((n:ℝ)+1)/Real.sqrt d := by positivity
        linarith
      rw [hzero _ hoff]; rfl

end
end Pinning.Lattice
