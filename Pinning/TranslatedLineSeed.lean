import Pinning.LineClipping

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def shiftedLine (v : ℤ → ℝ) (K : ℕ) (k : ℤ) : ℝ := v (k+(K:ℤ))

theorem shifted_line_subsolution {a d : ℝ} {v : ℤ → ℝ} (K : ℕ)
    (hs : ∀ k, 0 ≤ lineResidual a d v k) :
    ∀ k, 0 ≤ lineResidual a d (shiftedLine v K) k := by
  intro k
  have h1 : (k-1)+(K:ℤ)=(k+(K:ℤ))-1 := by omega
  have h2 : (k+1)+(K:ℤ)=(k+(K:ℤ))+1 := by omega
  simpa only [lineResidual,shiftedLine,h1,h2] using hs (k+(K:ℤ))

theorem shifted_line_incoming_limit {v : ℤ → ℝ} {H : ℝ} (K : ℕ)
    (hl : Filter.Tendsto (fun n => v (-((n+1:ℕ):ℤ))) Filter.atTop (nhds H)) :
    Filter.Tendsto (fun n => junctionFromLine (shiftedLine v K) (.site .incoming n))
      Filter.atTop (nhds H) := by
  apply limit_of_exact_tail (N:=K) (T:=fun n => v (-((n+1:ℕ):ℤ))) ?_ hl
  intro n
  change v (-((K+n+1:ℕ):ℤ)+(K:ℤ))=v (-((n+1:ℕ):ℤ))
  congr 1
  omega

/-- A clipped line subsolution can be moved below an arbitrary upper
    profile whose incoming limit is one. No spatial order of the upper
    profile is used. The seed is zero at the junction and on both outputs. -/
theorem translated_line_seed {a d H : ℝ} {v : ℤ → ℝ} {U : Vertex → ℝ}
    (hd : 0 ≤ d) (hH1 : H < 1)
    (hr : ∀ k, 0 ≤ v k ∧ v k ≤ H) (hm : Antitone v)
    (hs : ∀ k, 0 ≤ lineResidual a d v k)
    (hz : ∃ J : ℕ, ∀ k : ℤ, (J:ℤ) ≤ k → v k=0)
    (hl : Filter.Tendsto (fun n => v (-((n+1:ℕ):ℤ))) Filter.atTop (nhds H))
    (hU : ∀ x, 0 ≤ U x)
    (hUI : Filter.Tendsto (fun n => U (.site .incoming n)) Filter.atTop (nhds 1)) :
    ∃ L : Vertex → ℝ, (∀ x, 0 ≤ residual a d L x) ∧
      (∀ x, 0 ≤ L x ∧ L x ≤ H) ∧ InSpatialCone L ∧
      (∀ x, L x ≤ U x) ∧
      Filter.Tendsto (fun n => L (.site .incoming n)) Filter.atTop (nhds H) := by
  obtain ⟨J,hJ⟩ := hz
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hUI.eventually (eventually_gt_nhds hH1))
  let K := J+N+1
  let q := shiftedLine v K
  let L := junctionFromLine q
  have hqr : ∀ k, 0 ≤ q k ∧ q k ≤ H := fun k => hr _
  have hqz : ∀ k : ℤ, 0 ≤ k → q k=0 := by
    intro k hk
    apply hJ
    dsimp [K]
    omega
  have hqm : Antitone q := by
    intro k l hkl
    exact hm (show k+(K:ℤ) ≤ l+(K:ℤ) by omega)
  have hLr : ∀ x, 0 ≤ L x ∧ L x ≤ H := by
    intro x
    cases x with
    | junction => exact hqr 0
    | site j n => cases j <;> exact hqr _
  refine ⟨L,line_subsolution_zero_right_junction hd (fun k => (hqr k).1)
    (shifted_line_subsolution K hs) hqz,hLr,line_antitone_junction_cone hqm,?_,
    shifted_line_incoming_limit K hl⟩
  intro x
  cases x with
  | junction => simpa only [L,junctionFromLine,starProfile,hqz 0 le_rfl] using hU .junction
  | site j n =>
    cases j with
    | incoming =>
      by_cases hn : N ≤ n
      · exact (hLr _).2.trans (hN n hn).le
      · have he : L (.site .incoming n)=0 := by
          change v (-((n+1:ℕ):ℤ)+(K:ℤ))=0
          apply hJ
          dsimp [K]
          omega
        rw [he]
        exact hU _
    | out₁ =>
      simpa only [L,junctionFromLine,starProfile,hqz ((n+1:ℕ):ℤ) (by omega)] using hU (.site .out₁ n)
    | out₂ =>
      simpa only [L,junctionFromLine,starProfile,hqz ((n+1:ℕ):ℤ) (by omega)] using hU (.site .out₂ n)

end
end Pinning.Lattice
