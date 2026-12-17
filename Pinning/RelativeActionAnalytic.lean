import Pinning.RelativeActionData

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem relative_action_polynomial_analytic (d : ℝ) (B : RelativeActionBackground)
    (p : LatticeL2 × ℝ) :
    AnalyticAt ℝ (fun z : LatticeL2 × ℝ => relativeActionPolynomial d B z.1 z.2) p := by
  have hv : AnalyticAt ℝ (fun z : LatticeL2 × ℝ => z.1) p := analyticAt_fst
  have hb : AnalyticAt ℝ (fun z : LatticeL2 × ℝ => z.2) p := analyticAt_snd
  have hdiff := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => z.1) (latticeDifference.analyticAt p.1) hv
  have hsq := lattice_product_analytic hv hv
  have hdiag := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => z.1)
    ((balancedDerivativeDiagonal B.profile B.range).analyticAt p.1) hv
  have hslope := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => z.1) ((relativeSlopeDiagonal B).analyticAt p.1) hv
  have hcube := AnalyticAt.comp (f:=fun z : LatticeL2 × ℝ => latticeProduct z.1 z.1)
    ((relativeProfileDiagonal B).analyticAt (latticeProduct p.1 p.1)) hsq
  unfold relativeActionPolynomial
  apply AnalyticAt.add
  · apply AnalyticAt.sub
    · apply AnalyticAt.add
      · apply AnalyticAt.sub
        · apply AnalyticAt.sub
          · apply AnalyticAt.add
            · apply AnalyticAt.sub
              · exact (analyticAt_const.mul (lattice_inner_analytic analyticAt_const hdiff)).add
                  (analyticAt_const.mul (lattice_inner_analytic hdiff hdiff))
              · exact lattice_inner_analytic analyticAt_const hv
            · exact (hb.sub analyticAt_const).mul (lattice_inner_analytic analyticAt_const hv)
          · exact analyticAt_const.mul (lattice_inner_analytic hv hdiag)
        · exact ((hb.sub analyticAt_const).div_const (c:=2)).mul (lattice_inner_analytic hv hslope)
      · exact lattice_inner_analytic hv hcube
    · exact ((analyticAt_const.add hb).div_const (c:=3)).mul (lattice_inner_analytic hv hsq)
  · exact analyticAt_const.mul (lattice_inner_analytic hsq hsq)

/-- Joint analyticity of the actual renormalized infinite sum on the
    entire affine l2 space and for every real reaction parameter. -/
theorem relative_action_joint_analytic {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (p : LatticeL2 × ℝ) :
    AnalyticAt ℝ (fun z : LatticeL2 × ℝ => relativeAction d z.2 s z.1) p := by
  let B := relativeActionBackground hd s hs hsum
  have he : (fun z : LatticeL2 × ℝ => relativeAction d z.2 s z.1)=
      (fun z : LatticeL2 × ℝ => relativeActionPolynomial d B z.1 z.2) := by
    funext z
    exact relative_action_polynomial_identity d z.2 B z.1
  rw [he]
  exact relative_action_polynomial_analytic d B p

theorem relative_action_analytic {d : ℝ} (hd : 0 < d) {s : ℤ → ℝ}
    (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) (hsum : Summable (balancedActionTerm d s))
    (b : ℝ) (v : LatticeL2) : AnalyticAt ℝ (relativeAction d b s) v := by
  have hp : AnalyticAt ℝ (fun x : LatticeL2 => (x,b)) v := analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (f:=fun x : LatticeL2 => (x,b)) (relative_action_joint_analytic hd hs hsum (v,b)) hp

end
end Pinning.Lattice
