import Pinning.CenteredProfiles
import Pinning.FailedConnectionCore

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def HasOrderedLatticeConnection (a d : ℝ) : Prop :=
  ∃ v : ℤ → ℝ, (∀ k, 0 ≤ v k ∧ v k ≤ 1) ∧
    (∀ k, lineResidual a d v k=0) ∧ Antitone v ∧
    Filter.Tendsto (fun n : ℕ => v (-(n:ℤ))) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n : ℕ => v (n:ℤ)) Filter.atTop (nhds 0)

/-- The complete compactness alternative for actual stationary connections.
    A joint compact extraction retains original and centered coordinates;
    a constant original limit forces escape from every centered stencil. -/
theorem stationary_connections_compactness_at_height {A : ℕ → ℝ} {a d theta : ℝ}
    (ha : Filter.Tendsto A Filter.atTop (nhds a)) (hd : 0 < d)
    (ht0 : 0 < theta) (ht1 : theta < 1) (hnonroot : f a theta ≠ 0)
    (hconn : ∀ m, HasOrderedStationaryConnection (A m) d) :
    HasOrderedStationaryConnection a d ∨ HasOrderedLatticeConnection a d := by
  classical
  have hex : ∀ m, ∃ U : Vertex → ℝ, IsStationaryConnection (A m) d U ∧ InSpatialCone U := hconn
  choose U hU hC using hex
  let w : ℕ → ℤ → ℝ := fun m => signedProfile (U m)
  have hmono : ∀ m, Antitone (w m) := fun m => spatial_cone_signed_order (hC m)
  have hcross : ∀ m, ∃ k : ℤ, theta ≤ w m k ∧ w m (k+1) < theta := fun m =>
    signed_connection_crossing (hU m).2.2.2.1 (hU m).2.2.2.2.1 (hmono m) ht0 ht1
  choose centers hhigh hlow using hcross
  let R : ℕ → Bool × ℤ → ℝ := fun m z =>
    if z.1 then w m (z.2+centers m) else w m z.2
  have hR : ∀ m z, 0 ≤ R m z ∧ R m z ≤ 1 := by
    intro m z
    dsimp [R]
    split <;> exact signed_profile_range (hU m).2.2.1 _
  obtain ⟨q,hqr,phi,hphi,hq⟩ := bounded_profiles_subsequence hR
  let v : ℤ → ℝ := fun k => q (false,k)
  let s : ℤ → ℝ := fun k => q (true,k)
  let P := junctionFromLine v
  have hvlim : ∀ k, Filter.Tendsto (fun m => signedProfile (U (phi m)) k)
      Filter.atTop (nhds (v k)) := by
    intro k; simpa only [R,Bool.false_eq_true,ite_false,v,w] using hq (false,k)
  have hslim : ∀ k, Filter.Tendsto
      (fun m => centeredLine (signedProfile (U (phi m))) (centers (phi m)) k)
      Filter.atTop (nhds (s k)) := by
    intro k; simpa only [R,ite_true,s,w,centeredLine] using hq (true,k)
  have hap := ha.comp hphi.tendsto_atTop
  have hPlim := signed_limit_to_junction (fun m => (hC (phi m)).1) hvlim
  have hPs : ∀ x, residual a d P x=0 :=
    junction_parameter_limit_stationary hap hPlim (fun m => (hU (phi m)).1)
  have hPr : ∀ x, 0 ≤ P x ∧ P x ≤ 1 := by
    intro x
    exact ⟨ge_of_tendsto (hPlim x) (Filter.Eventually.of_forall (fun m => ((hU (phi m)).2.2.1 x).1)),
      le_of_tendsto (hPlim x) (Filter.Eventually.of_forall (fun m => ((hU (phi m)).2.2.1 x).2))⟩
  have hPc : InSpatialCone P := line_antitone_junction_cone
    (antitone_profile_limit (fun m => hmono (phi m)) hvlim)
  by_cases hnc : ∃ x y, P x ≠ P y
  · left
    obtain ⟨hI,hO1,hO2⟩ := stationary_junction_spatial_cone_ends hd hPr hPs hPc hnc
    exact ⟨P,⟨hPs,fun x => (hPs x).le,hPr,hI,hO1,hO2⟩,hPc⟩
  · right
    push Not at hnc
    have hall : ∀ x, P x=P .junction := fun x => hnc x .junction
    have hvc : ∀ k, v k=v 0 := constant_junction_from_line hall
    have hfroot : f a (v 0)=0 := stationary_constant_value_root hPs hall
    have hrne : v 0 ≠ theta := by intro he; rw [he] at hfroot; exact hnonroot hfroot
    have hconstant : ∀ k, Filter.Tendsto (fun m => signedProfile (U (phi m)) k)
        Filter.atTop (nhds (v 0)) := by
      intro k; simpa only [hvc k] using hvlim k
    have he := constant_limit_centers_escape hconstant hrne
      (fun m => And.intro (hhigh (phi m)) (hlow (phi m)))
    have hSs : ∀ k, lineResidual a d s k=0 :=
      escaping_center_limit_stationary hap (fun m => (hU (phi m)).1) he hslim
    have hSr : ∀ k, 0 ≤ s k ∧ s k ≤ 1 := fun k => hqr (true,k)
    have hSm : Antitone s := by
      apply antitone_profile_limit ?_ hslim
      intro m k l hkl
      exact hmono (phi m) (show k+centers (phi m) ≤ l+centers (phi m) by omega)
    have hSc : theta ≤ s 0 ∧ s 1 ≤ theta := by
      constructor
      · exact ge_of_tendsto (hslim 0) (Filter.Eventually.of_forall (fun m => by
          simpa only [centeredLine,zero_add] using hhigh (phi m)))
      · exact le_of_tendsto (hslim 1) (Filter.Eventually.of_forall (fun m => by
          simpa only [centeredLine,add_comm] using (hlow (phi m)).le))
    obtain ⟨hI,hO⟩ := stationary_lattice_spatial_order_ends hd hSr hSs hSm
      (lattice_crossing_nonconstant hSs hnonroot hSc)
    exact ⟨s,hSr,hSs,hSm,hI,hO⟩

theorem stationary_connections_compactness {A : ℕ → ℝ} {a d : ℝ}
    (ha : Filter.Tendsto A Filter.atTop (nhds a)) (ha01 : 0 < a ∧ a < 1) (hd : 0 < d)
    (hconn : ∀ m, HasOrderedStationaryConnection (A m) d) :
    HasOrderedStationaryConnection a d ∨ HasOrderedLatticeConnection a d := by
  apply stationary_connections_compactness_at_height (theta:=(1+a)/2) ha hd
    (by linarith [ha01.1]) (by linarith [ha01.2]) (crossing_height_nonroot ha01) hconn

end
end Pinning.Lattice
