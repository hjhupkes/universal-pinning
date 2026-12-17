import Pinning.SignedLineGeometry
import Mathlib.Topology.Sequences

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

theorem reaction_parameter_tendsto {A V : ℕ → ℝ} {a v : ℝ}
    (ha : Filter.Tendsto A Filter.atTop (nhds a))
    (hv : Filter.Tendsto V Filter.atTop (nhds v)) :
    Filter.Tendsto (fun m => f (A m) (V m)) Filter.atTop (nhds (f a v)) := by
  exact (hv.mul (tendsto_const_nhds.sub hv)).mul (hv.sub ha)

theorem ray_parameter_tendsto {A L V R : ℕ → ℝ} {a d l v r : ℝ}
    (ha : Filter.Tendsto A Filter.atTop (nhds a))
    (hl : Filter.Tendsto L Filter.atTop (nhds l))
    (hv : Filter.Tendsto V Filter.atTop (nhds v))
    (hr : Filter.Tendsto R Filter.atTop (nhds r)) :
    Filter.Tendsto (fun m => ray (A m) d (L m) (V m) (R m)) Filter.atTop
      (nhds (ray a d l v r)) :=
  (((hl.sub (hv.const_mul 2)).add hr).const_mul d).add (reaction_parameter_tendsto ha hv)

theorem junction_parameter_limit_stationary {A : ℕ → ℝ} {a d : ℝ}
    {U : ℕ → Vertex → ℝ} {W : Vertex → ℝ}
    (ha : Filter.Tendsto A Filter.atTop (nhds a))
    (hu : ∀ x, Filter.Tendsto (fun m => U m x) Filter.atTop (nhds (W x)))
    (hs : ∀ m x, residual (A m) d (U m) x=0) :
    ∀ x, residual a d W x=0 := by
  have hlim : ∀ x, Filter.Tendsto (fun m => residual (A m) d (U m) x)
      Filter.atTop (nhds (residual a d W x)) := by
    intro x
    cases x with
    | junction =>
      exact (((((hu (.site .incoming 0)).add (hu (.site .out₁ 0))).add
        (hu (.site .out₂ 0))).sub ((hu .junction).const_mul 3)).const_mul d).add
        (reaction_parameter_tendsto ha (hu .junction))
    | site j n => cases n with
      | zero => exact ray_parameter_tendsto ha (hu .junction) (hu (.site j 0)) (hu (.site j 1))
      | succ n => exact ray_parameter_tendsto ha (hu (.site j n)) (hu (.site j (n+1))) (hu (.site j (n+2)))
  intro x
  have hz : Filter.Tendsto (fun m => residual (A m) d (U m) x) Filter.atTop (nhds (0:ℝ)) := by
    simpa only [hs] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0))
  exact tendsto_nhds_unique (hlim x) hz

theorem lattice_parameter_limit_stationary {A : ℕ → ℝ} {a d : ℝ}
    {U : ℕ → ℤ → ℝ} {W : ℤ → ℝ}
    (ha : Filter.Tendsto A Filter.atTop (nhds a))
    (hu : ∀ k, Filter.Tendsto (fun m => U m k) Filter.atTop (nhds (W k)))
    (hs : ∀ k, ∀ᶠ m in Filter.atTop, lineResidual (A m) d (U m) k=0) :
    ∀ k, lineResidual a d W k=0 := by
  intro k
  have hlim := ray_parameter_tendsto (d:=d) ha (hu (k-1)) (hu k) (hu (k+1))
  have hz : Filter.Tendsto (fun m => lineResidual (A m) d (U m) k)
      Filter.atTop (nhds (0:ℝ)) := tendsto_const_nhds.congr' ((hs k).mono (fun _ h => h.symm))
  exact tendsto_nhds_unique hlim hz

theorem signed_limit_to_junction {U : ℕ → Vertex → ℝ} {v : ℤ → ℝ}
    (hs : ∀ m, OutgoingSymmetric (U m))
    (hl : ∀ k, Filter.Tendsto (fun m => signedProfile (U m) k) Filter.atTop (nhds (v k))) :
    ∀ x, Filter.Tendsto (fun m => U m x) Filter.atTop (nhds (junctionFromLine v x)) := by
  intro x
  cases x with
  | junction => exact hl 0
  | site j n =>
    cases j with
    | incoming => exact hl (-((n+1:ℕ):ℤ))
    | out₁ => exact hl ((n+1:ℕ):ℤ)
    | out₂ =>
      apply (hl ((n+1:ℕ):ℤ)).congr'
      exact Filter.Eventually.of_forall (fun m => hs m n)

end
end Pinning.Lattice
