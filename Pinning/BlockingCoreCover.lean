import Pinning.BlockingCoreData
import Pinning.RationalCoreBarrier

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Pinning.Lattice

theorem blocking_core_cell_count : blockingCoreCells.length=481 := by decide

theorem blocking_core_value_count :
    (blockingCoreCells.map (fun c => c.core.length)).sum=64207 := by decide

theorem blocking_core_cover_checked :
    rationalCoreCover 48357032784585166988247 (595*coreDiffusionScale) blockingCoreCells = true := by
  decide

noncomputable section

theorem blocking_core_cover {d : ℝ} (hdlo : 1/25 ≤ d) (hdhi : d ≤ 595) :
    ∃ c ∈ blockingCoreCells, (c.lo:ℝ)/(coreDiffusionScale:ℝ) ≤ d ∧
      d ≤ (c.hi:ℝ)/(coreDiffusionScale:ℝ) := by
  apply rationalCoreCover_sound blocking_core_cover_checked
  · exact lt_of_lt_of_le (by norm_num [coreDiffusionScale]) hdlo
  · simpa only [Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _
      (ne_of_gt core_scales_positive.2.2)] using hdhi

theorem blocking_core_range_barrier {d : ℝ} (hdlo : 1/25 ≤ d) (hdhi : d ≤ 595) :
    ∃ U : Vertex → ℝ, IsConnectionBarrier (2/5) d U := by
  obtain ⟨c,hmem,hlo,hhi⟩ := blocking_core_cover hdlo hdhi
  have haccepted := (List.all_eq_true.mp blockingCoreCells_accepted) c hmem
  exact ⟨_,rationalCoreAccepts_barrier haccepted hlo hhi⟩

end
end Pinning.Lattice
