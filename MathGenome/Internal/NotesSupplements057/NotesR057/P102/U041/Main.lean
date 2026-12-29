import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U041.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.P102.U041.StrictLevels
import MathGenome.Internal.FourierSobolev.P102.U2.CZWeakExtension

/-! R057-P1-02-041. Extension with the original weak (1,1) constant. -/
open MeasureTheory Filter
open scoped Topology

namespace P102.U2.CZWeak
open P102.U2.CZWeakExtension.Library

/-- R057-P1-02-041. Pass to the limit at a fixed strict threshold. -/
theorem weakBound_of_core : Specs.P102.U2.CZWeak.weakBound_of_core := by
  intro d T S C hC hT hS hc f t ht
  obtain ⟨u, hu⟩ := ExpandedFA.SingularIntegrals.CZWeak.core_dense_sequence f
  have hct := div_nonneg hC ht.le
  rw [← ENNReal.ofReal_mul hct]
  refine strictLevel_le_of_tendstoInMeasure (fun n => S (u n).val) (S f)
    (fun n => C / t * ‖(u n).val‖) _ t ht
    (fun n => mul_nonneg hct (norm_nonneg _)) (mul_nonneg hct (norm_nonneg _))
    (hu.norm.const_mul _) (hc _ f hu) ?_
  intro n
  rw [compatible_core T S hS (u n), ENNReal.ofReal_mul hct]
  exact coreAction_weak T hT (u n) t ht

/-- The difference estimate holds for every core term, independently of
the choice of approximating sequence. -/
theorem R057_P1_02_041 : Specs.P102.U2.CZWeak.R057_P1_02_041 := by
  intro d T C hC hT
  obtain ⟨S, hS, _, hc, ha, hu, hs⟩ :=
    P102.U2.CZWeakExtension.abstract_extension d T C hC hT
  have hw := weakBound_of_core T S C hC hT hS hc
  refine ⟨S, hS, hw, hc, ha, hu, hs, ?_⟩
  intro g hg f t ht
  have he := hS g (Lp.memLp g) hg
  rw [Lp.toLp_coeFn] at he
  have hsub : (S (g - f) : Point d → ℂ) =ᵐ[volume]
      fun x => T (hg.toLp g) x - S f x := by
    rw [map_sub, he]
    exact AEEqFun.coeFn_sub _ _
  refine le_trans (measure_mono_ae ?_) (hw (g - f) t ht)
  filter_upwards [hsub] with x hx
  simp only [hx, le_refl]

end P102.U2.CZWeak
