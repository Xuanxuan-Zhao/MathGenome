import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1007.Restriction
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.IntegralOperators.ContinuousTraceDiagonal

open MeasureTheory
open ExpandedFA.IntegralOperators.ContinuousTraceDiagonal
universe u

namespace NotesR057.D16.U1007

/-- R057-D16-1007. Pullback along the support inclusion is onto because
each representative extends measurably and the inclusion preserves measure. -/
theorem realSupportRestriction : Spec.RealSupportRestriction.{u} := by
  intro Q _ _ _ _ μ _
  let i : μ.support → Q := Subtype.val
  have hi : MeasurableEmbedding i :=
    MeasurableEmbedding.subtype_coe μ.isClosed_support.measurableSet
  have hp : MeasurePreserving i (μ.comap i) μ := support_measurePreserving μ
  let R := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ i hp
  have onto : Function.Surjective R := by
    intro g
    obtain ⟨F, _, hF⟩ := hi.exists_stronglyMeasurable_extend
      (Lp.stronglyMeasurable g) (fun _ => inferInstance)
    have h₂ : MemLp F 2 μ := by
      rw [← hp.map_eq, hi.memLp_map_measure_iff, hF]
      exact Lp.memLp g
    refine ⟨h₂.toLp F, Lp.ext ?_⟩
    apply (Lp.coeFn_compMeasurePreserving (h₂.toLp F) hp).trans
    exact (hp.quasiMeasurePreserving.ae_eq h₂.coeFn_toLp).trans
      (Filter.EventuallyEq.of_eq hF)
  exact ⟨support_measure_isOpenPos μ, LinearIsometryEquiv.ofSurjective R onto,
    fun f => Lp.coeFn_compMeasurePreserving f hp⟩

end NotesR057.D16.U1007
