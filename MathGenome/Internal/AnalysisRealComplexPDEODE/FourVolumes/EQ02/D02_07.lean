import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.FixedFieldLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.VaryingLimit

namespace FourVolumes.EQ02.D02_07
universe u

theorem changingStartAndField : changingStartAndFieldType.{u} := by
  refine ⟨FixedFieldLimit.convergence, ?_, FixedFieldLimit.lifetimes⟩
  intro E _ _ _ V f I x a b s U g ho hx hi hs hg hm hl hd τ ξ hτ hξ ε he
  have hc := ACPrimitive.continuous_of_local_ac hx.1.1 hx.2.2.1
  obtain ⟨l, hrate⟩ := VaryingLimit.common ho hc hi (hs.1.trans hs.2) hl
  apply (VaryingLimit.varying ho hx hi hs hg hm hrate hd τ ξ hτ hξ ε he).mono
  intro j hj
  refine ⟨hj.1, ?_⟩
  intro K y hy hb
  obtain ⟨hK, hdist⟩ := hj.2 K y hy hb
  exact ⟨hK, fun t ht => (hdist t ht).1⟩

end FourVolumes.EQ02.D02_07
