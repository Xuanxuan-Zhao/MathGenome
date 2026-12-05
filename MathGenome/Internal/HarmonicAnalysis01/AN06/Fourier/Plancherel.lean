import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Plancherel
import MathGenome.Internal.FourierSobolev.P102.U3.Plancherel

/-! Plancherel and the integral formula for the canonical Euclidean transform. -/

open MeasureTheory
open scoped ComplexInnerProductSpace

namespace AN06.Fourier.Plancherel

theorem schwartz_extension : Specs.AN06.Fourier.Plancherel.schwartzExtensionType := by
  intro d _ f
  exact ⟨l2Fourier_toLp f, l2FourierInv_toLp f⟩

theorem inner_preservation : Specs.AN06.Fourier.Plancherel.innerPreservationType := by
  intro d _ f g
  exact (l2Fourier d).inner_map_map f g

theorem uniqueness : Specs.AN06.Fourier.Plancherel.uniquenessType := by
  intro d _ A hA hSchwartz
  have hdense : DenseRange (fun f : Schwartz d => f.toLp 2 volume) :=
    SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top
  apply hdense.equalizer hA (l2Fourier d).continuous
  funext f
  exact (hSchwartz f).trans (l2Fourier_toLp f).symm

theorem integral_compatibility :
    Specs.AN06.Fourier.Plancherel.integralCompatibilityType := by
  intro d _ f hf h1
  exact P102.U3.Plancherel.integral_compatibility f hf h1

theorem inverse_integral_compatibility :
    Specs.AN06.Fourier.Plancherel.inverseIntegralCompatibilityType := by
  intro d _ f hf h1
  exact (P102.U3.Plancherel.inverse_compatibility (V := Euclidean d) (H := ℂ)).2 f hf h1

end AN06.Fourier.Plancherel
