import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.DyadicStopping
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.DyadicDifferentiation
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.RadonMeasureDifferentiation
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.DyadicAndMeasureDifferentiation

open Filter MeasureTheory Set
open scoped Topology

namespace AN06.Maximal

open AN06.Geometry
open Specs.AN06.Maximal

private theorem standard_dyadic_function_differentiation :
    standardDyadicFunctionDifferentiationType := by
  intro d _ F _ _ _ f hf
  let G := standardDyadicGrid d
  filter_upwards [ae_dyadic_differentiation f hf] with x hx
  let L : Filter G.Index := 𝓟 {q : G.Index | x ∈ dyadicBox (G.cube q)} ⊓
    comap (fun q : G.Index => ((G.cube q).2 : ℝ)) (𝓝[>] (0 : ℝ))
  have hside : Tendsto (fun q : G.Index => ((G.cube q).2 : ℝ)) L (𝓝[>] (0 : ℝ)) :=
    tendsto_inf_right tendsto_comap
  have hcontains : ∀ᶠ q in L, x ∈ dyadicBox (G.cube q) :=
    (eventually_mem_principal _).filter_mono inf_le_left
  have hcubes : Tendsto G.cube L (containingDyadicCubes x) :=
    tendsto_along_containingDyadicCubes G.cube (hside.mono_right nhdsWithin_le_nhds) hcontains
  exact ⟨hx.2.2.1.comp hcubes, hx.2.2.2⟩

/-- The constant-one dyadic weak bound, differentiation and approximate continuity
for functions, and differentiation for positive, signed and complex Radon measures. -/
theorem dyadic_and_measure_differentiation : dyadicAndMeasureDifferentiationType :=
  ⟨standardDyadicMaximal_weak_one, standard_dyadic_function_differentiation,
    positive_radon_differentiation, signed_radon_differentiation, complex_radon_differentiation⟩

end AN06.Maximal
