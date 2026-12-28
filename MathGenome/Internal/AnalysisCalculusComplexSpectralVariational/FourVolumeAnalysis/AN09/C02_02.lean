import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C02_02

noncomputable section
namespace FourVolumeAnalysis.AN09.C02_02

/-- AN09-C02-02. The cokernel is the quotient by the actual range. -/
def IsFredholm : Spec.IsFredholmType :=
  fun {𝕜} _ {_} {Y} _ _ _ _ _ _ T =>
    IsClosed (T.range : Set Y) ∧
      FiniteDimensional 𝕜 T.ker ∧ FiniteDimensional 𝕜 (Y ⧸ T.range)

/-- The Fredholm hypothesis ensures both dimensions are finite. -/
def fredholmIndex : Spec.fredholmIndexType :=
  fun {𝕜} _ {_} {Y} _ _ _ _ _ _ T _ =>
    (Module.finrank 𝕜 T.ker : ℤ) - (Module.finrank 𝕜 (Y ⧸ T.range) : ℤ)

end FourVolumeAnalysis.AN09.C02_02
