import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Lidskii

namespace FourVolumeAnalysis.AN09.Specs
universe u v w

def lidskiiFormula : Prop := lidskii.{u} ∧ lidskii_multiplicity.{u}

def schattenTwoBasis : Prop :=
  ∀ {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K), MemSchattenValue 2 A →
    ∀ {ι : Type w} (b : HilbertBasis ι ℂ H),
      HasSum (fun i => ‖A (b i)‖ ^ 2) (schattenNormValue 2 A ^ 2)

/-- The printed pairing of A with B is Lean's inner product of B with A. -/
def schattenTwoHilbert : Prop :=
  ∀ {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    ∃ (E : Type (max u v)) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (j : E →ₗ[ℂ] (H →L[ℂ] K)),
      Function.Injective j ∧
      (∀ A, (∃ x, j x = A) ↔ MemSchattenValue 2 A) ∧
      (∀ x, ‖x‖ = schattenNormValue 2 (j x)) ∧
      (∀ x y, MemSchattenValue 1 ((j y).adjoint.comp (j x)) ∧
        inner ℂ y x = idealTraceValue ((j y).adjoint.comp (j x)))

end FourVolumeAnalysis.AN09.Specs
