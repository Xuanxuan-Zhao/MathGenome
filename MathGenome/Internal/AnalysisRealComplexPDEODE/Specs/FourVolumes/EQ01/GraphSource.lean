import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution

open Set MeasureTheory ExpandedFA ExpandedFA.Semigroups Unbounded
open scoped NNReal
namespace FourVolumes.EQ01.GraphSource.Expected
open Evolution.Expected

/-- F represents f almost everywhere in the sum graph norm space.
Both convolutions use zero initial data. -/
def GraphConvolution : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (S : C0Semigroup 𝕜 X) (b : ℝ≥0), 0 < (b : ℝ) →
    ∀ (f : ℝ → X) (F : ℝ → GraphDomain (GeneratorValue S)),
    IntegrableOn F (Icc 0 (b : ℝ)) →
    f =ᵐ[volume.restrict (Icc 0 (b : ℝ))] (fun s => (GraphDomain.toDomain _ (F s) : X)) →
    let g := fun s => GeneratorValue S (GraphDomain.toDomain _ (F s))
    IntegrableOn f (Icc 0 (b : ℝ)) ∧ IntegrableOn g (Icc 0 (b : ℝ)) ∧
    ContinuousOn (mildSolutionValue S 0 g) (Icc 0 (b : ℝ)) ∧
    ∃ v : Icc (0 : ℝ) (b : ℝ) → GraphDomain (GeneratorValue S),
      Continuous v ∧ ∀ t,
        (GraphDomain.toDomain _ (v t) : X) = mildSolutionValue S 0 f t ∧
        GeneratorValue S (GraphDomain.toDomain _ (v t)) = mildSolutionValue S 0 g t

end FourVolumes.EQ01.GraphSource.Expected
