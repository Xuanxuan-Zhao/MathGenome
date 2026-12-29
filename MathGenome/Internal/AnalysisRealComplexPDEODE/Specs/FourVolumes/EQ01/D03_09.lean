import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DampedLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpectralHeat

noncomputable section
open ExpandedFA.Unbounded RealNonnegativeSpectralCalculus Set
open scoped NNReal
namespace FourVolumes.EQ01.D03_09.Expected
open DampedData.Expected PositiveOperators.Expected
universe u

/-- Uniform bounds are stated at every nonnegative time with the same numerical
constant. Every operator-domain datum has a representative in the graph space. -/
def dampedToHeat : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : Operator ℝ H H), NonnegativeSelfAdjointValue A →
    (∃ C, RealizesValue A C) ∧
    ∀ C, RealizesValue A C →
      (∀ z : A.domain, ∃ x : VValue C, inclusionValue C x = (z : H)) ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (x : VValue C) (y : H),
      ∃ (u : ℝ → VValue C) (v : ℝ → H),
        EnergySolutionValue C ε x y u v ∧
        (∀ a b, EnergySolutionValue C ε x y a b → EqOn a u (Ici 0) ∧ EqOn b v (Ici 0)) ∧
        ∀ t : ℝ≥0,
          let err := ‖inclusionValue C (u t) - heatValue A t (inclusionValue C x)‖
          err ≤ 16 * (Real.sqrt ε * ‖gradientValue C x‖ + ε * ‖y‖) ∧
          ∀ z : A.domain, inclusionValue C x = (z : H) →
            err ≤ 16 * (ε * ‖A z‖ + ε * ‖y‖)

end FourVolumes.EQ01.D03_09.Expected
