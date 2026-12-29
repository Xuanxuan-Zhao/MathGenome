import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_09

noncomputable section
open ExpandedFA.Unbounded RealNonnegativeSpectralCalculus Set
open scoped NNReal
namespace FourVolumes.EQ01.D03_10.Expected
open DampedData.Expected PositiveOperators.Expected
universe u

/-- The same numerical constant works on the entire half-line. S is the
time-weighted second power, evaluated by two successive graph relations. -/
def correction : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : Operator ℝ H H) (C : Calculus (H := H)), RealizesValue A C →
    ∀ (x : (threeHalvesValue C).domain) (y : VValue C),
    ∃ X D : VValue C, inclusionValue C X = (x : H) ∧
      ((x : H), inclusionValue C D - inclusionValue C y) ∈ A.graph ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u v,
        EnergySolutionValue C ε X (inclusionValue C y) u v →
        ∀ t : ℝ≥0, ∃ S R : H,
          (t = 0 → S = 0) ∧
          (0 < t → ∃ a b : H, (heatValue A t x, a) ∈ A.graph ∧
            (a,b) ∈ A.graph ∧ S = (t : ℝ) • b) ∧
          ‖S‖ ≤ Real.sqrt t * ‖threeHalvesValue C x‖ ∧
          inclusionValue C (u t) = heatValue A t x + ε •
            (heatValue A t (inclusionValue C D) - S -
              Real.exp (-(t : ℝ)/ε) • inclusionValue C D) + R ∧
          ‖R‖ ≤ 512 * (ε * Real.sqrt ε) * (‖threeHalvesValue C x‖ + ‖gradientValue C D‖)

/-- For the identity every nonzero position admits matched velocity
and the slow term is nonzero at every positive time. -/
def matchedIdentity : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
    let A := (ContinuousLinearMap.id ℝ H).toPMap ⊤
    ∃ C : Calculus (H := H), RealizesValue A C ∧
      ∀ x : H, x ≠ 0 → x ∈ (threeHalvesValue C).domain ∧
        -x ∈ (squareRoot C).domain ∧ A ⟨x, Submodule.mem_top⟩ + -x = 0 ∧
        ∀ t : ℝ≥0, 0 < t → -(t : ℝ) • heatValue A t x ≠ 0

end FourVolumes.EQ01.D03_10.Expected
