import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Geo05.MTorusRademacherSpec

open MTorusSpec MPeriodicSpec

/-- The distance formulation of a Lipschitz bound for the quotient norm distance. -/
def QuotientLipschitzWith (F : PlaneNorm) (L : ℝ≥0) (f : Flat F → ℝ) : Prop :=
  ∀ p q, dist (f p) (f q) ≤ (L : ℝ) * flatDist F p q

/-- A quotient-Lipschitz function has a globally Lipschitz lift to the coordinate plane. -/
def LipschitzLift : Prop :=
  ∀ (F : PlaneNorm) (L : ℝ≥0) (f : Flat F → ℝ),
    QuotientLipschitzWith F L f →
      ∃ C : ℝ≥0, LipschitzWith C ((f ∘ torusEquiv F) ∘ proj)

/-- The coordinate differential descends to a measurable, essentially bounded
field with an (L^2) class. On a single full-measure subset of the torus it
gives the Fréchet differential at every lift. -/
def DifferentialDescent : Prop :=
  ∀ (F : PlaneNorm) (L : ℝ≥0) (f : Flat F → ℝ),
    QuotientLipschitzWith F L f →
      ∃ g : T → EuclideanSpace ℝ (Fin 2), Measurable g ∧
        (∀ t i, WithLp.ofLp (g t) i = periodicPartial (f ∘ torusEquiv F) i t) ∧
        (∃ B : ℝ, ∀ᵐ t ∂haar, ‖g t‖ ≤ B) ∧
        ∃ G : TorusVectorL2, (G : T → EuclideanSpace ℝ (Fin 2)) =ᵐ[haar] g ∧
          ∀ᵐ t ∂haar, ∀ x : E, proj x = t →
            ∃ D : E →L[ℝ] ℝ, HasFDerivAt ((f ∘ torusEquiv F) ∘ proj) D x ∧
              ∀ i, D (Pi.single i 1) = WithLp.ofLp (G t) i

end Geo05.MTorusRademacherSpec
