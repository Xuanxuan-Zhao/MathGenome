import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusFormula

open MeasureTheory

namespace Geo05.MEuclideanEnergySpec

open MTorusSpec

/-- The dual of the Euclidean norm on the coordinate plane is Euclidean. -/
def EuclideanDualNorm : Prop :=
  ∀ a : E, dualNorm euclideanNorm a = euclideanNorm.1 a

/-- The Cheeger energy on the Euclidean flat torus with Haar probability satisfies
the parallelogram identity for every pair of finite-energy classes. -/
def EuclideanCheegerQuadratic : Prop :=
  ∀ [m : MetricSpace (Flat euclideanNorm)] [CompactSpace (Flat euclideanNorm)]
    [BorelSpace (Flat euclideanNorm)] [IsProbabilityMeasure (flatMeasure euclideanNorm)],
    m.toDist.dist = flatDist euclideanNorm →
    Specs.Geo05.MCheeger.CheegerQuadraticValue (flatMeasure euclideanNorm)

end Geo05.MEuclideanEnergySpec
