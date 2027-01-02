import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleImmersion

namespace IndexGeometry.TOP08.MiddleNormalColumns
open NormalMapSpec MiddleSpec

def tailPropertiesType : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    (R : Representative (2*k) A) {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (F : Family R B) (r : ℕ) (same : B → B → Prop) (T : Triv R F r same),
    Continuous (fun x => (T.tail x).toContinuousLinearMap) ∧
      ∀ x, Function.Injective (T.tail x) ∧
        LinearMap.range (T.tail x) = NormalSpec.normal R.M R.b.emb (F.u x)

end IndexGeometry.TOP08.MiddleNormalColumns
