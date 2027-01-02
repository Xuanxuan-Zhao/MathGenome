import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleImmersion

noncomputable section
open scoped unitInterval
namespace IndexGeometry.TOP08.MiddleTangentAdjustmentSpec
open GEO12 NormalSpec NormalMapSpec MiddleSpec

def adjust : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    (R : Representative (2*k) A) {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (F : Family R B) (r : ℕ) (same : B → B → Prop) (T : Triv R F r same),
    Continuous (fun x => (T.tail x).toContinuousLinearMap) →
    (∀ x, Function.Injective (T.tail x) ∧ LinearMap.range (T.tail x) =
      normal R.M R.b.emb (F.u x)) →
    ∀ (Z : Set B) (L : B → Columns R) (K : PathGL (B := B) R), Stable T L K →
    (∀ x ∈ Z, Set.range (L x) = Set.range (derivative R.M R.b.emb (F.u x))) →
    ∃ L' H', Actual R F L' ∧ Stable T L' H' ∧
      ∀ x ∈ Z, L' x = L x ∧ ∀ a, H' (a,x) = K (a,x)

end IndexGeometry.TOP08.MiddleTangentAdjustmentSpec
