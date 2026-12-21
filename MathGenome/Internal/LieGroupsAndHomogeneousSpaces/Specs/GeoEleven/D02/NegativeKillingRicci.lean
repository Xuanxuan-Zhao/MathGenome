import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.BiInvariantConnection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CurvatureDefs
import Mathlib.Algebra.Lie.Killing

open scoped ContDiff Manifold BigOperators

namespace Specs.GeoEleven.D02.NegativeKillingRicci

open _root_.GeoEleven (RiemannianMetricData)
open AffineDefs CurvatureDefs LeviCivitaBasic C06.BiInvariantMetric

/-- The negative Killing metric has Ricci tensor one quarter of the metric.
At the identity the summands are the squared metric norms of the brackets
with the vectors of any orthonormal basis. -/
def negativeKillingRicciType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    let 𝔤 := GroupLieAlgebra I G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let B := killingForm ℝ 𝔤
    (∀ X : 𝔤, X ≠ 0 → B X X < 0) →
    ∃ g : RiemannianMetricData (M := G) I,
      LeftInvariant g ∧ RightInvariant g ∧
      (∀ X Y : 𝔤, g.inner 1 X Y = -B X Y) ∧
      ∃ (C : AffineConnectionValue (M := G) I) (R : CurvatureTensorData (M := G) I),
        IsLeviCivitaValue g C ∧ RepresentsAffineCurvatureValue C R ∧
        (∀ p (U V : TangentSpace I p), ricciValue R p U V = g.inner p U V / 4) ∧
        (∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ 𝔤),
          (∀ i j, g.inner 1 (e i) (e j) = if i = j then 1 else 0) →
          ∀ X : 𝔤,
            ricciValue R 1 X X = (∑ i, g.inner 1 ⁅X, e i⁆ ⁅X, e i⁆) / 4 ∧
            (∑ i, g.inner 1 ⁅X, e i⁆ ⁅X, e i⁆) / 4 = -B X X / 4)

end Specs.GeoEleven.D02.NegativeKillingRicci
