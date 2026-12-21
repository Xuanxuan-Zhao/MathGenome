import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.AbelianExponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.CirclePeriod
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DiscreteQuotient

open Function Module
open scoped ContDiff Manifold

namespace Specs.GeoEleven.AbelianClassification

attribute [local instance] VectorGroup.chartedSpaceValue

/-- The exponential identifies its smooth quotient with the original group.
The product has the standard vector space and period-one circle factors. -/
def classificationType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G],
  ∃ f : Multiplicative E →* G,
    (∀ X : TangentSpace 𝓘(ℝ, E) (1 : G),
      f (Multiplicative.ofAdd (show E from X)) = Exponential.expValue X) ∧
    let Q := Multiplicative E ⧸ f.ker
    let p : Multiplicative E →* Q := QuotientGroup.mk' f.ker
    let r := finrank ℤ f.ker.toAddSubgroup'.toIntSubmodule
    let n := finrank ℝ E
    (∃ (B : Submodule ℝ E) (c : ChartedSpace B Q),
      letI := c
      ∃ (_ : LieGroup 𝓘(ℝ, B) ∞ Q),
        IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ p ∧
        ∃ e : Diffeomorph 𝓘(ℝ, B) 𝓘(ℝ, E) Q G ∞,
          (∀ x, e (p x) = f x) ∧
          (∀ x y, e (x * y) = e x * e y)) ∧
    r ≤ n ∧ (CompactSpace G → r = n) ∧
    ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin 1)) UnitAddCircle,
      letI := c
      LieAddGroup (𝓡 1) ∞ UnitAddCircle ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun x : ℝ => (x : UnitAddCircle)) ∧
      ∃ d : Diffeomorph 𝓘(ℝ, E)
          (𝓘(ℝ, Fin (n - r) → ℝ).prod (ModelWithCorners.pi (fun _ : Fin r => 𝓡 1)))
          G ((Fin (n - r) → ℝ) × (Fin r → UnitAddCircle)) ∞,
        ∀ x y, d (x * y) = d x + d y

end Specs.GeoEleven.AbelianClassification
