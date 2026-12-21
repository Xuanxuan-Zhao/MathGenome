import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.AbelianClassification

open Function Module
open scoped ContDiff Manifold

namespace Specs.GeoEleven.CompactAbelian

attribute [local instance] VectorGroup.chartedSpaceValue

/-- A compact connected abelian Lie group is a product of as many circles as
its real dimension. The exponential presents the group as the smooth quotient
of its identity tangent space by a full period lattice. -/
def compactAbelianType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T],
    ∃ f : Multiplicative E →* T,
      (∀ X : TangentSpace 𝓘(ℝ, E) (1 : T),
        f (Multiplicative.ofAdd (show E from X)) = Exponential.expValue X) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f ∧ Surjective f ∧ DiscreteTopology f.ker ∧
      (∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
        Submodule.span ℤ (Set.range b) = f.ker.toAddSubgroup'.toIntSubmodule) ∧
      (let Q := Multiplicative E ⧸ f.ker
       let p : Multiplicative E →* Q := QuotientGroup.mk' f.ker
       ∃ (B : Submodule ℝ E) (c : ChartedSpace B Q),
         letI := c
         ∃ (_ : LieGroup 𝓘(ℝ, B) ∞ Q),
           IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ p ∧
           ∃ e : Diffeomorph 𝓘(ℝ, B) 𝓘(ℝ, E) Q T ∞,
             (∀ x, e (p x) = f x) ∧ (∀ x y, e (x * y) = e x * e y)) ∧
      ∃ d : Diffeomorph 𝓘(ℝ, E) (ModelWithCorners.pi (fun _ : Fin (finrank ℝ E) => 𝓡 1))
          T (Fin (finrank ℝ E) → Circle) ∞,
        ∀ x y, d (x * y) = d x * d y

end Specs.GeoEleven.CompactAbelian
