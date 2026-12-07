import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Specs.SchemeFoundations.MovingProjectionSampleMultiplicity

open _root_.SchemeFoundations.ChowCycleSpecs

/-- A finite flat projection with an étale neighborhood and no other point
of the specified integral subscheme above each sample. The fibre product
with the scheme-theoretic image agrees locally with that subscheme at the
samples and has its fundamental cycle with coefficient one, plus an
effective residual cycle disjoint from the samples. -/
def sampleMultiplicityType : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (d : ℕ)
    {X Y Z : Scheme.{u}} [IsIntegral Z]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (π : X ⟶ Y) [IsFinite π] [Flat π]
    (z : Z ⟶ X) [IsClosedImmersion z],
    topologicalKrullDim Z = (d : WithBot ℕ∞) →
    ∀ (S : Finset X), S.Nonempty →
    (∀ x ∈ S, IsClosed ({x} : Set X) ∧ x ∈ Set.range z ∧
      (∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ π)) ∧
      ∀ s : Z, π (z s) = π x → z s = x) →
    ∀ {F : Scheme.{u}} (f : F ⟶ X) [IsClosedImmersion f]
      (g : F ⟶ (z ≫ π).image), IsPullback f g π (z ≫ π).imageι →
    letI : IsNoetherian X := by
      have := LocallyOfFiniteType.isLocallyNoetherian (π ≫ p)
      have := QuasiCompact.compactSpace_of_compactSpace (π ≫ p)
      constructor
    IsIntegral (z ≫ π).image ∧ topologicalKrullDim (z ≫ π).image = (d : WithBot ℕ∞) ∧
    (∃ j : Z ⟶ F, j ≫ f = z ∧ j ≫ g = (z ≫ π).toImage ∧
      ∀ x ∈ S, ∃ U : X.Opens, x ∈ U ∧ IsIso (j ∣_ (f ⁻¹ᵁ U))) ∧
    (∀ y ∈ genericPointsIn (Set.range f), HasDimension (pointDim y) d) ∧
    z (genericPoint Z) ∈ genericPointsIn (Set.range f) ∧
    Module.length (X.presheaf.stalk (z (genericPoint Z)))
      (ModuleStalk (closedModule f) (z (genericPoint Z))) = 1 ∧
    ∃ r : Cycles X d, closedCycle d f = closedCycle d z + r ∧
      ∀ y ∈ r.support, 0 < r y ∧ y.1 ≠ z (genericPoint Z) ∧
        closure ({y.1} : Set X) ⊆ Set.range f ∧
        ∀ x ∈ S, x ∉ closure ({y.1} : Set X)

end Specs.SchemeFoundations.MovingProjectionSampleMultiplicity
