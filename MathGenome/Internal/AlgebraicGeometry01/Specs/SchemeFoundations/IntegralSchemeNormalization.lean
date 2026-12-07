import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.ResidueField

open AlgebraicGeometry CategoryTheory

namespace Specs.SchemeFoundations.IntegralSchemeNormalization

universe u

abbrev GenericPointMorphismType :=
  (X : Scheme.{u}) → [IsIntegral X] → Spec X.functionField ⟶ X

/-- The generic point map from the spectrum of the generic stalk. -/
noncomputable abbrev genericPointMorphism : GenericPointMorphismType.{u} :=
  fun X ↦ X.fromSpecStalk (genericPoint X)

abbrev NormalizationType := (X : Scheme.{u}) → [IsIntegral X] → Scheme.{u}

/-- The normalization of an integral scheme in its own function field. -/
noncomputable abbrev normalization : NormalizationType.{u} :=
  fun X ↦ (genericPointMorphism X).normalization

abbrev FromNormalizationType :=
  (X : Scheme.{u}) → [IsIntegral X] → normalization X ⟶ X

/-- The structure morphism of the normalization. -/
noncomputable abbrev fromNormalization : FromNormalizationType.{u} :=
  fun X ↦ (genericPointMorphism X).fromNormalization

/-- The generic stalk is canonically identified with its residue field by the residue map. -/
def IsIsoGenericResidue : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X], IsIso (X.residue (genericPoint X))

/-- The identification over X of the function field spectrum and the generic residue spectrum. -/
def FromSpecResidueFieldEq : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X],
    X.fromSpecResidueField (genericPoint X) =
      Spec.map (X.residue (genericPoint X)) ≫ genericPointMorphism X

end Specs.SchemeFoundations.IntegralSchemeNormalization
