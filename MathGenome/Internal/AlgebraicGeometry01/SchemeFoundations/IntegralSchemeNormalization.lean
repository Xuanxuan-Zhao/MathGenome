import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeNormalization

open AlgebraicGeometry CategoryTheory

namespace SchemeFoundations.IntegralSchemeNormalization

universe u

variable (X : Scheme.{u}) [IsIntegral X]

/-- The canonical map from the spectrum of the function field to the integral scheme. -/
noncomputable abbrev genericPointMorphism : Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

/-- The residue map at the generic point identifies the function field with the residue field. -/
theorem isIso_genericResidue : IsIso (X.residue (genericPoint X)) := by
  let _ : Field (X.presheaf.stalk (genericPoint X)) :=
    inferInstanceAs (Field X.functionField)
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(X.residue (genericPoint X)).hom.injective, X.residue_surjective (genericPoint X)⟩

/-- Under the canonical identification of the two spectra, their maps to the scheme agree. -/
theorem fromSpecResidueField_eq :
    X.fromSpecResidueField (genericPoint X) =
      Spec.map (X.residue (genericPoint X)) ≫ genericPointMorphism X :=
  rfl

/-- The normalization of the integral scheme in its own function field. -/
noncomputable abbrev normalization : Scheme.{u} :=
  (genericPointMorphism X).normalization

/-- The structural morphism from the normalization to the original scheme. -/
noncomputable abbrev fromNormalization : normalization X ⟶ X :=
  (genericPointMorphism X).fromNormalization

end SchemeFoundations.IntegralSchemeNormalization
