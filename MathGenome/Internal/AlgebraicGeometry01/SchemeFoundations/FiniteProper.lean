import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteMorphisms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperMorphismCalculus

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemeFoundations.FiniteProper

/-- A finite morphism is separated and of finite type, and integrality makes it
universally closed. -/
theorem isProper_of_isFinite {X S : Scheme.{u}} (f : X ⟶ S) (hf : IsFinite f) :
    IsProper f := by
  obtain ⟨hIntegral, hLocallyFiniteType⟩ :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType f).mp hf
  clear hf
  let _ : IsIntegralHom f := hIntegral
  have hUniversallyClosed : UniversallyClosed f := inferInstance
  exact (ProperMorphismCalculus.isProper_iff_separated_finiteType_universallyClosed f).mpr
    ⟨IsSeparated.of_isAffineHom f, ⟨hLocallyFiniteType, inferInstance⟩, hUniversallyClosed⟩

/-- A closed immersion is proper since its affine coordinate algebras are quotients. -/
theorem isProper_of_isClosedImmersion {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : IsClosedImmersion f) : IsProper f := by
  obtain ⟨hAffine, hSurjective⟩ := isClosedImmersion_iff_isAffineHom.mp hf
  apply isProper_of_isFinite f
  refine (FiniteMorphisms.isFinite_iff_affine_and_moduleFinite f).mpr ⟨hAffine, ?_⟩
  intro U hU
  exact RingHom.Finite.of_surjective (f.app U).hom (hSurjective U hU)

end SchemeFoundations.FiniteProper
