import Mathlib.AlgebraicGeometry.Morphisms.Proper
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeMorphisms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u v

namespace SchemeFoundations.ProperMorphismCalculus

variable {X S T P Z : Scheme.{u}}

/-- Universal closedness tests the point map of the projection to every new base. -/
theorem universallyClosed_iff_isClosedMap_afterBaseChange (f : X ⟶ S) :
    UniversallyClosed f ↔
      ∀ {T P : Scheme.{u}} (g : T ⟶ S) (p : P ⟶ X) (q : P ⟶ T),
        IsPullback p q f g → IsClosedMap (q : P → T) := by
  rw [universallyClosed_eq]
  constructor
  · intro hf T P g p q sq
    exact hf p g q sq.flip
  · intro hf P T p g q sq
    exact hf g p q sq.flip

/-- Properness is separatedness, finite type, and universal closedness. -/
theorem isProper_iff_separated_finiteType_universallyClosed (f : X ⟶ S) :
    IsProper f ↔ IsSeparated f ∧ IsOfFiniteType f ∧ UniversallyClosed f := by
  rw [isProper_iff]
  constructor
  · rintro ⟨hSeparated, hClosed, hLocallyFiniteType⟩
    let _ : UniversallyClosed f := hClosed
    exact ⟨hSeparated, ⟨hLocallyFiniteType, inferInstance⟩, hClosed⟩
  · rintro ⟨hSeparated, hFiniteType, hClosed⟩
    exact ⟨hSeparated, hClosed, hFiniteType.1⟩

theorem universallyClosed_iff_on_openCover (f : X ⟶ S) {I : Type v}
    (U : I → S.Opens) (hU : iSup U = ⊤) :
    UniversallyClosed f ↔ ∀ i, UniversallyClosed (f ∣_ U i) :=
  IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @UniversallyClosed) U hU

theorem isProper_iff_on_openCover (f : X ⟶ S) {I : Type v}
    (U : I → S.Opens) (hU : iSup U = ⊤) :
    IsProper f ↔ ∀ i, IsProper (f ∣_ U i) :=
  IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsProper) U hU

theorem universallyClosed_baseChange {f : X ⟶ S} {g : T ⟶ S}
    {p : P ⟶ X} {q : P ⟶ T} (sq : IsPullback p q f g) (hf : UniversallyClosed f) :
    UniversallyClosed q :=
  MorphismProperty.of_isPullback (P := @UniversallyClosed) sq hf

theorem isProper_baseChange {f : X ⟶ S} {g : T ⟶ S}
    {p : P ⟶ X} {q : P ⟶ T} (sq : IsPullback p q f g) (hf : IsProper f) :
    IsProper q :=
  MorphismProperty.of_isPullback (P := @IsProper) sq hf

theorem universallyClosed_comp (f : X ⟶ S) (g : S ⟶ Z)
    (hf : UniversallyClosed f) (hg : UniversallyClosed g) : UniversallyClosed (f ≫ g) :=
  MorphismProperty.comp_mem @UniversallyClosed f g hf hg

theorem isProper_comp (f : X ⟶ S) (g : S ⟶ Z)
    (hf : IsProper f) (hg : IsProper g) : IsProper (f ≫ g) :=
  MorphismProperty.comp_mem @IsProper f g hf hg

end SchemeFoundations.ProperMorphismCalculus
