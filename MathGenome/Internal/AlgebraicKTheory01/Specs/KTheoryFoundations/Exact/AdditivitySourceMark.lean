import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExtensionCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenCategory
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations

namespace SourceMarkData

attribute [local instance] Specs.C03.categoryValue

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructureData E} [HasFiniteBiproducts (ExtensionCategoryData.Extensions A)]
  {T : ExactStructureData (ExtensionCategoryData.Extensions A)}

/-- The comma category of extensions with a pair of arrows to the specified marks. -/
abbrev Marked (Qs Qq : QuillenObject T ⥤ QuillenObject A) (M N : E) :=
  CostructuredArrow (Qs.prod' Qq) ((⟨M⟩, ⟨N⟩) : QuillenObject A × QuillenObject A)

/-- The first mark is represented by a span whose right leg is the identity. -/
def FullSource {Qs Qq : QuillenObject T ⥤ QuillenObject A} {M N : E}
    (X : Marked Qs Qq M N) : Prop :=
  ∃ (p : M ⟶ (Qs.obj X.left).obj) (hp : Specs.C03.deflations A p),
    X.hom.1 = Specs.C03.classOfSpanValue
      (X := Qs.obj X.left) (Y := (⟨M⟩ : QuillenObject A))
      ⟨M, p, 𝟙 M, hp, A.admissibleMono_id M⟩

/-- The full subcategory with normalized first mark. -/
abbrev Normalized (Qs Qq : QuillenObject T ⥤ QuillenObject A) (M N : E) :=
  ObjectProperty.FullSubcategory (FullSource (Qs := Qs) (Qq := Qq) (M := M) (N := N))

noncomputable abbrev inclusion (Qs Qq : QuillenObject T ⥤ QuillenObject A) (M N : E) :
    Normalized Qs Qq M N ⥤ Marked Qs Qq M N :=
  ObjectProperty.ι FullSource

end SourceMarkData

namespace Specs.C05SourceMark

open ExtensionCategoryData SourceMarkData

attribute [local instance] C03.categoryValue

set_option linter.checkUnivs false
def MarkedType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)},
    (QuillenObject T ⥤ QuillenObject A) → (QuillenObject T ⥤ QuillenObject A) → E → E →
      Type (max u v)

def markedValue : MarkedType := fun Qs Qq M N => Marked Qs Qq M N

def normalizedValue : MarkedType := fun Qs Qq M N => Normalized Qs Qq M N

/-- This is stated for the specified termwise structure and its induced endpoint
functors, independently of the choices of their implementations. -/
def SourceReflection : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)}
    (_ : ∀ S, T.IsConflation S ↔ termwise A S)
    {hs : C01.isExactFunctorValue T A (source A)}
    {hq : C01.isExactFunctorValue T A (quotient A)}
    {Qs Qq : QuillenObject T ⥤ QuillenObject A},
    C03.IsInduced hs Qs → C03.IsInduced hq Qq → ∀ M N : E,
    ∃ L : Marked Qs Qq M N ⥤ Normalized Qs Qq M N,
      Nonempty (L ⊣ inclusion Qs Qq M N)

def SourceNerveEquivalence : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)}
    (_ : ∀ S, T.IsConflation S ↔ termwise A S)
    {hs : C01.isExactFunctorValue T A (source A)}
    {hq : C01.isExactFunctorValue T A (quotient A)}
    {Qs Qq : QuillenObject T ⥤ QuillenObject A},
    C03.IsInduced hs Qs → C03.IsInduced hq Qq → ∀ M N : E,
    ∃ L : Marked Qs Qq M N ⥤ Normalized Qs Qq M N,
      Nonempty (SSet.Homotopy (𝟙 _) (nerveMap L ≫ nerveMap (inclusion Qs Qq M N))) ∧
      Nonempty (SSet.Homotopy (nerveMap (inclusion Qs Qq M N) ≫ nerveMap L) (𝟙 _))

end Specs.C05SourceMark
end KTheoryFoundations
