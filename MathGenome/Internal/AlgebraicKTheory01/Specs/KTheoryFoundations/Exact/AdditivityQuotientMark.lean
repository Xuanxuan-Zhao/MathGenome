import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.AdditivitySourceMark

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations

namespace QuotientMarkData

attribute [local instance] Specs.C03.categoryValue

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructureData E} [HasFiniteBiproducts (ExtensionCategoryData.Extensions A)]
  {T : ExactStructureData (ExtensionCategoryData.Extensions A)}

/-- The second mark is represented by an inflation, with identity left leg. -/
def MonoQuotient {Qs Qq : QuillenObject T ⥤ QuillenObject A} {M N : E}
    (X : SourceMarkData.Normalized Qs Qq M N) : Prop :=
  ∃ (i : (Qq.obj X.obj.left).obj ⟶ N) (hi : Specs.C03.inflations A i),
    X.obj.hom.2 = Specs.C03.classOfSpanValue
      (X := Qq.obj X.obj.left) (Y := (⟨N⟩ : QuillenObject A))
      ⟨_, 𝟙 _, i, A.admissibleEpi_id _, hi⟩

/-- Extensions with normalized source mark and normalized quotient mark. -/
abbrev Normalized (Qs Qq : QuillenObject T ⥤ QuillenObject A) (M N : E) :=
  ObjectProperty.FullSubcategory (MonoQuotient (Qs := Qs) (Qq := Qq) (M := M) (N := N))

noncomputable abbrev inclusion (Qs Qq : QuillenObject T ⥤ QuillenObject A) (M N : E) :
    Normalized Qs Qq M N ⥤ SourceMarkData.Normalized Qs Qq M N :=
  ObjectProperty.ι MonoQuotient

end QuotientMarkData

namespace Specs.C05QuotientMark

open ExtensionCategoryData QuotientMarkData

attribute [local instance] C03.categoryValue

set_option linter.checkUnivs false

def MonoQuotientType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)}
    {Qs Qq : QuillenObject T ⥤ QuillenObject A} {M N : E},
    SourceMarkData.Normalized Qs Qq M N → Prop

def monoQuotientValue : MonoQuotientType := @MonoQuotient

def normalizedValue : C05SourceMark.MarkedType :=
  fun Qs Qq M N => Normalized Qs Qq M N

def QuotientReflection : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)}
    (_ : ∀ S, T.IsConflation S ↔ termwise A S)
    {hs : C01.isExactFunctorValue T A (source A)}
    {hq : C01.isExactFunctorValue T A (quotient A)}
    {Qs Qq : QuillenObject T ⥤ QuillenObject A},
    C03.IsInduced hs Qs → C03.IsInduced hq Qq → ∀ M N : E,
    ∃ L : SourceMarkData.Normalized Qs Qq M N ⥤ Normalized Qs Qq M N,
      Nonempty (L ⊣ inclusion Qs Qq M N)

def ZeroExtensionInitial : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)}
    (_ : ∀ S, T.IsConflation S ↔ termwise A S)
    {hs : C01.isExactFunctorValue T A (source A)}
    {hq : C01.isExactFunctorValue T A (quotient A)}
    {Qs Qq : QuillenObject T ⥤ QuillenObject A},
    C03.IsInduced hs Qs → C03.IsInduced hq Qq → ∀ M N : E,
    ∃ Z : Normalized Qs Qq M N, IsZero Z.obj.obj.left.obj ∧ Nonempty (IsInitial Z)

def QuotientNerveEquivalence : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)}
    (_ : ∀ S, T.IsConflation S ↔ termwise A S)
    {hs : C01.isExactFunctorValue T A (source A)}
    {hq : C01.isExactFunctorValue T A (quotient A)}
    {Qs Qq : QuillenObject T ⥤ QuillenObject A},
    C03.IsInduced hs Qs → C03.IsInduced hq Qq → ∀ M N : E,
    ∃ L : SourceMarkData.Normalized Qs Qq M N ⥤ Normalized Qs Qq M N,
      Nonempty (SSet.Homotopy (𝟙 _) (nerveMap L ≫ nerveMap (inclusion Qs Qq M N))) ∧
      Nonempty (SSet.Homotopy (nerveMap (inclusion Qs Qq M N) ≫ nerveMap L) (𝟙 _))

end Specs.C05QuotientMark
end KTheoryFoundations
