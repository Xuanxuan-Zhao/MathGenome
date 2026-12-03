import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExactStructure
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace KTheoryFoundations.Specs.C01

/-- Every split short complex is a conflation in any exact structure. -/
def SplitIsConflation : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) {S : ShortComplex E},
    Nonempty S.Splitting → A.IsConflation S

/-- Exact functors carry admissible first and second legs to admissible legs. -/
def MapAdmissibleMono : Prop :=
  ∀ {E : Type u} {D : Type u'} [Category.{v} E] [Category.{v'} D]
    [Preadditive E] [Preadditive D] [HasFiniteBiproducts E] [HasFiniteBiproducts D]
    {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D},
    isExactFunctorValue A B F → ∀ {X Y : E} {i : X ⟶ Y},
    admissibleMonoValue A i → admissibleMonoValue B (F.map i)

/-- Exact functors carry admissible second legs to admissible second legs. -/
def MapAdmissibleEpi : Prop :=
  ∀ {E : Type u} {D : Type u'} [Category.{v} E] [Category.{v'} D]
    [Preadditive E] [Preadditive D] [HasFiniteBiproducts E] [HasFiniteBiproducts D]
    {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D},
    isExactFunctorValue A B F → ∀ {X Y : E} {p : X ⟶ Y},
    admissibleEpiValue A p → admissibleEpiValue B (F.map p)

/-- An exact functor preserves every pushout along an admissible monomorphism. -/
def MapAdmissiblePushout : Prop :=
  ∀ {E : Type u} {D : Type u'} [Category.{v} E] [Category.{v'} D]
    [Preadditive E] [Preadditive D] [HasFiniteBiproducts E] [HasFiniteBiproducts D]
    {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D},
    isExactFunctorValue A B F → ∀ {X Y X' P : E}
    {i : X ⟶ Y} {f : X ⟶ X'} {j : Y ⟶ P} {i' : X' ⟶ P},
    admissibleMonoValue A i → IsPushout i f j i' →
    IsPushout (F.map i) (F.map f) (F.map j) (F.map i')

/-- An exact functor preserves every pullback along an admissible epimorphism. -/
def MapAdmissiblePullback : Prop :=
  ∀ {E : Type u} {D : Type u'} [Category.{v} E] [Category.{v'} D]
    [Preadditive E] [Preadditive D] [HasFiniteBiproducts E] [HasFiniteBiproducts D]
    {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D},
    isExactFunctorValue A B F → ∀ {Y Z Z' P : E}
    {p : Y ⟶ Z} {f : Z' ⟶ Z} {q : P ⟶ Y} {p' : P ⟶ Z'},
    admissibleEpiValue A p → IsPullback q p' p f →
    IsPullback (F.map q) (F.map p') (F.map p) (F.map f)

/-- The split short complexes give an exact structure in any additive category. -/
def SplitExactStructureExists : Prop :=
  ∀ (E : Type u) [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ∃ A : ExactStructureData E, ∀ S : ShortComplex E,
      A.IsConflation S ↔ Nonempty S.Splitting

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The short exact sequences give an exact structure in any abelian category. -/
def AbelianExactStructureExists : Prop :=
  ∀ (E : Type u) [Category.{v} E] [Abelian E],
    ∃ A : ExactStructureData E, ∀ S : ShortComplex E,
      A.IsConflation S ↔ S.ShortExact

end KTheoryFoundations.Specs.C01
