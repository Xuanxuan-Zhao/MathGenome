import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.IntervalNerve
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.SConstruction
import Mathlib.CategoryTheory.Core

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v u' v'

namespace KTheoryFoundations.Specs.C09Flags

open _root_.KTheoryFoundations.Waldhausen (WaldhausenStructure)
open _root_.KTheoryFoundations.Waldhausen.SConstructionSpec
open IntervalNerveSpec

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

attribute [local instance] C03.categoryValue

/-- The Waldhausen structure used in the comparison with the exact category. -/
def Models (A : ExactStructureData E) (W : WaldhausenStructure E) : Prop :=
  W.zero = C01.zeroObjectValue A ∧
    W.cofibrations = C03.inflations A ∧
    W.weakEquivalences = MorphismProperty.isomorphisms E

def WaldhausenModel : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), ∃ W : WaldhausenStructure E, Models A W

/-- Strings of Quillen arrows and natural isomorphisms. -/
abbrev Strings (A : ExactStructureData E) (n : SimplexCategory) :=
  Core (Fin (n.len + 1) ⥤ QuillenObject A)

/-- An ordinal operator precomposes the whole string, including its natural isomorphisms. -/
def restrictStrings (A : ExactStructureData E) {m n : SimplexCategory} (f : m ⟶ n) :
    Strings A n ⥤ Strings A m :=
  ((Functor.whiskeringLeft _ _ _).obj f.toOrderHom.toFunctor).core

/-- The simplicial category of strings of Quillen arrows. -/
def simplicialStrings (A : ExactStructureData E) : SimplicialObject Cat.{max u v, max u v} where
  obj n := Cat.of (Strings A n.unop)
  map f := (restrictStrings A f.unop).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nested quotients are the entries at the paired ends of the subdivided ordinal. -/
abbrev pairedEntry (n : SimplexCategory) (i : Fin (n.len + 1)) : Ar (doubled n).len :=
  interval (leftEnd n i) (rightEnd n i) (leftEnd_le_rightEnd n i i)

/-- For nested pairs i ≤ j, the middle term keeps the larger interval's left end
and the smaller interval's right end. -/
abbrev spanEntry (n : SimplexCategory) (i j : Fin (n.len + 1)) : Ar (doubled n).len :=
  interval (leftEnd n j) (rightEnd n i) (leftEnd_le_rightEnd n j i)

abbrev spanLeft {n : SimplexCategory} {i j : Fin (n.len + 1)} (h : i ≤ j) :
    spanEntry n i j ⟶ pairedEntry n i :=
  homOfLE ⟨leftEnd_antitone n h, le_rfl⟩

abbrev spanRight {n : SimplexCategory} {i j : Fin (n.len + 1)} (h : i ≤ j) :
    spanEntry n i j ⟶ pairedEntry n j :=
  homOfLE ⟨le_rfl, rightEnd_monotone n h⟩

/-- The comparison on all objects, arrows and isomorphisms, including composites
and identities in the string. HEq allows the prescribed object equalities to
be expressed without selecting transports. -/
def IsDegreeComparison {A : ExactStructureData E} {W : WaldhausenStructure E}
    {n : SimplexCategory} (T : wS W (doubled n).len ⥤ Strings A n) : Prop :=
  (∀ X i, ((T.obj X).of.obj i).obj = X.obj.obj.obj (pairedEntry n i)) ∧
  (∀ X i j (h : i ≤ j),
    ∃ (hl : C03.deflations A (X.obj.obj.map (spanLeft h)))
      (hr : C03.inflations A (X.obj.obj.map (spanRight h))),
      HEq ((T.obj X).of.map (homOfLE h))
        (C03.classOfSpanValue (X := ⟨X.obj.obj.obj (pairedEntry n i)⟩)
          (Y := ⟨X.obj.obj.obj (pairedEntry n j)⟩)
          ⟨X.obj.obj.obj (spanEntry n i j), X.obj.obj.map (spanLeft h),
            X.obj.obj.map (spanRight h), hl, hr⟩)) ∧
  (∀ {X Y : wS W (doubled n).len} (f : X ⟶ Y) i, ∃ (e :
      X.obj.obj.obj (pairedEntry n i) ≅ Y.obj.obj.obj (pairedEntry n i)),
      e.hom = f.hom.hom.app (pairedEntry n i) ∧
      HEq ((T.map f).iso.hom.app i)
        (C03.classOfSpanValue (X := ⟨X.obj.obj.obj (pairedEntry n i)⟩)
          (Y := ⟨Y.obj.obj.obj (pairedEntry n i)⟩) (C03.isoSpanValue A e)))

/-- The comparison as a simplicial family, allowing different hom universes on
the two sides. For small categories the restriction equations are the
naturality equations of a transformation of simplicial categories. -/
structure Comparison (A : ExactStructureData E) (W : WaldhausenStructure E) where
  degree (n : SimplexCategory) : wS W (doubled n).len ⥤ Strings A n
  formula (n : SimplexCategory) : IsDegreeComparison (degree n)
  restrict {m n : SimplexCategory} (f : m ⟶ n) :
    restrictWeak W (pairedOrdinal.map f) ⋙ degree m = degree n ⋙ restrictStrings A f

/-- Assemble the comparison as a map of simplicial categories when objects and
morphisms lie in a common universe. -/
def Comparison.simplicialMap {C : Type u} [Category.{u} C] [Preadditive C]
    [HasFiniteBiproducts C] {A : ExactStructureData C} {W : WaldhausenStructure C}
    (T : Comparison A W) : pairedOrdinal.op ⋙ simplicialWeakS W ⟶ simplicialStrings A where
  app n := (T.degree n.unop).toCatHom
  naturality := by
    intro m n f
    exact congrArg Functor.toCatHom (T.restrict f.unop)

/-- The degree comparisons form a simplicial map whose components are equivalences. -/
def FlagComparison : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (W : WaldhausenStructure E), Models A W →
    ∃ T : Comparison A W, ∀ n, (T.degree n).IsEquivalence

/-- Postcomposition on strings, for a functor between the Quillen categories. -/
def mapStrings {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    {A : ExactStructureData E} {B : ExactStructureData D}
    (QF : QuillenObject A ⥤ QuillenObject B) (n : SimplexCategory) :
    Strings A n ⥤ Strings B n :=
  ((Functor.whiskeringRight _ _ _).obj QF).core

/-- Exact functors commute with the comparison by the canonical isomorphism on
each paired quotient. Normalization transports every zero entry to the chosen
zero of the target, as required by the shared literal-zero S-model. -/
def ExactNaturality : Prop :=
  ∀ {E : Type u} {D : Type u'} [Category.{v} E] [Category.{v'} D] [Preadditive E] [Preadditive D]
    [HasFiniteBiproducts E] [HasFiniteBiproducts D]
    {A : ExactStructureData E} {B : ExactStructureData D}
    {W : WaldhausenStructure E} {V : WaldhausenStructure D},
    Models A W → Models B V →
    ∀ {F : E ⥤ D} (hF : C01.isExactFunctorValue A B F)
      (T : Comparison A W) (U : Comparison B V),
      ∃ (QF : QuillenObject A ⥤ QuillenObject B), C03.IsInduced hF QF ∧
        ∃ (h : Specs.KTheoryFoundations.Waldhausen.isExact W V (F ⋙ normalizeZeros V))
          (h0 : (F ⋙ normalizeZeros V).obj W.zero = V.zero),
          ∃ η : ∀ n : SimplexCategory, T.degree n ⋙ mapStrings QF n ≅
                mapWeakSStrict W V (F ⋙ normalizeZeros V) h h0 (doubled n).len ⋙ U.degree n,
            (∀ (n : SimplexCategory) X i, HEq (((η n).hom.app X).iso.hom.app i)
                (C03.classOfSpanValue
                  (X := ⟨F.obj (X.obj.obj.obj (pairedEntry n i))⟩)
                  (Y := ⟨normalizedObj V (F.obj (X.obj.obj.obj (pairedEntry n i)))⟩)
                  (C03.isoSpanValue B (normalizationIso V _)))) ∧
            ∀ {m n : SimplexCategory} (f : m ⟶ n) X i,
              HEq (((η m).hom.app ((restrictWeak W (pairedOrdinal.map f)).obj X)).iso.hom.app i)
                (((η n).hom.app X).iso.hom.app (f.toOrderHom i))

end KTheoryFoundations.Specs.C09Flags
