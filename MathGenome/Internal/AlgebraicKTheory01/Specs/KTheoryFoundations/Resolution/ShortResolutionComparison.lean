import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKSpace

/-! The short-resolution comparison for a full subcategory with inherited conflations. -/

open CategoryTheory CategoryTheory.Limits

namespace KTheoryFoundations.Specs.D02Short

universe u v

variable {P H : Type u} [Category.{v} P] [Preadditive P] [HasFiniteBiproducts P]
  [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]

/-- Membership in a full subcategory, expressed independently of its object labels. -/
def InImage (F : P ⥤ H) (X : H) : Prop :=
  ∃ Y : P, Nonempty (F.obj Y ≅ X)

/-- The exact structure of the subcategory is the restriction of the ambient one. -/
def ReflectsConflations {A : ExactStructureData P} {B : ExactStructureData H}
    {F : P ⥤ H} (hF : C01.isExactFunctorValue A B F) : Prop :=
  letI : F.Additive := hF.choose
  ∀ S : ShortComplex P, B.IsConflation (S.map F) → A.IsConflation S

/-- An admissible subobject of an object of the subcategory belongs to it. -/
def ClosedUnderAdmissibleSubobjects (B : ExactStructureData H) (F : P ⥤ H) : Prop :=
  ∀ ⦃X Y : H⦄ (i : X ⟶ Y), InImage F Y → C01.admissibleMonoValue B i → InImage F X

/-- A conflation with both end terms in the subcategory has middle term in it. -/
def ClosedUnderExtensions (B : ExactStructureData H) (F : P ⥤ H) : Prop :=
  ∀ S : ShortComplex H, B.IsConflation S →
    InImage F S.X₁ → InImage F S.X₃ → InImage F S.X₂

/-- Each object has a length-at-most-one admissibly exact resolution in the subcategory. -/
def HasShortResolutions (B : ExactStructureData H) (F : P ⥤ H) : Prop :=
  ∀ M : H, ∃ (P₁ P₀ : H) (i : P₁ ⟶ P₀) (p : P₀ ⟶ M) (w : i ≫ p = 0),
    InImage F P₁ ∧ InImage F P₀ ∧ B.IsConflation (ShortComplex.mk i p w)

/-- The comparison is induced by the given exact inclusion on the Q-model
and its based loop space. -/
def ShortResolutionComparison : Prop :=
  ∀ {P H : Type u} [Category.{v} P] [Preadditive P] [HasFiniteBiproducts P]
    [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    {A : ExactStructureData P} {B : ExactStructureData H} {F : P ⥤ H}
    [F.Full] [F.Faithful] (hF : C01.isExactFunctorValue A B F),
    ReflectsConflations hF →
    ClosedUnderExtensions B F →
    ClosedUnderAdmissibleSubobjects B F →
    HasShortResolutions B F →
    ∃ maps : C04.ExactMaps hF,
      TopologyModelSpec.IsWeakEquivalence maps.bq.map ∧
      TopologyModelSpec.IsWeakEquivalence maps.space.map

end KTheoryFoundations.Specs.D02Short
