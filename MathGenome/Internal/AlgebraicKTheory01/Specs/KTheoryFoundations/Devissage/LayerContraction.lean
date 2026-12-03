import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Realization
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Subobject.Limits

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject Topology

universe u v

namespace KTheoryFoundations.Devissage

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A B : Type u} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]

/-- Membership in the essential image of the inclusion. -/
def InImage (F : A ⥤ B) (X : B) : Prop :=
  ∃ T : A, Nonempty (F.obj T ≅ X)

/-- Closure of the abelian subcategory under subobjects and quotients in the ambient category. -/
def ClosedUnderSubquotients (F : A ⥤ B) : Prop :=
  (∀ ⦃X Y : B⦄ (i : X ⟶ Y) [Mono i], InImage F Y → InImage F X) ∧
  (∀ ⦃X Y : B⦄ (p : X ⟶ Y) [Epi p], InImage F X → InImage F Y)

/-- The quotient of two nested subobjects of the same object. -/
def layerQuotient {M : B} {L U : Subobject M} (h : L ≤ U) : B :=
  cokernel (Subobject.ofLE L U h)

/-- Layers of a subobject, expressed as subobjects of the common ambient object.
The order reverses the lower subobject and preserves the order of the upper one. -/
def BoundedLayer (F : A ⥤ B) {M : B} (V : Subobject M) :=
  {p : (Subobject M)ᵒᵈ × Subobject M //
    ∃ h : OrderDual.ofDual p.1 ≤ p.2, p.2 ≤ V ∧ InImage F (layerQuotient h)}
  deriving PartialOrder

abbrev Layer (F : A ⥤ B) (M : B) := BoundedLayer F (⊤ : Subobject M)

namespace BoundedLayer

variable {F : A ⥤ B} {M : B} {V W : Subobject M}

def lower (x : BoundedLayer F V) : Subobject M := OrderDual.ofDual x.val.1
def upper (x : BoundedLayer F V) : Subobject M := x.val.2
omit [Abelian A] in
theorem lower_le_upper (x : BoundedLayer F V) : x.lower ≤ x.upper := x.property.choose
omit [Abelian A] in
theorem upper_le_bound (x : BoundedLayer F V) : x.upper ≤ V := x.property.choose_spec.1
omit [Abelian A] in
theorem quotient_mem (x : BoundedLayer F V) : InImage F (layerQuotient x.lower_le_upper) :=
  x.property.choose_spec.2

def mk (L U : Subobject M) (h : L ≤ U) (hU : U ≤ V)
    (hq : InImage F (layerQuotient h)) : BoundedLayer F V :=
  ⟨(OrderDual.toDual L, U), h, hU, hq⟩

/-- The inclusion of the layers in a smaller subobject. -/
def inclusion (h : W ≤ V) : BoundedLayer F W →o BoundedLayer F V where
  toFun x := mk x.lower x.upper x.lower_le_upper (x.upper_le_bound.trans h) x.quotient_mem
  monotone' := fun _ _ hab => hab

end BoundedLayer

/-- Finite filtrations from zero by successive quotients in the subcategory. -/
inductive FilteredBy (F : A ⥤ B) (M : B) : Subobject M → Prop
  | zero : FilteredBy F M ⊥
  | step {W V : Subobject M} (h : W ≤ V) :
      FilteredBy F M W → InImage F (layerQuotient h) → FilteredBy F M V

/-- The standard exact structure of an abelian category. -/
def IsAbelianExactStructure {C : Type u} [Category.{v} C] [Abelian C]
    (S : ExactStructureData C) : Prop :=
  ∀ T : ShortComplex C, S.IsConflation T ↔ T.ShortExact

namespace LayerSpec

open Specs.C03 TopologyModelSpec

attribute [local instance] categoryValue

private abbrev LiftLayers (F : A ⥤ B) {M : B} (V : Subobject M) :=
  ULiftHom.{max u v} (BoundedLayer F V)

/-- The comma category of the actual induced Quillen functor is equivalent to the
layer poset. The image of a span has upper subobject its right leg and lower
subobject the composite of the kernel of its left leg with its right leg. -/
def CommaEquivalence : Prop :=
  ∀ {A B : Type u} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]
    {S : ExactStructureData A} {T : ExactStructureData B}
    (_ : IsAbelianExactStructure S) (_ : IsAbelianExactStructure T)
    {F : A ⥤ B} [F.Full] [F.Faithful] (_ : ClosedUnderSubquotients F)
    (hF : Specs.C01.isExactFunctorValue S T F)
    (QF : QuillenObject S ⥤ QuillenObject T) (_ : IsInduced hF QF) (M : B),
    ∃ e : CostructuredArrow QF (⟨M⟩ : QuillenObject T) ≌ LiftLayers F (⊤ : Subobject M),
      ∀ (X : CostructuredArrow QF (⟨M⟩ : QuillenObject T))
        (s : AdmissibleSpan T (QF.obj X.left).obj M) [Mono s.r],
        X.hom = classOfSpanValue s →
        (e.functor.obj X).objDown.lower = Subobject.mk (kernel.ι s.l ≫ s.r) ∧
        (e.functor.obj X).objDown.upper = Subobject.mk s.r

/-- Intersection with the smaller subobject is a homotopy inverse to the
inclusion on realized layer posets. -/
def IntersectionHomotopyInverse : Prop :=
  ∀ {A B : Type u} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]
    {F : A ⥤ B} [F.Full] [F.Faithful] [F.Additive]
    (_ : ClosedUnderSubquotients F) {M : B} {W V : Subobject M} (h : W ≤ V),
    InImage F (layerQuotient h) →
    ∃ r : BoundedLayer F V →o BoundedLayer F W,
      (∀ x, (r x).lower = x.lower ⊓ W ∧ (r x).upper = x.upper ⊓ W) ∧
      (classifyingSpace.map (r.monotone.functor).toCatHom).hom.comp
          (classifyingSpace.map ((BoundedLayer.inclusion (F := F) h).monotone.functor).toCatHom).hom =
        ContinuousMap.id _ ∧
      ((classifyingSpace.map ((BoundedLayer.inclusion (F := F) h).monotone.functor).toCatHom).hom.comp
          (classifyingSpace.map (r.monotone.functor).toCatHom).hom).Homotopic
        (ContinuousMap.id _)

/-- The comma space at any finitely filtered object is contractible. -/
def CommaContraction : Prop :=
  ∀ {A B : Type u} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]
    {S : ExactStructureData A} {T : ExactStructureData B}
    (_ : IsAbelianExactStructure S) (_ : IsAbelianExactStructure T)
    {F : A ⥤ B} [F.Full] [F.Faithful] (_ : ClosedUnderSubquotients F)
    (hF : Specs.C01.isExactFunctorValue S T F)
    (QF : QuillenObject S ⥤ QuillenObject T) (_ : IsInduced hF QF) (M : B),
    FilteredBy F M ⊤ →
    ∃ x : classifyingSpace.obj (Cat.of (CostructuredArrow QF (⟨M⟩ : QuillenObject T))),
      (ContinuousMap.id _).Homotopic (ContinuousMap.const _ x)

end LayerSpec
end
end KTheoryFoundations.Devissage
