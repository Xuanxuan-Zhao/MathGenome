import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.MarkedQuotientObjects
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.SerreKernelComparison
import Mathlib.CategoryTheory.Filtered.Basic

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

namespace KTheoryFoundations.Specs.D04Transport

open D04Serre (quotient quotientFunctor)
open D04Marked (Usual commaValue markedValue)
open D04EpiKernel (Over)
open TopologyModelSpec (classifyingSpace IsWeakEquivalence)

attribute [local instance] Abelian.hasFiniteBiproducts C03.categoryValue

set_option backward.isDefEq.respectTransparency false

section Lifts

variable {A : Type u} [SmallCategory A] [Abelian A]
variable (P : ObjectProperty A) [P.IsSerreClass]

local notation "s" => quotientFunctor

/-- Lifts of a fixed quotient object with the quotient identification specified. -/
structure Lift (V : quotient P) where
  obj : A
  mark : (s P).obj obj ≅ V

variable {P} {V : quotient P}

/-- A transition respects the chosen identification with the quotient object. -/
def Lift.Hom (X Y : Lift P V) :=
  {f : X.obj ⟶ Y.obj // (s P).map f ≫ Y.mark.hom = X.mark.hom}

instance : SmallCategory (Lift P V) where
  Hom := Lift.Hom
  id X := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.val ≫ g.val, by
    simp only [Functor.map_comp, Category.assoc, g.property, f.property]⟩
  id_comp _ := Subtype.ext (by simp)
  comp_id _ := Subtype.ext (by simp)
  assoc _ _ _ := Subtype.ext (by simp)

theorem Lift.map_isIso {X Y : Lift P V} (f : X ⟶ Y) :
    IsIso ((s P).map f.val) := by
  have hf : (s P).map f.val = X.mark.hom ≫ Y.mark.inv := by
    calc
      _ = ((s P).map f.val ≫ Y.mark.hom) ≫ Y.mark.inv := by simp
      _ = _ := congrArg (· ≫ Y.mark.inv) f.property
  rw [hf]
  infer_instance

/-- The diagram of compatible span categories over the ordinary lifts. -/
noncomputable def liftDiagram (E : ExactStructureData A) : Lift P V ⥤ Cat.{u,u} where
  obj X := Cat.of (Over P X.obj E)
  map f := (D04AllKernel.postcompose E f.val (Lift.map_isIso f)).toCatHom
  map_id X := by
    have hi := Lift.map_isIso (𝟙 X)
    apply Cat.Hom.ext
    change D04AllKernel.postcompose E (𝟙 X.obj) hi = 𝟭 (Over P X.obj E)
    refine Functor.hext ?_ ?_
    · intro Y
      cases Y
      simp [D04AllKernel.postcompose]
    · intro U W f
      refine (Subtype.heq_iff_coe_eq ?_).2 rfl
      intro g
      simp [D04AllKernel.postcompose, D04EpiKernel.Compatible, Category.assoc]
  map_comp {X Y Z} f g := by
    have hf := Lift.map_isIso f
    have hg := Lift.map_isIso g
    have hfg := Lift.map_isIso (f ≫ g)
    apply Cat.Hom.ext
    change D04AllKernel.postcompose E (f.val ≫ g.val) hfg =
      D04AllKernel.postcompose E f.val hf ⋙ D04AllKernel.postcompose E g.val hg
    refine Functor.hext ?_ ?_
    · intro T
      cases T
      simp [D04AllKernel.postcompose, Category.assoc]
    · intro U W f
      refine (Subtype.heq_iff_coe_eq ?_).2 rfl
      intro g
      simp [D04AllKernel.postcompose, D04EpiKernel.Compatible, Category.assoc]

end Lifts

/-- The Q-arrow of the ordinary inclusion of the zero object. -/
noncomputable def zeroInclusion {D : Type u} [SmallCategory D] [Abelian D]
    {E : ExactStructureData D} (hE : Usual E) (V : D) :
    (⟨(0 : D)⟩ : QuillenObject E) ⟶ ⟨V⟩ :=
  C03.classOfSpanValue ⟨0, 𝟙 _, 0, E.admissibleEpi_id _, by
    let i : (0 : D) ⟶ V := 0
    have : Mono i := (isZero_zero D).mono i
    exact ⟨cokernel i, cokernel.π i, cokernel.condition i,
      (hE _).2 (ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
        inferInstance inferInstance)⟩⟩

section

variable {A : Type u} [SmallCategory A] [Abelian A]
  {P : ObjectProperty A} [P.IsSerreClass]
  {EA : ExactStructureData A} {ED : ExactStructureData (quotient P)}

/-- The map from the comma category over `V` to that over zero is induced
by precomposition with the span of the ordinary monomorphism `0 ⟶ V`. -/
noncomputable abbrev toZero (Qs : QuillenObject EA ⥤ QuillenObject ED)
    (hD : Usual ED) (V : quotient P) :
    commaValue Qs V ⥤ commaValue Qs 0 :=
  StructuredArrow.map (zeroInclusion hD V)

/-- The canonical stage functor uses the inverse of the composite
`sM ≅ sN ≅ V` as its marking and keeps the underlying Quillen span on morphisms. -/
def IsCanonicalStage (Qs : QuillenObject EA ⥤ QuillenObject ED) {V : quotient P}
    (N : Lift P V) (F : Over P N.obj EA ⥤ markedValue Qs V) : Prop :=
  (∀ X,
    (F.obj X).obj.right = ⟨X.obj⟩ ∧
      HEq (F.obj X).obj.hom
        (C03.classOfSpanValue (X := (⟨V⟩ : QuillenObject ED))
          (Y := ⟨(quotientFunctor P).obj X.obj⟩)
          (C03.isoSpanValue ED (N.mark.symm ≪≫ (@asIso _ _ _ _ ((quotientFunctor P).map X.hom) X.inverted).symm)))) ∧
  ∀ {X Y} (f : X ⟶ Y), HEq (F.map f).hom.right f.val

/-- The category of lifts is filtered and the canonical marking cocone exhibits
the marked category as the colimit of the categories of compatible spans. -/
def FilteredColimit : Prop :=
  ∀ {A : Type u} [SmallCategory A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {EA : ExactStructureData A} {ED : ExactStructureData (quotient P)}
    (_ : Usual EA) (_ : Usual ED)
    {h : C01.isExactFunctorValue EA ED (quotientFunctor P)}
    {Qs : QuillenObject EA ⥤ QuillenObject ED} (_ : C03.IsInduced h Qs)
    (V : quotient P),
    IsFiltered (Lift P V) ∧
    ∃ legs : liftDiagram (V := V) EA ⟶ (Functor.const _).obj (Cat.of (markedValue Qs V)),
      (∀ N, IsCanonicalStage Qs N (legs.app N).toFunctor) ∧
      Nonempty (IsColimit ⟨_, legs⟩)

/-- Invariance under precomposition by the inclusion of zero. -/
def ZeroTransport : Prop :=
  ∀ {A : Type u} [SmallCategory A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {EA : ExactStructureData A} {ED : ExactStructureData (quotient P)}
    (_ : Usual EA) (hD : Usual ED)
    {h : C01.isExactFunctorValue EA ED (quotientFunctor P)}
    {Qs : QuillenObject EA ⥤ QuillenObject ED} (_ : C03.IsInduced h Qs)
    (V : quotient P),
    IsWeakEquivalence (classifyingSpace.map (toZero Qs hD V).toCatHom).hom

/-- Invariance under precomposition by every arrow in the quotient Q-category. -/
def CommaTransport : Prop :=
  ∀ {A : Type u} [SmallCategory A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {EA : ExactStructureData A} {ED : ExactStructureData (quotient P)}
    (_ : Usual EA) (_ : Usual ED)
    {h : C01.isExactFunctorValue EA ED (quotientFunctor P)}
    {Qs : QuillenObject EA ⥤ QuillenObject ED} (_ : C03.IsInduced h Qs)
    {V' V : quotient P} (a : (⟨V'⟩ : QuillenObject ED) ⟶ ⟨V⟩),
    IsWeakEquivalence (classifyingSpace.map (StructuredArrow.map (T := Qs) a).toCatHom).hom

end

end KTheoryFoundations.Specs.D04Transport
