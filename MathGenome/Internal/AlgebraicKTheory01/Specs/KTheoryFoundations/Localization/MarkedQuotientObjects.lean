import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StandardExactStructures
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.SerreQuotient
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Realization
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Category.Preorder

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace KTheoryFoundations.Specs.D04Marked

open D04Serre

attribute [local instance] C03.categoryValue
attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

set_option linter.checkUnivs false

variable {A : Type u} [Category.{v} A] [Abelian A]
  {P : ObjectProperty A} [P.IsSerreClass]

/-- The usual exact structure has all short exact sequences as conflations. -/
def Usual {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (S : ExactStructureData E) : Prop :=
  ∀ T : ShortComplex E, S.IsConflation T ↔ T.ShortExact

variable {EA : ExactStructureData A} {ED : ExactStructureData (quotient P)}

/-- Objects over a fixed quotient object, marked by a Q-arrow. -/
abbrev commaValue (Qs : QuillenObject EA ⥤ QuillenObject ED) (V : quotient P) :=
  StructuredArrow (⟨V⟩ : QuillenObject ED) Qs

/-- The full subcategory where the marking comes from an ordinary isomorphism. -/
abbrev markedValue (Qs : QuillenObject EA ⥤ QuillenObject ED) (V : quotient P) :=
  ObjectProperty.FullSubcategory (fun X : commaValue Qs V => IsIso X.hom)

abbrev inclusionValue (Qs : QuillenObject EA ⥤ QuillenObject ED) (V : quotient P) :
    markedValue Qs V ⥤ commaValue Qs V :=
  ObjectProperty.ι _

def CommaType := type_of% (@commaValue)
def MarkedType := type_of% (@markedValue)
def InclusionType := type_of% (@inclusionValue)

section Layers

variable {E : Type u} [Category.{v} E] [Abelian E]
  {D : ExactStructureData E} {X Y : E}

private theorem mono_right (S : C03.AdmissibleSpan D X Y) : Mono S.r := by
  obtain ⟨Z, q, w, h⟩ := S.wr
  exact mono_of_isLimit_fork (D.isKernel h).some

/-- The image of the right leg, with the kernel of the left leg inside it. -/
noncomputable def layersValue (S : C03.AdmissibleSpan D X Y) : Subobject Y × Subobject Y :=
  haveI := mono_right S
  (Subobject.mk (kernel.ι S.l ≫ S.r), Subobject.mk S.r)

def LayersType := type_of% (@layersValue)

end Layers

/-- Lifts of both subobjects of a quotient layer, with reverse inclusion on the lower term. -/
abbrev liftsValue (P : ObjectProperty A) [P.IsSerreClass] (M : A)
    (L U : Subobject ((quotientFunctor P).obj M)) :=
  { t : (Subobject M)ᵒᵈ × Subobject M //
    (OrderDual.ofDual t.1) ≤ t.2 ∧
    subobjectImage P (OrderDual.ofDual t.1) = L ∧ subobjectImage P t.2 = U }

def LiftsType := type_of% (@liftsValue)

def LayerComparison : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {EA : ExactStructureData A} {ED : ExactStructureData (quotient P)} (_ : Usual EA) (_ : Usual ED)
    {h : C01.isExactFunctorValue EA ED (quotientFunctor P)}
    {Qs : QuillenObject EA ⥤ QuillenObject ED} (hQs : C03.IsInduced h Qs)
    {V : quotient P} (m : commaValue Qs V)
    (S : C03.AdmissibleSpan ED V ((Qs.obj m.right).obj))
    (_ : C03.classOfSpanValue (X := ⟨V⟩) (Y := Qs.obj m.right) S = m.hom),
    let L := layersValue S
    let e : (Qs.obj m.right).obj ≅ (quotientFunctor P).obj m.right.obj :=
      eqToIso (congrArg QuillenObject.obj (hQs.1 m.right))
    Nonempty (CostructuredArrow (inclusionValue Qs V) m ≌
      liftsValue P m.right.obj
        ((Subobject.map e.hom).obj L.1) ((Subobject.map e.hom).obj L.2))

def InclusionWeakEquivalence : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {EA : ExactStructureData A} {ED : ExactStructureData (quotient P)} (_ : Usual EA) (_ : Usual ED)
    {h : C01.isExactFunctorValue EA ED (quotientFunctor P)}
    {Qs : QuillenObject EA ⥤ QuillenObject ED} (_ : C03.IsInduced h Qs) (V : quotient P),
    TopologyModelSpec.IsWeakEquivalence
      (TopologyModelSpec.classifyingSpace.map (inclusionValue Qs V).toCatHom).hom

def ZeroComparison : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    [HasFiniteBiproducts (subcategory P)]
    {EA : ExactStructureData A} {EB : ExactStructureData (subcategory P)}
    {ED : ExactStructureData (quotient P)} (_ : Usual EA) (_ : Usual EB) (_ : Usual ED)
    {h : C01.isExactFunctorValue EA ED (quotientFunctor P)}
    {hi : C01.isExactFunctorValue EB EA (inclusion P)}
    {Qs : QuillenObject EA ⥤ QuillenObject ED} (hQs : C03.IsInduced h Qs)
    {Qi : QuillenObject EB ⥤ QuillenObject EA} (_ : C03.IsInduced hi Qi),
    ∃ e : QuillenObject EB ≌ markedValue Qs (0 : quotient P),
      e.functor ⋙ inclusionValue Qs _ ⋙ StructuredArrow.proj _ Qs = Qi

end

end KTheoryFoundations.Specs.D04Marked
