import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedLimits
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Fubini

/-! The tensor coend, the weighted limit in the base, and interchange of balances. -/

noncomputable section

namespace TopicsUA.EnrichedTensorCoendSpec

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open WeightedLimitsSpec

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]

/-- One relation for each ordered pair of objects, with endpoints the respective summands. -/
abbrev shape (D : Type i) : MultispanShape.{i, i} := ⟨D × D, D, Prod.fst, Prod.snd⟩

/-- The two maps act on the presheaf and on the covariant diagram, respectively. -/
def presentation (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V) :
    MultispanIndex (shape D) V where
  left p := (W.obj (Opposite.op p.2) ⊗ (p.1 ⟶[V] p.2)) ⊗ H.obj p.1
  right d := W.obj (Opposite.op d) ⊗ H.obj d
  fst p := MonoidalClosed.uncurry (W.map (Opposite.op p.2) (Opposite.op p.1)) ▷ H.obj p.1
  snd p := (α_ _ _ _).hom ≫ W.obj (Opposite.op p.2) ◁
    ((β_ (p.1 ⟶[V] p.2) (H.obj p.1)).hom ≫ MonoidalClosed.uncurry (H.map p.1 p.2))

/-- The coequalizer of the two action maps between coproducts. -/
def coend (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V) : V :=
  coequalizer (presentation W H).fstSigmaMap (presentation W H).sndSigmaMap

/-- The canonical summand maps of the enriched tensor coend. -/
def ι (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V) (d : D) :
    (presentation W H).right d ⟶ coend W H :=
  Sigma.ι (presentation W H).right d ≫ coequalizer.π _ _

/-- Balancing of a family out of the coend with a tensor parameter. -/
def Balanced (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V) {Z Y : V}
    (b : ∀ d, (presentation W H).right d ⊗ Z ⟶ Y) : Prop :=
  ∀ c d : D, ((presentation W H).fst (c, d) ▷ Z) ≫ b c =
    ((presentation W H).snd (c, d) ▷ Z) ≫ b d

/-- The dual formula is the natural hom equalizer, using powers in the base. -/
abbrev limitObj (U H : EnrichedFunctor V D V) : V := EnrichedNaturalHomSpec.homObj U H

set_option linter.checkUnivs false

def CoendType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] {D : Type i}
    [EnrichedCategory V D] [EnrichedBase.{w, v, i} V],
    EnrichedFunctor V Dᵒᵖ V → EnrichedFunctor V D V → V

def InjectionType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] {D : Type i}
    [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V) (d : D),
    (presentation W H).right d ⟶ coend W H

def LimitType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] {D : Type i}
    [EnrichedCategory V D] [EnrichedBase.{w, v, i} V],
    EnrichedFunctor V D V → EnrichedFunctor V D V → V

def expectedCoend : CoendType := @coend
def expectedInjection : InjectionType := @ι
def expectedLimit : LimitType := @limitObj

/-- Introduction and extensionality for arbitrary tensor-parameterized balanced families. -/
def TensorRepresentation : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] {D : Type i}
    [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V) (Z Y : V)
    (b : ∀ d, (presentation W H).right d ⊗ Z ⟶ Y),
    Balanced W H b ↔ ∃! f : coend W H ⊗ Z ⟶ Y, ∀ d, (ι W H d ▷ Z) ≫ f = b d

/-- The canonical coend family is an enriched weighted colimit. -/
def CoendColimit : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] {D : Type i}
    [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V),
    ∃ c : Cocone W H (coend W H), IsColimit c ∧
      ∀ d : Dᵒᵖ, leg c d =
        MonoidalClosed.curry ((β_ (H.obj d.unop) (W.obj d)).hom ≫ ι W H d.unop)

/-- The natural hom equalizer with its evaluation legs is the enriched weighted limit. -/
def WeightedLimit : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] {D : Type i}
    [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    (U H : EnrichedFunctor V D V),
    ∃ c : Cone U H (limitObj U H), IsLimit c ∧
      ∀ d : D, leg c d = MonoidalClosed.curry
        ((β_ (limitObj U H) (U.obj d)).hom ≫
          MonoidalClosed.uncurry (EnrichedNaturalHomSpec.proj U H d))

section Interchange

variable {E : Type i}

/-- A diagram of two commuting coend presentations. Each direction has all ordered-pair
relations, including when either variable is an off-diagonal term of the other. -/
abbrev BalanceDiagram (V : Type v) [Category.{w} V] (D E : Type i) :=
  WalkingMultispan (shape D) ⥤ WalkingMultispan (shape E) ⥤ V

variable {D' : Type i} (F : BalanceDiagram V D' E)

abbrev firstCoend : V := colimit (F ⋙ colim)
abbrev secondCoend : V := colimit (F.flip ⋙ colim)

def firstι (d : D') (e : E) :
    (F.obj (.right d)).obj (.right e) ⟶ firstCoend F :=
  colimit.ι (F.obj (.right d)) (.right e) ≫ colimit.ι (F ⋙ colim) (.right d)

def secondι (d : D') (e : E) :
    (F.obj (.right d)).obj (.right e) ⟶ secondCoend F :=
  colimit.ι (F.flip.obj (.right e)) (.right d) ≫ colimit.ι (F.flip ⋙ colim) (.right e)

/-- A family satisfies each of the two sets of relations on the full hom-objects. -/
def DoubleBalanced {Y : V}
    (b : ∀ d : D', ∀ e : E, (F.obj (.right d)).obj (.right e) ⟶ Y) : Prop :=
  (∀ (p : D' × D') (e : E),
    (F.map (WalkingMultispan.Hom.fst p)).app (.right e) ≫ b p.1 e =
      (F.map (WalkingMultispan.Hom.snd p)).app (.right e) ≫ b p.2 e) ∧
  (∀ (d : D') (q : E × E),
    (F.obj (.right d)).map (WalkingMultispan.Hom.fst q) ≫ b d q.1 =
      (F.obj (.right d)).map (WalkingMultispan.Hom.snd q) ≫ b d q.2)

/-- An iterated coend represents exactly the families that satisfy both sets of relations. -/
def DoubleRepresentation : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {D E : Type i} (F : BalanceDiagram V D E) (Y : V)
    (b : ∀ d : D, ∀ e : E, (F.obj (.right d)).obj (.right e) ⟶ Y),
    DoubleBalanced F b ↔
      ∃! h : firstCoend F ⟶ Y, ∀ d e, firstι F d e ≫ h = b d e

/-- Interchanging the two coend presentations carries each double summand to itself. -/
def Fubini : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {D E : Type i} (F : BalanceDiagram V D E),
    ∃ e : firstCoend F ≅ secondCoend F, ∀ d b, firstι F d b ≫ e.hom = secondι F d b

end Interchange
end TopicsUA.EnrichedTensorCoendSpec
