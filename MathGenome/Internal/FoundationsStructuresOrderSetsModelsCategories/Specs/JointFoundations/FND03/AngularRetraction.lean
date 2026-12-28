import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PureExtension
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedInterpret

noncomputable section
open FirstOrder FirstOrder.Language Cardinal
namespace JointFoundations.FND03.AngularRetraction
open Valued ValuedSyntax Interpret RingTranslation
universe u v
variable {K : Type u} [Field K] {L : Type v} [Field L]
  {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}

def Sat (A : ValuationSubring K) :=
  letI := divStructure A
  Specs.JointFoundations.FND03.IsSaturated_value divLanguage K (ℵ_ 1 : Cardinal.{0})

def Elementary (A : ValuationSubring K) (B : ValuationSubring L) (f : K →+* L) :=
  letI := divStructure A
  letI := divStructure B
  IsValuedEmbedding A B f ∧ Preserves divLanguage f

def Sides (h : IsValuedEmbedding A B f) :=
  letI := orderedModel (Gamma A)
  letI := orderedModel (Gamma B)
  letI := pureModel (Residue A)
  letI := pureModel (Residue B)
  Preserves orderedGroup (valueMap h) ∧ Preserves pureRing (residueMap h)

inductive PairRel : ℕ → Type
  | div : PairRel 2
  | small : PairRel 1

abbrev pairLang := lang PairRel

@[instance_reducible] def pairModel (B : ValuationSubring L) (f : K →+* L) :
    pairLang.Structure L := model (R := PairRel) fun {_} r x => match r with
  | .div => Divides B (x 0) (x 1)
  | .small => x 0 ∈ Set.range f

def Retracts (A : ValuationSubring K) (r : Kˣ →* Aˣ) (c : Angular A) :=
  (∀ u : Aˣ, r (Units.map A.subtype.toMonoidHom u) = u) ∧
  ∀ x : Kˣ, c.val x = IsLocalRing.residue A (r x : A)

def singleType : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K), Sat A →
    ∃ (r : Kˣ →* Aˣ) (c : Angular A), Retracts A r c

def torsionType : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}
    (h : IsValuedEmbedding A B f), Sides h →
    ∀ (n : ℕ), 0 < n → ∀ g : Gamma B, n • g ∈ Set.range (valueMap h) →
      g ∈ Set.range (valueMap h)

def compatibleType : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}
    (h : IsValuedEmbedding A B f), Sides h → Sat B →
    ∀ (r : Kˣ →* Aˣ) (c : Angular A), Retracts A r c →
    ∃ (s : Lˣ →* Bˣ) (d : Angular B), Retracts B s d ∧
      (∀ (u : Bˣ) (x : Kˣ), s (Units.map B.subtype.toMonoidHom u *
        Units.map f.toMonoidHom x) = u * Units.map (integralMap h).toMonoidHom (r x)) ∧
      ∀ x, d.val (f x) = residueMap h (c.val x)

def pairType : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}
    (h : IsValuedEmbedding A B f), Sides h →
    ∃ (E F : Type v) (_ : Field E) (_ : Field F)
      (C : ValuationSubring E) (D : ValuationSubring F)
      (i : K →+* E) (j : L →+* F) (g : E →+* F) (k : IsValuedEmbedding C D g),
      letI := pairModel B f
      letI := pairModel D g
      Preserves pairLang j ∧
      Specs.JointFoundations.FND03.IsSaturated_value pairLang F (ℵ_ 1 : Cardinal.{0}) ∧
      g.comp i = j.comp f ∧ Elementary A C i ∧ Elementary B D j ∧
      Sat C ∧ Sat D ∧ Sides k ∧
      ∃ (c : Angular C) (d : Angular D), ∀ x, d.val (g x) = residueMap k (c.val x)
end JointFoundations.FND03.AngularRetraction
