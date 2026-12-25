import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.ModelTheory.Order

open FirstOrder
open scoped FirstOrder

namespace Specs.GEO13_Compactness

open JointGeometry.OrderedRing

universe u v w a

abbrev orderedRing : Language := Language.ring.sum Language.order
abbrev namedOrderedRing (A : Type u) := orderedRing[[A]]
abbrev ringIn : Language.ring →ᴸ orderedRing := Language.LHom.sumInl

/-- The ordered-ring structure of a ring with a specified order relation. -/
@[instance_reducible] def orderedStructure (R : Type v) [Ring R] [LE R] : orderedRing.Structure R :=
  letI := FirstOrder.Ring.compatibleRingOfRing R
  letI := Language.orderStructure R
  inferInstanceAs ((Language.ring.sum Language.order).Structure R)

/-- Expand the ordered-ring structure by an arbitrary assignment to the new constants. -/
@[instance_reducible] def namedStructure {A : Type u} {R : Type v} [Ring R] [LE R] (c : A → R) :
    (namedOrderedRing A).Structure R :=
  letI := orderedStructure R
  letI := Language.constantsOn.structure c
  Language.withConstantsStructure orderedRing A

abbrev namedRingIn (A : Type u) : Language.ring →ᴸ namedOrderedRing A :=
  (orderedRing.lhomWithConstants A).comp ringIn

def addTerm {A : Type u} {X : Type w} (p q : (namedOrderedRing A).Term X) :
    (namedOrderedRing A).Term X :=
  .func ((namedRingIn A).onFunction .add) ![p, q]

def mulTerm {A : Type u} {X : Type w} (p q : (namedOrderedRing A).Term X) :
    (namedOrderedRing A).Term X :=
  .func ((namedRingIn A).onFunction .mul) ![p, q]

def negTerm {A : Type u} {X : Type w} (p : (namedOrderedRing A).Term X) :
    (namedOrderedRing A).Term X :=
  .func ((namedRingIn A).onFunction .neg) ![p]

def termTranslation {A : Type u} {n : ℕ} : Term A n →
    (namedOrderedRing A).Term (Empty ⊕ Fin n)
  | .const a => (orderedRing.con a).term
  | .var i => .var (.inr i)
  | .add p q => addTerm (termTranslation p) (termTranslation q)
  | .mul p q => mulTerm (termTranslation p) (termTranslation q)
  | .neg p => negTerm (termTranslation p)

instance namedIsOrdered (A : Type u) : (namedOrderedRing A).IsOrdered :=
  ⟨Sum.inl (Language.leSymb : orderedRing.Relations 2)⟩

def formulaTranslation {A : Type u} : {n : ℕ} → Formula A n →
    (namedOrderedRing A).BoundedFormula Empty n
  | _, .atom .negative p => (termTranslation p).lt ((namedRingIn A).onTerm 0)
  | _, .atom .zero p => (termTranslation p).bdEqual ((namedRingIn A).onTerm 0)
  | _, .atom .positive p => ((namedRingIn A).onTerm 0).lt (termTranslation p)
  | _, .falsum => ⊥
  | _, .verum => ⊤
  | _, .neg φ => (formulaTranslation φ).not
  | _, .conj φ ψ => formulaTranslation φ ⊓ formulaTranslation ψ
  | _, .disj φ ψ => formulaTranslation φ ⊔ formulaTranslation ψ
  | _, .ex φ => (formulaTranslation φ).ex
  | _, .all φ => (formulaTranslation φ).all

open Language BoundedFormula

/-- Translation invariance of the order under addition. -/
def addOrder : orderedRing.Sentence :=
  ∀' ∀' ∀' ((&0).le &1 ⟹
    ((ringIn.onTerm ((&0 : Language.ring.Term _) + &2)).le
      (ringIn.onTerm ((&1 : Language.ring.Term _) + &2))))

/-- The product of positive elements is positive. -/
def mulOrder : orderedRing.Sentence :=
  let z := ringIn.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 2))
  ∀' ∀' ((z.lt &0 ⊓ z.lt &1) ⟹
    z.lt (ringIn.onTerm ((&0 : Language.ring.Term _) * &1)))

/-- Every positive element is a square. -/
def positiveSquare : orderedRing.Sentence :=
  ∀' ((ringIn.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 1))).lt &0 ⟹
    ∃' (&0 =' ringIn.onTerm ((&1 : Language.ring.Term _) * &1)))

def orderedFieldTheory : orderedRing.Theory :=
  ringIn.onTheory Language.Theory.field ∪ orderedRing.linearOrderTheory ∪ {addOrder, mulOrder}

/-- The root scheme is indexed by odd degrees. Making a polynomial monic by scaling
its leading coefficient preserves both its degree and its roots. -/
noncomputable def realClosedTheory : orderedRing.Theory :=
  orderedFieldTheory ∪ {positiveSquare} ∪
    (ringIn.onSentence ∘ FirstOrder.Field.genericMonicPolyHasRoot) '' {n | Odd n}

def TheoryType := orderedRing.Theory

def TermTranslationType := ∀ {A : Type u} {n : ℕ}, Term A n →
  (namedOrderedRing A).Term (Empty ⊕ Fin n)
def FormulaTranslationType := ∀ {A : Type u} {n : ℕ}, Formula A n →
  (namedOrderedRing A).BoundedFormula Empty n

def RealizeTerm : Prop :=
  ∀ {A : Type u} {R : Type v} {n : ℕ} [Ring R] [LE R] (c : A → R)
    (x : Fin n → R) (p : Term A n),
    letI := namedStructure c
    (termTranslation p).realize (Sum.elim Empty.elim x) = p.eval c x

def RealizeFormula : Prop :=
  ∀ {A : Type u} {R : Type v} {n : ℕ} [Ring R] [LinearOrder R] (c : A → R)
    (x : Fin n → R) (φ : Formula A n),
    letI := namedStructure c
    (formulaTranslation φ).Realize Empty.elim x ↔ φ.interpret c x

def ModelOrderedField : Prop :=
  ∀ {R : Type v} [Field R] [LinearOrder R],
    letI := orderedStructure R
    (R ⊨ orderedFieldTheory) ↔ IsStrictOrderedRing R

def ModelRealClosed : Prop :=
  ∀ {R : Type v} [Field R] [LinearOrder R],
    letI := orderedStructure R
    (R ⊨ realClosedTheory) ↔ IsStrictOrderedRing R ∧ IsRealClosed R

/-- Recover both the algebra and the order on the original carrier of a model. -/
def RecoverOrderedField : Prop :=
  ∀ {R : Type v} (s : orderedRing.Structure R) (_ : @Theory.Model _ R s orderedFieldTheory),
    ∃ (f : Field R) (o : LinearOrder R),
      letI := f
      letI := o
      IsStrictOrderedRing R ∧ s = orderedStructure R

def RecoverRealClosed : Prop :=
  ∀ {R : Type v} (s : orderedRing.Structure R) (_ : @Theory.Model _ R s realClosedTheory),
    ∃ (f : Field R) (o : LinearOrder R),
      letI := f
      letI := o
      IsStrictOrderedRing R ∧ IsRealClosed R ∧ s = orderedStructure R

/-- Satisfiability in real closed fields with a freely interpreted set of names. -/
def HasRealClosedModel {A : Type u} (T : (namedOrderedRing A).Theory) : Prop :=
  ∃ (R : Type u) (f : Field R) (o : LinearOrder R),
    letI := f
    letI := o
    IsStrictOrderedRing R ∧ IsRealClosed R ∧
      ∃ c : A → R, @Theory.Model _ R (namedStructure c) T

def NamedCompactness : Prop :=
  ∀ {A : Type u} (T : (namedOrderedRing A).Theory),
    HasRealClosedModel T ↔ ∀ F : Finset (namedOrderedRing A).Sentence,
      (F : (namedOrderedRing A).Theory) ⊆ T → HasRealClosedModel (F : (namedOrderedRing A).Theory)

def HasFormulaModel {A : Type u} (T : Set (Formula A 0)) : Prop :=
  ∃ (R : Type u) (f : Field R) (o : LinearOrder R),
    letI := f
    letI := o
    IsStrictOrderedRing R ∧ IsRealClosed R ∧
      ∃ c : A → R, ∀ φ ∈ T, φ.interpret c Fin.elim0

def FormulaCompactness : Prop :=
  ∀ {A : Type u} (T : Set (Formula A 0)),
    HasFormulaModel T ↔ ∀ F : Finset (Formula A 0), (F : Set (Formula A 0)) ⊆ T →
      HasFormulaModel (F : Set (Formula A 0))

def FirstOrderCompactness : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory), T.IsSatisfiable ↔ T.IsFinitelySatisfiable

/-- Compactness with an elementary diagram in an arbitrary language. -/
def DiagramCompactness : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] (T : L[[M]].Theory),
    (∀ F : Finset L[[M]].Sentence, (F : L[[M]].Theory) ⊆ T →
      (L.elementaryDiagram M ∪ (F : L[[M]].Theory)).IsSatisfiable) →
    ∃ N : Theory.ModelType.{max u w, v, max u v w} (L.elementaryDiagram M ∪ T),
      letI := (L.lhomWithConstants M).reduct N
      Nonempty (M ↪ₑ[L] N)

/-- The elementary diagram can be used alongside sentences naming new elements. -/
def DiagramCompactnessWithNames : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] {A : Type a}
    (T : L[[M]][[A]].Theory),
    let i := (L[[M]]).lhomWithConstants A
    let D := i.onTheory (L.elementaryDiagram M)
    (∀ F : Finset L[[M]][[A]].Sentence, (F : L[[M]][[A]].Theory) ⊆ T →
      (D ∪ (F : L[[M]][[A]].Theory)).IsSatisfiable) →
    ∃ N : Theory.ModelType.{max u w a, v, max u v w a} (D ∪ T),
      letI := i.reduct N
      letI := (L.lhomWithConstants M).reduct N
      Nonempty (M ↪ₑ[L] N)

end Specs.GEO13_Compactness
