import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SortedLogic
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND03.Interpret
open Valued ValuedSyntax RingTranslation
universe u v w z i

inductive GroupOp : ℕ → Type
  | zero : GroupOp 0
  | add : GroupOp 2
  | neg : GroupOp 1

abbrev orderedGroup : Language := ⟨GroupOp, Binary⟩
abbrev pureGroup : Language := ⟨GroupOp, fun _ => Empty⟩

@[instance_reducible] def orderedModel (G : Type u) [AddGroup G] [LE G] :
    orderedGroup.Structure G where
  funMap := fun {n} f x => match n, f, x with
    | _, .zero, _ => 0
    | _, .add, a => a 0 + a 1
    | _, .neg, a => -a 0
  RelMap := fun {n} r x => match n, r, x with
    | _, .symbol, a => a 0 ≤ a 1

@[instance_reducible] def groupModel (G : Type u) [Group G] : pureGroup.Structure G where
  funMap := fun {n} f x => match n, f, x with
    | _, .zero, _ => 1
    | _, .add, a => a 0 * a 1
    | _, .neg, a => (a 0)⁻¹
  RelMap := fun r => Empty.elim r

/-- A presentation by tuples, with definable domain, equality, operation graphs and relations.
The graph clauses only constrain representatives in the domain. -/
structure Code (K : Language.{u,v}) (L : Language.{0,0}) (d : ℕ) where
  dom : K.Formula (Fin d)
  eq : K.Formula (Fin d ⊕ Fin d)
  op : ∀ {n}, L.Functions n → K.Formula ((Fin n × Fin d) ⊕ Fin d)
  rel : ∀ {n}, L.Relations n → K.Formula (Fin n × Fin d)

structure Presents {K : Language.{u,v}} {L : Language.{0,0}} {d : ℕ}
    (c : Code K L d) {M : Type w} [K.Structure M] {N : Type z} [L.Structure N]
    (C : (Fin d → M) → N → Prop) : Prop where
  onto : ∀ y, ∃ x, C x y
  domain : ∀ x, c.dom.Realize x ↔ ∃ y, C x y
  equal : ∀ {x y a b}, C x a → C y b → (c.eq.Realize (Sum.elim x y) ↔ a = b)
  func : ∀ {n} (f : L.Functions n) (x : Fin n → Fin d → M) (a : Fin n → N) {y b},
    (∀ j, C (x j) (a j)) → C y b →
    ((c.op f).Realize (Sum.elim (Function.uncurry x) y) ↔ Structure.funMap f a = b)
  relation : ∀ {n} (r : L.Relations n) (x : Fin n → Fin d → M) (a : Fin n → N),
    (∀ j, C (x j) (a j)) →
    ((c.rel r).Realize (Function.uncurry x) ↔ Structure.RelMap r a)

def translateType : Prop :=
  ∀ {K : Language.{u,v}} {L : Language.{0,0}} {d : ℕ} (c : Code K L d)
    {α : Type i} (p : L.Formula α), ∃ q : K.Formula (α × Fin d),
    ∀ {M : Type w} [K.Structure M] {N : Type z} [L.Structure N]
      {C : (Fin d → M) → N → Prop}, Presents c C →
      ∀ (x : α → Fin d → M) (a : α → N), (∀ j, C (x j) (a j)) →
        (q.Realize (Function.uncurry x) ↔ p.Realize a)

variable {F : Type w} [Field F] (A : ValuationSubring F)
def gammaRep (x : Fin 1 → F) (a : Gamma A) := value A (x 0) = ↑a
def residueRep (x : Fin 1 → F) (a : Residue A) := x 0 ∈ A ∧ residue A (x 0) = a
def unitRep (x : Fin 1 → F) (a : Aˣ) := x 0 = (a : F)

def quotientsType : Prop :=
  ∃ (g : Code divLanguage orderedGroup 1) (r : Code divLanguage pureRing 1)
    (t : Code divLanguage pureGroup 1),
    ∀ {F : Type w} [Field F] (A : ValuationSubring F),
      letI := divStructure A
      letI := orderedModel (Gamma A)
      letI := pureModel (Residue A)
      letI := groupModel Aˣ
      Presents g (gammaRep A) ∧ Presents r (residueRep A) ∧ Presents t (unitRep A)

def Preserves (L : Language) {M : Type w} [L.Structure M] {N : Type z} [L.Structure N]
    (f : M → N) := ∀ (n : ℕ) (p : L.Formula (Fin n)) (x : Fin n → M),
      p.Realize x ↔ p.Realize (f ∘ x)

def transferType : Prop :=
  ∀ {F : Type w} [Field F] (A : ValuationSubring F)
    {E : Type z} [Field E] (B : ValuationSubring E),
    letI := divStructure A
    letI := divStructure B
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    ((F ≅[divLanguage] E) → (Gamma A ≅[orderedGroup] Gamma B) ∧ (Residue A ≅[pureRing] Residue B)) ∧
    ∀ (f : F →+* E) (h : IsValuedEmbedding A B f), Preserves divLanguage f →
      Preserves orderedGroup (valueMap h) ∧ Preserves pureRing (residueMap h)

def saturationType : Prop :=
  ∀ {F : Type w} [Field F] (A : ValuationSubring F) (κ : Cardinal.{i}),
    letI := divStructure A
    letI := orderedModel (Gamma A)
    letI := pureModel (Residue A)
    letI := groupModel Aˣ
    _root_.Specs.JointFoundations.FND03.IsSaturated_value divLanguage F κ →
      _root_.Specs.JointFoundations.FND03.IsSaturated_value orderedGroup (Gamma A) κ ∧
      _root_.Specs.JointFoundations.FND03.IsSaturated_value pureRing (Residue A) κ ∧
      _root_.Specs.JointFoundations.FND03.IsSaturated_value pureGroup Aˣ κ

def definableType : Prop :=
  ∀ {K : Language.{u,v}} {M : Type w} [K.Structure M] [Nonempty M]
    {κ : Cardinal.{i}}, _root_.Specs.JointFoundations.FND03.IsSaturated_value K M κ →
    ∀ (P : Set M), HasCardinalLT P κ →
    ∀ {L : Language.{0,0}} {N : Type z} [L.Structure N] [Nonempty N]
      {d : ℕ} {c : Code K[[P]] L d} {C : (Fin d → M) → N → Prop},
      Presents c C → _root_.Specs.JointFoundations.FND03.IsSaturated_value L N κ

def fieldTheoryType : Prop :=
  ∃ T U : divLanguage.Theory,
    ∀ (F : Type w) [Nonempty F] [S : divLanguage.Structure F],
    (F ⊨ T ↔ ∃ (_ : Field F) (A : ValuationSubring F), S = divStructure A) ∧
    (F ⊨ U ↔ ∃ (_ : Field F) (A : ValuationSubring F), S = divStructure A ∧
      IsAlgClosed F ∧ ∃ x : F, x ∉ A)

def LiftThrough (n : ℕ) := ∀ (p : Polynomial A), p.natDegree ≤ n → ∀ a : Residue A,
  (p.map (IsLocalRing.residue A)).eval a = 0 →
  (Polynomial.derivative (p.map (IsLocalRing.residue A))).eval a ≠ 0 →
  ∃ x : A, IsLocalRing.residue A x = a ∧ p.eval x = 0

def henselType : Prop :=
  ∃ σ : ℕ → divLanguage.Sentence, ∀ {F : Type w} [Field F] (A : ValuationSubring F),
    letI := divStructure A
    (∀ n, F ⊨ σ n ↔ LiftThrough A n) ∧ (F ⊨ Set.range σ ↔ Henselian A)

open Sorted VFSort
def sortedTheoryType : Prop :=
  ∀ flag : Bool, ∃ T : Sorted.Theory (signature flag),
    ∀ M : Model.{0,0,w} (signature flag), Models M T ↔
      ∃ (F : Type w) (_ : Field F) (A : ValuationSubring F) (c : flag = true → Angular A)
        (f : Sorted.Map (structureOf A c) M), Embeds f ∧ ∀ s, Function.Surjective (f s)

def PureTerm {flag : Bool} {V : Type} {τ : V → VFSort} (s : VFSort) :
    ∀ {r}, Sorted.Term (signature flag) τ r → Prop
  | _, .var x => τ x = s
  | r, .app _ t => r = s ∧ ∀ j, PureTerm s (t j)

def Pure {flag : Bool} {V : Type} {τ : V → VFSort} (s : VFSort) :
    ∀ {Γ}, Sorted.BFormula (signature flag) τ Γ → Prop
  | _, .bot => True
  | _, .eq t r => PureTerm s t ∧ PureTerm s r
  | _, .rel _ t => ∀ j, PureTerm s (t j)
  | _, .imp p q => Pure s p ∧ Pure s q
  | _, .ex r p => r = s ∧ Pure s p

def morleyType : Prop :=
  ∀ flag : Bool, ∃ P : Selection (signature flag),
    (∀ T : Sorted.Theory (signature flag), ∃ U : Sorted.Theory (Sorted.expanded P),
      ∀ B : Model.{0,0,w} (Sorted.expanded P), Models B U ↔
        ∃ M : Model (signature flag), Models M T ∧ expand P M = B) ∧
    (∀ (n : ℕ) (p : pureRing.Formula (Fin n)),
      ∃ q ∈ P n (fun _ => residueField),
        ∀ {F : Type w} [Field F] (A : ValuationSubring F) (c : flag = true → Angular A)
          (x : Fin n → Residue A),
          letI := pureModel (Residue A)
          Holds (structureOf A c) q x ↔ p.Realize x) ∧
    (∀ (n : ℕ) (p : orderedGroup.Formula (Fin n)),
      ∃ q ∈ P n (fun _ => group),
        ∀ {F : Type w} [Field F] (A : ValuationSubring F) (c : flag = true → Angular A)
          (x : Fin n → Gamma A),
          letI := orderedModel (Gamma A)
          Holds (structureOf A c) q (fun j => ↑(x j) : Fin n → WithTop (Gamma A)) ↔ p.Realize x) ∧
    ∀ (n : ℕ) (a : Fin n → VFSort) (q : Sorted.Formula (signature flag) a), q ∈ P n a →
      ((∀ j, a j = residueField) ∧ Pure residueField q) ∨ ((∀ j, a j = group) ∧ Pure group q)
end JointFoundations.FND03.Interpret
