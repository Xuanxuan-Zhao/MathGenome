import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Sorted
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Acl

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open JointFoundations.FND03.Sorted
universe u v w z

namespace JointFoundations.FND03.Imaginary

structure Template (L : Language.{u,v}) where
  objects : ℕ
  params : ℕ
  formula : L.Formula (Fin objects ⊕ Fin params)

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]

def fiber (p : Template L) (b : Fin p.params → M) : Set (Fin p.objects → M) :=
  {x | p.formula.Realize (Sum.elim x b)}

def sameSet (p : Template L) (M : Type w) [L.Structure M] : Setoid (Fin p.params → M) where
  r b c := ∀ x, x ∈ fiber p b ↔ x ∈ fiber p c
  iseqv := ⟨fun _ _ => Iff.rfl, fun h x => (h x).symm,
    fun h k x => (h x).trans (k x)⟩

abbrev Code (p : Template L) (M : Type w) [L.Structure M] := Quotient (sameSet p M)

def project (p : Template L) (b : Fin p.params → M) : Code p M :=
  Quotient.mk (sameSet p M) b

def decode (p : Template L) : Code p M → Set (Fin p.objects → M) :=
  Quotient.lift (fiber p) (fun _ _ h => Set.ext h)

inductive Kind (L : Language.{u,v})
  | real
  | classes (p : Template L)

def domain (M : Type w) [L.Structure M] : Kind L → Type w
  | .real => M
  | .classes p => Code p M

inductive Func (L : Language.{u,v}) : (n : ℕ) → (Fin n → Kind L) → Kind L → Type (max u v)
  | original {n} (f : L.Functions n) : Func L n (fun _ => .real) .real
  | projection (p : Template L) : Func L p.params (fun _ => .real) (.classes p)

def incidenceArgs (p : Template L) : Fin (p.objects + 1) → Kind L :=
  Fin.cons (.classes p) (fun _ => .real)

inductive Rel (L : Language.{u,v}) : (n : ℕ) → (Fin n → Kind L) → Type (max u v)
  | original {n} (r : L.Relations n) : Rel L n (fun _ => .real)
  | incidence (p : Template L) : Rel L (p.objects + 1) (incidenceArgs p)

def signature (L : Language.{u,v}) : Signature :=
  ⟨Kind L, Func L, Rel L⟩

variable [Nonempty M]

def expansion (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] :
    Sorted.Model (signature L) where
  D := domain M
  inhabitedSort := by
    intro s
    change Kind L at s
    cases s with
    | real => exact ‹Nonempty M›
    | classes p => exact ⟨project p (Classical.choice (inferInstance : Nonempty (Fin p.params → M)))⟩
  func := by
    intro n a s f
    change Func L n a s at f
    cases f with
    | original g => exact (funMap g : (Fin _ → M) → M)
    | projection p => exact project (M := M) p
  rel := by
    intro n a r
    change Rel L n a at r
    cases r with
    | original R => exact (RelMap R : (Fin _ → M) → Prop)
    | incidence p => exact fun t => decode (M := M) p (t 0) (fun i => t i.succ)

abbrev Point (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] :=
  Element (expansion L M)

def solutions (A : Set (Point L M)) (s : Kind L) (φ : OneFormula (expansion L M) A s) :
    Set (domain M s) :=
  {b | Holds (expansion L M) φ
    (push (expansion L M) (τ := fun a : A => a.val.1) (fun a => a.val.2) b)}

def closure (A : Set (Point L M)) : Set (Point L M) :=
  {b | ∃ φ, b.2 ∈ solutions A b.1 φ ∧ (solutions A b.1 φ).Finite}

variable {I : Type z}

def names (A : Set (Point L M)) (τ : I → Kind L) : I ⊕ A → Kind L :=
  Sum.elim τ (fun a => a.val.1)

abbrev Over (A : Set (Point L M)) (τ : I → Kind L) :=
  Sorted.Formula (signature L) (names A τ)

def tupleType (A : Set (Point L M)) (τ : I → Kind L)
    (b : Assignment (expansion L M) τ) : Set (Over A τ) :=
  {φ | Holds (expansion L M) φ (fun
    | .inl i => b i
    | .inr a => a.val.2)}

def consistent (A : Set (Point L M)) (τ : I → Kind L) (p : Set (Over A τ)) : Prop :=
  ∀ q : Set (Over A τ), q.Finite → q ⊆ p → ∃ b, q ⊆ tupleType A τ b

def complete (A : Set (Point L M)) (τ : I → Kind L) (p : Set (Over A τ)) : Prop :=
  consistent A τ p ∧ ∀ q, p ⊆ q → consistent A τ q → q ⊆ p

end JointFoundations.FND03.Imaginary

open JointFoundations.FND03.Imaginary
namespace Specs.JointFoundations.FND03.Imaginary

def expand_type := ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M],
  JointFoundations.FND03.Sorted.Model.{max u v,max u v,w} (signature L)
def expand_value : expand_type.{u,v,w} := expansion

def canonical_type := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
  (p : Template L), (Fin p.params → M) → Code p M
def canonical_value : canonical_type.{u,v,w} := fun p b => project p b

def member_type := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
  (p : Template L), Code p M → (Fin p.objects → M) → Prop
def member_value : member_type.{u,v,w} := fun p c x => x ∈ decode p c

def aclEq_type := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M],
  Set (Point L M) → Set (Point L M)
def aclEq_value : aclEq_type.{u,v,w} := fun A => closure A

def typeOfTuple_type := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {I : Type z} (A : Set (Point L M)) (τ : I → Kind L),
  Assignment (expansion L M) τ → Set (Over A τ)
def typeOfTuple_value : typeOfTuple_type.{u,v,w,z} := fun A τ => tupleType A τ

def isCompleteType_type := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {I : Type z} (A : Set (Point L M)) (τ : I → Kind L), Set (Over A τ) → Prop
def isCompleteType_value : isCompleteType_type.{u,v,w,z} := fun A τ => complete A τ

def code_eq_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
  (p : Template L) (b c : Fin p.params → M),
  project p b = project p c ↔ ∀ x, p.formula.Realize (Sum.elim x b) ↔
    p.formula.Realize (Sum.elim x c)

def code_surjective_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
  (p : Template L), Function.Surjective (project (M := M) p)

def member_project_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
  (p : Template L) (b : Fin p.params → M) (x : Fin p.objects → M),
  x ∈ decode p (project p b) ↔ p.formula.Realize (Sum.elim x b)

-- An arbitrary definable equivalence E occurs by using E itself as the template.
def equivalence_code_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
  {n : ℕ} (E : L.Formula (Fin n ⊕ Fin n)),
  Equivalence (fun x y : Fin n → M => E.Realize (Sum.elim x y)) →
  ∀ b c : Fin n → M, project ⟨n,n,E⟩ b = project ⟨n,n,E⟩ c ↔ E.Realize (Sum.elim b c)

end Specs.JointFoundations.FND03.Imaginary
