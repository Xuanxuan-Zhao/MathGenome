import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.HasCardinalLT

namespace JointFoundations.FND03.Sorted
open Filter
universe u v w z i k

structure Signature where
  S : Type u
  Func : (n : ℕ) → (Fin n → S) → S → Type v
  Rel : (n : ℕ) → (Fin n → S) → Type v

structure Model (L : Signature.{u,v}) where
  D : L.S → Type w
  inhabitedSort : ∀ s, Nonempty (D s)
  func : ∀ {n a s}, L.Func n a s → ((j : Fin n) → D (a j)) → D s
  rel : ∀ {n a}, L.Rel n a → ((j : Fin n) → D (a j)) → Prop

variable {L : Signature.{u,v}}

inductive Term (L : Signature.{u,v}) {V : Type z} (τ : V → L.S) : L.S → Type (max u v z)
  | var (x : V) : Term L τ (τ x)
  | app {n a s} (f : L.Func n a s) (t : (j : Fin n) → Term L τ (a j)) : Term L τ s

/-- The new bound variable is none. Old names are lifted by some. -/
def extend {V : Type z} {S : Type u} (τ : V → S) (s : S) : Option V → S
  | none => s
  | some x => τ x

variable {V : Type z} {τ : V → L.S}

def context (τ : V → L.S) (Γ : List L.S) : V ⊕ Fin Γ.length → L.S :=
  Sum.elim τ Γ.get

inductive BFormula (L : Signature.{u,v}) {V : Type z} (τ : V → L.S) :
    List L.S → Type (max u v z)
  | bot {Γ} : BFormula L τ Γ
  | eq {Γ s} (t r : Term L (context (L := L) τ Γ) s) : BFormula L τ Γ
  | rel {Γ n a} (R : L.Rel n a)
      (t : (j : Fin n) → Term L (context (L := L) τ Γ) (a j)) : BFormula L τ Γ
  | imp {Γ} (p q : BFormula L τ Γ) : BFormula L τ Γ
  | ex {Γ} (s : L.S) (p : BFormula L τ (s :: Γ)) : BFormula L τ Γ

abbrev Formula (L : Signature) {V : Type z} (τ : V → L.S) := BFormula L τ []
abbrev Assignment (M : Model L) (τ : V → L.S) := (x : V) → M.D (τ x)

def push (M : Model L) (ρ : Assignment M τ) {s : L.S} (b : M.D s) :
    Assignment M (extend τ s)
  | none => b
  | some x => ρ x

def eval (M : Model L) (ρ : Assignment M τ) : ∀ {s}, Term L τ s → M.D s
  | _, .var x => ρ x
  | _, .app f t => M.func f (fun j => eval M ρ (t j))

variable {Γ : List L.S}

abbrev Bound (M : Model L) (Γ : List L.S) := (j : Fin Γ.length) → M.D (Γ.get j)

def cons (M : Model L) {s : L.S} (b : M.D s) (η : Bound M Γ) : Bound M (s :: Γ) :=
  Fin.cases b η

def env (M : Model L) (ρ : Assignment M τ) (η : Bound M Γ) :
    Assignment M (context (L := L) τ Γ)
  | .inl x => ρ x
  | .inr j => η j

def Satisfies (M : Model L) (ρ : Assignment M τ) :
    ∀ {Γ}, BFormula L τ Γ → Bound M Γ → Prop
  | _, .bot, _ => False
  | _, .eq t r, η => eval M (env M ρ η) t = eval M (env M ρ η) r
  | _, .rel R t, η => M.rel R (fun j => eval M (env M ρ η) (t j))
  | _, .imp p q, η => Satisfies M ρ p η → Satisfies M ρ q η
  | _, .ex s p, η => ∃ b : M.D s, Satisfies M ρ p (cons M b η)

def Holds (M : Model L) (φ : Formula L τ) (ρ : Assignment M τ) : Prop :=
  Satisfies M ρ φ (fun j => Fin.elim0 j)

def BFormula.neg (p : BFormula L τ Γ) : BFormula L τ Γ := p.imp .bot
def BFormula.top : BFormula L τ Γ := BFormula.bot.neg
def BFormula.conj (p q : BFormula L τ Γ) := (p.imp q.neg).neg
def BFormula.all (s : L.S) (p : BFormula L τ (s :: Γ)) : BFormula L τ Γ :=
  (BFormula.ex s p.neg).neg

abbrev Element (M : Model L) := Σ s, M.D s
abbrev OneFormula (M : Model L) (A : Set (Element M)) (s : L.S) :=
  Formula L (extend (fun a : A => a.val.1) s)

def Realizes (M : Model L) (A : Set (Element M)) (s : L.S) (p : Set (OneFormula M A s))
    (b : M.D s) : Prop :=
  ∀ φ ∈ p, Holds M φ (push M (τ := fun a : A => a.val.1) (fun a => a.val.2) b)

/-- Finite consistency over the complete named theory, tested by existential
closure of each finite conjunction in the named model (C03-01). -/
def PartialType (M : Model L) (A : Set (Element M)) (s : L.S) (p : Set (OneFormula M A s)) : Prop :=
  ∀ q : Set (OneFormula M A s), q.Finite → q ⊆ p → ∃ b, Realizes M A s q b

def CompleteType (M : Model L) (A : Set (Element M)) (s : L.S) (p : Set (OneFormula M A s)) : Prop :=
  PartialType M A s p ∧ ∀ q, p ⊆ q → PartialType M A s q → q ⊆ p

def Saturated (M : Model L) (κ : Cardinal.{k}) : Prop :=
  ∀ A : Set (Element M), HasCardinalLT A κ → ∀ (s : L.S) (p : Set (OneFormula M A s)),
    CompleteType M A s p → ∃ b, Realizes M A s p b

variable {I : Type i} (F : Filter I)

def classOf {D : I → Type w} (x : ∀ i, D i) : F.Product D :=
  Quotient.mk (productSetoid F D) x

noncomputable def rep {D : I → Type w} (x : F.Product D) : ∀ i, D i :=
  @Quotient.out _ (productSetoid F D) x

noncomputable def reducedProduct (M : I → Model.{u,v,w} L) : Model L where
  D s := F.Product fun i => (M i).D s
  inhabitedSort s := ⟨classOf F (D := fun i => (M i).D s)
    (fun i => Classical.choice ((M i).inhabitedSort s))⟩
  func f x := classOf F (fun i => (M i).func f (fun j => rep F (x j) i))
  rel R x := ∀ᶠ i in F, (M i).rel R (fun j => rep F (x j) i)

variable (U : Ultrafilter I)
abbrev Star (S : Type w) := U.toFilter.Product (fun _ => S)
def starClass {S : Type w} (x : I → S) : Star U S :=
  classOf U.toFilter (D := fun _ => S) x
def diagonal {S : Type w} (x : S) : Star U S := starClass U (fun _ => x)
noncomputable abbrev ultrapower (M : Model L) := reducedProduct U.toFilter (fun _ => M)

noncomputable def represented {S : Type w} (A : Star U (Set S)) : Set (Star U S) :=
  {x | ∀ᶠ i in U.toFilter, rep U.toFilter x i ∈ rep U.toFilter A i}

def Internal {S : Type w} (B : Set (Star U S)) : Prop := ∃ A, represented U A = B

/-- A designated powerset sort in any larger signature. -/
def pairSort {S : Type u} (s t : S) : Fin 2 → S := Fin.cases s (Fin.cases t Fin.elim0)
def pair (M : Model L) {s t : L.S} (x : M.D s) (y : M.D t) :
    Assignment M (pairSort s t) := Fin.cases x (Fin.cases y (fun j => Fin.elim0 j))

structure PowerSort (M : Model L) (s : L.S) where
  power : L.S
  sets : M.D power ≃ Set (M.D s)
  mem : L.Rel 2 (pairSort s power)
  correct : ∀ x A, M.rel mem (pair M x A) ↔ x ∈ sets A

end JointFoundations.FND03.Sorted

namespace JointFoundations.FND03.Sorted
universe w

inductive PowerRelation : (n : ℕ) → (Fin n → Bool) → Type
  | mem : PowerRelation 2 (pairSort false true)

def powerLanguage : Signature where
  S := Bool
  Func := fun _ _ _ => Empty
  Rel := PowerRelation

def powerDomain (S : Type w) : Bool → Type w
  | false => S
  | true => Set S

def powerModel (S : Type w) [Nonempty S] : Model powerLanguage where
  D := powerDomain S
  inhabitedSort := by
    intro s
    change Bool at s
    cases s
    · exact ‹Nonempty S›
    · exact ⟨(∅ : Set S)⟩
  func := fun f => nomatch f
  rel := by
    intro n a R
    change PowerRelation n a at R
    cases R
    exact fun x => (x 1 : Set S) (x 0)

def standardPowerSort (S : Type w) [Nonempty S] : PowerSort (powerModel S) false where
  power := true
  sets := Equiv.refl (Set S)
  mem := PowerRelation.mem
  correct := fun _ _ => Iff.rfl

end JointFoundations.FND03.Sorted

open JointFoundations.FND03.Sorted Filter
namespace Specs.JointFoundations.FND03.Sorted
universe u v w z i k

def interpret_type := ∀ (L : Signature.{u,v}) (M : Model.{u,v,w} L) (V : Type z) (τ : V → L.S), Formula L τ → Assignment M τ → Prop
noncomputable def interpret_value : interpret_type.{u,v,w,z} :=
  fun _ M _ _ => Holds M

def filterProduct_type := ∀ (L : Signature.{u,v}) (I : Type i) (F : Filter I) , (I → Model.{u,v,w} L) → Model.{u,v,max i w} L
noncomputable def filterProduct_value : filterProduct_type.{u,v,w,i} :=
  fun _ _ F => reducedProduct F

def constantClass_type := ∀ (I : Type i) (U : Ultrafilter I) (S : Type w) , S → Star U S
noncomputable def constantClass_value : constantClass_type.{w,i} :=
  fun _ U _ => diagonal U

def internalSet_type := ∀ (I : Type i) (U : Ultrafilter I) (S : Type w) , Set (Star U S) → Prop
noncomputable def internalSet_value : internalSet_type.{w,i} :=
  fun _ U _ => Internal U

def powersetSort_type := ∀ (S : Type w) [Nonempty S], PowerSort (powerModel S) false
noncomputable def powersetSort_value : powersetSort_type.{w} :=
  fun S _ => standardPowerSort S

def isSaturated_type := ∀ (L : Signature.{u,v}) (M : Model.{u,v,w} L) , Cardinal.{k} → Prop
noncomputable def isSaturated_value : isSaturated_type.{u,v,w,k} :=
  fun _ M => Saturated M

def class_eq_type : Prop := ∀ (I : Type i) (F : Filter I) (D : I → Type w) (x y : ∀ i, D i),
    classOf F x = classOf F y ↔ ∀ᶠ i in F, x i = y i

def func_class_type : Prop := ∀ (L : Signature.{u,v}) (I : Type i) (F : Filter I) (M : I → Model.{u,v,w} L)
    (n : ℕ) (a : Fin n → L.S) (s : L.S) (f : L.Func n a s) (x : (j : Fin n) → (i : I) → (M i).D (a j)),
    (reducedProduct F M).func f (fun j => classOf F (x j)) =
      classOf F (D := fun i => (M i).D s) (fun i => (M i).func f (fun j => x j i))

def rel_class_type : Prop := ∀ (L : Signature.{u,v}) (I : Type i) (F : Filter I) (M : I → Model.{u,v,w} L)
    (n : ℕ) (a : Fin n → L.S) (R : L.Rel n a) (x : (j : Fin n) → (i : I) → (M i).D (a j)),
    (reducedProduct F M).rel R (fun j => classOf F (x j)) ↔
      ∀ᶠ i in F, (M i).rel R (fun j => x j i)

def mem_represented_type : Prop := ∀ (I : Type i) (U : Ultrafilter I) (S : Type w) (x : I → S) (A : I → Set S),
    starClass U x ∈ represented U (starClass U A) ↔ ∀ᶠ i in U.toFilter, x i ∈ A i

end Specs.JointFoundations.FND03.Sorted
