import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.AtomicForcing

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Core.ForcingSyntax
open Atomic Forcing Names

inductive Tree (α : Type) : ℕ → Type
  | bot {n} : Tree α n
  | equal {n} (x y : α ⊕ Fin n) : Tree α n
  | member {n} (x y : α ⊕ Fin n) : Tree α n
  | neg {n} (t : Tree α n) : Tree α n
  | conj {n} (t u : Tree α n) : Tree α n
  | ex {n} (t : Tree α (n+1)) : Tree α n

variable {α : Type} {n : ℕ}
def slot {β : Type} : L.Term β → β
  | .var i => i
  | .func f _ => nomatch f

def parse : ∀ {n}, L.BoundedFormula α n → Tree α n
  | _, .falsum => .bot
  | _, .equal x y => .equal (slot x) (slot y)
  | _, .rel r ts => .member (slot (ts (Fin.cast r.down.symm 0)))
      (slot (ts (Fin.cast r.down.symm 1)))
  | _, .imp t u => .neg (.conj (parse t) (.neg (parse u)))
  | _, .all t => .neg (.ex (.neg (parse t)))

variable {M : Type w} (E : M → M → Prop)
def truth (v : α → M) : ∀ {n}, Tree α n → (Fin n → M) → Prop
  | _, .bot, _ => False
  | _, .equal x y, b => Sum.elim v b x = Sum.elim v b y
  | _, .member x y, b => E (Sum.elim v b x) (Sum.elim v b y)
  | _, .neg t, b => ¬ truth v t b
  | _, .conj t u, b => truth v t b ∧ truth v u b
  | _, .ex t, b => ∃ a, truth v t (Fin.snoc b a)

def negative (P R : M) (F : M → Prop) (p : M) :=
  ∀ q, E q P → stronger E R q p → ¬ F q

def good (P R : M) (F : M → Prop) :=
  (∀ p q, E p P → E q P → stronger E R q p → F p → F q) ∧
  (∀ p, E p P → (denseAt E P R F p ↔ F p)) ∧
  (∀ p, E p P → ∃ q, E q P ∧ stronger E R q p ∧ (F q ∨ negative E P R F q))

variable [Nonempty M] (C : Atomic.Codes) (P R : M) (A : Set M) (v : α → M)
def forces : ∀ {n}, Tree α n → (Fin n → M) → M → Prop
  | _, .bot, _, _ => False
  | _, .equal x y, b, p => test E C.equal P R (Sum.elim v b x) (Sum.elim v b y) p
  | _, .member x y, b, p => test E C.member P R (Sum.elim v b x) (Sum.elim v b y) p
  | _, .neg t, b, p => negative E P R (forces t b) p
  | _, .conj t u, b, p => forces t b p ∧ forces u b p
  | _, .ex t, b, p => denseAt E P R
      (fun q => ∃ x, isName E P x ∧ x ∈ A ∧ forces t (Fin.snoc b x) q) p

def represented (P : M) (F : M → Prop) := ∃ d, ∀ p, E p d ↔ E p P ∧ F p

end JointFoundations.FND02.Core.ForcingSyntax

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02

def parseCorrect_type : Prop :=
  ∀ {M : Type w} (E : M → M → Prop) {α : Type} {n : ℕ}
    (t : L.BoundedFormula α n) (v : α → M) (b : Fin n → M),
    ForcingSyntax.truth E v (parse t) b ↔ @BoundedFormula.Realize L M (interpret E) α n t v b

def forcingFormula_type : Prop :=
  ∀ (C : Atomic.Codes) {α β : Type} {n : ℕ} (t : Tree α n)
    (P R p : β) (D : Form (Option β)) (v : α → β) (b : Fin n → β),
    ∃ f : Form β, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (s : β → M),
      satisfies E f s ↔ forces E C (s P) (s R)
        {x | satisfies E D (fun i => i.elim x s)} (s ∘ v) t (s ∘ b) (s p)

def forcingLaws_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (P R : M), Forcing.isPreorder E P R →
    ∀ C : Atomic.Codes, Atomic.regular E P R (Atomic.test E C.member P R) →
    Atomic.regular E P R (Atomic.test E C.equal P R) →
    ∀ (A : Set M) {α : Type} {n : ℕ} (v : α → M) (t : Tree α n) (b : Fin n → M),
      good E P R (forces E C P R A v t b)

def forcingSets_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ (P R : M) (C : Atomic.Codes) (D : ClassCode M) {α : Type} {n : ℕ}
      (v : α → M) (t : Tree α n) (b : Fin n → M),
      let F := forces E C P R (classSet E D) v t b
      represented E P F ∧ represented E P (fun p => F p ∨ negative E P R F p) ∧
      ∀ u : Tree α (n+1), represented E P (fun p => ∃ x, Names.isName E P x ∧
        x ∈ classSet E D ∧ forces E C P R (classSet E D) v u (Fin.snoc b x) p)

end Specs.JointFoundations.FND02
