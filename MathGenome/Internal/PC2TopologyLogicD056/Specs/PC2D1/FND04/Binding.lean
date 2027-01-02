import Init

/-! FND-04, Binding and residuals. The labels carry the nonbinding data
of constructors. The two finite arities count binder slots and children.
A child's mask selects exactly the slots in scope there, nearest first
(in increasing slot order). A language can restrict the node shapes. -/
namespace PC2D1.FND04.Binding
universe u v

abbrev Var (S : Type u) := S × Nat

inductive Raw (S : Type u) (L : Type v) where
  | var (x : Var S)
  | node (sort : S) (label : L) {b n : Nat} (names : Fin b → Var S)
      (scope : Fin n → Fin b → Bool) (child : Fin n → Raw S L)

inductive Ptr (S : Type u) (L : Type v) where
  | free (x : Var S)
  | bound (sort : S) (distance : Nat)
  | node (sort : S) (label : L) {b n : Nat} (sorts : Fin b → S)
      (scope : Fin n → Fin b → Bool) (child : Fin n → Ptr S L)

variable {S : Type u} {L : Type v}

def Raw.sort : Raw S L → S
  | .var x => x.1
  | .node s _ _ _ _ => s

def Ptr.sort : Ptr S L → S
  | .free x => x.1
  | .bound s _ | .node s _ _ _ _ => s

def visible {A : Type u} {b : Nat} (slots : Fin b → A) (mask : Fin b → Bool) : List A :=
  ((List.ofFn (fun i : Fin b => i)).filter mask).map slots

/-- Distances count all visible slots, starting at zero. -/
def Ptr.Scoped : Ptr S L → List S → Prop
  | .free _, _ => True
  | .bound s k, Γ => Γ[k]? = some s
  | .node _ _ sorts scope child, Γ =>
      ∀ i, (child i).Scoped (visible sorts (scope i) ++ Γ)

def lookup [DecidableEq S] (x : Var S) : List (Var S) → Option Nat
  | [] => none
  | y :: ys => if x = y then some 0 else (lookup x ys).map Nat.succ

def Raw.erase [DecidableEq S] : Raw S L → List (Var S) → Ptr S L
  | .var x, Γ =>
      match lookup x Γ with
      | none => .free x
      | some k => .bound x.1 k
  | .node s l names scope child, Γ =>
      .node s l (fun j => (names j).1) scope
        (fun i => (child i).erase (visible names (scope i) ++ Γ))

def Raw.pointers [DecidableEq S] (t : Raw S L) : Ptr S L := t.erase []

def Raw.Alpha [DecidableEq S] (t r : Raw S L) : Prop := t.pointers = r.pointers

/-- List of occurrences, retaining multiplicity. -/
def Ptr.freeLeaves : Ptr S L → List (Var S)
  | .free x => [x]
  | .bound _ _ => []
  | .node _ _ _ _ child => (List.ofFn fun i => (child i).freeLeaves).flatten

def Ptr.FV (t : Ptr S L) : Var S → Prop := fun x => x ∈ t.freeLeaves

/-- Give the first b fresh indices to this node, then interleave the
remaining supply between the n children. The default is unreachable
for scoped inputs with a matching stack. -/
def Ptr.readback : Ptr S L → List (Var S) → (Nat → Nat) → Raw S L
  | .free x, _, _ => .var x
  | .bound s k, Γ, _ => .var (Γ[k]?.getD (s, 0))
  | .node s l (b := b) (n := n) sorts scope child, Γ, supply =>
      let names := fun j : Fin b => (sorts j, supply j.val)
      .node s l names scope (fun i =>
        (child i).readback (visible names (scope i) ++ Γ)
          (fun k => supply (b + i.val + n * k)))

def Ptr.realize (t : Ptr S L) (avoid : List (Var S)) : Raw S L :=
  let top := ((avoid ++ t.freeLeaves).map Prod.snd).foldr Nat.max 0
  t.readback [] (fun k => top + 1 + k)

def Raw.freshen [DecidableEq S] (t : Raw S L) (avoid : List (Var S)) : Raw S L :=
  t.pointers.realize avoid

/-- A finite upper bound on the support permits redundant identity entries. -/
structure Assignment (S : Type u) (L : Type v) where
  keys : List (Var S)
  value : Var S → Raw S L
  sorted : ∀ x, (value x).sort = x.1
  outside : ∀ x, x ∉ keys → value x = .var x

def Assignment.identity : Assignment S L :=
  ⟨[], Raw.var, fun _ => rfl, fun _ _ => rfl⟩

def Assignment.single [DecidableEq S] (x : Var S) (t : Raw S L) (h : t.sort = x.1) :
    Assignment S L where
  keys := [x]
  value y := if y = x then t else .var y
  sorted y := by
    by_cases e : y = x
    · subst y; simpa using h
    · simp [e, Raw.sort]
  outside y hy := by simp at hy; simp [hy]

/-- The images used for substitution are independently scoped at the root.
This recursion also makes sense on open fragments. -/
def Ptr.graft (σ : Var S → Ptr S L) : Ptr S L → Ptr S L
  | .free x => σ x
  | .bound s k => .bound s k
  | .node s l sorts scope child =>
      .node s l sorts scope (fun i => (child i).graft σ)

def Ptr.subst [DecidableEq S] (t : Ptr S L) (σ : Assignment S L) : Ptr S L :=
  t.graft (fun x => (σ.value x).pointers)

def Raw.subst [DecidableEq S] (t : Raw S L) (σ : Assignment S L) : Raw S L :=
  (t.pointers.subst σ).realize σ.keys

inductive Lam where
  | var (x : Nat)
  | app (fn arg : Lam)
  | abs (x : Nat) (body : Lam)
  deriving DecidableEq

inductive LamLabel where
  | app | abs
  deriving DecidableEq

def Lam.raw : Lam → Raw Unit LamLabel
  | .var x => .var ((), x)
  | .app f a => .node () .app (b := 0) (n := 2) Fin.elim0
      (fun _ => Fin.elim0) (fun i => if i.val = 0 then f.raw else a.raw)
  | .abs x m => .node () .abs (b := 1) (n := 1) (fun _ => ((), x))
      (fun _ _ => true) (fun _ => m.raw)

def Lam.Alpha (m n : Lam) : Prop := m.raw.Alpha n.raw

namespace Expected
def RawValue := Raw
def PtrValue := Ptr
def AssignmentValue := Assignment
def LamValue := Lam
def RawType := Type u → Type v → Type (max u v)
def PtrType := Type u → Type v → Type (max u v)
def AssignmentType := Type u → Type v → Type (max u v)
def LamType := Type
def Lam_rawType := Lam → Raw Unit LamLabel
def Lam_AlphaType := Lam → Lam → Prop
def Raw_eraseType := {S : Type u} → {L : Type v} → [DecidableEq S] → Raw S L → List (Var S) → Ptr S L
def Raw_pointersType := {S : Type u} → {L : Type v} → [DecidableEq S] → Raw S L → Ptr S L
def Raw_AlphaType := {S : Type u} → {L : Type v} → [DecidableEq S] → Raw S L → Raw S L → Prop
def Ptr_ScopedType := {S : Type u} → {L : Type v} → Ptr S L → List S → Prop
def Ptr_freeLeavesType := {S : Type u} → {L : Type v} → Ptr S L → List (Var S)
def Ptr_FVType := {S : Type u} → {L : Type v} → Ptr S L → Var S → Prop
def Ptr_readbackType := {S : Type u} → {L : Type v} → Ptr S L → List (Var S) → (Nat → Nat) → Raw S L
def Ptr_realizeType := {S : Type u} → {L : Type v} → Ptr S L → List (Var S) → Raw S L
def Raw_freshenType := {S : Type u} → {L : Type v} → [DecidableEq S] → Raw S L → List (Var S) → Raw S L
def Assignment_identityType := {S : Type u} → {L : Type v} → Assignment S L
def Assignment_singleType := {S : Type u} → {L : Type v} → [DecidableEq S] → (x : Var S) → (t : Raw S L) → t.sort = x.1 → Assignment S L
def Ptr_graftType := {S : Type u} → {L : Type v} → (Var S → Ptr S L) → Ptr S L → Ptr S L
def Ptr_substType := {S : Type u} → {L : Type v} → [DecidableEq S] → Ptr S L → Assignment S L → Ptr S L
def Raw_substType := {S : Type u} → {L : Type v} → [DecidableEq S] → Raw S L → Assignment S L → Raw S L
end Expected
end PC2D1.FND04.Binding
