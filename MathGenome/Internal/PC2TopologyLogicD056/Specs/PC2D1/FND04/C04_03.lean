import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_01

namespace PC2D1.FND04.TheoryT.C04_03
open Judgment Expr

structure Decl where
  params : Ctx
  body : Expr
  classifier : Option Expr

/-- Newest first, with permanent numbers in declaration order. -/
abbrev Book := List Decl
inductive Entry : Book → Nat → Decl → Prop where
  | here {B d} : Entry (d :: B) B.length d
  | prior {B i d e} : Entry B i d → Entry (e :: B) i d

def pack : List Expr → Expr
  | [] => atom .unit
  | a :: s => join a (pack s)

def call (i : Nat) (s : List Expr) := join (atom (.extra i)) (pack s)

def ordinary : Head → Prop
  | .extra _ => False
  | _ => True

/-- Raw binding trees with saturated definition occurrences. -/
inductive Raw (B : Book) : Expr → Prop where
  | variable (i) : Raw B (var i)
  | constant {h} : ordinary h → Raw B (atom h)
  | binary {t u} : Raw B t → Raw B u → Raw B (join t u)
  | bind {t} : Raw B t → Raw B (scope t)
  | use {i d s} : Entry B i d → List.length s = d.params.length →
      (∀ a ∈ s, Raw B a) → Raw B (call i s)

/-- Finite premises for two equal substitutions. On the diagonal the
extra checks are repetitions and reflexivity of component typings. -/
inductive Inputs (Γ : Ctx) : Ctx → List Expr → List Expr → List Judgment → Prop where
  | nil : Inputs Γ [] [] [] [valid Γ]
  | cons {Δ s t ps A a b} : Inputs Γ Δ s t ps →
      Inputs Γ (A :: Δ) (a :: s) (b :: t)
        (ty Δ A :: tm Γ a (inst A s) :: tm Γ b (inst A t) ::
          tmEq Γ a b (inst A s) :: ps)

inductive Extra (B : Book) : List Judgment → Judgment → Prop where
  | intro {Γ i d s ps} : Entry B i d → Inputs Γ d.params s s ps →
      Extra B ps (has Γ (call i s) (d.classifier.map (fun A => inst A s)))
  | unfoldDef {Γ i d s ps} : Entry B i d → Inputs Γ d.params s s ps →
      Extra B ps (equal Γ (call i s) (inst d.body s) (d.classifier.map (fun A => inst A s)))
  | congr {Γ i d s t ps} : Entry B i d → Inputs Γ d.params s t ps →
      Extra B ps (equal Γ (call i s) (call i t) (d.classifier.map (fun A => inst A s)))

def rules (B : Book) : Rules := { base with extension := Extra B }

inductive Ordered : Book → Prop where
  | nil : Ordered []
  | add {B d} : Ordered B → (∀ A ∈ d.params, Raw B A) → Raw B d.body → (∀ A ∈ d.classifier, Raw B A) →
      Provable (rules B) (has d.params d.body d.classifier) → Ordered (d :: B)

abbrev Table := Nat → Expr

/-- The second projection decodes the right-associated argument list.
The first projection only reads it at the reserved call tag. -/
def fold (b : Table) : Expr → Expr × List Expr
  | var i => (var i, [])
  | atom h => (atom h, [])
  | scope t => (scope (fold b t).1, [])
  | join t u =>
    let x := fold b t
    let y := fold b u
    (match t with
      | atom (.extra i) => inst (b i) y.2
      | _ => join x.1 y.1, x.1 :: y.2)

def expand (b : Table) (t : Expr) := (fold b t).1

def compile : Book → Table
  | [] => fun _ => atom .unit
  | d :: B => fun i => if i = B.length then expand (compile B) d.body else compile B i

def translate (f : Expr → Expr) : Judgment → Judgment
  | valid Γ => valid (Γ.map f)
  | has Γ t C => has (Γ.map f) (f t) (C.map f)
  | equal Γ t u C => equal (Γ.map f) (f t) (f u) (C.map f)

def Old : Judgment → Prop
  | valid Γ => ∀ A ∈ Γ, Raw [] A
  | has Γ t C => (∀ A ∈ Γ, Raw [] A) ∧ Raw [] t ∧ ∀ A ∈ C, Raw [] A
  | equal Γ t u C => (∀ A ∈ Γ, Raw [] A) ∧ Raw [] t ∧ Raw [] u ∧ ∀ A ∈ C, Raw [] A

namespace Expected
def expansion : Prop := ∀ {B}, Ordered B →
  let f := expand (compile B)
  (∀ {i d}, Entry B i d → ∀ s, f (call i s) = inst (f d.body) (s.map f)) ∧
  (∀ {e}, Raw B e → ∀ σ, (∀ i, Raw B (σ i)) → f (subst σ e) = subst (fun i => f (σ i)) (f e)) ∧
  (∀ {e}, Raw B e → ∀ s, (∀ a ∈ s, Raw B a) → f (inst e s) = inst (f e) (s.map f)) ∧
  (∀ {j}, Provable (rules B) j → T (translate f j)) ∧
  (∀ {j}, Old j → translate f j = j ∧ (Provable (rules B) j → T j))
end Expected
end PC2D1.FND04.TheoryT.C04_03
