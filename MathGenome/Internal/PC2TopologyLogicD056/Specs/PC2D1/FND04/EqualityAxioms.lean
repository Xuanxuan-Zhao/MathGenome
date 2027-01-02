import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Deductions

namespace PC2D1.FND04.EqualityAxioms
open FirstOrder FOL Deductions
universe u v
variable {L : Language.{u,v}} {e : Bool}

noncomputable def close (A : Formula L e) := A.fv.toList.foldr Formula.all A

def instances (T : Set (Formula L e)) : Set (Formula L e) :=
  {B | ∃ A ∈ T, ∃ σ, A.subst σ = B}

inductive Rel (L : Language.{u,v}) : Nat → Type v
  | old {n} (r : L.Relations n) : Rel L n
  | eq : Rel L 2

def extLang (L : Language.{u,v}) : Language.{u,v} := ⟨L.Functions, Rel L⟩
abbrev ET (L : Language.{u,v}) := Term (extLang L)
abbrev EF (L : Language.{u,v}) := Pure (extLang L)

def liftTerm : Term L → ET L
  | .var i => .var i
  | .func f ts => .func f (fun i => liftTerm (ts i))

def eqn (s t : ET L) : EF L :=
  .atom (Rel.eq (L := L)) (fun i => if i.val = 0 then s else t)

def tr : WithEq L → EF L
  | .atom r ts => .atom (Rel.old r) (fun i => liftTerm (ts i))
  | .equal _ s t => eqn (liftTerm s) (liftTerm t)
  | .bot => .bot
  | .conj A B => .conj (tr A) (tr B)
  | .disj A B => .disj (tr A) (tr B)
  | .imp A B => .imp (tr A) (tr B)
  | .all x A => .all x (tr A)
  | .ex x A => .ex x (tr A)

def premises {n : Nat} (s t : Fin n → ET L) (C : EF L) :=
  (List.ofFn fun i => eqn (s i) (t i)).foldr Formula.imp C

def leftVars {n : Nat} (i : Fin n) : ET L := .var i.val
def rightVars {n : Nat} (i : Fin n) : ET L := .var (n+i.val)

local notation "V" => Language.Term.var

/-- Curried congruences, including the empty premise list at arity zero. -/
inductive Ax (L : Language.{u,v}) : EF L → Prop
  | refl : Ax L (close (eqn (V 0) (V 0)))
  | sym : Ax L (close (.imp (eqn (V 0) (V 1)) (eqn (V 1) (V 0))))
  | trans : Ax L (close (.imp (eqn (V 0) (V 1))
      (.imp (eqn (V 1) (V 2)) (eqn (V 0) (V 2)))))
  | func {n} (f : L.Functions n) : Ax L (close (premises (n := n) leftVars rightVars
      (eqn (.func f leftVars) (.func f rightVars))))
  | rel {n} (r : L.Relations n) : Ax L (close (premises (n := n) leftVars rightVars
      (.imp (.atom (Rel.old r) leftVars) (.atom (Rel.old r) rightVars))))

def axioms (L : Language.{u,v}) : Set (EF L) := {A | Ax L A}

namespace Expected
def theory : Prop := ∀ {L : Language.{u,v}} {e k : Bool} {S T : Set (Formula L e)} {A},
  Derives k (S ∪ instances T) A → Derives k (S ∪ close '' T) A

def translate : Prop := ∀ {L : Language.{u,v}} {k : Bool} {S : Set (WithEq L)} {A},
  Derives k S A → Derives k (tr '' S ∪ axioms L) (tr A)

def termReplacement : Prop := ∀ {L : Language.{u,v}} {k : Bool} (r : ET L)
    (x : Nat) (s t : ET L),
  let S := insert (eqn s t) (axioms L)
  Derives k S (eqn (r.subst (single x s)) (r.subst (single x t))) ∧
  Derives k S (eqn (r.subst (single x t)) (r.subst (single x s)))

def replacement : Prop := ∀ {L : Language.{u,v}} {k : Bool} (A : EF L)
    (x : Nat) (s t : ET L),
  let S := insert (eqn s t) (axioms L)
  Derives k S (.imp (A.inst x s) (A.inst x t)) ∧
  Derives k S (.imp (A.inst x t) (A.inst x s))
end Expected
end PC2D1.FND04.EqualityAxioms
