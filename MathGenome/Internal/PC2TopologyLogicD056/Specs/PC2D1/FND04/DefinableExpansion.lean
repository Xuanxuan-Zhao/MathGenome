import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ACA
import Mathlib.Data.Nat.Pairing

namespace PC2D1.FND04.DefinableExpansion
open Arithmetic FirstOrder Function
universe w
variable {M : Type w} [I : (lang [1]).Structure M] [Nonempty M]

@[instance_reducible] def reduct (M : Type w) [J : (lang [1]).Structure M] :
    (lang []).Structure M where
  funMap := J.funMap
  RelMap := fun r => Fin.elim0 r.val

attribute [local instance] reduct

def SatisfiesPAX (M : Type w) [(lang [1]).Structure M] [Nonempty M] :=
  ∀ s ∈ PAX, ∀ ρ : Nat → M, s.val.toFOL.Realize ρ

/-- Only variables in the finite free support of B other than x contribute parameters. -/
def Represents (U : Set M) (B : Fm [1]) (x : Nat) (b : Nat → M) :=
  ∀ m, m ∈ U ↔ B.toFOL.Realize (update b x m)

def sets (M : Type w) [(lang [1]).Structure M] [Nonempty M] : Set (Set M) :=
  {U | ∃ B x b, Represents U B x b}

def predicate (M : Type w) [J : (lang [1]).Structure M] : Set M :=
  {m | J.RelMap (n := 1) ⟨0,rfl⟩ (fun _ => m)}

def liftTerm : Tm [] → Tm [1]
  | .var i => .var (Nat.pair 0 i)
  | .func f v => .func f (fun i => liftTerm (v i))

def insertDef (B : Nat → Fm [1]) (x : Nat → Nat) (u : Nat) (t : Tm [1]) :=
  (B u).subst (update (fun i => Language.Term.var (Nat.pair (u+1) i)) (x u) t)

def translate (B : Nat → Fm [1]) (x : Nat → Nat) : TwoSort.Formula → Fm [1]
  | .equal s t => .equal (liftTerm s) (liftTerm t)
  | .mem t u => insertDef B x u (liftTerm t)
  | .setEq u v =>
    let p := insertDef B x u (.var (Nat.pair 0 0))
    let q := insertDef B x v (.var (Nat.pair 0 0))
    .all (Nat.pair 0 0) ((p.imp q).conj (q.imp p))
  | .neg a => .neg (translate B x a)
  | .imp a c => .imp (translate B x a) (translate B x c)
  | .all i a => .all (Nat.pair 0 i) (translate B x a)
  | .allSet _ _ => .falsum -- excluded by IsArithmetic

def env (ρ : Nat → M) (b : Nat → Nat → M) (n : Nat) :=
  match n.unpair.1 with
  | 0 => ρ n.unpair.2
  | u+1 => b u n.unpair.2

namespace Expected
def substitution : Prop :=
  ∀ {D : Type w} [(lang [1]).Structure D] [Nonempty D]
    (S : Set (Set D)) [Nonempty S] (η : Nat → S)
    (B : Nat → Fm [1]) (x : Nat → Nat) (b : Nat → Nat → D),
    (∀ u, Represents (η u).val (B u) (x u) (b u)) →
    ∀ a : TwoSort.Formula, a.IsArithmetic → ∀ ρ : Nat → D,
      (translate B x a).toFOL.Realize (env ρ b) ↔ a.Realize S ρ η

def expansion : Prop :=
  ∀ (D : Type w) [(lang [1]).Structure D] [Nonempty D], SatisfiesPAX D →
    ∃ h : predicate D ∈ sets D,
      letI : Nonempty (sets D) := ⟨⟨_, h⟩⟩
      TwoSort.Models (sets D) TwoSort.ACA
end Expected
end PC2D1.FND04.DefinableExpansion
