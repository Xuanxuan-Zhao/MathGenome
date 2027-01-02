import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PolyChurch
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PolyCheck
import Mathlib.Data.Nat.Find

namespace PC2D1.FND04.Poly.C02_08
open Relation
universe u
variable {O : Type u}

def Normal (a : Tm O) := ∀ b, ¬ Step a b

def rounds : Nat → Tm O → Tm O
  | 0, a => a
  | k+1, a => rounds k (develop a)

def Stops (a : Tm O) := ∃ k, develop (rounds k a) = rounds k a

/-- Search for the first stationary development. The termination argument
is erased, and will be supplied for every well-typed input. -/
def normalize [DecidableEq O] (a : Tm O) (h : Stops a) : Tm O :=
  rounds (Nat.find (show ∃ k, develop (rounds k a) = rounds k a from h)) a

def compareNF [DecidableEq O] (a b : Tm O) (ha : Stops a) (hb : Stops b) :=
  decide (normalize a ha = normalize b hb)

def bottomTy (O : Type u) : Ty O := .all (.var (.bound 0))

namespace Expected
def checking : Prop := PolyCheck.Expected.checking.{u} ∧ PolyCheck.Expected.unique.{u}

def termination : Prop := ∀ {O : Type u} {s : Fragment} {d : Delta} {g : Gamma O}
    {a : Tm O} {A : Ty O}, HasType s d g a A → Stops a

def normalization : Prop := ∀ {O : Type u} [DecidableEq O] {s : Fragment} {d : Delta}
    {g : Gamma O} {a : Tm O} {A : Ty O}, HasType s d g a A → ∀ h : Stops a,
    let b := normalize a h
    ReflTransGen Step a b ∧ HasType s d g b A ∧ Normal b ∧
    (∀ c, ReflTransGen Step a c → Normal c → c = b) ∧
    (s = .simple → ReflTransGen SimpleStep a b ∧
      ∀ c, ReflTransGen SimpleStep a c → (∀ z, ¬ SimpleStep c z) → c = b)

def decision : Prop := ∀ {O : Type u} [DecidableEq O] {s t : Fragment} {d e : Delta}
    {g f : Gamma O} {a b : Tm O} {A B : Ty O}, HasType s d g a A → HasType t e f b B →
    ∀ (ha : Stops a) (hb : Stops b),
    (compareNF a b ha hb = true ↔ EqvGen Step a b) ∧
    (s = .simple → t = .simple → (compareNF a b ha hb = true ↔ EqvGen SimpleStep a b))

def typedJoin : Prop := ∀ {O : Type u} {s : Fragment} {d : Delta} {g : Gamma O}
    {a b : Tm O} {A : Ty O}, HasType s d g a A → HasType s d g b A → EqvGen Step a b →
    ∃ c, ReflTransGen Step a c ∧ ReflTransGen Step b c ∧ HasType s d g c A ∧
      (s = .simple → ReflTransGen SimpleStep a c ∧ ReflTransGen SimpleStep b c)

def consistency : Prop := ∀ {O : Type u} {d : Delta} (a : Tm O),
  ¬ HasType .poly d [] a (bottomTy O)
end Expected
end PC2D1.FND04.Poly.C02_08
