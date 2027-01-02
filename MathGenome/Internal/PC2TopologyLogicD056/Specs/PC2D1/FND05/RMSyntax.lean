import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMModelData

namespace PC2D1.FND05.RMSyntax
open PC2D1.FND04 TwoSort RM RMModelData
open Arithmetic (zero succ add)
open RMRecords (v)
local notation "Z" => (zero : Tm)
local notation "D" => Derives RCA0
local infixr:35 " ⋏ " => both
local infixr:32 " ⋎ " => either
local infixr:28 " ⟹ " => entails
local infix:26 " ⟺ " => equiv
local infix:50 " ≐ " => eq
local infixr:65 " ⋆ " => pair

def uniqueOutput (p : Tm → Pred) :=
  someNum fun y => p y ⋏ every fun z => p z ⟹ z ≐ y

def conjunction (a b : Tm) := negCode (impCode a (negCode b))
def truth := allCode Z (equalityCode (variableCode Z) (variableCode Z))

/-- Fold left over a beta record, with a closed empty conjunction. -/
def foldP (n b d c : Tm) :=
  someNum fun r => someNum fun s =>
    reads r s Z truth ⋏ reads r s n c ⋏
    every fun i => below i n ⟹ someNum fun a => someNum fun u =>
      reads r s i a ⋏ reads b d i u ⋏ reads r s (succ i) (conjunction a u)

def each (n b d : Tm) (p : Tm → Pred) :=
  every fun i => below i n ⟹ someNum fun x => reads b d i x ⋏ p x

/-- Rename the free slots to [k+l,k+l+k), then substitute the
target names from the record. Each step allows alpha conversion. -/
def pass (L : Nat) (second : Bool) (k l b d a c : Tm) :=
  someNum fun r => someNum fun s =>
    reads r s Z a ⋏ reads r s k c ⋏
    every fun i => below i k ⟹ someNum fun u => someNum fun w => someNum fun x =>
      reads r s i u ⋏ reads r s (succ i) w ⋏ reads b d i x ⋏
      (let z := add (add k l) i
       if second then inst L z (variableCode x) u w else inst L i (variableCode z) u w)

def substP (L : Nat) (k l b d a c : Tm) :=
  someNum fun u => pass L false k l b d a u ⋏ pass L true k l b d u c

def validInput (L : Nat) (k l b d a : Tm) :=
  form L k a ⋏ each k b d (fun x => below x l)

def refinement (L T : Nat) (b d i n : Tm) :=
  every fun j => no (below j i) ⋏ no (below n j) ⟹
    someNum fun u => reads b d j u ⋏ form L j u ⋏
      (below j n ⟹ someNum fun w => reads b d (succ j) w ⋏ impliesP T (succ j) w u)

namespace Expected
def closures : Prop := ∀ e : Bool, D (uniqueOutput (closureP e (v 0) (v 1)) 2)
def folds : Prop := D (uniqueOutput (foldP (v 0) (v 1) (v 2)) 3)
def parsing : Prop := ∀ L : Nat, D (.imp (language L) (.exSet (L+1)
  ((every fun k => every fun a => has (L+1) (k ⋆ a) ⟺ form L k a) 0)))

def substitution : Prop := ∀ L : Nat, D (.imp (language L) (.exSet (L+1)
  ((every fun k => every fun l => every fun b => every fun d => every fun a =>
    validInput L k l b d a ⟹ someNum fun c =>
      (let key := k ⋆ l ⋆ b ⋆ d ⋆ a
       has (L+1) (key ⋆ c) ⋏ substP L k l b d a c ⋏
       (every fun z => has (L+1) (key ⋆ z) ⟹ z ≐ c) ⋏
       (every fun z => substP L k l b d a z ⟹ form L l z))) 0)))

def chains : Prop := ∀ L T, D ((theoryP L T ⟹
  every fun b => every fun d => every fun i => every fun n =>
    no (below n i) ⋏ refinement L T b d i n ⟹
    every fun a => every fun c => reads b d i a ⋏ reads b d n c ⟹ impliesP T n c a) 0)

def logic : Prop := ∀ L T, D ((theoryP L T ⟹ every fun k => every fun a =>
  form L k a ⟹
  impliesP T k a truth ⋏
  (every fun b => form L k b ⟹
    (consistentP L T k a ⟹ no (impliesP T k a b ⋏ impliesP T k a (negCode b))) ⋏
    (every fun l => no (below l k) ⟹ impliesP T k a b ⟹ impliesP T l a b) ⋏
    (every fun c => form L k c ⟹
      (impliesP T k a b ⋏ impliesP T k b c ⟹ impliesP T k a c) ⋏
      (impliesP T k a b ⋏ impliesP T k a (impCode b c) ⟹ impliesP T k a c) ⋏
      (impliesP T k a (negCode b) ⟹ impliesP T k a (impCode b c)) ⋏
      (impliesP T k a c ⟹ impliesP T k a (impCode b c)))) ⋏
  (belongs T false k a ⟺ derivesP L T a) ⋏
  (every fun n => every fun b => every fun d => every fun c =>
    each n b d (form L k) ⋏ foldP n b d c ⟹
      form L k c ⋏ (impliesP T k a c ⟺ each n b d (impliesP T k a)))) 0)

def replacement : Prop := ∀ L T, D ((theoryP L T ⟹ every fun k => every fun a =>
  every fun x => every fun u => every fun s => every fun t => every fun c => every fun e =>
    form L k a ⋏ form L k (equalityCode s t) ⋏ form L k c ⋏ form L k e ⋏
    inst L x s u c ⋏ inst L x t u e ⋏ impliesP T k a (equalityCode s t) ⋏
    impliesP T k a c ⟹ impliesP T k a e) 0)

def witnesses : Prop := ∀ L T, D ((theoryP L T ⟹ every fun k => every fun a =>
  form L k a ⟹
  (consistentP L T k a ⟹ consistentP L T (succ k) a) ⋏
  (every fun x => every fun u => form L k (exCode x u) ⟹
    (every fun t => every fun c => checked L anyName one t ⋏ inst L x t u c ⋏
      form L k c ⋏ impliesP T k a c ⟹ impliesP T k a (exCode x u)) ⋏
    (every fun c => inst L x (variableCode k) u c ⋏
      consistentP L T k a ⋏ impliesP T k a (exCode x u) ⟹
      consistentP L T (succ k) (conjunction a c)))) 0)

def transport : Prop := ∀ L T, D ((theoryP L T ⟹ every fun k => every fun l =>
  every fun b => every fun d => every fun a => every fun c =>
  validInput L k l b d a ⋏ substP L k l b d a c ⟹
  (belongs T false k a ⟹ belongs T false l c) ⋏
  (every fun z => substP L k l b d a z ⟹ impliesP T l c z)) 0)
end Expected
end PC2D1.FND05.RMSyntax
