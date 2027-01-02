import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMPrincipal

namespace PC2D1.FND05.RMDecisions
open PC2D1.FND04 TwoSort RM RMModelData RMSyntax RMPrincipal
open Arithmetic (zero succ)
local notation "Z" => (zero : Tm)
local infixr:35 " ⋏ " => both
local infixr:28 " ⟹ " => entails
local infix:26 " ⟺ " => equiv
local infixr:65 " ⋆ " => pair

/-- Column zero deals with formulas whose free variables already name
elements. Column one takes arbitrary beta records of name indices. -/
def named (U : Nat) (a : Tm) := has U (Z ⋆ a)
def decision (U : Nat) (k a b d : Tm) := has U (one ⋆ k ⋆ a ⋆ b ⋆ d)
def sameName (U : Nat) (i j : Tm) :=
  named U (equalityCode (variableCode i) (variableCode j))

def agreement (L T G U : Nat) :=
  every fun s => every fun p => has G (s ⋆ p) ⟹
    (every fun a => form L s a ⟹ (named U a ⟺ impliesP T s p a)) ⋏
    (every fun k => every fun a => every fun b => every fun d =>
      validInput L k s b d a ⟹
        (someNum fun c => substP L k s b d a c) ⋏
        every fun c => substP L k s b d a c ⟹
          form L s c ⋏ (decision U k a b d ⟺ named U c))

def boolean (L U : Nat) :=
  every fun s => every fun a => form L s a ⟹
    (named U (negCode a) ⟺ no (named U a)) ⋏
    every fun c => form L s c ⟹
      (named U (impCode a c) ⟺ (named U a ⟹ named U c))

def equality (L U : Nat) :=
  (every fun i => every fun j => every fun k =>
    sameName U i i ⋏ (sameName U i j ⟹ sameName U j i) ⋏
    (sameName U i j ⋏ sameName U j k ⟹ sameName U i k)) ⋏
  every fun n => every fun x => every fun a => every fun t => every fun u =>
    every fun c => every fun e =>
    form L n (equalityCode t u) ⋏ form L n c ⋏ form L n e ⋏
    inst L x t a c ⋏ inst L x u a e ⋏ named U (equalityCode t u) ⟹
    (named U c ⟺ named U e)

def instances (L U : Nat) :=
  every fun n => every fun x => every fun a => form L n (exCode x a) ⟹
    (named U (exCode x a) ⟺ someNum fun i => someNum fun c =>
      inst L x (variableCode i) a c ⋏ named U c) ⋏
    (every fun t => every fun c => checked L anyName one t ⋏
      inst L x t a c ⋏ named U c ⟹ named U (exCode x a))

def scheduledWitnesses (L G U : Nat) :=
  every fun k => every fun x => every fun a => every fun b => every fun d =>
    every fun n =>
    let e := exCode x a
    form L k e ⋏ decision U k e b d ⟹
      someNum fun r =>
      let s := stage k e b d r
      below n s ⋏ validInput L k s b d e ⋏
      someNum fun y => someNum fun u => someNum fun c => someNum fun p =>
        substP L k s b d e (exCode y u) ⋏ inst L y (variableCode s) u c ⋏
        has G (succ s ⋆ p) ⋏ form L (succ s) c ⋏ named U c

def table (L T G U : Nat) :=
  agreement L T G U ⋏ boolean L U ⋏ equality L U ⋏ instances L U ⋏ scheduledWitnesses L G U

namespace Expected
def decisions : Prop := ∀ L T I : Nat,
  let G := max L (max T I) + 1
  Derives RCA0 (.imp ((theoryP L T ⋏ coveringP L T I) 0)
    (.exSet G (.conj (commitments L T I G 0) (.exSet (G+1) (table L T G (G+1) 0)))))
end Expected
end PC2D1.FND05.RMDecisions
