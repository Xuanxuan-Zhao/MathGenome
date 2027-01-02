import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntax

namespace PC2D1.FND05.RMPrincipal
open PC2D1.FND04 TwoSort RM RMModelData RMSyntax
open Arithmetic (zero succ)
local notation "Z" => (zero : Tm)
local notation "D" => Derives RCA0
local infixr:35 " ⋏ " => both
local infixr:28 " ⟹ " => entails
local infix:50 " ≐ " => eq
local infixr:65 " ⋆ " => pair

/-- The argument record has declared length k and beta parameters b,d.
The last coordinate permits arbitrary repetitions of a task. -/
def stage (k a b d r : Tm) := (k ⋆ a ⋆ b ⋆ d) ⋆ r

def listed (I : Nat) (s a : Tm) := someNum fun i => has I (i ⋆ s ⋆ a)

def scheduled (L T : Nat) (s a next : Tm) :=
  every fun k => every fun x => every fun u => every fun b => every fun d => every fun r =>
    let e := exCode x u
    s ≐ stage k e b d r ⋏ validInput L k s b d e ⟹
      someNum fun y => someNum fun w =>
        substP L k s b d e (exCode y w) ⋏ form L s (exCode y w) ⋏
        (impliesP T s a (exCode y w) ⟹ someNum fun c =>
          inst L y (variableCode s) w c ⋏ form L (succ s) c ⋏
          consistentP L T (succ s) (conjunction a c) ⋏
          impliesP T (succ s) next (conjunction a c) ⋏ impliesP T (succ s) next c)

def commitments (L T I G : Nat) :=
  (someNum fun a => has G (Z ⋆ a) ⋏ impliesP T Z a truth) ⋏
  every fun s => someNum fun a =>
    has G (s ⋆ a) ⋏ (every fun z => has G (s ⋆ z) ⟹ z ≐ a) ⋏
    listed I s a ⋏ isolatesP L T s a ⋏
    someNum fun next => has G (succ s ⋆ next) ⋏
      impliesP T (succ s) next a ⋏ scheduled L T s a next

namespace Expected
/-- All codes, even malformed ones, are visited beyond every bound
at a stage containing all names in the supplied tuple. -/
def cofinal : Prop := D ((every fun k => every fun a => every fun b => every fun d =>
  every fun n => someNum fun r =>
    let s := stage k a b d r
    below n s ⋏ each k b d (fun x => below x s)) 0)

def principal : Prop := ∀ L T I : Nat,
  D (.imp ((theoryP L T ⋏ coveringP L T I) 0)
    (.exSet (max L (max T I) + 1) (commitments L T I (max L (max T I) + 1) 0)))
end Expected
end PC2D1.FND05.RMPrincipal
