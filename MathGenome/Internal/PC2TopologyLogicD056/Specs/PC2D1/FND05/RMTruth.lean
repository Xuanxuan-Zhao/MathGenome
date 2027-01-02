import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMDecisions

namespace PC2D1.FND05.RMTruth
open PC2D1.FND04 TwoSort RM RMModelData RMPrincipal RMDecisions
open Arithmetic (zero succ)
local notation "Z" => (zero : Tm)
local infixr:35 " ⋏ " => both
local infixr:32 " ⋎ " => either
local infixr:28 " ⟹ " => entails
local infix:26 " ⟺ " => equiv
local infix:50 " ≐ " => eq
local infixr:65 " ⋆ " => pair

def leastName (U : Nat) (i j : Tm) :=
  sameName U i j ⋏ every fun h => below h j ⟹ no (sameName U i h)

def quotientDomain (U D : Nat) :=
  (every fun i => has D i ⟺ leastName U i i) ⋏
  every fun i => someNum fun j => has D j ⋏ leastName U i j

/-- Convert a cons list of representatives to the list of corresponding variableList. -/
def variableList (xs ts : Tm) :=
  trace (fun prev q => q ≐ Z ⋆ Z ⋎
    someNum fun x => someNum fun r => someNum fun u =>
      prev (r ⋆ u) ⋏ q ≐ (x ⋆ r) ⋆ (variableCode x ⋆ u)) (xs ⋆ ts)

def output (U : Nat) (f ts i : Tm) :=
  named U (equalityCode (appCode f ts) (variableCode i))

def interpretation (L U D F R : Nat) :=
  every fun f => every fun k => every fun xs => tupleP D k xs ⟹
    (someNum fun ts => variableList xs ts) ⋏
    every fun ts => variableList xs ts ⟹
      (letter L Z f k ⟹ someNum fun i => output U f ts i ⋏
        (every fun h => below h i ⟹ no (output U f ts h)) ⋏
        every fun j => has F ((f ⋆ xs) ⋆ j) ⟺ leastName U i j) ⋏
      (letter L one f k ⟹ (has R (f ⋆ xs) ⟺ named U (atomCode f ts)))

def represents (k xs b d : Tm) :=
  every fun i => below i k ⟹ someNum fun x => entry xs i x ⋏ reads b d i x

def restriction (L U D S : Nat) :=
  every fun k => every fun xs => tupleP D k xs ⟹
    (someNum fun b => someNum fun d => represents k xs b d) ⋏
    every fun b => every fun d => represents k xs b d ⟹
      every fun a => form L k a ⟹ (holds S a xs ⟺ decision U k a b d)

/-- Test a term's graph by assigning the unused slot k to its proposed value. -/
def termGraphs (L U D F : Nat) :=
  every fun k => every fun xs => every fun t =>
    tupleP D k xs ⋏ checked L (fun x => below x k) one t ⟹
    (someNum fun y => has D y ⋏ evalP F xs Z t y) ⋏
    every fun b => every fun d => represents k xs b d ⟹
      every fun y => has D y ⋏ reads b d k y ⟹
        (evalP F xs Z t y ⟺ decision U (succ k) (equalityCode t (variableCode k)) b d)

def realization (L T U D F R S : Nat) :=
  quotientDomain U D ⋏ interpretation L U D F R ⋏ termGraphs L U D F ⋏
    restriction L U D S ⋏ modelP L T D F R S

namespace Expected
def truth : Prop := ∀ L T I : Nat,
  let G := max L (max T I) + 1
  let U := G+1
  Derives RCA0 (.imp ((theoryP L T ⋏ coveringP L T I) 0)
    (.exSet G (.conj (commitments L T I G 0)
      (.exSet U (.conj (table L T G U 0)
        (.exSet (U+1) (.exSet (U+2) (.exSet (U+3) (.exSet (U+4)
          (realization L T U (U+1) (U+2) (U+3) (U+4) 0))))))))))
end Expected
end PC2D1.FND05.RMTruth
