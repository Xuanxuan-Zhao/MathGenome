import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PAUnits
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PACollect

namespace PC2D1.FND04.PARecordExist
open Arithmetic HilbertSyntax PABase PAUnits
local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj

/-- The input formula has index and value in slots 0 and 1. All its other
free variables are parameters, moved out of the working range. -/
def entry (a : F) : F := a.subst fun
  | 0 => v 0
  | 1 => v 1
  | n+2 => v (n+20)

def readAt (b d i u : T) : F := betaGraph.subst fun
  | 0 => b
  | 1 => d
  | 2 => i
  | 3 => u
  | n => v n

def each (p : F) : F := .all 0 (Arithmetic.lt (v 0) (v 2) ⟹ p)
def small (a : F) : F := each (.ex 1 (Arithmetic.le (v 1) (v 3) ⋏ entry a))
def recorded (a : F) : F :=
  each (.ex 1 (Arithmetic.le (v 1) (v 3) ⋏ entry a ⋏ readAt (v 10) (v 4) (v 0) (v 1)))

/-- Slots 2,3,4 are L,K,d. Even for multivalued relations the record
selects a bounded witness at each index. -/
def boundedBody (a : F) : F :=
  small a ⟹ large (v 2) (v 3) (v 4) ⟹ Formula.ex 10 (recorded a)
def existenceBody (a : F) : F :=
  each (.ex 1 (entry a)) ⟹ Formula.ex 3 (small a ⋏
    Formula.ex 4 (large (v 2) (v 3) (v 4) ⋏ Formula.ex 10 (recorded a)))

/-- Old b,d are in 20,21. Slot 2 is the length of the preserved prefix. -/
def preserves : F :=
  each (.all 1 (readAt (v 20) (v 21) (v 0) (v 1) ⟹
    readAt (v 10) (v 4) (v 0) (v 1)))
def appendBody : F :=
  .ex 4 (.ex 10 (preserves ⋏ readAt (v 10) (v 4) (v 2) (v 22)))
def restrictBody : F :=
  Arithmetic.le (v 2) (v 23) ⟹ Formula.ex 4 (.ex 10 preserves)

namespace Expected
def bounded : Prop := ∀ a, Proves PA (close (boundedBody a))
def existence : Prop := ∀ a, Proves PA (close (existenceBody a))
def append : Prop := Proves PA (close appendBody)
def restrict : Prop := Proves PA (close restrictBody)
end Expected
end PC2D1.FND04.PARecordExist
