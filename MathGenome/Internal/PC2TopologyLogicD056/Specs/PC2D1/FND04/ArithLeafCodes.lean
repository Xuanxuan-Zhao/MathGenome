import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ArithCodes

namespace PC2D1.FND04.ArithCodes.Spec
open Arithmetic SyntaxCodes HilbertSyntax

def distanceWalk : Prop := ∀ P (a : Fm P) (g : List ℕ),
  (walk (fun s i => .var (FOL.Formula.leafCode s i)) (fun _ => 0) a g).toFOL =
    a.toFOL.alphaCode g

def toFOLInjective : Prop := ∀ P, Function.Injective (Formula.toFOL (L := lang P))

def distanceTest : Prop := ∀ P (a b : Fm P), a.Alpha b ↔
  form (walk (fun g i => .var (FOL.Formula.leafCode g i)) (fun _ => 0) a []) =
  form (walk (fun g i => .var (FOL.Formula.leafCode g i)) (fun _ => 0) b [])

def distancePR : Prop := Primrec₂ FOL.Formula.leafCode

def envPR : Prop := ∀ P, Primrec₂ (fun (u : ((ℕ × ℕ) × ℕ) × List ℕ) i =>
  term (env u.1.1.1 (parse P u.1.1.2).1 u.1.2 u.2 i))

end PC2D1.FND04.ArithCodes.Spec
