import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D03_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Realization

namespace JointGeometry.ForcedCubeSpec

open JoinProgramSpec (Program)
open FramedArithmeticSpec (additionProgram multiplicationProgram affinePoint)
open RealizationSpec

/-- The prescribed relations of a program, together with its initial register labels. -/
structure ProgramRelations (P L : Type) (p l : Nat) where
  initialPoints : Fin p → P
  initialLines : Fin l → L
  incidences : List (P × L) := []
  distinctPoints : List (P × P) := []
  distinctLines : List (L × L) := []

/-- Label each register and impose the two incidences and argument inequality
of each join and meet. The label maps can identify registers. -/
def programRelations {P L : Type} {p l p' l' : Nat} :
    Program p l p' l' → (Fin p' → P) → (Fin l' → L) → ProgramRelations P L p l
  | .done, points, lines => ⟨points, lines, [], [], []⟩
  | .join i j rest, points, lines =>
    let r := programRelations rest points lines
    let result := r.initialLines (Fin.last _)
    { initialPoints := r.initialPoints
      initialLines := r.initialLines ∘ Fin.castSucc
      incidences := (r.initialPoints i, result) :: (r.initialPoints j, result) :: r.incidences
      distinctPoints := (r.initialPoints i, r.initialPoints j) :: r.distinctPoints
      distinctLines := r.distinctLines }
  | .meet i j rest, points, lines =>
    let r := programRelations rest points lines
    let result := r.initialPoints (Fin.last _)
    { initialPoints := r.initialPoints ∘ Fin.castSucc
      initialLines := r.initialLines
      incidences := (result, r.initialLines i) :: (result, r.initialLines j) :: r.incidences
      distinctPoints := r.distinctPoints
      distinctLines := (r.initialLines i, r.initialLines j) :: r.distinctLines }

-- Point labels 0–3 are the frame, 4 is the unknown, 5 is the affine unit,
-- 6 is the square, and 7 is the common output.
def additionPoints : Fin 12 → Fin 23 := ![0, 1, 2, 3, 5, 5, 8, 9, 10, 11, 12, 7]
def squarePoints : Fin 12 → Fin 23 := ![0, 1, 2, 3, 4, 4, 13, 14, 15, 16, 17, 6]
def cubePoints : Fin 12 → Fin 23 := ![0, 1, 2, 3, 6, 4, 18, 19, 20, 21, 22, 7]

def additionLines : Fin 10 → Fin 28 := Fin.castAdd 18
def squareLines : Fin 9 → Fin 28 := Fin.natAdd 10 ∘ Fin.castAdd 9
def cubeLines : Fin 9 → Fin 28 := Fin.natAdd 19

def additionRelations := programRelations additionProgram additionPoints additionLines
def squareRelations := programRelations multiplicationProgram squarePoints squareLines
def cubeRelations := programRelations multiplicationProgram cubePoints cubeLines

/-- Rationally framed incidence constraints for two successive products and
the sum of two units. In characteristic zero the prime subfield is rational.
The extra incidence and nonincidence put the unknown on the finite axis. -/
def configuration {F : Type*} [Field F] : Configuration (⊥ : Subfield F) (Fin 23) (Fin 28) where
  incidences := (4, 1) :: additionRelations.incidences ++
    squareRelations.incidences ++ cubeRelations.incidences
  nonincidences := [(4, 0)]
  distinctPoints := additionRelations.distinctPoints ++
    squareRelations.distinctPoints ++ cubeRelations.distinctPoints
  distinctLines := additionRelations.distinctLines ++
    squareRelations.distinctLines ++ cubeRelations.distinctLines
  fixedPoints :=
    [(0, ⟨![0, 0, 1], fun h => one_ne_zero (congrFun h (2 : Fin 3))⟩),
     (1, ⟨![1, 0, 0], fun h => one_ne_zero (congrFun h (0 : Fin 3))⟩),
     (2, ⟨![0, 1, 0], fun h => one_ne_zero (congrFun h (1 : Fin 3))⟩),
     (3, ⟨![1, 1, 1], fun h => one_ne_zero (congrFun h (2 : Fin 3))⟩),
     (5, ⟨![1, 0, 1], fun h => one_ne_zero (congrFun h (2 : Fin 3))⟩)]

def configurationType :=
  ∀ {F : Type*} [Field F], Configuration (⊥ : Subfield F) (Fin 23) (Fin 28)

def forcesCube : Prop :=
  ∀ {F : Type*} [Field F] [CharZero F] (r : Assignment F (Fin 23) (Fin 28)),
    IsRealization configuration r →
      ∃ a : F, r.point 4 = affinePoint (LinearEquiv.refl F _) a 0 ∧ a ^ 3 = 2

def realizationOfRoot : Prop :=
  ∀ {F : Type*} [Field F] [CharZero F] (a : F), a ^ 3 = 2 →
    ∃ r : Assignment F (Fin 23) (Fin 28),
      IsRealization configuration r ∧ r.point 4 = affinePoint (LinearEquiv.refl F _) a 0

end JointGeometry.ForcedCubeSpec
