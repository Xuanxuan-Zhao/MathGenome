import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_JoinProgram

namespace JointGeometry.FramedArithmeticSpec

open JoinProgramSpec

abbrev Coordinates (F : Type*) [Field F] := (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)

/-- The coordinates use the last homogeneous coordinate for the affine chart. -/
def affinePoint {F : Type*} [Field F] (e : Coordinates F) (x y : F) : Point F :=
  ProjectiveSpec.projectivity e
    (Projectivization.mk F ![x, y, 1] (fun h => one_ne_zero (congrFun h (2 : Fin 3))))

def horizontalIdeal {F : Type*} [Field F] (e : Coordinates F) : Point F :=
  ProjectiveSpec.projectivity e
    (Projectivization.mk F ![1, 0, 0] (fun h => one_ne_zero (congrFun h (0 : Fin 3))))

def verticalIdeal {F : Type*} [Field F] (e : Coordinates F) : Point F :=
  ProjectiveSpec.projectivity e
    (Projectivization.mk F ![0, 1, 0] (fun h => one_ne_zero (congrFun h (1 : Fin 3))))

def affinePointType := ∀ {F : Type*} [Field F], Coordinates F → F → F → Point F
def additionProgramType := Program 6 0 12 10
def multiplicationProgramType := Program 6 0 12 9

/-- The initial registers are O, U, V, S, A, B. Construct the line at infinity,
the two axes, the two unit points, and the transfer direction. -/
def frameSetup {p l : Nat} (rest : Program 9 6 p l) : Program 6 0 p l :=
  .join 1 2 <| .join 0 1 <| .join 0 2 <| .join 3 2 <| .meet 3 1 <|
  .join 3 1 <| .meet 4 2 <| .join 6 7 <| .meet 5 0 rest

/-- Transfer B to the vertical axis, form the affine corner, and project
it along the transfer direction onto the horizontal axis. -/
def additionProgram : Program 6 0 12 10 :=
  frameSetup <|
  .join 5 8 <| .meet 6 2 <| .join 4 2 <| .join 9 1 <|
  .meet 7 8 <| .join 10 8 <| .meet 9 1 .done

/-- Transfer A to the vertical axis and project it back along the direction
of the line through the vertical unit point and B. -/
def multiplicationProgram : Program 6 0 12 9 :=
  frameSetup <|
  .join 4 8 <| .meet 6 2 <| .join 7 5 <| .meet 7 0 <|
  .join 9 10 <| .meet 8 1 .done

/-- The specified output is obtained, and any execution has that output.
Input registers are allowed to contain the same point. -/
def Computes {F : Type*} [Field F] {l : Nat} (program : Program 6 0 12 l)
    (frame : Frame F) (inputs : Fin 2 → Point F) (output : Point F) : Prop :=
  (∃ points lines, Executes program frame inputs points lines ∧ points 11 = output) ∧
  ∀ points lines, Executes program frame inputs points lines → points 11 = output

/-- A frame determines an affine chart and an axis. The two programs work
uniformly on the finite points of that axis over any commutative field. -/
def framedArithmetic : Prop :=
  ∀ {F : Type*} [Field F] (frame : Frame F),
    ∃ (e : Coordinates F) (infinity axis : Line F)
      (chart : (F × F) ≃ {p : Point F // ¬ Incident p infinity}),
      (∀ i, frame.val i =
        (![affinePoint e 0 0, horizontalIdeal e, verticalIdeal e, affinePoint e 1 1] :
          Fin 4 → Point F) i) ∧
      Incident (horizontalIdeal e) infinity ∧ Incident (verticalIdeal e) infinity ∧
      Incident (affinePoint e 0 0) axis ∧ Incident (horizontalIdeal e) axis ∧
      (∀ x y, (chart (x, y)).val = affinePoint e x y) ∧
      (∀ x y, Incident (affinePoint e x y) axis ↔ y = 0) ∧
      ∀ a b : F,
        Computes additionProgram frame ![affinePoint e a 0, affinePoint e b 0]
          (affinePoint e (a + b) 0) ∧
        Computes multiplicationProgram frame ![affinePoint e a 0, affinePoint e b 0]
          (affinePoint e (a * b) 0)

end JointGeometry.FramedArithmeticSpec
