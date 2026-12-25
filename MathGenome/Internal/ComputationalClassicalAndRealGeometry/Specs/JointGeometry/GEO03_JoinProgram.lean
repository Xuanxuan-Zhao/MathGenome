import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Projective
import Mathlib.Data.Fin.Tuple.Basic

namespace JointGeometry.JoinProgramSpec

abbrev Point (F : Type*) [Field F] := Projectivization F (Fin 3 → F)

abbrev Line (F : Type*) [Field F] :=
  {L : Submodule F (Fin 3 → F) // ProjectiveSpec.IsLine L}

def Incident {F : Type*} [Field F] (p : Point F) (L : Line F) : Prop :=
  p ∈ ProjectiveSpec.pointSet L.val

/-- An ordered projective frame has four points, any three of which
have linearly independent homogeneous representatives. -/
def Frame (F : Type*) [Field F] :=
  {f : Fin 4 → Point F //
    ∀ e : Fin 3 ↪ Fin 4, LinearIndependent F (fun i => (f (e i)).rep)}

/-- A finite sequence of operations, indexed by its initial and final numbers
of available point and line registers. Each operation appends one register of
its output kind. Its arguments refer to registers available before the step. -/
inductive Program : Nat → Nat → Nat → Nat → Type
  | done {p l : Nat} : Program p l p l
  | join {p l p' l' : Nat} (i j : Fin p) (rest : Program p (l + 1) p' l') :
      Program p l p' l'
  | meet {p l p' l' : Nat} (i j : Fin l) (rest : Program (p + 1) l p' l') :
      Program p l p' l'

/-- An execution checks distinctness of argument values and incidence of each
result. Register assignments need not be injective. -/
def Runs {F : Type*} [Field F] {p l p' l' : Nat} :
    Program p l p' l' → (Fin p → Point F) → (Fin l → Line F) →
      (Fin p' → Point F) → (Fin l' → Line F) → Prop
  | .done, points, lines, finalPoints, finalLines =>
      points = finalPoints ∧ lines = finalLines
  | .join i j rest, points, lines, finalPoints, finalLines =>
      points i ≠ points j ∧
        ∃ L : Line F, Incident (points i) L ∧ Incident (points j) L ∧
          Runs rest points (Fin.snoc lines L) finalPoints finalLines
  | .meet i j rest, points, lines, finalPoints, finalLines =>
      lines i ≠ lines j ∧
        ∃ P : Point F, Incident P (lines i) ∧ Incident P (lines j) ∧
          Runs rest (Fin.snoc points P) lines finalPoints finalLines

/-- Start with the four ordered frame points followed by the designated input
points, and with no lines. The returned assignments include all registers. -/
def Executes {F : Type*} [Field F] {n p l : Nat} (program : Program (4 + n) 0 p l)
    (frame : Frame F) (inputs : Fin n → Point F)
    (points : Fin p → Point F) (lines : Fin l → Line F) : Prop :=
  Runs program (Fin.addCases frame.val inputs) Fin.elim0 points lines

def pointType := ∀ (F : Type*) [Field F], Type _
def lineType := ∀ (F : Type*) [Field F], Type _
def incidentType := ∀ {F : Type*} [Field F], Point F → Line F → Prop
def frameType := ∀ (F : Type*) [Field F], Type _
def programType := Nat → Nat → Nat → Nat → Type
abbrev programValue : programType := Program

def runsType := ∀ {F : Type*} [Field F] {p l p' l' : Nat},
  Program p l p' l' → (Fin p → Point F) → (Fin l → Line F) →
    (Fin p' → Point F) → (Fin l' → Line F) → Prop

def executesType := ∀ {F : Type*} [Field F] {n p l : Nat},
  Program (4 + n) 0 p l → Frame F → (Fin n → Point F) →
    (Fin p → Point F) → (Fin l → Line F) → Prop

def joinExistsUnique : Prop :=
  ∀ {F : Type*} [Field F] (P Q : Point F), P ≠ Q →
    ∃! L : Line F, Incident P L ∧ Incident Q L

def meetExistsUnique : Prop :=
  ∀ {F : Type*} [Field F] (L M : Line F), L ≠ M →
    ∃! P : Point F, Incident P L ∧ Incident P M

def runsUnique : Prop :=
  ∀ {F : Type*} [Field F] {p l p' l' : Nat} (program : Program p l p' l')
    (points : Fin p → Point F) (lines : Fin l → Line F)
    {points₁ points₂ : Fin p' → Point F} {lines₁ lines₂ : Fin l' → Line F},
    Runs program points lines points₁ lines₁ →
    Runs program points lines points₂ lines₂ →
      points₁ = points₂ ∧ lines₁ = lines₂

end JointGeometry.JoinProgramSpec
