import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Modal
import Mathlib.Basic.Finite.Defs

namespace PC2D1.FND04.Paths

open Modal
universe u v

def IsPath (F : Frame) (π : ℕ → F.W) : Prop :=
  ∀ i, F.R (π i) (π (i + 1))

def FromState (F : Frame) (x : F.W) (π : ℕ → F.W) : Prop :=
  π 0 = x ∧ IsPath F π

def Serial (F : Frame) : Prop := ∀ x, ∃ y, F.R x y

abbrev Trace (AP : Type v) [Finite AP] := ℕ → Set AP

inductive LTL (AP : Type v) where
  | atom (p : AP)
  | bot
  | top
  | neg (A : LTL AP)
  | conj (A B : LTL AP)
  | disj (A B : LTL AP)
  | imp (A B : LTL AP)
  | iff (A B : LTL AP)
  | next (A : LTL AP)
  | until (A B : LTL AP)
  deriving DecidableEq

section Linear

variable {AP : Type v} [Finite AP]

def LabelTrace {W : Type u} (label : W → Set AP) (π : ℕ → W) : Trace AP :=
  fun i => label (π i)

def InitialTraces (F : Frame) (label : F.W → Set AP) (I : Set F.W) : Set (Trace AP) :=
  {s | ∃ π, IsPath F π ∧ π 0 ∈ I ∧ LabelTrace label π = s}

def LTL.eventually (A : LTL AP) : LTL AP := .until .top A

def LTL.always (A : LTL AP) : LTL AP := .neg (.eventually (.neg A))

def Holds (s : Trace AP) (i : ℕ) : LTL AP → Prop
  | .atom p => p ∈ s i
  | .bot => False
  | .top => True
  | .neg A => ¬ Holds s i A
  | .conj A B => Holds s i A ∧ Holds s i B
  | .disj A B => Holds s i A ∨ Holds s i B
  | .imp A B => Holds s i A → Holds s i B
  | .iff A B => Holds s i A ↔ Holds s i B
  | .next A => Holds s (i + 1) A
  | .until A B => ∃ j, i ≤ j ∧ Holds s j B ∧ ∀ k, i ≤ k → k < j → Holds s k A

def Language (A : LTL AP) : Set (Trace AP) := {s | Holds s 0 A}

def Universal (F : Frame) (label : F.W → Set AP) (I : Set F.W) (A : LTL AP) : Prop :=
  ∀ π, IsPath F π → π 0 ∈ I → Holds (LabelTrace label π) 0 A

end Linear

section Branching

variable {W : Type u}

def NextOn (P : Set W) (π : ℕ → W) : Prop := π 1 ∈ P

def UntilOn (P Q : Set W) (π : ℕ → W) : Prop :=
  ∃ j, π j ∈ Q ∧ ∀ k, k < j → π k ∈ P

def AlwaysOn (P : Set W) (π : ℕ → W) : Prop := ∀ i, π i ∈ P

def SomePath (F : Frame) (T : (ℕ → F.W) → Prop) : Set F.W :=
  {x | ∃ π, FromState F x π ∧ T π}

def EveryPath (F : Frame) (T : (ℕ → F.W) → Prop) : Set F.W :=
  {x | ∀ π, FromState F x π → T π}

end Branching
namespace Expected

def infinitePathType := (F : Frame.{u}) → (ℕ → F.W) → Prop
def infinitePathValue : (F : Frame.{u}) → (ℕ → F.W) → Prop := IsPath

def pathFromType := (F : Frame.{u}) → F.W → (ℕ → F.W) → Prop
def pathFromValue : (F : Frame.{u}) → F.W → (ℕ → F.W) → Prop := FromState

def serialFrameType := Frame.{u} → Prop
def serialFrameValue : Frame.{u} → Prop := Serial

def traceSpaceType := (AP : Type v) → [Finite AP] → Type v
def traceSpaceValue : (AP : Type v) → [Finite AP] → Type v := Trace

def linearFormulaType := (AP : Type v) → Type v
def linearFormulaValue : (AP : Type v) → Type v := LTL

def traceOfType := (AP : Type v) → [Finite AP] → (W : Type u) → (W → Set AP) → (ℕ → W) → Trace AP
def traceOfValue : (AP : Type v) → [Finite AP] → (W : Type u) → (W → Set AP) → (ℕ → W) → Trace AP := fun AP _ W => @LabelTrace AP _ W

def initialLanguageType := (AP : Type v) → [Finite AP] → (F : Frame.{u}) → (F.W → Set AP) → Set F.W → Set (Trace AP)
def initialLanguageValue : (AP : Type v) → [Finite AP] → (F : Frame.{u}) → (F.W → Set AP) → Set F.W → Set (Trace AP) := @InitialTraces

def eventuallyType := (AP : Type v) → LTL AP → LTL AP
def eventuallyValue : (AP : Type v) → LTL AP → LTL AP := @LTL.eventually

def alwaysType := (AP : Type v) → LTL AP → LTL AP
def alwaysValue : (AP : Type v) → LTL AP → LTL AP := @LTL.always

def truthAtType := (AP : Type v) → [Finite AP] → Trace AP → ℕ → LTL AP → Prop
def truthAtValue : (AP : Type v) → [Finite AP] → Trace AP → ℕ → LTL AP → Prop := @Holds

def formulaLanguageType := (AP : Type v) → [Finite AP] → LTL AP → Set (Trace AP)
def formulaLanguageValue : (AP : Type v) → [Finite AP] → LTL AP → Set (Trace AP) := @Language

def universallySatisfiesType := (AP : Type v) → [Finite AP] → (F : Frame.{u}) → (F.W → Set AP) → Set F.W → LTL AP → Prop
def universallySatisfiesValue : (AP : Type v) → [Finite AP] → (F : Frame.{u}) → (F.W → Set AP) → Set F.W → LTL AP → Prop := @Universal

def nextTestType := (W : Type u) → Set W → (ℕ → W) → Prop
def nextTestValue : (W : Type u) → Set W → (ℕ → W) → Prop := @NextOn

def untilTestType := (W : Type u) → Set W → Set W → (ℕ → W) → Prop
def untilTestValue : (W : Type u) → Set W → Set W → (ℕ → W) → Prop := @UntilOn

def alwaysTestType := (W : Type u) → Set W → (ℕ → W) → Prop
def alwaysTestValue : (W : Type u) → Set W → (ℕ → W) → Prop := @AlwaysOn

def existsPathType := (F : Frame.{u}) → ((ℕ → F.W) → Prop) → Set F.W
def existsPathValue : (F : Frame.{u}) → ((ℕ → F.W) → Prop) → Set F.W := SomePath

def forallPathType := (F : Frame.{u}) → ((ℕ → F.W) → Prop) → Set F.W
def forallPathValue : (F : Frame.{u}) → ((ℕ → F.W) → Prop) → Set F.W := EveryPath

end Expected

end PC2D1.FND04.Paths
