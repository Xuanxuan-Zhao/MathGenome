import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Paths

namespace PC2D1.FND04.Paths

open Modal
universe u v

def infinitePath : (F : Frame.{u}) → (ℕ → F.W) → Prop := IsPath

def pathFrom : (F : Frame.{u}) → F.W → (ℕ → F.W) → Prop := FromState

def serialFrame : Frame.{u} → Prop := Serial

def traceSpace : (AP : Type v) → [Finite AP] → Type v := Trace

def linearFormula : (AP : Type v) → Type v := LTL

def traceOf : (AP : Type v) → [Finite AP] → (W : Type u) → (W → Set AP) → (ℕ → W) → Trace AP := fun AP _ W => @LabelTrace AP _ W

def initialLanguage : (AP : Type v) → [Finite AP] → (F : Frame.{u}) → (F.W → Set AP) → Set F.W → Set (Trace AP) := @InitialTraces

def eventually : (AP : Type v) → LTL AP → LTL AP := @LTL.eventually

def always : (AP : Type v) → LTL AP → LTL AP := @LTL.always

def truthAt : (AP : Type v) → [Finite AP] → Trace AP → ℕ → LTL AP → Prop := @Holds

def formulaLanguage : (AP : Type v) → [Finite AP] → LTL AP → Set (Trace AP) := @Language

def universallySatisfies : (AP : Type v) → [Finite AP] → (F : Frame.{u}) → (F.W → Set AP) → Set F.W → LTL AP → Prop := @Universal

def nextTest : (W : Type u) → Set W → (ℕ → W) → Prop := @NextOn

def untilTest : (W : Type u) → Set W → Set W → (ℕ → W) → Prop := @UntilOn

def alwaysTest : (W : Type u) → Set W → (ℕ → W) → Prop := @AlwaysOn

def existsPath : (F : Frame.{u}) → ((ℕ → F.W) → Prop) → Set F.W := SomePath

def forallPath : (F : Frame.{u}) → ((ℕ → F.W) → Prop) → Set F.W := EveryPath

end PC2D1.FND04.Paths
