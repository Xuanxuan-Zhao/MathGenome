import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPathPolish
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

open scoped unitInterval
open TopologicalSpace
universe u

namespace A056.Transport

def dyadicTimes : Set I :=
  {t | ∃ n k : ℕ, (t : ℝ) = k / (2 : ℝ)^n}

abbrev DyadicTime := ↥dyadicTimes

instance : Zero DyadicTime := ⟨⟨0, 0, 0, by simp⟩⟩
instance : One DyadicTime := ⟨⟨1, 0, 1, by simp⟩⟩

def dyadicPaths (X : Type u) [MetricSpace X] : Set (DyadicTime → X) :=
  {x | ∀ s t : DyadicTime, dist (x s) (x t) =
    |(s.val : ℝ) - (t.val : ℝ)| * dist (x 0) (x 1)}

end A056.Transport

namespace Specs.A056.OTPathExtension
open _root_.A056.Transport

def countableTimes : Prop := Countable DyadicTime

def denseTimes : Prop := Dense dyadicTimes

def measurablePaths : Prop :=
  ∀ (X : Type u) [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X], MeasurableSet (dyadicPaths X)

def uniformDistance : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ η : C(I, X)),
    dist γ η = ⨆ q : DyadicTime, dist (γ q.val) (η q.val)

def extension : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X],
    ∃ F : ↥(dyadicPaths X) → Geo X, Measurable F ∧
      ∀ x, (∀ q : DyadicTime, Geo.eval q.val (F x) = x.val q) ∧
        ∀ γ : Geo X, (∀ q : DyadicTime, Geo.eval q.val γ = x.val q) → γ = F x

end Specs.A056.OTPathExtension
