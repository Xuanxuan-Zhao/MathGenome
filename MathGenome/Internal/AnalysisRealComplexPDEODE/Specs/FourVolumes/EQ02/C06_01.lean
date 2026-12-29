import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Barrier
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.CantorPath

open Set MeasureTheory FourVolumes.EQ02
namespace Specs.FourVolumes.EQ02.C06
universe u

def monotone : Prop :=
  ∀ (D : (ℝ → ℝ) → ℝ → EReal),
    (D = diniUpperRight ∨ D = diniLowerRight ∨ D = diniUpperLeft ∨ D = diniLowerLeft) →
    ∀ (I N : Set ℝ) (f : ℝ → ℝ), I.OrdConnected → N.Countable →
    ContinuousOn f I →
    (∀ x ∈ interior I, x ∉ N → D f x ≥ 0) →
    MonotoneOn f I

def lowerIntegral : Prop :=
  ∀ (D : (ℝ → ℝ) → ℝ → EReal),
    (D = diniUpperRight ∨ D = diniLowerRight ∨ D = diniUpperLeft ∨ D = diniLowerLeft) →
    ∀ (I N : Set ℝ) (f b : ℝ → ℝ), I.OrdConnected → N.Countable →
    ContinuousOn f I → ContinuousOn b I →
    (∀ x ∈ interior I, x ∉ N → D f x ≥ ↑(b x)) →
    ∀ a ∈ I, ∀ z ∈ I, a ≤ z → f z - f a ≥ ∫ x in a..z, b x

def antitone : Prop :=
  ∀ (D : (ℝ → ℝ) → ℝ → EReal),
    (D = diniUpperRight ∨ D = diniLowerRight ∨ D = diniUpperLeft ∨ D = diniLowerLeft) →
    ∀ (I N : Set ℝ) (f : ℝ → ℝ), I.OrdConnected → N.Countable →
    ContinuousOn f I →
    (∀ x ∈ interior I, x ∉ N → D f x ≤ 0) →
    AntitoneOn f I

def upperIntegral : Prop :=
  ∀ (D : (ℝ → ℝ) → ℝ → EReal),
    (D = diniUpperRight ∨ D = diniLowerRight ∨ D = diniUpperLeft ∨ D = diniLowerLeft) →
    ∀ (I N : Set ℝ) (f b : ℝ → ℝ), I.OrdConnected → N.Countable →
    ContinuousOn f I → ContinuousOn b I →
    (∀ x ∈ interior I, x ∉ N → D f x ≤ ↑(b x)) →
    ∀ a ∈ I, ∀ z ∈ I, a ≤ z → f z - f a ≤ ∫ x in a..z, b x

def normBound : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (v : E) (t : ℝ), g t = 0 → HasDerivWithinAt g v (Ici t) t →
    diniUpperRight (fun x => ‖g x‖) t ≤ ↑‖v‖

def cantorFailure : Prop :=
  let f := fun x => -Specs.FourVolumes.AN01.cantorPath x
  ContinuousOn f (Icc 0 1) ∧ ¬ MonotoneOn f (Icc 0 1) ∧
    ∀ᵐ x ∂(volume : Measure ℝ), diniUpperRight f x = 0 ∧ diniLowerRight f x = 0 ∧
      diniUpperLeft f x = 0 ∧ diniLowerLeft f x = 0

end Specs.FourVolumes.EQ02.C06
