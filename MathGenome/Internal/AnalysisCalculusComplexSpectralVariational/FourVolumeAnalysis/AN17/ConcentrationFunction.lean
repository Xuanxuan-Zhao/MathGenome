import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ConcentrationFunction

open MeasureTheory

namespace FourVolumeAnalysis.AN17

/-- The supremum of masses of open Euclidean balls of radius r. -/
noncomputable abbrev concentration {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (r : ℝ) : ℝ :=
  Specs.FourVolumeAnalysis.AN17.concentration μ r

/-- Eventual tightness up to translation, with one choice of centers for all tolerances. -/
abbrev tight {d : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (m : ℝ) : Prop :=
  Specs.FourVolumeAnalysis.AN17.tight μ m

/-- Splitting of total mass m into inner mass a and exterior mass m - a. -/
abbrev splitting {d : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (m a : ℝ) : Prop :=
  Specs.FourVolumeAnalysis.AN17.splitting μ m a

end FourVolumeAnalysis.AN17
