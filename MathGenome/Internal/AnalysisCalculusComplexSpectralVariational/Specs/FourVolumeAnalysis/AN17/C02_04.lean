import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.IntervalH1

noncomputable section
namespace FourVolumeAnalysis.AN17.C02_04
open MeasureTheory IntervalH1

def profile (m t : ℝ) := 3*m*(t-t^2/2)
def flux (m t : ℝ) := 3*m*(1-t)

def feasible (m : ℝ) (u : Space) : Prop :=
  ∃ f, Represents u f ∧ f 0 = 0 ∧ (∫ t, f t ∂μ) = m

def energy (u : Space) : ℝ := (∫ t, gradFn u t ^ 2 ∂μ) / 2

def minimumSpec : Prop :=
  ∀ m : ℝ, deriv (profile m) = flux m ∧ flux m 1 = 0 ∧
    (∀ t, -deriv (flux m) t = 3*m) ∧
    ∃ u : Space, Represents u (profile m) ∧ feasible m u ∧ energy u = 3*m^2/2 ∧
      ∀ v : Space, feasible m v →
        energy v - energy u = (∫ t, (gradFn v t - gradFn u t)^2 ∂μ) / 2 ∧
        energy u ≤ energy v ∧ (energy v = energy u ↔ v = u)

end FourVolumeAnalysis.AN17.C02_04
