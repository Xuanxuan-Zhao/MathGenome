import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BandBounds
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Differences

noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp difference)
namespace Specs.JointAnalysis.AN11.BesovCharts

/-- Transition on the overlap in output coordinates, with an interior cutoff. -/
structure Transition (d : ℕ) where
  change : OpenPartialHomeomorph (Euclidean d) (Euclidean d)
  smooth : ContDiffOn ℝ ∞ change change.source
  inverseSmooth : ContDiffOn ℝ ∞ change.symm change.target
  cutoff : Euclidean d → ℂ
  regular : ContDiff ℝ ∞ cutoff
  compact : HasCompactSupport cutoff
  interior : tsupport cutoff ⊆ change.source

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def Transition.localize (a : Transition d) (f : Euclidean d → ℂ) :=
  a.change.source.indicator (fun x => a.cutoff x * f (a.change x))

def Acts (a : Transition d) (L : EuclideanLp d p →L[ℂ] EuclideanLp d p) : Prop :=
  ∀ f, (L f : Euclidean d → ℂ) =ᵐ[volume] a.localize f

def normB (r : InhomogeneousResolution d) (s : ℝ) (f : EuclideanLp d p) :=
  inhomogeneousBesovNorm r s p p (Tempered.regularLp f)

def blockEstimateType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (r : InhomogeneousResolution d) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ⊤ → ∀ m : ℕ, 0 < s → s < m →
    ∀ a : Transition d, ∃ L : EuclideanLp d p →L[ℂ] EuclideanLp d p, Acts a L ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (j : ℕ) (T : Tempered.Distribution d) (g : EuclideanLp d p),
      Tempered.regularLp g = inhomogeneousBlock r j T → ∀ h : Euclidean d,
      ‖difference m h (L g)‖ₑ ≤
        C * ENNReal.ofReal (min 1 (((2 : ℝ)^j * ‖h‖)^m)) * ‖g‖ₑ

def boundedType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (r : InhomogeneousResolution d) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ⊤ → 0 < s →
    ∀ a : Transition d, ∃ L : EuclideanLp d p →L[ℂ] EuclideanLp d p, Acts a L ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f, normB r s (L f) ≤ C * normB r s f

/-- Change of finite localization. Each new piece is the sum of the old
pieces in its coordinates, multiplied by overlap cutoffs. -/
def Recharts {ι κ : Type} [Fintype ι] (a : κ → ι → Transition d)
    (f : ι → EuclideanLp d p) (g : κ → EuclideanLp d p) : Prop :=
  ∀ k, (g k : Euclidean d → ℂ) =ᵐ[volume] fun x => ∑ i, (a k i).localize (f i) x

def atlasType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (r : InhomogeneousResolution d) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ⊤ → 0 < s →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ι → Transition d)
      (b : ι → κ → Transition d), ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (f : ι → EuclideanLp d p) (g : κ → EuclideanLp d p),
      Recharts a f g → Recharts b g f →
      (∑ k, normB r s (g k)) ≤ C * ∑ i, normB r s (f i) ∧
      (∑ i, normB r s (f i)) ≤ C * ∑ k, normB r s (g k)
end Specs.JointAnalysis.AN11.BesovCharts
