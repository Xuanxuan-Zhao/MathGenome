import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BesovGagliardo
import MathGenome.Internal.FourierSobolev.Specs.P102.Fractional.Localization

noncomputable section
open MeasureTheory P102.Fractional
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp)
namespace Specs.JointAnalysis.AN11.SliceTrace

abbrev Bulk (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  Space ℂ (Set.univ : Set (Domain (n+1))) s p

abbrev Half (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  Space ℂ (upperHalfSpace n) s p

def point {n : ℕ} (t : ℝ) (x : Domain n) : Domain (n+1) :=
  WithLp.toLp 2 (Fin.cons t x.ofLp)

variable {n : ℕ} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def Extends (v : Bulk n s p) (u : Half n s p) : Prop :=
  (⇑(firstProjection v)) =ᵐ[domainMeasure (upperHalfSpace n)] firstProjection u

def Slices (v : Bulk n s p) (f : ℝ → EuclideanLp n p) : Prop :=
  Continuous f ∧ ∀ᵐ t : ℝ, (⇑(f t)) =ᵐ[volume] fun x => firstProjection v (point t x)

def Bound (r : InhomogeneousResolution n) (s : ℝ) (g : EuclideanLp n p)
    (b : ℝ≥0∞) : Prop :=
  inhomogeneousBesovNorm r (s - 1 / p.toReal) p p (Tempered.regularLp g) ≤ b

def wholeType : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    1 < p → p < ∞ → 1 / p.toReal < s → s < 1 → ∀ r : InhomogeneousResolution n,
    ∃ T : ℝ → Bulk n s p →L[ℂ] EuclideanLp n p,
      (∀ v, Slices v (fun t => T t v)) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ v, Bound r s (T 0 v) (C * ‖v‖ₑ)

def halfType : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    1 < p → p < ∞ → 1 / p.toReal < s → s < 1 → ∀ r : InhomogeneousResolution n,
    ∃ T : Half n s p →L[ℂ] EuclideanLp n p, ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ u, Bound r s (T u) (C * ‖u‖ₑ) ∧
        (∃ v, Extends v u ∧ ∃ f, Slices v f ∧ f 0 = T u) ∧
        ∀ v, Extends v u → ∀ f, Slices v f → f 0 = T u

end Specs.JointAnalysis.AN11.SliceTrace
