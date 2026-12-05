import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Hardy.BMOQuotient

/-!
The ball means, oscillation, and quotient in AN-06, Theorem 3.2.
The Euclidean structure and volume are those of the common Fourier conventions.
-/

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Hardy

noncomputable section

open Specs.AN06.Fourier (Euclidean)
open ExpandedFA.Hardy.BMOQuotientSpec
  (MeanValue MeanOscillationValue BMOENormValue BMOFunctionValue ModConstantsValue BMOValue)

def ballMeanType : Type := ∀ {d : ℕ}, (Euclidean d → ℂ) → Euclidean d → ℝ → ℂ
abbrev ballMean : ballMeanType := fun f x r => MeanValue f x r

def meanOscillationType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℂ) → Euclidean d → ℝ → ℝ≥0∞
abbrev meanOscillation : meanOscillationType := fun f x r => MeanOscillationValue f x r

def bmoENormType : Type := ∀ {d : ℕ}, (Euclidean d → ℂ) → ℝ≥0∞
abbrev bmoENorm : bmoENormType := fun f => BMOENormValue f

def bmoFunctionType : Type 1 := ℕ → Type
abbrev BMOFunction : bmoFunctionType := fun d => BMOFunctionValue d ℂ

def modConstantsType : Type := ∀ {d : ℕ}, BMOFunction d → BMOFunction d → Prop
abbrev ModConstants : modConstantsType := fun f g => ModConstantsValue f g

def bmoType : Type 1 := ℕ → Type
abbrev BMO : bmoType := fun d => BMOValue d ℂ

def classOfType : Type := ∀ {d : ℕ}, BMOFunction d → BMO d
abbrev classOf : classOfType := fun f => ExpandedFA.Hardy.BMOQuotientSpec.classOf f

def bmoNormType : Type := ∀ {d : ℕ}, BMO d → ℝ
abbrev bmoNorm : bmoNormType := fun q => ‖q‖

/-- On each positive-radius ball the extended integral gives the source oscillation. -/
def meanOscillationFormula : Prop :=
  ∀ {d : ℕ} (f : Euclidean d → ℂ), LocallyIntegrable f volume →
    ∀ x r, 0 < r →
      meanOscillation f x r =
        ENNReal.ofReal ((volume.real (Metric.ball x r))⁻¹ *
          ∫ y in Metric.ball x r, ‖f y - ballMean f x r‖)

/-- The quotient identifies representatives whose difference is a.e. one constant. -/
def classOfEqIff : Prop :=
  ∀ {d : ℕ} (f g : BMOFunction d),
    classOf f = classOf g ↔ ∃ c : ℂ, ∀ᵐ x ∂volume, f.val x - g.val x = c

def bmoNormClassOf : Prop :=
  ∀ {d : ℕ} (f : BMOFunction d), bmoNorm (classOf f) = (bmoENorm f.val).toReal

/-- The real quotient norm is the supremum of the real normalized oscillations. -/
def bmoNormEqSup : Prop :=
  ∀ {d : ℕ} (f : BMOFunction d),
    bmoNorm (classOf f) =
      ⨆ p : Euclidean d × {r : ℝ // 0 < r},
        (volume.real (Metric.ball p.1 p.2.val))⁻¹ *
          ∫ y in Metric.ball p.1 p.2.val, ‖f.val y - ballMean f.val p.1 p.2.val‖

end

end Specs.AN06.Hardy
