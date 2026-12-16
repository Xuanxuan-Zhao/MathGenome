import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyCuspMeasure

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace ShiftLimits.Classical.HeightMean

def heightVolume (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo a b)).withDensity fun h => ENNReal.ofReal ((h ^ 3)⁻¹)

def heightTest (s : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ s

def weakDerivative (a b : ℝ) (u g : ℝ → ℂ) : Prop :=
  ∀ φ : ℝ → ℝ, heightTest (Ioo a b) φ →
    (∫ h in Ioo a b, deriv φ h • u h) = -(∫ h in Ioo a b, φ h • g h)

def mean {X : Type} [MeasurableSpace X] (ν : Measure X) (u : ℝ × X → ℂ)
    (h : ℝ) : ℂ :=
  ∫ x, u (h, x) ∂ν

/-- The height weak derivative identity restricted to tests constant on the
horizontal torus. Such tests are compactly supported since the torus is compact. -/
def heightWeakIdentity {X : Type} [MeasurableSpace X] (ν : Measure X)
    (a b : ℝ) (u g : ℝ × X → ℂ) : Prop :=
  ∀ φ : ℝ → ℝ, heightTest (Ioo a b) φ →
    (∫ z, deriv φ z.1 • u z ∂((volume.restrict (Ioo a b)).prod ν)) =
      -(∫ z, φ z.1 • g z ∂((volume.restrict (Ioo a b)).prod ν))

namespace Spec

/-- A band lies strictly inside the positive height domain. The probability
measure specializes to normalized Haar measure on the horizontal torus. -/
def heightMeanStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (a b : ℝ), 0 < a → a < b →
    ∀ (u g : ℝ × X → ℂ),
      MemLp u 2 ((heightVolume a b).prod ν) →
      MemLp g 2 ((heightVolume a b).prod ν) →
      heightWeakIdentity ν a b u g →
      MemLp (mean ν u) 2 (heightVolume a b) ∧
      MemLp (mean ν g) 2 (heightVolume a b) ∧
      weakDerivative a b (mean ν u) (mean ν g) ∧
      MemLp (fun t => mean ν u (Real.exp t)) 2
        (volume.restrict (Ioo (Real.log a) (Real.log b))) ∧
      MemLp (fun t => Real.exp t • mean ν g (Real.exp t)) 2
        (volume.restrict (Ioo (Real.log a) (Real.log b))) ∧
      weakDerivative (Real.log a) (Real.log b)
        (fun t => mean ν u (Real.exp t)) (fun t => Real.exp t • mean ν g (Real.exp t)) ∧
      ∀ q : ℝ → ℂ, LocallyIntegrableOn q (Ioo (Real.log a) (Real.log b)) →
        weakDerivative (Real.log a) (Real.log b) (fun t => mean ν u (Real.exp t)) q →
        (fun t => Real.exp t • mean ν g (Real.exp t))
          =ᵐ[volume.restrict (Ioo (Real.log a) (Real.log b))] q

def cuspHeightBandStatement : Prop :=
  ∀ (T a b : ℝ), T ≤ a →
    Measure.map (Subtype.val : Ioi T → ℝ)
      ((LocalUniformity.Eisenstein.ZEnergyCuspMeasureSpec.heightVolume T).restrict
        (Subtype.val ⁻¹' Ioo a b)) = heightVolume a b

open LocalUniformity.Eisenstein
attribute [local instance] LocalUniformity.Eisenstein.ZEnergySpec.torusBorel

def cuspHorizontalMeanStatement : Prop :=
  ∀ {H : Subgroup KubSpec.Group} {m : ℤ} {T : ℝ} (e : ZEnergySpec.End H m T)
    (u : ZQuotientSpec.OrbitSpace H → ℂ) (y : Ioi T),
    mean e.horizontalMeasure
      (fun z => if hz : T < z.1 then u (e.coord (z.2, ⟨z.1, hz⟩)).val else 0) y.val =
      ZEnergySpec.horizontalMean e u y

end Spec
end ShiftLimits.Classical.HeightMean
