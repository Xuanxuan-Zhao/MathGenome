import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Obstacle
import Mathlib.Analysis.Calculus.FDeriv.Basic

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Penalty
variable {d : ℕ} (Ω : Opens (Domain d))

def valueTwo : H1Zero Ω 1 →L[ℝ] Lp ℝ 2 (domainMeasure Ω) :=
  let h : Exponent.two.ennreal = 2 := by norm_num [Exponent.two, Exponent.ennreal]
  let e : P102.U4.DomainLp ℝ Ω Exponent.two.ennreal ≃ₗᵢ[ℝ] Lp ℝ 2 (domainMeasure Ω) :=
    lpExponentEquiv (domainMeasure Ω) h
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp (Obstacle.Spec.scalar Ω Exponent.two)

def violation (ψ u : H1Zero Ω 1) :=
  Lp.posPart (valueTwo Ω ψ - valueTwo Ω u)

def multiplier (ψ : H1Zero Ω 1) (ε : ℝ) (u : H1Zero Ω 1) :=
  ε⁻¹ • violation Ω ψ u

def load (z : Lp ℝ 2 (domainMeasure Ω)) :=
  (innerSL ℝ z).comp (valueTwo Ω)

def cost (ψ : H1Zero Ω 1) (ε : ℝ) (u : H1Zero Ω 1) :=
  ε⁻¹ * (‖violation Ω ψ u‖ ^ 2 / 2)

def energy (f : H1Zero Ω 1 →L[ℝ] ℝ) (ψ : H1Zero Ω 1) (ε : ℝ) (u : H1Zero Ω 1) :=
  ‖Obstacle.Spec.gradTwo Ω u‖ ^ 2 / 2 - f u + cost Ω ψ ε u

namespace Spec
def Derivative : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Domain d)) (ψ : H1Zero Ω 1) (ε : ℝ), 0 < ε →
    ∀ u, HasFDerivAt (cost Ω ψ ε) (-(load Ω (multiplier Ω ψ ε u))) u

def Euler : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (Ω : Opens (Domain d)), Bornology.IsBounded (Ω : Set (Domain d)) →
    ∀ (f : H1Zero Ω 1 →L[ℝ] ℝ) (ψ : H1Zero Ω 1) (ε : ℝ), 0 < ε →
      (∃! u, ∀ v, energy Ω f ψ ε u ≤ energy Ω f ψ ε v) ∧
      ∀ u, (∀ v, energy Ω f ψ ε u ≤ energy Ω f ψ ε v) →
        Obstacle.Spec.negLaplacian Ω u = f + load Ω (multiplier Ω ψ ε u)
end Spec
end FourVolumeAnalysis.AN17.Penalty
