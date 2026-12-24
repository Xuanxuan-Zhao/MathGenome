import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.SmoothIntegration

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Specs.YeChenExp.SmoothParameter

open Base (planeArea Sphere)
open Beurling (L2 dz dbar)
open CauchyKernel (cauchyPotential)
open Resolvent (Solves coefficientNorm)
open SmoothIntegration (SphereSmooth PositiveDegree reciprocal)

def smoothParameter_type : Prop :=
  ∀ (ν : ℂ → ℂ) (a : ℂ), ContDiff ℝ ∞ ν → HasCompactSupport ν → a ≠ 0 →
    let D := {t : ℂ | ‖t‖ * coefficientNorm ν < 1}
    ∃ (u : ℂ → L2) (v : ℂ → ℂ → ℂ) (h H : ℂ → (ℂ ≃ₜ ℂ)),
      DifferentiableOn ℂ u D ∧
      (∀ z, DifferentiableOn ℂ (fun t => h t z) D) ∧
      (∀ z, DifferentiableOn ℂ (fun t => H t z) D) ∧
      ∀ t ∈ D,
        Solves (fun z => t * ν z) (fun z => t * ν z) (u t) ∧
        ContDiff ℝ ∞ (v t) ∧ HasCompactSupport (v t) ∧
        (v t =ᵐ[planeArea] u t) ∧
        (∀ z, h t z = z + cauchyPotential (v t) z) ∧
        (∀ z, H t z = a / (h t a - h t 0) * (h t z - h t 0)) ∧
        SphereSmooth (h t) ∧ SphereSmooth (H t) ∧
        PositiveDegree (h t) ∧ PositiveDegree (H t) ∧
        AnalyticAt ℂ (reciprocal (h t)) 0 ∧ HasDerivAt (reciprocal (h t)) 1 0 ∧
        AnalyticAt ℂ (reciprocal (H t)) 0 ∧
        H t 0 = 0 ∧ H t a = a ∧
        (H t).onePointCongr (OnePoint.infty : Sphere) = OnePoint.infty ∧
        (∀ z, dbar (h t) z = (t * ν z) * dz (h t) z) ∧
        (∀ z, dbar (H t) z = (t * ν z) * dz (H t) z)

end Specs.YeChenExp.SmoothParameter
