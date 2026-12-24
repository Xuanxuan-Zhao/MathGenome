import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PrincipalDerivative
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Winding

noncomputable section

open Filter Topology
open scoped ContDiff unitInterval

namespace Specs.YeChenExp.SmoothIntegration

open Base (Sphere chordal)
open CauchyKernel (cauchyPotential)
open Resolvent (coefficientNorm Solves)
open Beurling (L2 dz dbar)
open Winding (ComplexCurve winding turn)

/-- The reciprocal-coordinate expression near infinity of the one-point
extension of a planar map. Values outside the chart domains are auxiliary. -/
def reciprocal (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  if u = 0 then 0 else (f u⁻¹)⁻¹

/-- A plane homeomorphism and its inverse are smooth in the two sphere charts. -/
def SphereSmooth (h : ℂ ≃ₜ ℂ) : Prop :=
  ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h.symm ∧
    ContDiffAt ℝ ∞ (reciprocal h) 0 ∧ ContDiffAt ℝ ∞ (reciprocal h.symm) 0

def degreeLoop (f : ℂ → ℂ) (hf : Continuous f) (x : ℂ) (r : ℝ) : ComplexCurve :=
  ⟨fun t => f (circleMap x r (2 * Real.pi * (t : ℝ))), by fun_prop⟩

/-- Positive local degree for the extension fixing infinity. For a plane
homeomorphism the circles about a finite point compute the local degree
at that point. Using every radius gives the same condition. -/
def PositiveDegree (h : ℂ ≃ₜ ℂ) : Prop :=
  ∀ x r, 0 < r → winding (degreeLoop h h.continuous x r) (h x) = 1

def smoothIntegration_type : Prop :=
  ∀ (β : ℂ → ℂ) (k : ℝ),
    ContDiff ℝ ∞ β → HasCompactSupport β → coefficientNorm β ≤ k → k < 1 →
    ∃ (u : L2) (v : ℂ → ℂ) (h H : ℂ ≃ₜ ℂ),
      Solves β β u ∧ ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (v =ᵐ[Base.planeArea] u) ∧
      (∀ z, h z = z + cauchyPotential v z) ∧
      (∀ z, H z = turn / (h turn - h 0) * (h z - h 0)) ∧
      SphereSmooth h ∧ SphereSmooth H ∧ PositiveDegree h ∧ PositiveDegree H ∧
      AnalyticAt ℂ (reciprocal h) 0 ∧ HasDerivAt (reciprocal h) 1 0 ∧
      AnalyticAt ℂ (reciprocal H) 0 ∧ H 0 = 0 ∧ H turn = turn ∧
      (∀ z, dbar h z = β z * dz h z) ∧ (∀ z, dbar H z = β z * dz H z)

/-- Spherical uniform convergence of the one-point extensions preserves
positive local degree when the limit is a homeomorphism fixing infinity. -/
def positiveDegree_of_uniform_limit_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (h : ι → ℂ ≃ₜ ℂ) (H : ℂ ≃ₜ ℂ),
    (∀ i, PositiveDegree (h i)) →
    (∀ ε > 0, ∀ᶠ i in l, ∀ p : Sphere,
      chordal ((h i).onePointCongr p) (H.onePointCongr p) < ε) →
    PositiveDegree H

end Specs.YeChenExp.SmoothIntegration
