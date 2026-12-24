import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field

open Filter MeasureTheory
open scoped Topology

universe u

namespace Specs.YeChenExp.CWeakStrong

abbrev WeakStarConvergesOn_type :=
  {ι : Type u} → Filter ι → Set ℂ → (ι → ℂ → ℂ) → (ℂ → ℂ) → Prop

/-- For bounded measurable coefficients, weak-star convergence means testing
against all integrable complex functions on the common domain. -/
def WeakStarConvergesOn : WeakStarConvergesOn_type.{u} :=
  fun {_} l V ν μ => ∀ g : ℂ → ℂ, IntegrableOn g V Base.planeArea →
    Tendsto (fun i => ∫ z in V, ν i z * g z ∂Base.planeArea) l
      (𝓝 (∫ z in V, μ z * g z ∂Base.planeArea))

/-- Weak-star convergence in the unit ball to a unit-modulus coefficient
implies strong local (L^1) convergence. The index filter is arbitrary. -/
def locallyL1ConvergesOn_of_weakStar_type : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (V : Set ℂ) (ν : ι → ℂ → ℂ) (μ : ℂ → ℂ),
    (∀ i, AEMeasurable (ν i) (Base.planeArea.restrict V)) →
    AEMeasurable μ (Base.planeArea.restrict V) →
    (∀ i, ∀ᵐ z ∂Base.planeArea.restrict V, ‖ν i z‖ ≤ 1) →
    (∀ᵐ z ∂Base.planeArea.restrict V, ‖μ z‖ = 1) →
    WeakStarConvergesOn l V ν μ →
    Field.LocallyL1ConvergesOn l (fun _ => V) V ν μ

end Specs.YeChenExp.CWeakStrong
