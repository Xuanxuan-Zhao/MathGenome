import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInterpolation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTResolvent
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInverseMaps

open MeasureTheory
namespace A056.OT.Spec
open OTPotential

def inverseTransport : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {μ ν : ProbabilityMeasure (E d)}
    {π : ProbabilityMeasure (E d × E d)},
    HasFiniteMoment 2 μ → HasFiniteMoment 2 ν →
    (μ : Measure (E d)) ≪ euclideanVolume d →
    (ν : Measure (E d)) ≪ euclideanVolume d →
    let c : E d × E d → EReal := fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)
    IsOptimalPlan c μ ν π ∨ IsOptimalPlan (powerCost 2) μ ν π →
    ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
    let a := 1 - (t : ℝ)
    let b := (t : ℝ)
    let m : Measure (E d) := interpolationLaw π t
    m ≪ euclideanVolume d ∧
    ∃ (u : E d → EReal) (S T : E d → E d),
      ProperConvex u ∧ LowerSemicontinuous u ∧
      (∀ p ∈ (π : Measure (E d × E d)).support, p.2 ∈ subdifferential u p.1) ∧
      (∀ z, a • S z + b • T z = z) ∧
      (∀ z, T z ∈ subdifferential u (S z)) ∧
      (∀ x y, y ∈ subdifferential u x →
        S (a • x + b • y) = x ∧ T (a • x + b • y) = y) ∧
      (∀ z, OTPotential.HasGradientAt (conjugate (quadraticPotential a b u)) (S z) z) ∧
      (∀ z, OTPotential.HasGradientAt (conjugate (quadraticPotential b a (conjugate u))) (T z) z) ∧
      LipschitzWith (Real.toNNReal (1 / a)) S ∧ LipschitzWith (Real.toNNReal (1 / b)) T ∧
      m.map (fun z => (S z, T z)) = π ∧ m.map S = μ ∧ m.map T = ν ∧
      ∃ (F R : E d → E d) (D : Set (E d)),
        let G := fun x => a • x + b • F x
        let H := fun y => a • R y + b • y
        IsOptimalMap c μ ν F ∧ IsOptimalMap c ν μ R ∧
        (∀ᵐ p ∂(π : Measure (E d × E d)), p.2 = F p.1 ∧ p.1 = R p.2) ∧
        Measurable G ∧ Measurable H ∧ MeasurableSet D ∧ (∀ᵐ z ∂m, z ∈ D) ∧
        (∀ z ∈ D, T z = F (S z) ∧ S z = R (T z)) ∧
        Set.LeftInvOn G S D ∧ Set.LeftInvOn H T D ∧ Set.InjOn S D ∧ Set.InjOn T D ∧
        ∀ A ⊆ D, MeasurableSet A → MeasurableSet (S '' A) ∧ MeasurableSet (T '' A)

end A056.OT.Spec
