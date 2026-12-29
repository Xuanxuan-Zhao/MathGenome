import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInterpolation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotential

open MeasureTheory
namespace A056.OT.Spec

/-- The prescribed optimal plan gives a geodesic, also for p = 1. -/
def euclideanDisplacement : Prop :=
  ∀ {d : ℕ} {p : ℝ} {hp : 1 ≤ p} (μ ν : Pp (E d) p hp)
    (π : ProbabilityMeasure (E d × E d)), IsPowerOptimal μ ν π →
    ∃ γ : unitInterval → Pp (E d) p hp,
      (∀ t, (γ t).law = interpolationLaw π t) ∧ IsWpGeodesicFrom μ ν γ

/-- One optimal endpoint plan represents every time of the given curve. -/
def displacementOfGeodesic : Prop :=
  ∀ {d : ℕ} {p : ℝ} {hp : 1 ≤ p}, 1 < p → ∀ (μ ν : Pp (E d) p hp)
    (γ : unitInterval → Pp (E d) p hp),
    IsWpGeodesicFrom μ ν γ → IsDisplacementInterpolation μ ν γ

/-- The unique curve between the two laws is induced by the Brenier map. -/
def brenierGeodesic : Prop :=
  ∀ {d : ℕ} (μ ν : Pp (E d) 2 (by norm_num)),
    (μ.law : Measure (E d)) ≪ euclideanVolume d →
    ∃ T : E d → E d,
      IsOptimalMap (fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)) μ.law ν.law T ∧
      (∃ φ : E d → EReal, OTPotential.ProperConvex φ ∧ LowerSemicontinuous φ ∧
        ∀ᵐ x ∂(μ.law : Measure (E d)), OTPotential.DifferentiableAt φ x ∧
          T x = OTPotential.gradient φ x) ∧
      ∃ γ : unitInterval → Pp (E d) 2 (by norm_num),
        IsWpGeodesicFrom μ ν γ ∧
        (∀ t, (γ t).law = μ.law.map (fun x => (1 - (t : ℝ)) • x + (t : ℝ) • T x)) ∧
        ∀ η, IsWpGeodesicFrom μ ν η → η = γ

end A056.OT.Spec
