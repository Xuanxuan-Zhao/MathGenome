import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTContinuityEquation

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff
noncomputable section
namespace A056.OT.Dynamic.Spec

/-- Integrated equation on an interior strip. Only continuity is needed at
the two traces. The joint differential acts on the space-time velocity. -/
def integratedCE : Prop :=
  ∀ {n : ℕ} {a b : ℝ} {μ : Curve n a b} {K : Kernel ℝ (E n)} {v : Velocity n},
    AdmissibleVelocity μ K v →
    ∀ {s t : ℝ}, a < s → s ≤ t → t < b →
    ∀ F : ℝ × E n → ℝ,
    ContinuousOn F (Icc s t ×ˢ univ) →
    ContDiffOn ℝ ∞ F (Ioo s t ×ˢ univ) →
    (∃ C : ℝ, (∀ z ∈ Icc s t ×ˢ (univ : Set (E n)), ‖F z‖ ≤ C) ∧
      ∀ z ∈ Ioo s t ×ˢ (univ : Set (E n)), ‖fderiv ℝ F z‖ ≤ C) →
    let M := Measure.compProd (volume.restrict (Ioo s t)) K
    let g := fun z => fderiv ℝ F z (1, v z)
    Integrable g M ∧
      (∫ x, F (t,x) ∂K t) - (∫ x, F (s,x) ∂K s) = ∫ z, g z ∂M

end A056.OT.Dynamic.Spec
