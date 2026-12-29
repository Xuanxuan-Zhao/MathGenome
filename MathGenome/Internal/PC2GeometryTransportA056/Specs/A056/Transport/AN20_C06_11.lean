import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTOUData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTBLDistance
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFokkerPlanck

open MeasureTheory Set
namespace A056.OT.HeatSpec

def solution : Prop :=
  ∀ {n : ℕ} {κ : ℝ}, 0 ≤ κ → ∀ m : JKO.Law n,
    IsFokkerPlanckSolution (ouPotential κ) m.law (fun t => ouFlow κ t m.law) ∧
    (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      HasFiniteMoment 2 (ouFlow κ t m.law) ∧
      (∫ x, ‖x‖ ^ 2 ∂(ouFlow κ t m.law : Measure (E n))) ≤ C) ∧
    ∀ μ : ℝ → ProbabilityMeasure (E n),
      IsFokkerPlanckSolution (ouPotential κ) m.law μ →
      (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T,
        Integrable (fun x => ‖x‖ ^ 2) (μ t : Measure (E n)) ∧
        (∫ x, ‖x‖ ^ 2 ∂(μ t : Measure (E n))) ≤ C) →
      ∀ t : ℝ, 0 ≤ t → μ t = ouFlow κ t m.law

def convergence : Prop :=
  ∀ {n : ℕ} {κ : ℝ}, 0 ≤ κ → ∀ m : JKO.Law n,
    freeEnergy (ouPotential κ) m.law ≠ ⊥ → freeEnergy (ouPotential κ) m.law ≠ ⊤ →
    (∀ τ : ℝ, 0 < τ → ∃ μ, JKO.IsSequence (ouPotential κ) τ m μ) ∧
    ∀ T ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ τ : ℝ, 0 < τ → τ < δ → ∀ μ, JKO.IsSequence (ouPotential κ) τ m μ →
        ∀ t ∈ Icc 0 T, blDist (JKO.curve τ μ t).law (ouFlow κ t m.law) < ε

def contraction : Prop :=
  ∀ {n : ℕ} {κ t : ℝ}, 0 ≤ κ → 0 ≤ t → ∀ m p : JKO.Law n,
    ∃ u v : JKO.Law n, u.law = ouFlow κ t m.law ∧ v.law = ouFlow κ t p.law ∧
      Wp u v ≤ Real.exp (-κ * t) * Wp m p

end A056.OT.HeatSpec
