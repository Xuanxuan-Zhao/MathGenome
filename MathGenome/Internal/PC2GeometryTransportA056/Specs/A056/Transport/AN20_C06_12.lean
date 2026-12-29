import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEVILimit
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEnergyIdentity

open MeasureTheory Set Filter A056.Transport
open scoped Topology
namespace A056.OT.HeatSpec

def heatEVI : Prop :=
  ∀ {n : ℕ} {κ : ℝ}, 0 ≤ κ → ∀ μ : Pp (E n) 2 one_le_two,
    ∃ d : MetricSpace (Pp (E n) 2 one_le_two), d.dist = Wp ∧
    ∃ m : ℝ → Pp (E n) 2 one_le_two,
      (∀ t, 0 ≤ t → (m t).law = ouFlow κ t μ.law) ∧
      m 0 = μ ∧ Tendsto m (𝓝[≥] 0) (𝓝 μ) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → AC m a b) ∧
      EVI (fun ξ => freeEnergy (ouPotential κ) ξ.law) κ m ∧
      ∀ t, 0 < t → freeEnergy (ouPotential κ) (m t).law ≠ ⊤ ∧
        freeEnergy (ouPotential κ) (m t).law ≠ ⊥

def classicalIdentity : Prop :=
  ∀ {n : ℕ} (μ : ProbabilityMeasure (E n)), Mixture.BoundedLaw μ →
    ∀ {κ t : ℝ}, 0 ≤ κ → 0 < t →
      let ρ := Mixture.rho μ κ t
      let F := fun s => freeEnergy (ouPotential κ) (ouFlow κ s μ)
      let D := fun x => ‖gradient (fun z => Real.log (ρ z) + ouPotential κ z) x‖ ^ 2 * ρ x
      (ouFlow κ t μ : Measure (E n)) = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
      (∀ x, 0 < ρ x) ∧ F t ≠ ⊤ ∧ F t ≠ ⊥ ∧ Integrable D volume ∧
      HasDerivAt (fun s => (F s).toReal) (-(∫ x, D x)) t

end A056.OT.HeatSpec
