import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMixtureEstimates
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGaussianEntropy

open MeasureTheory
namespace A056.OT.Mixture

def EnergyIdentity : Prop :=
  ∀ {n : ℕ} (μ : ProbabilityMeasure (E n)), BoundedLaw μ →
    ∀ {κ t : ℝ}, 0 ≤ κ → 0 < t →
      let F := fun s => freeEnergy (ouPotential κ) (ouFlow κ s μ)
      let D := fun x => ‖gradient (fun z => Real.log (rho μ κ t z) + ouPotential κ z) x‖ ^ 2 *
        rho μ κ t x
      F t ≠ ⊤ ∧ F t ≠ ⊥ ∧ Integrable D volume ∧
        HasDerivAt (fun s => (F s).toReal) (-(∫ x, D x)) t

end A056.OT.Mixture
