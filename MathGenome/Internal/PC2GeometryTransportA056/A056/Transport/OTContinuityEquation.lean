import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTContinuityEquation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace A056.OT.Dynamic

namespace Checked
variable {n : ℕ} {a b : ℝ}

abbrev Represents := @Dynamic.Represents n a b
abbrev energy := @Dynamic.energy n
abbrev action := @Dynamic.action n
abbrev ContinuityEquation := @Dynamic.ContinuityEquation n
abbrev AdmissibleVelocity := @Dynamic.AdmissibleVelocity n a b
end Checked

theorem finiteEnergy : Spec.finiteEnergy := by
  intro n a b K hK v hv h
  have hf : Measurable (fun z => ENNReal.ofReal (‖v z‖ ^ 2)) :=
    (hv.norm.pow_const 2).ennreal_ofReal
  have hm : Measurable (energy K v) :=
    hf.lintegral_kernel_prod_right' (κ := K)
  let dt := volume.restrict (Icc a b)
  have hi : (∫⁻ t, energy K v t ∂dt) ≠ ⊤ := h.ne
  refine ⟨hm, ?_, integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi⟩
  exact (ae_lt_top hm hi).mono fun t ht => ⟨ht, ENNReal.ofReal_toReal ht.ne⟩

end A056.OT.Dynamic
