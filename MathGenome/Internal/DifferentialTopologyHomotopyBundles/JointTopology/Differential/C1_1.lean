import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Partition

namespace JointTopology.Differential
universe u

/-- TOP02-1.1, smooth cutoffs for compact sets, including the empty set. -/
theorem fixedCutoff : Contracts.fixedCutoffType.{u} := by
  intro n a L inst S A U hA hU hAU
  obtain ⟨χ, hs, hr, ⟨V, ho, hav, he⟩, hsub, hc⟩ :=
    Partition.compactSmoothCutoff S A U hA hU hAU
  exact ⟨fun x => ⟨χ x, hr x⟩, hs, hc, hsub, V, ho, hav, fun _ hx => he hx⟩

end JointTopology.Differential
