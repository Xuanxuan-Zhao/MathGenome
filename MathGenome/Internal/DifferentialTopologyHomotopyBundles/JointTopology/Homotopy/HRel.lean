import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRel

noncomputable section
universe u v
namespace JointTopology.Homotopy.HRel

/-- Index n corresponds to relative dimension n + 1. -/
abbrev J := @Spec.J
abbrev T := @Spec.T
abbrev admissible := @Spec.admissible.{u}
abbrev relativeCube := @Spec.relativeCube.{u}
abbrev relativeSetoid := @Spec.relativeSetoid.{u}
abbrev relativePi := @Spec.relativePi.{u}
abbrev constantClass := @Spec.constantClass.{u}
abbrev topFace := @Spec.topFace.{u}
abbrev boundary := @Spec.boundary.{u}
abbrev endpoint := @Spec.endpoint.{u}
abbrev induced := @Spec.induced.{u,v}
abbrev relativeConnected := @Spec.relativeConnected.{u}

end JointTopology.Homotopy.HRel
