import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SStableNormal

/-! Normal quotients, stabilization and framings for Chapter 7. -/
namespace JointTopology.SStableNormal
noncomputable section
universe u v w z t

abbrev NormalBundle := @StableNormalDefs.NormalBundle.{u}

abbrev EuclideanNormal := @StableNormalDefs.EuclideanNormal

abbrev TrivialBundle := @StableNormalDefs.TrivialBundle.{u}

abbrev StablyEquivalent := @StableNormalDefs.StablyEquivalent.{u,v,w,z,t}

abbrev Framing := @StableNormalDefs.Framing.{u}

end
end JointTopology.SStableNormal
