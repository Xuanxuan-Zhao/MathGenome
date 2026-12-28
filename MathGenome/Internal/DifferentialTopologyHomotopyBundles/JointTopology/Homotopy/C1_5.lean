import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCG
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_5

namespace JointTopology.Homotopy.C1_5

universe u v w

/-- Homotopy lifting for a specified parameter space. -/
abbrev HasHomotopyLiftingProperty := @Spec.HasHomotopyLiftingProperty.{u,v,w}

/-- Hurewicz lifting for every compactly generated parameter space in universe w. -/
abbrev IsHurewiczFibration := @Spec.IsHurewiczFibration.{u,v,w}

/-- Serre lifting for all finite cubes, including the point. -/
abbrev IsSerreFibration := @Spec.IsSerreFibration.{u,v}

/-- Inclusion with homotopy extension into every compactly generated target in universe w. -/
abbrev IsCofibration := @Spec.IsCofibration.{u,v,w}

end JointTopology.Homotopy.C1_5
