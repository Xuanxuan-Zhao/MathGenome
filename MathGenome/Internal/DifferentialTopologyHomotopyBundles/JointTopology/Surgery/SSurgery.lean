import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

/-! Public chapter 6 definitions. Constructors and the finite attachment
sequence are in JointTopology.SurgeryData. -/
noncomputable section
namespace JointTopology.Surgery
universe u

abbrev Framing : SurgeryData.FramingType.{u} := @SurgeryData.Framing.{u}

abbrev complement : SurgeryData.complementType.{u} := @SurgeryData.complement.{u}

abbrev free : SurgeryData.freeType := @SurgeryData.free

abbrev Replacement : SurgeryData.ReplacementType.{u} := @SurgeryData.Replacement.{u}

abbrev Step : SurgeryData.StepType.{u} := @SurgeryData.Step.{u}

abbrev Trace : SurgeryData.TraceType.{u} := @SurgeryData.Trace.{u}

abbrev coreDisk : SurgeryData.coreDiskType.{u} := @SurgeryData.coreDisk.{u}

abbrev cocoreDisk : SurgeryData.cocoreDiskType.{u} := @SurgeryData.cocoreDisk.{u}

abbrev attaching : SurgeryData.attachingType.{u} := @SurgeryData.attaching.{u}

abbrev beltSphere : SurgeryData.beltSphereType.{u} := @SurgeryData.beltSphere.{u}

abbrev HandleLayer : SurgeryData.HandleLayerType.{u} := @SurgeryData.HandleLayer.{u}

abbrev Cylinder : SurgeryData.CylinderType.{u} := @SurgeryData.Cylinder.{u}

abbrev TwoLayer : SurgeryData.TwoLayerType.{u} := @SurgeryData.TwoLayer.{u}

abbrev IsHCobordism : SurgeryData.IsHCobordismType.{u} := @SurgeryData.IsHCobordism.{u}

end JointTopology.Surgery
