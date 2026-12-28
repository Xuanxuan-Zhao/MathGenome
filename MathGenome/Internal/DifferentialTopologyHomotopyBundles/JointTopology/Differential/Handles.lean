import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

/-! Public names for the shared definitions of TOP02 chapters 3 and 5.
Use HandleData for the structure constructors and auxiliary chart predicates. -/
noncomputable section
namespace JointTopology.Handles
universe u v

abbrev Body : HandleData.BodyType.{u} := @HandleData.Body.{u}

abbrev Closed : HandleData.ClosedType.{u} := @HandleData.Closed.{u}

abbrev Face : HandleData.FaceType.{u} := @HandleData.Face.{u}

abbrev Collar : HandleData.CollarType.{u,v} := @HandleData.Collar.{u,v}

abbrev Cobordism : HandleData.CobordismType.{u} := @HandleData.Cobordism.{u}

abbrev Collared : HandleData.CollaredType.{u} := @HandleData.Collared.{u}

abbrev Oriented : HandleData.OrientedType.{u} := @HandleData.Oriented.{u}

abbrev compatible : HandleData.compatibleType.{u} := @HandleData.compatible.{u}

abbrev classOf : HandleData.classOfType.{u} := @HandleData.classOf.{u}

abbrev orientedClassOf : HandleData.orientedClassOfType.{u} := @HandleData.orientedClassOf.{u}

abbrev cobordant : HandleData.cobordantType.{u} := @HandleData.cobordant.{u}

abbrev orientedCobordant : HandleData.orientedCobordantType.{u} := @HandleData.orientedCobordant.{u}

abbrev Disk : HandleData.DiskType := @HandleData.Disk

abbrev Sphere : HandleData.SphereType := @HandleData.Sphere

abbrev Handle : HandleData.HandleType := @HandleData.Handle

abbrev Wall : HandleData.WallType := @HandleData.Wall

abbrev Rim : HandleData.RimType := @HandleData.Rim

abbrev handlePlots : HandleData.handlePlotsType := @HandleData.handlePlots

abbrev wallPlots : HandleData.wallPlotsType := @HandleData.wallPlots

abbrev wall : HandleData.wallType := @HandleData.wall

abbrev freeFace : HandleData.freeFaceType := @HandleData.freeFace

abbrev core : HandleData.coreType := @HandleData.core

abbrev cocore : HandleData.cocoreType := @HandleData.cocore

abbrev belt : HandleData.beltType := @HandleData.belt

abbrev attachingSphere : HandleData.attachingSphereType := @HandleData.attachingSphere

abbrev framed : HandleData.framedType.{u} := @HandleData.framed.{u}

abbrev Pushout : HandleData.PushoutType.{u} := @HandleData.Pushout.{u}

abbrev Rounding : HandleData.RoundingType.{u} := @HandleData.Rounding.{u}

abbrev Attachment : HandleData.AttachmentType.{u} := @HandleData.Attachment.{u}

abbrev Layer : HandleData.LayerType.{u} := @HandleData.Layer.{u}

abbrev transportFoot : HandleData.transportFootType.{u} := @HandleData.transportFoot.{u}

abbrev Presentation : HandleData.PresentationType.{u} := @HandleData.Presentation.{u}

abbrev closedPresentation : HandleData.closedPresentationType.{u} := @HandleData.closedPresentation.{u}

abbrev relativePresentation : HandleData.relativePresentationType.{u} := @HandleData.relativePresentation.{u}

end JointTopology.Handles
