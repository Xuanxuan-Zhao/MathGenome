import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SheafData

noncomputable section
universe u
namespace JointExpansions.AN19

-- Expose the shared definitions transparently for downstream constructions.
abbrev ComplexAlgebraSheaf := @SheafSpec.ComplexAlgebraSheaf.{u}
abbrev VectorSheaf := @SheafSpec.VectorSheaf.{u}
abbrev LeftModules := @SheafSpec.LeftModules.{u}
abbrev ringOn := @SheafSpec.ringOn.{u}
abbrev restrictModules := @SheafSpec.restrictModules.{u}
abbrev restrictSection := @SheafSpec.restrictSection.{u}
abbrev locallyGenerated := @SheafSpec.locallyGenerated.{u}
abbrev locallyPresented := @SheafSpec.locallyPresented.{u}
abbrev isCoherent := @SheafSpec.isCoherent.{u}
abbrev ringStalk := @SheafSpec.ringStalk.{u}
abbrev moduleStalk := @SheafSpec.moduleStalk.{u}
abbrev vectorStalk := @SheafSpec.vectorStalk.{u}
abbrev moduleSupport := @SheafSpec.moduleSupport.{u}
abbrev vectorSupport := @SheafSpec.vectorSupport.{u}
abbrev ModuleCochains := @SheafSpec.ModuleCochains.{u}
abbrev VectorCochains := @SheafSpec.VectorCochains.{u}
abbrev stalkModule := @SheafSpec.stalkModule.{u}
abbrev scalarsOn := @SheafSpec.scalarsOn.{u}
abbrev restrictVectors := @SheafSpec.restrictVectors.{u}

end JointExpansions.AN19
