import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth

/-! Transparent exports of the shared smooth conventions. -/
namespace JointTopology.Smooth
noncomputable section

abbrev Manifold : Contracts.ManifoldType := @JointTopology.Manifold

abbrev IsSmooth : Contracts.IsSmoothType := @JointTopology.IsSmooth

abbrev boundary : Contracts.boundaryType := @JointTopology.boundary

abbrev IsBoundaryless : Contracts.IsBoundarylessType := @JointTopology.IsBoundaryless

abbrev IsClosedManifold : Contracts.IsClosedManifoldType := @JointTopology.IsClosedManifold

abbrev Tangent : Contracts.TangentType := @JointTopology.Tangent

abbrev HasDifferential : Contracts.HasDifferentialType := @JointTopology.HasDifferential

abbrev IsSmoothImmersion : Contracts.IsSmoothImmersionType := @JointTopology.IsSmoothImmersion

abbrev IsSmoothEmbedding : Contracts.IsSmoothEmbeddingType := @JointTopology.IsSmoothEmbedding

abbrev IsDiffeomorphism : Contracts.IsDiffeomorphismType := @JointTopology.IsDiffeomorphism

abbrev IsProper : Contracts.IsProperType := @JointTopology.IsProper

abbrev Corners : Contracts.CornersType := @JointTopology.Corners

abbrev IsCornerSmooth : Contracts.IsCornerSmoothType := @JointTopology.IsCornerSmooth

abbrev IsCornerProduct : Contracts.IsCornerProductType := @JointTopology.IsCornerProduct

abbrev HasDepthAtMostOne : Contracts.HasDepthAtMostOneType := @JointTopology.HasDepthAtMostOne

abbrev IsOrdinaryCornerStructure : Contracts.IsOrdinaryCornerStructureType := @JointTopology.IsOrdinaryCornerStructure

abbrev JointExtension : Contracts.JointExtensionType := @JointTopology.JointExtension

abbrev IsSmoothFamily : Contracts.IsSmoothFamilyType := @JointTopology.IsSmoothFamily

abbrev IsSmoothPathFamily : Contracts.IsSmoothPathFamilyType := @JointTopology.IsSmoothPathFamily

abbrev IsSmoothHomotopy : Contracts.IsSmoothHomotopyType := @JointTopology.IsSmoothHomotopy

abbrev IsEmbeddingIsotopy : Contracts.IsEmbeddingIsotopyType := @JointTopology.IsEmbeddingIsotopy

abbrev IsAmbientIsotopy : Contracts.IsAmbientIsotopyType := @JointTopology.IsAmbientIsotopy

end
end JointTopology.Smooth
