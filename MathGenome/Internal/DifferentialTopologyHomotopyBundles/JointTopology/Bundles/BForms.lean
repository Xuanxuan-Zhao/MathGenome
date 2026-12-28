import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BForms

namespace JointTopology.Bundles.BForms
noncomputable section

abbrev VectorForm : FormExpected.VectorFormType := @FormData.VectorForm
abbrev vectorDerivative : FormExpected.vectorDerivativeType := @FormData.vectorDerivative
abbrev vectorPullback : FormExpected.vectorPullbackType := @FormData.vectorPullback
abbrev LieForm : FormExpected.LieFormType := @FormData.LieForm
abbrev lieBasisVector : FormExpected.lieBasisVectorType := @FormData.lieBasisVector
abbrev formBracket : FormExpected.formBracketType := @FormData.formBracket
abbrev multilinearWedge : FormExpected.multilinearWedgeType := @FormData.multilinearWedge
abbrev covariantDerivative : FormExpected.covariantDerivativeType := @FormData.covariantDerivative
abbrev localCurvature : FormExpected.localCurvatureType := @FormData.localCurvature
abbrev Connection : FormExpected.ConnectionType := @FormData.Connection
abbrev fundamental : FormExpected.fundamentalType := @FormData.fundamental
abbrev horizontal : FormExpected.horizontalType := @FormData.horizontal
abbrev curvature : FormExpected.curvatureType := @FormData.curvature
abbrev LocalSection : FormExpected.LocalSectionType := @FormData.LocalSection
abbrev localForm : FormExpected.localFormType := @FormData.localForm

/-- The same component formula computes curvature on the total space. -/
theorem curvature_eq_localCurvature.{u} {n d : ℕ} {M G P : Type u}
    [TopologicalSpace M] [TopologicalSpace G] [Group G] [TopologicalSpace P]
    {X : Manifold n .euclidean M} {L : Manifold d .euclidean G} {H : LieStructure L}
    (B : SmoothData.SmoothPrincipalBundle X L H P) (ω : Connection B) :
    curvature B ω = localCurvature H ω.form := rfl

end
end JointTopology.Bundles.BForms
