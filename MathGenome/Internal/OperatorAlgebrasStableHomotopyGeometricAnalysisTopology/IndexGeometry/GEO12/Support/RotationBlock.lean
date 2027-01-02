import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationBlock
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RotationPlane
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RotationSphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RotationLocalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RotationDolbeault
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RotationReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantIndex

noncomputable section
namespace IndexGeometry.GEO12.RotationBlock
open Equivariant Equivariant.Relative
open scoped _root_.Manifold ContDiff

/-- The normalized diagonal symbol on the sphere has the index of the
Dolbeault operator with its single invariant kernel generator. -/
theorem diagonalIndex (S : RotationSphere.Model) (r : Seam S.a S.b)
    (hr : ∀ x ξ, ξ ≠ 0 → r.s 1 x ξ = S.symbol x ξ) : ClosedValue r trivial := by
  obtain ⟨P,hP⟩ := RotationDolbeault.result S
  obtain ⟨_,_,spaces⟩ := invariantModels (G := Circle) (𝓡 1) S.closed
  obtain ⟨X⟩ := spaces S.D S.a
  obtain ⟨Y⟩ := spaces S.T S.b
  obtain ⟨u,hu,ker,fixed⟩ := hP.kernel
  refine RotationReduction.result S r hr P (RotationDolbeault.leading S) hP.principal
    (fun _ _ _ => rfl) X.rep Y.rep X.translates Y.translates
    (hP.intertwines X.rep Y.rep X.translates Y.translates) ?_ ?_ hP.surjective
  · exact ⟨(LinearEquiv.ofEq _ _ ker).trans
      (LinearEquiv.toSpanNonzeroSingleton ℂ _ u hu).symm⟩
  · intro g v hv
    have h : v ∈ LinearMap.ker P := hv
    rw [ker] at h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [map_smul, fixed X.rep X.translates g]

/-- Extend the plane Bott symbol across infinity, then remove the mass
term on the closed sphere by the equivariant relative homotopy. -/
theorem compactIndex_of_plane {U : Manifold} [MulAction Circle U]
    [ContMDiffSMul (𝓡 1) U.model ∞ Circle U] {D T : Psi.Summand U}
    {a : SummandAction (G := Circle) (𝓡 1) D} {b : SummandAction (G := Circle) (𝓡 1) T}
    {p : Seam a b} (hp : Plane p) : CompactIndex p trivial := by
  obtain ⟨S⟩ := RotationSphere.existsModel
  obtain ⟨i,q,r,hi,_,⟨e,_⟩,_,path,hr⟩ := RotationLocalization.result S p hp
  exact ⟨p, Relative.Path.refl p, S.M, S.action, S.smooth, S.closed, i, hi,
    S.D, S.T, S.a, S.b, q, ⟨e⟩, (closedValuePath path trivial).mpr (diagonalIndex S r hr)⟩

theorem normalization : result := by
  obtain ⟨U,act,reg,D,T,a,b,p,hp⟩ := RotationPlane.result
  exact ⟨U,act,reg,D,T,a,b,p,hp,compactIndex_of_plane hp⟩

end IndexGeometry.GEO12.RotationBlock
