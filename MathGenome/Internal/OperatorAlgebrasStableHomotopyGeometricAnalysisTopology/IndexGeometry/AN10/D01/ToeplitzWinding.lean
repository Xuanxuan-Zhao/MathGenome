import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.ToeplitzWinding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Toeplitz
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.ToeplitzModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.WindingCoordinate

noncomputable section
namespace IndexGeometry.AN10.D01.ToeplitzWinding
open StableData.Spec Groups.Spec CircleGroups.Spec WindingCoordinate.Spec
open ToeplitzModel ExpandedFA.Toeplitz.MatrixLoops
set_option maxHeartbeats 4000000

theorem toeplitzWinding : Spec.toeplitzWinding := by
  obtain ⟨i,π,hi,ext,hπ,_,_,p,r,g,_,b,k,d,_,⟨y,u,ey,hy⟩,rank,bd,sign⟩ :=
    Toeplitz.toeplitz
  letI := k1GroupWith g B
  obtain ⟨_,G,e,compat,_,coord⟩ := WindingCoordinate.coordinate
  -- The two integer parametrizations agree on the positive circle generator.
  let z := amplify (fun a : Star.Spec.ForcedUnitization B => a.snd + a.fst • (1 : B)) y
  obtain ⟨c,hc⟩ := compat u
  have dz : Det z unitEmbedding := by
    intro w
    rw [Matrix.det_fin_one]
    change (w : ℂ) = (y 0 0).snd w + (y 0 0).fst * 1
    rw [mul_one, hy]
  have one : e 1 = b 1 := by
    have hz := (coord z c).2 unitEmbedding dz
    rw [WindingCoordinate.windZ] at hz
    exact hz.symm.trans (hc.trans ey.symm)
  have agree (m : ℤ) : e m = b m := by
    calc
      e m = e (m • (1 : ℤ)) := by simp
      _ = b (m • (1 : ℤ)) := by rw [map_zsmul, map_zsmul, one]
      _ = b m := by simp
  refine ⟨i,π,hi,ext,hπ,p,r,g,k,d,G,rank,bd,compat,?_⟩
  intro n
  obtain ⟨U,hU,hcomp⟩ := ToeplitzModel.model.2.2.2 n
  refine ⟨U,hU,?_⟩
  intro f
  obtain ⟨x,v,hx⟩ := WindingCoordinate.symbols n f
  have det : Det x (detLoop f) := by
    intro w
    rw [hx]
    rfl
  obtain ⟨h,ind⟩ := (ToeplitzModel.index n f).2 U
  have value : k.symm (d (G.cls x v)) = -winding (detLoop f) := by
    rw [(coord x v).2 _ det, agree, sign, k.symm_apply_apply]
  exact ⟨x,v,hx,(hcomp f).2,h,ind.trans value.symm,value⟩

end IndexGeometry.AN10.D01.ToeplitzWinding
