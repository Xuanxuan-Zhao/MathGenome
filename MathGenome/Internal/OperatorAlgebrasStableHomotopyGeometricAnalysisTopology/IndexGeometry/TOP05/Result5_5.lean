import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result5_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.ToeplitzWinding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result5_3

noncomputable section
namespace IndexGeometry.TOP05.ToeplitzIndex
open IndexGeometry.AN10 IndexGeometry.AN10.D01
open ToeplitzModel ExpandedFA.Toeplitz.MatrixLoops ExpandedFA.Toeplitz.Definitions.Spec
set_option maxHeartbeats 5000000

theorem scalarSymbols : Spec.scalarSymbols := by
  intro a
  let F : _root_.Circle → Matrix.GeneralLinearGroup (Fin 1) ℂ :=
    fun w => Units.map (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom (a w)
  have hF : Continuous F := by
    apply Units.continuous_iff.mpr
    constructor
    · apply continuous_matrix
      intro i j
      fin_cases i
      fin_cases j
      simpa [F, Function.comp_def] using Units.continuous_val.comp a.continuous
    · apply continuous_matrix
      intro i j
      fin_cases i
      fin_cases j
      simpa [F, Function.comp_def] using Units.continuous_coe_inv.comp a.continuous
  let f : Symbol 1 := ⟨F,hF⟩
  have e (w) : (f w).val 0 0 = (a w : ℂ) := by simp [f,F]
  refine ⟨f,e,?_⟩
  ext w
  change (f w).val.det = (a w : ℂ)
  rw [Matrix.det_fin_one,e]

theorem comparison : Spec.comparison := by
  obtain ⟨i,π,hi,ext,hπ,p,r,g,k,d,G,rank,bd,compat,all⟩ :=
    ToeplitzWinding.toeplitzWinding
  refine ⟨i,π,hi,ext,hπ,p,r,g,k,d,G,rank,bd,?_,compat,?_⟩
  · intro n x hx v hv ev
    obtain ⟨_,_,_,δ,formula,defects⟩ := DefectIndex.defectIndex.{0}
    obtain ⟨a,c,ha,hc,sa,sc,ia,ic,eq⟩ := defects ext hx v hv ev
    refine ⟨a,c,ha,hc,sa,sc,ia,ic,?_⟩
    -- Compare both boundaries using a common doubled lift. Its descended
    -- projection is unique by injectivity of the ideal inclusion.
    obtain ⟨w,hw,ew⟩ := (bd hx).1
    obtain ⟨y,hy,hq,iy,dy⟩ := (bd hx).2 w hw ew
    obtain ⟨z,hz,_,iz,dz⟩ := (formula ext hx).2 w hw ew
    have yz : y = z := IndexMap.inj ext (iy.trans iz.symm)
    subst z
    exact dy.trans (dz.symm.trans eq)
  · intro n
    obtain ⟨U,hU,hf⟩ := all n
    refine ⟨U,hU,?_⟩
    intro f
    obtain ⟨x,b,hx,comp,h,ind,wind⟩ := hf f
    refine ⟨x,b,hx,comp,h,ind,wind,?_,?_⟩
    · intro e
      rw [wind,e,WindingCoordinate.windZ]
    · have : CompleteSpace BoundaryH2 := ToeplitzModel.model.1.2.completeSpace_coe
      let A := fun _ : Unit => compression f U
      obtain ⟨l,hl,uniq⟩ := FamilyIndex.unique A continuous_const (fun _ => h)
      exact ⟨l,⟨hl,FamilyIndex.point A continuous_const (fun _ => h) l hl ()⟩,
        fun m hm => uniq m hm.1⟩

end IndexGeometry.TOP05.ToeplitzIndex
