import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Bordism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_DisjointSum
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

/-! The forward Pontryagin–Thom construction for unoriented bordism over a point. -/

namespace JointGeometry.PTCollapse

open JointGeometry.PTCollapse.Specs
open JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open _root_.Specs.JointGeometry.GEO13_Bordism (Representative)

theorem gaussMapExists : gaussMapExistsType :=
  Closed.gaussMapExists

theorem placementExists : placementExistsType :=
  Closed.placementExists

theorem collapseExists : collapseExistsType :=
  Closed.collapseExists

theorem gaussCollapseExists : gaussCollapseExistsType :=
  Closed.gaussCollapseExists

theorem tubeAndNormalIndependence : tubeAndNormalIndependenceType :=
  Closed.tubeAndNormalIndependence

theorem stabilization : stabilizationType :=
  Closed.stabilization

theorem bordismInvariance : bordismInvarianceType :=
  Bordism.bordismInvariance

theorem embeddingIndependence : embeddingIndependenceType :=
  Closed.embeddingIndependence_of_bordismInvariance bordismInvariance

theorem additivity : additivityType :=
  DisjointSum.additivity_of_bordismInvariance bordismInvariance

theorem descends : descendsType :=
  Closed.descends_of_invariance bordismInvariance additivity

/-- The collapse homomorphism for the sequential Thom spectrum with line stabilization. -/
noncomputable def collapseHom (d : ℕ) (maps : StructureMaps) (hm : UsesLineStabilization maps) :
    Bordism.N d →+ stablePi (thomSpectrum maps) (d : ℤ) where
  toFun := (descends d maps hm).choose
  map_zero' := by
    rw [← JointGeometry.Bordism.classOf_empty d]
    exact (descends d maps hm).choose_spec.1
  map_add' := by
    intro x y
    obtain ⟨A, rfl⟩ := JointGeometry.Bordism.classOfSurjective d x
    obtain ⟨B, rfl⟩ := JointGeometry.Bordism.classOfSurjective d y
    rw [← JointGeometry.Bordism.classOf_sum A B]
    exact (descends d maps hm).choose_spec.2.1 A B

/-- Each embedded representative computes the homomorphism by its stage collapse. -/
theorem collapseHom_classOf {d n : ℕ} (maps : StructureMaps) (hm : UsesLineStabilization maps)
    (hn : tailStart (d : ℤ) ≤ n) (A : Representative d) {E : Embedded d n}
    {f : CubicalLoop (d + n) (thomStage n)}
    (hE : IsRealization E A.manifold) (hf : IsEmbeddedCollapse E f) :
    collapseHom d maps hm (JointGeometry.Bordism.classOf A) = stableClass maps hn f :=
  ((descends d maps hm).choose_spec.2.2 A).2 n hn E f hE hf

end JointGeometry.PTCollapse
