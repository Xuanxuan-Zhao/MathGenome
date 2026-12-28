import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceHandleSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_1

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceFrames
noncomputable section
namespace JointTopology.Surgery.TraceCharts
open SmoothManifolds HandleData SurgeryData TraceData Set ModelData OrientationData
universe u
variable {d k q : ℕ}
open TangentData Filter Topology OrientationProductData
open C3_1 OrientationProducts BoundaryOrientations
section CoreFrame
variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    {D : Prepared P} {A : Prepared.Atlas D}

private lemma rayImage {U : Type} {W : Type u} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (E : U ≃ₗ[ℝ] W)
    (h : Module.Ray ℝ U) (r : Module.Ray ℝ W)
    (hp : ∀ η, IsPositive h η → IsPositive r (E η)) :
    r = Module.Ray.map E h := by
  obtain ⟨η,hη⟩ := posExists h
  exact (hp η hη).choose_spec.symm.trans ((positive_map_iff E h η).mpr hη).choose_spec

private lemma centerInFrame {h : HandleRay d k q} {r : ∀ p, DeterminantRay A.S (P.block p)}
    (mid : AtCenter A h r)
    (R : (V k × V q) ≃ₗ[ℝ] TangentData.TangentSpace A.S (P.block (origin k q)))
    (hr : IsParamFrame A.S handleVal P.block (origin k q) R) :
    r (origin k q) = Module.Ray.map (determinantMap (d+1) R) h := by
  unfold AtCenter at mid
  obtain ⟨c,hc,hx,E,hE,b,hb,eb,pos⟩ := mid
  have eq : E.symm.toLinearMap.comp (fderiv ℝ b 0).toLinearMap = R.toLinearMap := by
    apply LinearMap.ext
    intro z
    exact (congrArg E.symm (hr c hc hx E hE b hb eb z).symm).trans (E.symm_apply_apply _)
  rw [eq] at pos
  refine @rayImage (⋀[ℝ]^(d+1) (V k × V q))
    (⋀[ℝ]^(d+1) (TangentData.TangentSpace A.S (P.block (origin k q)))) _ _ _ _
    (determinantMap (d+1) R) h (r (origin k q)) ?_
  intro η hη
  exact pos η hη

private lemma coreMatch (wallMatch : wallMatchType.{u}) (A : Prepared.Atlas D)
    (p : Handle k q) (hp : p.2.val = 0) :
    matchesAt (handlePlots k q) (charts A.S) P.block p := by
  by_cases hw : p ∈ range wall
  · obtain ⟨w,rfl⟩ := hw
    exact wallMatch A w hp
  · exact A.added p (disjoint_left.mp D.away.2.1 ⟨p,hp,rfl⟩) hw

end CoreFrame

theorem handleEndFrame_conditional
    (transferFixed : transferFixedType.{u,0})
    (handleEmb : handleEmbType) (handleUnique : handleUniqueType)
    (wallMatch : wallMatchType.{u}) : handleEndFrameType.{u} := by
  intro d k q L a P D A h r hr mid y hy
  let p := fun t : unitInterval => shrinkHandle (t,y)
  have cp : Continuous p := by unfold p shrinkHandle shrinkDisk; fun_prop
  have hm (t) : matchesAt (ambient handleVal) (charts A.S) P.block (p t) :=
    coreMatch wallMatch A (p t) (by change t.val • y.2.val = 0; rw [hy,smul_zero])
  have dim : Module.finrank ℝ (V k × V q) = d+1 := by simp [V,Module.finrank_prod,a.dim]
  have e0 : p 0 = origin k q := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [p,shrinkHandle,shrinkDisk,origin]
  have e1 : p 1 = y := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [p,shrinkHandle,shrinkDisk]
  -- Keep the original product group and module projections in the normed
  -- instances so exterior powers agree directly with those in HandleRay.
  let g : NormedAddCommGroup (V k × V q) :=
    { (inferInstance : AddCommGroup (V k × V q)), (inferInstance : NormedAddCommGroup (V k × V q)) with }
  let m : @NormedSpace ℝ (V k × V q) _ g.toSeminormedAddCommGroup :=
    { (inferInstance : Module ℝ (V k × V q)), (inferInstance : NormedSpace ℝ (V k × V q)) with }
  exact @transferFixed P.Z _ (Handle k q) _ (V k × V q) g m (d+1) _ A.S handleVal P.block _
    handleEmb P.right handleUnique dim r hr (origin k q) y p cp e0 e1 hm h
    (centerInFrame (A := A) mid)
end JointTopology.Surgery.TraceCharts

universe v8_closure_8596ea78f4b4dcc3_u0
theorem _root_.«JointTopology».«Surgery».«TraceCharts».«handleEndFrame» : _root_.«JointTopology».«Surgery».«TraceCharts».«handleEndFrameType».{v8_closure_8596ea78f4b4dcc3_u0} :=
  @_root_.«JointTopology».«Surgery».«TraceCharts».«handleEndFrame_conditional».{v8_closure_8596ea78f4b4dcc3_u0} (@_root_.«JointTopology».«Surgery».«TraceCharts».«transferFixed».{v8_closure_8596ea78f4b4dcc3_u0, 0}) (@_root_.«JointTopology».«Surgery».«TraceCharts».«handleEmb») (@_root_.«JointTopology».«Surgery».«TraceCharts».«handleUnique») (@_root_.«JointTopology».«Surgery».«TraceCharts».«wallMatch».{v8_closure_8596ea78f4b4dcc3_u0})
