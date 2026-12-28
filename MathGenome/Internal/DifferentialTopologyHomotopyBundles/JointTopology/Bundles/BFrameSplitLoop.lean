import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameSplitRead
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameSplitLoop
import Batteries.Tactic.OpenPrivate
noncomputable section
open CategoryTheory P202.Cellular P202Specs.CellularChains P202Specs.SpheresDisks
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open Top03Specs.LocalSingular (vertex postcompose)
namespace JointTopology.Bundles.FrameObstruction.SplitCompare
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems EulerSpec ThomSumSpec
open EulerCell EulerOb Characteristic ProjectiveFormula FrameNatural JointTopology.Homotopy
open P202Specs.CupProduct DiskSpec 
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
attribute [-instance] AddCommGroup.toIntModule
universe u
variable {X : Type u} [TopologicalSpace X] (W : VBundle ℝ X)

open Loop.Obstruction SplitGeometry
open private change_rep same_rep from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry
theorem splitLoop : splitLoopExpected.{u} := by
  intro Y _ _ W j hr U' hr' μ
  obtain ⟨⟨g⟩,_,hs⟩ := EulerOb.skeleton W (by omega)
  obtain ⟨v,hv⟩ := hs g
  have h : W.rank = 2 := hr
  obtain ⟨w,hw,h0,hu⟩ := at_rank W h le_rfl μ g v hv
  let m := splitMetric W g j
  obtain ⟨_,_,b,hb⟩ := degreeTwoBase (U W j) m j hr'
  refine ⟨m,b,hb,?_⟩
  obtain ⟨M,t,l,hM,hl,hi⟩ := hb
  let s := fixedSection W g j (d:=1) h v hv
  obtain ⟨u,hu',eu⟩ := hM.2 s
  have ru := change_rep Compare.maps l hi ((eu _).mpr rfl)
  have rw' : Represents (L:=FrameNatural.F Y) (fun c => l.app ⟨_⟩ (u c))
      (QuotientAddGroup.mk w) := by
    refine ⟨w,rfl,h0,?_⟩
    intro c a ha
    obtain ⟨E,f,d,hd,hf,he⟩ := hu c
    let k := f.comp (castSphere h.symm)
    let F := (orthoDisk W g E).frame (Loop.center 2)
    have eq : Loop.edge s c (frameChart W g j E) =
        (sphereFrame W g j _ F).comp k := by
      apply ContinuousMap.ext
      intro z
      rw [ContinuousMap.comp_apply,show k z = _ from hf z]
      exact consistent W g j E _ _ _ _
    dsimp only
    rw [←eval_loop,he _ (loop_fund' c a ha),hu' c (frameChart W g j E)]
    unfold Loop.value
    rw [eq]
    exact (read_loop W g j h F hl f hd k (fun z => by
      dsimp only [k,ContinuousMap.comp_apply]
      rw [castSphere_apply])).symm
  have same := same_rep (Components.all_cases DiskGenerator.geometry (FrameNatural.F Y)).2 ru rw'
  obtain ⟨b',hb'⟩ := Detection.realize b
  have ev := Detection.equal_rep hb' hw same
  rw [ev] at hb'
  exact hb'

end JointTopology.Bundles.FrameObstruction.SplitCompare
end
