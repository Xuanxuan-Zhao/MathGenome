import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameSplitRead
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameTwisted
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameSplitHigher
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

open P202Specs.Topology Stages Homotopy.C1_8.Spec SplitGeometry Stages.FirstGroup HSphereConn.Spec
open private higher_image from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry

lemma cast_eqv {m n : ℕ} (e : m = n) : IsHomeomorph (castSphere e) := by
  subst n
  exact (Homeomorph.refl _).isHomeomorph

theorem splitHigher (tw : Twisted.existenceType.{u}) : splitHigherExpected.{u} := by
  intro r Y _ _ W j hr U' hr' μ
  obtain ⟨⟨g⟩,_,hs⟩ := EulerOb.skeleton W (by omega)
  obtain ⟨v,hv⟩ := hs g
  have h : W.rank = r+3 := hr
  obtain ⟨w,hw,h0,hu⟩ := at_rank W h (by omega) μ g v hv
  let m := splitMetric W g j
  obtain ⟨A,a,ha⟩ := tw (U W j) m j r hr'
  obtain ⟨b,hb,_⟩ := higher_image (U W j) m stiefel Compare.maps hr' A a ha
  refine ⟨m,b,hb,?_⟩
  obtain ⟨M,t,l,hM,hl,hi⟩ := hb
  let s := fixedSection W g j (d:=r+2) h v hv
  obtain ⟨Q⟩ := hM.2.1
  obtain ⟨u,hbu,hu0,eu⟩ := reduced_representative (U W j) m Compare.maps M l hM hi s
  have same : FrameNatural.Same (FrameNatural.F Y) b.val w.val := by
    refine same_of_read (detect_all (coneComparisonForFrames r)) Q hbu
      (v:=u) (w:=w) ?_ hu0 h0 ?_
    · unfold FrameNatural.Same
      rw [sub_self]
      exact ⟨0,map_zero _⟩
    intro c
    obtain ⟨E,f,d,hd,hf,he⟩ := hu c
    let F := (orthoDisk W g E).frame (Loop.center (r+3))
    let H := castSphere h.symm
    have hh := cast_eqv h.symm
    have eq : rim s c (frameChart W g j E) =
        ((sphereFrame W g j _ F).comp f).comp H := by
      apply ContinuousMap.ext
      intro z
      rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,show f (H z) = _ from hf z]
      exact consistent W g j E _ _ _ _
    rw [←eval_cone r Q w c,he _ (ConeGeometry.small r Q),eu c (frameChart W g j E) Q,eq]
    let q : CubeMap (r+2) (H Q.pole) := ⟨H.comp Q.q,fun z hz => congrArg H ((Q.boundary z).mpr hz)⟩
    have hq : Topology.IsQuotientMap q.val := hh.isQuotientMap.comp Q.quotient
    have be (z) : q.val z = H Q.pole ↔ z ∈ CubeBoundary (r+2) :=
      hh.injective.eq_iff.trans (Q.boundary z)
    have inj (z t) (e : q.val z = q.val t) : z = t ∨ q.val z = H Q.pole :=
      (Q.injective z t (hh.injective e)).imp_right (congrArg H)
    exact read_higher W g j h F hl f (H Q.pole) q hq be inj hd
  obtain ⟨b',hb'⟩ := Detection.realize b
  have ev := Detection.equal_rep hb' hw same
  rw [ev] at hb'
  exact hb'

end JointTopology.Bundles.FrameObstruction.SplitCompare
end
