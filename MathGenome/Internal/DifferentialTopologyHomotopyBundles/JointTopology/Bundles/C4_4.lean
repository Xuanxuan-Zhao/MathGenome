import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameSplitHigher
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameSplitLoop
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameSplitReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameTwisted
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFramePull
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameDetection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameSplitLoop
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameSplitHigher
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameCone
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameSigns
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_4
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BObNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMetric
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_10
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameDetection

noncomputable section
namespace JointTopology.Bundles.FrameObstruction
open P202.Cellular P202Specs.CupProduct Loop FrameNatural Characteristic BOrientationSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u

theorem empty_conditional : emptyType.{u} := by
  intro X _ _ V h
  have : Subsingleton V.F := Module.finrank_zero_iff.mp h
  have : IsEmpty (Fin V.rank) := by rw [h]; infer_instance
  refine ⟨⟨⟨fun _ _ _ => 0, by simp, by simp, by simp, ?_, continuous_const⟩⟩, fun m => ?_⟩
  · intro x a ha
    exact (ha ((VectorBundle.continuousLinearEquivAt ℝ V.F V.E x).injective
      (Subsingleton.elim _ _))).elim
  · exact ⟨fun x => ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩,
      continuous_id.prodMk (continuous_pi fun i => isEmptyElim i)⟩

variable {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (m : V.Metric)
  (i j : BOrientationSpec.Chart V) (x : X)

lemma volume_ne_zero (hi : x ∈ i.val.baseSet) (a : Full V m x) :
    volume V m i x hi a ≠ 0 := by
  have li : LinearIndependent ℝ a.val := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc k
    let f : V.E x →ₗ[ℝ] ℝ :=
      { toFun := m.inner x (a.val k)
        map_add' := m.add x _
        map_smul' := m.smul x _ }
    have e := congrArg f hc
    rw [map_sum,map_zero] at e
    simpa [map_smul, f, a.property] using e
  let b := (EuclideanSpace.basisFun (Fin V.rank) ℝ).toBasis
  let L := (frame V i x hi).symm.toLinearEquiv
  have li' := li.map' L.toLinearMap L.ker
  have hc : Fintype.card (Fin V.rank) = Module.finrank ℝ (DiskSpec.E V.rank) := by
    exact (Module.finrank_eq_card_basis b).symm
  have hn := (b.isUnit_det (basisOfLinearIndependentOfCardEqFinrank' _ li' hc)).ne_zero
  rw [coe_basisOfLinearIndependentOfCardEqFinrank'] at hn
  exact hn

lemma change_volume (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet) (a : Full V m x) :
    volume V m j x hj a =
      (LinearEquiv.det ((frame V i x hi).trans (frame V j x hj).symm).toLinearEquiv).val *
        volume V m i x hi a := by
  rw [LinearEquiv.coe_det,volume,volume,← Module.Basis.det_comp]
  simp [Function.comp_def]

lemma change_label (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet) (a : Full V m x) :
    (LinearSignSpec.sign ((frame V i x hi).trans (frame V j x hj).symm) : ℝ) *
      label V m i x hi a = label V m j x hj a := by
  unfold label LinearSignSpec.sign
  rw [change_volume V m i j x hi hj a]
  have hd := Units.ne_zero (LinearEquiv.det
    ((frame V i x hi).trans (frame V j x hj).symm).toLinearEquiv)
  rcases lt_or_gt_of_ne hd with d|d <;>
    rcases lt_or_gt_of_ne (volume_ne_zero V m i x hi a) with v|v
  · simp only [ite_true,ite_false, d.not_gt,v.not_gt,mul_pos_of_neg_of_neg d v]
    norm_num
  · simp only [ite_true,ite_false, d.not_gt,v,(mul_neg_of_neg_of_pos d v).not_gt]
    norm_num
  · simp only [ite_true,ite_false, d,v.not_gt,(mul_neg_of_pos_of_neg d v).not_gt]
    norm_num
  · simp only [ite_true,d,v,mul_pos d v]
    norm_num


lemma components_of_fibers {D S : LineCore V} (h : DetAndOrientation V D S)
    (hf : ∀ (i : BOrientationSpec.Chart V) (x : X) (hi : x ∈ i.val.baseSet),
      Set.range (label V m i x hi) = {1,-1} ∧
      ∀ a b, Joined a b ↔ label V m i x hi a = label V m i x hi b) :
    Components V m S := by
  refine ⟨fun i => (h.1 i).2,hf,?_⟩
  intro i j x hi hj a
  rw [(h.2 i j x ⟨hi,hj⟩).2.1]
  exact change_label V m i j x hi hj a

theorem existence_conditional (hn : naturalType.{u}) [CWStructure X] (j n : ℕ)
    (hr : V.rank = j + (n+2)) :
    Nonempty V.Metric ∧ ∀ g : V.Metric, ∃ b, Primary V g j n b :=
  ⟨(hn V j n hr).1, fun g => ((hn V j n hr).2 g).2.1⟩

open Stages.FirstGroup P202Specs.Topology CategoryTheory

/-- In any coordinate on the last sphere, normalization determines the
image of every degree, including negative degrees. -/
lemma lastSphere {j n : ℕ} {L : LocalSystems.integral.{0,u} X}
    {e : ∀ y (a : D V m j y), HigherPi (n+1) _ a ≃* Multiplicative (Coeff L y)}
    {l : L ⟶ F X} (hl : Normal V m j n L e l)
    (h : Frames V.rank j ≃ₜ D V m j x) (a : Frames V.rank j)
    (d : DegreeCoord n a) (g : FiberGroup n a) :
    l.app ⟨x⟩ (e x (h a) (higherInduced n
      (⟨⟨h,h.continuous⟩,rfl⟩ : PointedMap _ _ a (h a))
      (inclusion n a g))).toAdd = ((d g).toAdd : ZMod 2) := by
  let t := (d g).toAdd
  have he : g = (d.symm (Multiplicative.ofAdd (1 : ℤ))) ^ t := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    exact (d.symm_apply_apply g).symm
  have hu := hl x h a _ ⟨d,rfl⟩
  conv_lhs => rw [he, map_zpow, map_zpow, map_zpow, toAdd_zpow, map_zsmul, hu]
  change t • (1 : ZMod 2) = (t : ZMod 2)
  simp


lemma reduce_first (hf : fiberSignsType.{u}) (hd : whitneyDetType.{u}) : firstType.{u} := by
  intro Y _ _ W hr
  obtain ⟨D,S,h,e⟩ := hd W
  exact ⟨(hf W hr).1, fun g => ⟨S,components_of_fibers W g h ((hf W hr).2 g),
    fun μ => (e μ).2.symm⟩⟩

/-- It suffices to test on split bundles W ⊕ ℝʲ, rank W = i.
The detection hypothesis can be proved on the i-skeleton. -/
theorem reduce_to_split
    (hn : naturalType.{u})
    (detect : detectType.{u}) (two : splitAt.{u} 0) (higher : ∀ r, splitAt.{u} (r+1)) :
    higherType.{u} := by
  intro X _ _ V j n hr
  obtain ⟨hm, nat⟩ := hn V j n hr
  refine ⟨hm,fun m => ⟨(nat m).2.1,?_⟩⟩
  intro b hb μ
  obtain ⟨Y,t,c,f,W,hw,hu,iso,test⟩ := detect V j n hr b μ
  have hs : splitAt.{u} n := Nat.casesOn (motive := splitAt.{u}) n @two higher
  obtain ⟨g,a,ha,rep⟩ := hs W j hw (hu.trans hr) μ
  exact test a ((nat m).2.2 b hb f _ hu iso g a ha) rep


theorem empty : emptyType.{u} := empty_conditional

theorem first : firstType.{u} := reduce_first fiberSigns Characteristic.whitneyDet

theorem higher : higherType.{u} :=
  reduce_to_split FrameNatural.natural Detection.detect SplitCompare.splitLoop splitHigher

end JointTopology.Bundles.FrameObstruction
end
