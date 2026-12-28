import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D04_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.LiftAtlas
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SurfaceTopology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringClassification
import Mathlib.Topology.Homotopy.Lifting

open D12Complex.Surfaces P202Specs.Topology
namespace FourVolumeAnalysis.AN04
universe u v w

theorem existsPointedUniversalCover :
    Specs.FourVolumeAnalysis.AN04.existsPointedUniversalCover_type.{u} := by
  intro X _ R x
  obtain ⟨hl, hc, hs⟩ := surfaceConnectivity R
  obtain ⟨hp, hsc, _⟩ :=
    P202.Topology.CoveringClassification.universalCover.{u,u} X hs x
  obtain ⟨S, hS, _⟩ := liftAtlas R hp
  exact ⟨_, _, S, _, SubgroupCover.basepoint ⊥, ⟨hS, hsc⟩, rfl⟩

theorem uniquePointedComparison :
    Specs.FourVolumeAnalysis.AN04.uniquePointedComparison_type.{u,v,w} := by
  intro X E F _ _ _ R S T p q x a b hp hq
  have cp := P202.Topology.covering_to_library hp.1.1.1
  have cq := P202.Topology.covering_to_library hq.1.1.1
  have : SimplyConnectedSpace E := hp.1.2
  have : SimplyConnectedSpace F := hq.1.2
  have : LocallyPathConnectedSpace E := (surfaceConnectivity S).1
  have : LocallyPathConnectedSpace F := (surfaceConnectivity T).1
  have hab : q b = p a := hq.2.trans hp.2.symm
  obtain ⟨f, ⟨fa, hf⟩, _⟩ :=
    cq.existsUnique_continuousMap_lifts ⟨p, cp.continuous⟩ a b hab
  obtain ⟨g, ⟨gb, hg⟩, _⟩ :=
    cp.existsUnique_continuousMap_lifts ⟨q, cq.continuous⟩ b a hab.symm
  change q ∘ f = p at hf
  change p ∘ g = q at hg
  have left : g ∘ f = id :=
    cp.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id
      (by rw [← Function.comp_assoc, hg, hf, Function.comp_id]) a
      (by simp only [Function.comp_apply, fa, gb, id_eq])
  have right : f ∘ g = id :=
    cq.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id
      (by rw [← Function.comp_assoc, hf, hg, Function.comp_id]) b
      (by simp only [Function.comp_apply, gb, fa, id_eq])
  let e : E ≃ₜ F :=
    ⟨⟨f, g, congrFun left, congrFun right⟩, f.continuous, g.continuous⟩
  refine ⟨e.toEquiv, ⟨comparisonBiholomorphic hp.1.1 hq.1.1 e hf, hf, fa⟩, ?_⟩
  rintro d ⟨hd, he, ha⟩
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun z => (hd.1 z).1
  exact Equiv.ext (congrFun (cq.eq_of_comp_eq cd f.continuous
    (he.trans hf.symm) a (ha.trans fa.symm)))

end FourVolumeAnalysis.AN04
