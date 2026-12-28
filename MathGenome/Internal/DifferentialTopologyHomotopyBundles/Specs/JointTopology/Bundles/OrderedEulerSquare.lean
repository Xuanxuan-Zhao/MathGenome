import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_16

open CategoryTheory P202Specs.CupProduct P202Specs.LocalOrientation
namespace JointTopology.Characteristic
open ProjectiveFormula BundleOrientationSpec BOrientationSpec EulerSpec ThomSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [-instance] AddCommGroup.toIntModule
universe w

def orderedEulerSquareType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (μ : NaturalCohomologyRing.{0,w} ℤ)
    (V : VBundle ℝ X) (hp : 0 < V.rank) (S : Orientation (V.sum V))
    (hs : 0 < (V.sum V).rank) (O : Orientation V) (t : constLine ℤ X ≅ O.system),
    ∃ χ : S.system ⟶ constLine ℤ X,
      (∀ (x : X) (b : Frame V x) f, DiskSpec.Radial V.rank f →
        let s := LinearSignSpec.orientedChain ℤ b 1 f
        ∃ z : BOrientationSpec.H (V.sum V) x,
          DiskSpec.Represents ℤ (localPair ((V.sum V).E x) 0)
            (DiskSpec.cross ℤ s s) (ThomSumSpec.crossValue V V x z) ∧
          χ.app ⟨x⟩ (S.fiber x z) = (1 : ℤ)) ∧
      ∃ a : cycles ℤ (base X) (constLine ℤ X) V.rank,
        Submodule.Quotient.mk a = orientedEuler V O ℤ hp t ∧
        ∃ v : H ℤ (TopCat.of X) V.rank, Rep v a.val.val ∧
          ReadsTop (V.sum V) (ThomSumSpec.rankEq V V).symm hs S χ
            ((μ.ring (TopCat.of X)).product V.rank V.rank v v)

end JointTopology.Characteristic
