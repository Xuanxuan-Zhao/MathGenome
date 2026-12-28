import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_16

open CategoryTheory P202Specs.CupProduct P202Specs.LocalOrientation
namespace JointTopology.Characteristic
open BOrientationSpec BundleOrientationSpec ThomSpec EulerSpec
set_option backward.isDefEq.respectTransparency false
attribute [-instance] AddCommGroup.toIntModule
universe w

def orderedPontryaginTopType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) {X : Type w} [TopologicalSpace X]
    (V : VBundle ℝ X) (_hp : 0 < V.rank) (S : Orientation (V.sum V))
    (hs : 0 < (V.sum V).rank) (T : Complexification V) (m : ℕ) (k : V.rank = 2*m)
    (χ : S.system ⟶ constLine ℤ X),
    (∀ (x : X) (b : Frame V x) f, DiskSpec.Radial V.rank f →
      let s := LinearSignSpec.orientedChain ℤ b 1 f
      ∃ z : BOrientationSpec.H (V.sum V) x,
        DiskSpec.Represents ℤ (localPair ((V.sum V).E x) 0)
          (DiskSpec.cross ℤ s s) (ThomSumSpec.crossValue V V x z) ∧
        χ.app ⟨x⟩ (S.fiber x z) = (1 : ℤ)) →
    ReadsTop (V.sum V) (show (V.sum V).rank = 4*m by
      rw [← ThomSumSpec.rankEq, k]; omega) hs S χ (pontryaginValue μ T m)

end JointTopology.Characteristic
