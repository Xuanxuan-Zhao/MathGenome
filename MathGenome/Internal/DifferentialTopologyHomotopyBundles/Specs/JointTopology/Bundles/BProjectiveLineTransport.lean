import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveSimplex
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory P202Specs P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.LocalOrientation P202Specs.ComplexProjectiveRing
namespace JointTopology.ProjectiveLineTransportSpec
open Bundles.Projective ProjectiveRingSpec DiskSpec

def transportType : Prop :=
  ∀ {n : ℕ} (h : 1 ≤ n) (e : P202.ComplexProjective.Space n ≃ₜ Lines ℂ n),
  ComplexMap n e → ∀ (F : ComplexFundamentalData 1) (i : C(Lines ℂ 1, Lines ℂ n)),
  (∀ x, i x = inclusion h x) → ∀ p : Lines ℂ 1,
  p.space = Submodule.span ℂ {pad (n := 1) (LineValueSpec.affineVector (0 : ℂ))} →
  ∀ A : DiskSpec.punctured 2 ⟶ localPair (Lines ℂ 1) p,
  (∀ z : E 2, (A.map z : Lines ℂ 1).space = Submodule.span ℂ
    {pad (n := 1) (LineValueSpec.affineVector ((z 0 : ℂ) + Complex.I * z 1))}) →
  ∃ (y : homology ℤ ℤ (X ℂ 1) 2) (g : relativeHomology ℤ ℤ (DiskSpec.punctured 2) 2),
    LinearSignSpec.Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E 2)) 1 g ∧
    absoluteToRelative (localPair (Lines ℂ 1) p) 2 y =
      (relativeHomologyFunctor ℤ ℤ 2).map A g ∧
    (homologyFunctor ℤ ℤ 2).map (TopCat.ofHom i) y =
      (homologyFunctor ℤ ℤ 2).map (P202.ComplexProjectiveRing.standardInclusion n 1 h ≫
        forward e) F.fundamental

end JointTopology.ProjectiveLineTransportSpec
