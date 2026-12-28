import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_12

noncomputable section
open P202Specs.CupProduct
namespace JointTopology.Characteristic
open ProjectiveFormula
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe w
variable {K R : Type} [RCLike K] [CommRing R] {d : ℕ}
  {B : Type w} [TopologicalSpace B] (V : VBundle K B)
  (L : Fin V.rank → VBundle K B)

/-- Coordinates of a bundle isomorphism to a finite sum of lines. -/
structure LineSplitting where
  rank : ∀ j, (L j).rank = 1
  coord : ∀ b, V.E b ≃ₗ[K] (∀ j, (L j).E b)
  continuous : ∀ j, Continuous (fun z : V.Total =>
    (⟨z.1, coord z.1 z.2 j⟩ : (L j).Total))

/-- Ordered product since the full cohomology ring can have odd classes. -/
def SplitFormula (μ : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K) : Prop :=
  letI := (μ.ring (TopCat.of B)).gradedRing
  relation V.rank (liftCoeff V (coeff μ std V)) =
    ((List.finRange V.rank).map fun j =>
      Polynomial.X + Polynomial.C
        (DirectSum.of (H R (TopCat.of B)) (d*1) (classes μ std (L j) 1))).prod

def splitRealType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} (ZMod 2)) {X : Type w} [TopologicalSpace X]
    (W : VBundle ℝ X) (M : Fin W.rank → VBundle ℝ X),
    LineSplitting W M → SplitFormula W M μ (d := 1) (fun z => z 0)

def splitComplexType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) {X : Type w} [TopologicalSpace X]
    (W : VBundle ℂ X) (M : Fin W.rank → VBundle ℂ X),
    LineSplitting W M → SplitFormula W M μ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1)
end JointTopology.Characteristic
