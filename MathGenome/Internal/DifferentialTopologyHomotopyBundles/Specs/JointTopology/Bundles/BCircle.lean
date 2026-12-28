import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHigherCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHureOne
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CoveringExamples

noncomputable section
namespace JointTopology.Bundles.BCircle.Spec
open P202Specs.Topology P202Specs.SingularChains P202Specs.HurewiczOne
open BasicFundamentalGroups CoveringExamples
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false

abbrev X := TopCat.of Circle
abbrev H := JointTopology.Homotopy.HHureOne.Spec.H₁.{0}

/-- Counterclockwise parametrization of the outward-first boundary of the complex disk. -/
def turn : Path (1 : Circle) 1 where
  toFun t := circleCover t
  continuous_toFun := circleCover.continuous.comp continuous_subtype_val
  source' := by simp [circleCover]
  target' := by simp [circleCover]

def normalize {z : Circle} (a : Path z z) : Path (1 : Circle) 1 :=
  (a.map (show Continuous (fun y : Circle => y / z) by fun_prop)).cast
    (div_self' z).symm (div_self' z).symm

def higherType : Prop :=
  ∀ (z : Circle) (n : ℕ), Subsingleton (HigherPi (n + 2) Circle z)

def windingType : Prop :=
  BasicFundamentalGroups.Expected.circleCovering ∧ BasicFundamentalGroups.Expected.windingNumber

def degreeType : Prop :=
  ∀ w : Pi1 Circle 1 ≃* Multiplicative ℤ, WindingFormula w →
    ∃ d : H.obj X ≃+ ℤ,
      (∀ (z : Circle) (a : Path z z),
        let c := pathChain (X := X) a
        ∃ hc : boundary ℤ ℤ X 0 c = 0,
          d (cycleClass X c hc) = (w (loopClass (normalize a))).toAdd) ∧
      (∃ ht : boundary ℤ ℤ X 0 (pathChain (X := X) turn) = 0,
        d (cycleClass X (pathChain (X := X) turn) ht) = 1) ∧
      ∀ f : C(Circle, Circle),
        d (H.map (TopCat.ofHom f) (d.symm 1)) =
          (w (loopClass (normalize (turn.map f.continuous)))).toAdd

def parityType : Prop :=
  Covering (circlePower 2) ∧ (∀ z, Nat.card (Fiber (circlePower 2) z) = 2) ∧
  ∀ w : Pi1 Circle 1 ≃* Multiplicative ℤ, WindingFormula w →
    ∃ χ : Pi1 Circle 1 →* Multiplicative (ZMod 2),
      Function.Surjective χ ∧ χ.ker = (circlePowerPointed 2).induced.range ∧
      ∀ a, (χ a).toAdd = ((w a).toAdd : ZMod 2)

end JointTopology.Bundles.BCircle.Spec
