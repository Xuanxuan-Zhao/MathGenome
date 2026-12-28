import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Chains
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.HurewiczOne

noncomputable section
namespace JointTopology.Homotopy.HHureOne.Spec
open P202Specs.Topology P202Specs.SingularChains P202Specs.HurewiczOne
universe u

abbrev H₁ := JointTopology.Chains.singularHomologyFunctor_value.{0,0,u} ℤ ℤ 1

/-- The degree-one comparison is natural and sends every oriented one-cube
to the singular cycle represented by that very path. -/
def hurewiczOne : Prop :=
  ∃ e : ∀ (X : TopCat.{u}) [PathConnectedSpace X] (x : X),
      Additive (Abelianization (HPi.Spec.positivePi 0 X x)) ≃+ H₁.obj X,
    (∀ (X : TopCat.{u}) [PathConnectedSpace X] (x : X) (a : CubeMap 1 x),
      let c := pathChain (X := X) (genLoopEquivOfUnique (Fin 1) a)
      ∃ hc : boundary ℤ ℤ X 0 c = 0,
        e X x (Additive.ofMul (Abelianization.of (cubeClass a))) = cycleClass X c hc) ∧
    ∀ (X Y : TopCat.{u}) [PathConnectedSpace X] [PathConnectedSpace Y]
      (x : X) (y : Y) (f : PointedMap X Y x y) (z : Abelianization (HPi.Spec.positivePi 0 X x)),
      e Y y (Additive.ofMul (Abelianization.map (HPi.Spec.induced 0 f) z)) =
        (H₁.map (TopCat.ofHom f.map)) (e X x (Additive.ofMul z))

end JointTopology.Homotopy.HHureOne.Spec
