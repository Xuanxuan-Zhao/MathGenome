import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHureOne
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_8

noncomputable section
universe u v
namespace JointTopology.Bundles.BAxes.Spec
open JointTopology.Homotopy HPi.Spec HDiskClass.Spec
open P202Specs.Topology P202Specs.CohomologyPairs P202Specs.HurewiczOne
open P202Specs.SingularChains
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev TrivialLoops (X : Type u) [TopologicalSpace X] :=
  ∀ x : X, Subsingleton (positivePi 0 X x)

abbrev Coh (A : Type v) [AddCommGroup A] (n : ℤ) (X : Type u) [TopologicalSpace X] :=
  ordinaryCohomology ℤ A (TopCat.of X) n

abbrev pull (A : Type v) [AddCommGroup A] (n : ℤ)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :=
  (ordinaryCohomologyFunctor ℤ A n).map (TopCat.ofHom f).op

def detects (n : ℤ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) : Prop :=
  ∀ (A : Type v) [AddCommGroup A] (a b : Coh A n (X × Y)),
    pull A n (⟨fun z => (z,y), by fun_prop⟩ : C(X,X × Y)) a =
      pull A n (⟨fun z => (z,y), by fun_prop⟩ : C(X,X × Y)) b →
    pull A n (⟨fun z => (x,z), by fun_prop⟩ : C(Y,X × Y)) a =
      pull A n (⟨fun z => (x,z), by fun_prop⟩ : C(Y,X × Y)) b → a = b

def axesOne : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (x : X) (y : Y), detects.{u,v} 1 x y

def axesTwo : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (x : X) (y : Y),
    TrivialLoops X → TrivialLoops Y → detects.{u,v} 2 x y

def degreeOne : Prop :=
  ∀ (X : TopCat.{u}) [PathConnectedSpace X] (x : X),
    ∃ e : Additive (Abelianization (positivePi 0 X x)) ≃+ (H 1).obj X,
      (∀ a : CubeMap 1 x,
        let c := pathChain (X := X) (genLoopEquivOfUnique (Fin 1) a)
        ∃ hc : boundary ℤ ℤ X 0 c = 0,
          e (Additive.ofMul (Abelianization.of (cubeClass a))) = cycleClass X c hc) ∧
      ∀ (A : Type v) [AddCommGroup A],
        Function.Bijective (fun a : Coh A 1 X =>
          (Chains.ordinaryPairing_value ℤ A X 1 a).toAddMonoidHom.comp (e.toAddMonoidHom))

def degreeTwo : Prop :=
  ∃ f : Absolute.{u}, sphereFormula f ∧ C2_8.Spec.basedNatural f ∧
    ∀ (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x : X), TrivialLoops X →
      ∃ e : additivePi 1 X x ≃+ (H 2).obj (TopCat.of X),
        (∀ a, e (Additive.ofMul a) = f 0 X x a) ∧
        ∀ (A : Type v) [AddCommGroup A],
          Function.Bijective (fun a : Coh A 2 X =>
            (Chains.ordinaryPairing_value ℤ A (TopCat.of X) 2 a).toAddMonoidHom.comp
              e.toAddMonoidHom)

end JointTopology.Bundles.BAxes.Spec
