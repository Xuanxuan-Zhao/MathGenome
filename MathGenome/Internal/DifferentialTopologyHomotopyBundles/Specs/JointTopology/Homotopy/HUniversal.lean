import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEM
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHureOne

noncomputable section
universe u v
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
open P202Specs.UniversalCoefficientsCohomology
namespace JointTopology.Homotopy.HUniversal.Spec
open HDiskClass.Spec HPi.Spec P202Specs.HurewiczOne P202Specs.SingularChains

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y} {A B : Type v} [AddCommGroup A] [AddCommGroup B]

/-- Reduced singular chains as chains relative to the distinguished point. -/
abbrev red (x : X) := ordinary ℤ ℤ (boundaryPair X {x})
abbrev cohom (A : Type v) [AddCommGroup A] (r : ℕ) (x : X) :=
  (dualChain ℤ A (red x)).homology ((r+1 : ℕ) : ℤ)

def chain (k : PointedMap X Y x y) : red x ⟶ red y :=
  relativeMap K (show boundaryPair X {x} ⟶ boundaryPair Y {y} from
    ⟨TopCat.ofHom k.map, by intro z hz; change z = x at hz; rw [hz]; exact k.point⟩)

abbrev project (r : ℕ) (x : X) :=
  homologyMap (projection K (boundaryPair X {x})) ((r+1 : ℕ) : ℤ)

abbrev Hure := ∀ (r : ℕ) (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]
  (x : X), positivePi r X x → (red x).homology ((r+1 : ℕ) : ℤ)

def normalized (h : Hure.{u}) : Prop :=
  (∀ (r : ℕ) (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (x : X) (y : Y)
    (k : PointedMap X Y x y) (a : positivePi r X x),
    h r Y y (induced r k a) = homologyMap (chain k) ((r+1 : ℕ) : ℤ) (h r X x a)) ∧
  (∀ (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x : X) (a : CubeMap 1 x),
    let c := pathChain (X := TopCat.of X) (genLoopEquivOfUnique (Fin 1) a)
    ∃ hc : boundary ℤ ℤ (TopCat.of X) 0 c = 0,
      h 0 X x (cubeClass a) = project 0 x (P202Specs.HurewiczOne.cycleClass (TopCat.of X) c hc)) ∧
  ∃ (z : ∀ n, Volume.{u} (n+1)) (g : Family.{u}) (f : Absolute.{u}),
    (∀ n, ∃ e : Volume.{u} (n+1) ≃ₗ[ℤ] ℤ, e (z n) = 1) ∧
    formula z g ∧ specializes g f ∧ sphereFormula f ∧
    ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x : X)
      (a : positivePi (n+1) X x), h (n+1) X x a = project (n+1) x (f n X x a)

abbrev Model (A : Type v) [AddCommGroup A] (r : ℕ) (X : Type u)
    [TopologicalSpace X] [CWStructure X] := HEM.Spec.Model (Multiplicative A) r X

variable {r : ℕ}

def realizes [CWStructure X] (h : Hure.{u}) (M : Model A r X)
    (c : cohom A r M.point) : Prop :=
  ∀ [PathConnectedSpace X] (a : positivePi r X M.point),
    evaluation ℤ A (red M.point) ((r+1 : ℕ) : ℤ) c (h r X M.point a) =
      (M.label a).toAdd

/-- Pullback and coefficient change together, on arbitrary pointed spaces. -/
abbrev pullChange (r : ℕ) (k : PointedMap X Y x y) (l : A →ₗ[ℤ] B) :=
  homologyMap (dualMap ℤ A (chain k) B l) ((r+1 : ℕ) : ℤ)

def universal : Prop :=
  ∃ h : Hure.{u}, normalized h ∧
    (∀ (A : Type v) [AddCommGroup A] (r : ℕ) (X : Type u) [TopologicalSpace X]
      [CWStructure X] (M : Model A r X), PathConnectedSpace X ∧
        ∃! c : cohom A r M.point, realizes h M c) ∧
    (∀ (A B : Type v) [AddCommGroup A] [AddCommGroup B] (r : ℕ)
      (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
      (x : X) (y : Y) (k : PointedMap X Y x y) (l : A →ₗ[ℤ] B)
      (c : cohom A r y) (z : (red x).homology ((r+1 : ℕ) : ℤ)),
      evaluation ℤ B (red x) _ (pullChange r k l c) z =
        l (evaluation ℤ A (red y) _ c (homologyMap (chain k) ((r+1 : ℕ) : ℤ) z))) ∧
    ∀ (A B : Type v) [AddCommGroup A] [AddCommGroup B] (r : ℕ)
      (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
      [CWStructure X] [CWStructure Y] (M : Model A r X) (N : Model B r Y)
      (k : PointedMap X Y M.point N.point) (l : A →ₗ[ℤ] B)
      (c : cohom A r M.point) (d : cohom B r N.point),
      realizes h M c → realizes h N d →
      (∀ a, (N.label (induced r k a)).toAdd = l (M.label a).toAdd) →
      pullChange r k (LinearMap.id : B →ₗ[ℤ] B) d =
        homologyMap (coefficientMap ℤ A B (red M.point) l) ((r+1 : ℕ) : ℤ) c

end JointTopology.Homotopy.HUniversal.Spec
