import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalData
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCG
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! TOP04-5.1, paper.tex 8728–8749. Based CW points are vertices (7588). -/
noncomputable section
universe u
open P202.Cellular P202Specs.Topology
namespace JointTopology.Homotopy.C5_1.Spec
open HLocalData.Spec HPi.Spec HCG.Spec

abbrev precomposeType := ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {x : X} {y : Y}, PointedMap X Y x y → ∀ z : Z,
  basedClasses y z → basedClasses x z

def precompose {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x : X} {y : Y} (f : PointedMap X Y x y) (z : Z) :
    basedClasses y z → basedClasses x z :=
  Quotient.map (fun g : basedMap y z =>
    (⟨g.val.comp f.map, (congrArg g.val f.point).trans g.property⟩ : basedMap x z)) (by
      intro g h gh
      change ContinuousMap.HomotopicRel g.val h.val {y} at gh
      obtain ⟨H⟩ := gh
      change ContinuousMap.HomotopicRel (g.val.comp f.map) (h.val.comp f.map) {x}
      exact ⟨{ toHomotopy := H.toHomotopy.compContinuousMap f.map
               prop' := by
                 intro t a ha
                 have e : a = x := ha
                 exact H.prop t (f.map a) (e ▸ f.point : f.map a = y) }⟩)

abbrev rLocalType := Set Nat.Primes → ∀ {X : Type u} [TopologicalSpace X]
  [CWStructure X], ↥(skeleton X 0) → Prop

def rLocal (P : Set Nat.Primes) {X : Type u} [TopologicalSpace X] [CWStructure X]
    (x : ↥(skeleton X 0)) : Prop :=
  SimplyConnectedSpace X ∧ ∀ r : ℕ, Nonempty (Module (localRing P) (additivePi (r + 1) X x.val))

def moduleCriterionType : Prop :=
  ∀ (P : Set Nat.Primes) (A : Type u) [AddCommGroup A],
    Nonempty (Module (localRing P) A) ↔
      ∀ s : denominators P, Function.Bijective (fun a : A => (s.val : ℤ) • a)

def rLocalIffType : Prop :=
  ∀ (P : Set Nat.Primes) {X : Type u} [TopologicalSpace X] [CWStructure X]
    (x : ↥(skeleton X 0)), rLocal P x ↔ SimplyConnectedSpace X ∧
      ∀ (r : ℕ) (s : denominators P),
        Function.Bijective (fun a : additivePi (r + 1) X x.val => (s.val : ℤ) • a)

abbrev modPLocalType := Nat.Primes → ∀ {Z : Type u} [TopologicalSpace Z]
  [CWStructure Z], ↥(skeleton Z 0) → Prop

def modPLocal (p : Nat.Primes) {Z : Type u} [TopologicalSpace Z] [CWStructure Z]
    (z : ↥(skeleton Z 0)) : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    [ConnectedSpace X] [ConnectedSpace Y] (x : ↥(skeleton X 0)) (y : ↥(skeleton Y 0))
    (f : PointedMap X Y x.val y.val), homologyEquivalence (primeField p) f →
      Function.Bijective (precompose f z.val)

abbrev pCompletionType := Nat.Primes → ∀ {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [CWStructure X] [CWStructure Y] {x : ↥(skeleton X 0)}
  {y : ↥(skeleton Y 0)}, PointedMap X Y x.val y.val → Prop

def pCompletion (p : Nat.Primes) {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [CWStructure X] [CWStructure Y] {x : ↥(skeleton X 0)}
    {y : ↥(skeleton Y 0)} (f : PointedMap X Y x.val y.val) : Prop :=
  homologyEquivalence (primeField p) f ∧ modPLocal p y

end JointTopology.Homotopy.C5_1.Spec
