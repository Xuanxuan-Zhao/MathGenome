import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalTest

open P202.Cellular P202Specs.Topology
universe u v
namespace JointTopology.Homotopy.C5_5.Spec
open HPi.Spec HCG.Spec HStageData.Spec HLocalData.Spec

/-- Precomposition by every connected based CW test is bijective. -/
def IsLocal (B : Type v) [CommRing B] {Y : Type u} [TopologicalSpace Y] (y : Y) : Prop :=
    ∀ {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
      [CWStructure U] [CWStructure V] [ConnectedSpace U] [ConnectedSpace V]
      {a : U} {b : V}, a ∈ skeleton U 0 → b ∈ skeleton V 0 →
      ∀ f : PointedMap U V a b, HLocalData.Spec.homologyEquivalence B f →
        ∃ F : basedClasses b y → basedClasses a y,
          Function.Bijective F ∧ ∀ g : basedMap b y,
            F (Quotient.mk (basedSetoid b y) g) =
              Quotient.mk (basedSetoid a y)
                ⟨g.val.comp f.map, (congrArg g.val f.point).trans g.property⟩

/-- The locality assertion requires only cohomological comparison. -/
def locality : Prop :=
  ∀ (B : Type v) [CommRing B] {Y : Type u} [TopologicalSpace Y]
    [CWStructure Y] [SimplyConnectedSpace Y] (y : Y) (hy : y ∈ skeleton Y 0),
    localityCriterion B y hy → IsLocal B y

/-- TOP04-5.5, uniformly in B, including localizations of ℤ and prime fields.
The coefficient indexed by r belongs to degree r+2. -/
def change : Prop :=
  ∀ (B : Type v) [CommRing B] {X : Type u} [TopologicalSpace X]
    [CWStructure X] [SimplyConnectedSpace X] (x : X) (hx : x ∈ skeleton X 0)
    (D : ℕ → Type u) [∀ r, AddCommGroup (D r)]
    (φ : ∀ r, additivePi (r+1) X x →+ D r), stageHypotheses B x hx D φ →
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y)
    (y : Y) (f : PointedMap X Y x y),
    y ∈ skeleton Y 0 ∧ SimplyConnectedSpace Y ∧ homologyEquivalence B f ∧
    (∀ r, ∃ e : positivePi (r+1) Y y ≃* Multiplicative (D r),
      ∀ a, (e (induced (r+1) f a)).toAdd = φ r (Additive.ofMul a)) ∧
    IsLocal B y

end JointTopology.Homotopy.C5_5.Spec
