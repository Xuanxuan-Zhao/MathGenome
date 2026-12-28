import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HStageKernel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HWeakLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_2

noncomputable section
universe u v
open P202.Cellular P202Specs.Topology Function
namespace JointTopology.Homotopy.HChangeStep.Spec
open HUniversal.Spec HTrunc.Spec HPi.Spec HStageKernel.Spec HCG.Spec C3_6.Spec HLocalData.Spec
set_option backward.isDefEq.respectTransparency false

def start : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [SimplyConnectedSpace X]
    (x : X), x ∈ skeleton X 0 →
    ∃ (P : ∀ n, Stage x 1 n) (q : ∀ n, C((P (n+1)).space,(P n).space)),
      (∀ n, Cellular (q n) ∧ (q n).comp (P (n+1)).i = (P n).i) ∧
      ∀ (B : Type v) [CommRing B], homologyEquivalence B
        (⟨ContinuousMap.id _,rfl⟩ : PointedMap _ _ ((P 1).i x) ((P 1).i x))

/-- Index r denotes the change in degree r+2. The input label can be
the inverse of the isomorphism induced by the truncation map. -/
def step : Prop :=
  ∀ (B : Type v) [CommRing B] (r : ℕ) {A D : Type u} [AddCommGroup A] [AddCommGroup D]
    (φ : A →+ D), HStageData.Spec.emComparison B r φ → HStageData.Spec.comparison B D →
  ∀ {E X Y : Type u} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure E] [CWStructure X] [CWStructure Y]
    [SimplyConnectedSpace E] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (q : C(E,X)) (e : E) {y : Y}, e ∈ skeleton E 0 → y ∈ skeleton Y 0 →
    Cellular q → Truncated e (r+2) → Truncated (q e) (r+1) → Truncated y (r+1) →
    (∀ i, i < r+1 → Bijective (induced i (⟨q,rfl⟩ : PointedMap _ _ e (q e)))) →
  ∀ (L : positivePi (r+1) E e ≃* Multiplicative A)
    (f : PointedMap X Y (q e) y), homologyEquivalence B f →
  ∃ (V : Type u) (_ : TopologicalSpace V) (_ : CWStructure V)
    (N : Model D (r+2) V) (j : PointedMap Y V y N.point)
    (Z : Type u) (_ : TopologicalSpace Z) (_ : CWStructure Z)
    (z : Z) (p : PointedMap Z _ z (origin j)) (g : PointedMap Z Y z y)
    (F : PointedMap E Z e z) (M : positivePi (r+1) Z z ≃* Multiplicative D),
    z ∈ skeleton Z 0 ∧ SimplyConnectedSpace Z ∧ Truncated z (r+2) ∧
    weakEquivalence p.map ∧ (∀ a, g.map a = proj j (p.map a)) ∧
    (∀ i, i < r+1 → Bijective (induced i g)) ∧ homologyEquivalence B F ∧
    (g.comp F).map.HomotopicRel (f.map.comp q) {e} ∧
    ∀ a, (M (induced (r+1) F a)).toAdd = φ (L a).toAdd

end JointTopology.Homotopy.HChangeStep.Spec
