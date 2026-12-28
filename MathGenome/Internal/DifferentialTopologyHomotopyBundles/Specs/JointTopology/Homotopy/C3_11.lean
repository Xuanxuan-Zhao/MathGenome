import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTrunc
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEM
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HReplacements

universe u
open P202.Cellular P202Specs.Topology
namespace JointTopology.Homotopy.C3_11.Spec
open HTrunc.Spec HReplacements.Spec HPi.Spec

/-- The approximation is itself a labelled Eilenberg–Mac Lane model.
The label agrees with the identification on the fiber. -/
def fiberType {F X : Type u} [TopologicalSpace F] [TopologicalSpace X]
    (z : F) (x : X) (r : ℕ) : Prop :=
  PathConnectedSpace F ∧
  (∀ j : ℕ, j ≠ r → Subsingleton (positivePi j F z)) ∧
  ∃ e : positivePi r F z ≃* positivePi r X x,
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : CWStructure W)
      (M : HEM.Spec.Model (positivePi r X x) r W) (f : PointedMap W F M.point z),
      weakEquivalence f.map ∧ ∀ a, e (higherInduced r f a) = M.label a

/-- Index r on the bonding map denotes the step from degree r+1 to r.
The lower stage basepoint is q (i x) by strict compatibility. -/
def postnikov : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (x : X), x ∈ skeleton X 0 →
    ∃ (P : ∀ n, Stage x 0 n) (q : ∀ r, C((P (r+1)).space,(P r).space)),
      ∀ r, Cellular (q r) ∧ (q r).comp (P (r+1)).i = (P r).i ∧
        fiberType (F := hofib (q r) (q r ((P (r+1)).i x)))
          (HCG.forgetK.symm ⟨constantPath (q r) ((P (r+1)).i x),rfl⟩) x r
end JointTopology.Homotopy.C3_11.Spec
