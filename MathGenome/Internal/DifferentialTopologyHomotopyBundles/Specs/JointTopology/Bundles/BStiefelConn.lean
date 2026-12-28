import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BNumerable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSphereConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_8

noncomputable section
namespace JointTopology.Bundles.Stages
open JointTopology.Homotopy HSphereConn.Spec C1_8.Spec C1_4.Spec P202Specs.Topology
open P202.Cellular
abbrev Ambient (K : Type) [RCLike K] (N : ℕ) := EuclideanSpace K (Fin N)
abbrev V (K : Type) [RCLike K] (N j : ℕ) :=
  {a : Fin j → Ambient K N // Orthonormal K a}
variable {K : Type} [RCLike K] {N j : ℕ}

def drop : C(V K N (j+1), V K N j) :=
  ⟨fun a => ⟨fun i => a.val i.castSucc, a.property.comp _ (Fin.castSucc_injective _)⟩,
    (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_subtype_val).subtype_mk _⟩

abbrev UnitComplement (a : V K N j) :=
  {v : Ambient K N // ‖v‖ = 1 ∧ ∀ i, inner K (a.val i) v = 0}

def BundleAt (K : Type) [RCLike K] (N j d : ℕ) : Prop :=
  (∃ B : OrdinaryBundle (Sphere (d+1)) (V K N j) (V K N (j+1)),
    B.proj = drop ∧ NumerableBundle B) ∧
  ∀ a : V K N j, ∃ e : {x : V K N (j+1) // drop x = a} ≃ₜ UnitComplement a,
    (∀ x, (e x).val = x.val.val (Fin.last j)) ∧
    Nonempty (UnitComplement a ≃ₜ ↥(Sphere (d+1)))

def comparison : Prop :=
  ∀ (K : Type) [RCLike K] (N j : ℕ), ∃ e : Grass.Stiefel K j ↑N ≃ₜ V K N j,
    ∀ a i k, (e a).val i k = Grass.columns a i k.val

def realStages : Prop :=
  ∀ N j : ℕ, j+1 ≤ N → BundleAt ℝ N j (N-(j+1)) ∧
    ConnectedBelow (N-(j+1)) (V ℝ N (j+1))

def complexStages : Prop :=
  ∀ N j : ℕ, j+1 ≤ N → BundleAt ℂ N j (2*(N-j)-1) ∧
    ConnectedBelow (2*(N-j)-1) (V ℂ N (j+1))

def relations : Prop :=
  ∀ N j n : ℕ, N = j+1+(n+1) → ∀ x : V ℝ N (j+1),
    Function.Surjective (higherInduced n (incl (pt drop x))) ∧
    ∃ L : Comparison drop x, lifts drop x L ∧
      (∀ a b, delta drop x L n (a*b) = delta drop x L n a * delta drop x L n b) ∧
      ∀ a, a ∈ Set.range (delta drop x L n) ↔ higherInduced n (incl (pt drop x)) a = 1
end JointTopology.Bundles.Stages
