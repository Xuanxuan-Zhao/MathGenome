import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CWTopology

noncomputable section
universe u v
namespace JointTopology.Homotopy.HCellCover.Spec
open P202.Cellular P202Specs.Topology SubgroupCover HCover.Spec

def localConditions : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [ConnectedSpace X],
    LocallyPathConnectedSpace X ∧ PathConnectedSpace X ∧ SemilocallySimplyConnected X

variable {X : Type u} [TopologicalSpace X] [CWStructure X]
  {E : Type v} [TopologicalSpace E]

abbrev Lifts (p : E → X) (n : ℕ) :=
  {f : C(Disk n,E) // ∃ c : Cell X n, ∀ z, p (f z) = characteristic X n c z}

def liftedStructure : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
    {E : Type v} [TopologicalSpace E] (p : E → X), Covering p →
    (∀ n (c : Cell X n) (z : Disk n) (y : E), p y = characteristic X n c z →
      ∃! f : C(Disk n,E), (∀ w, p (f w) = characteristic X n c w) ∧ f z = y) ∧
    ∃ (_ : CWStructure E) (e : ∀ n, Lifts p n ≃ Cell E n),
      (∀ n f, characteristic E n (e n f) = f.val) ∧
      ∀ A : Subcomplex X, ∃ B : Subcomplex E, B.carrier = p ⁻¹' A.carrier

def deckOrbit : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X] (b : X),
    Covering (endpoint (⊥ : Subgroup (Pi1 X b))) ∧
    ∀ n (c : Cell X n),
      (∃ f : C(Disk n,Total b), ∀ z, endpoint ⊥ (f z) = characteristic X n c z) ∧
      ∀ f h : C(Disk n,Total b), (∀ z, endpoint ⊥ (f z) = characteristic X n c z) →
        (∀ z, endpoint ⊥ (h z) = characteristic X n c z) →
        ∃! g : Pi1 X b, ∀ z, prepend g (f z) = h z

end JointTopology.Homotopy.HCellCover.Spec
