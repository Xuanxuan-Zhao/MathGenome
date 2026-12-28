import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMarkedDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_3
import Mathlib.Data.Finsupp.Single

noncomputable section
universe u
open P202.Cellular
namespace JointTopology.Homotopy.HHureLayer.Spec
open HRel.Spec HMarkedDisk.Spec C1_2.Spec C1_3.Spec

variable {X : Type u} [TopologicalSpace X] {A : Set X} {n : ℕ}

def characteristic (L : CellAttachment A Set.univ (n+2)) (i : L.Index) :
    C(D (n+1),X) :=
  ⟨fun z => (L.disk i z).val, continuous_subtype_val.comp (L.disk i).continuous⟩

/-- Any marked representative of the disk, transported along any path in A. -/
def represents (L : CellAttachment A Set.univ (n+2)) (v : A) (d : Chart (n+1))
    (i : L.Index) (b : relativePi (n+1) A v) : Prop :=
  ∃ (x : A) (a : relativeCube (n+1) A x) (p : Path x v)
    (E : relativePi (n+1) A x ≃ relativePi (n+1) A v),
    ContinuousMap.HomotopicWith (characteristic L i) (forget d a) (marked d A x) ∧
      Relative p E ∧ E (cls a) = b

/-- In relative degree n+2, with the vertex as basepoint. The first two
skeleta of the base are the vertex. No finiteness assumption on the layer. -/
def layer : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A : Set X) [CWStructure A] (v : A),
    (∀ k : ℕ, k < 2 → skeleton A k = {v}) →
    ∀ (n : ℕ) (L : CellAttachment A Set.univ (n+2)) (d : Chart (n+1)), good d →
    ∀ G : Group (relativePi (n+1) A v), letI := G
    laws G → ∃ e : relativePi (n+1) A v ≃ (L.Index →₀ ℤ),
      (∀ a b, e (a * b) = e a + e b) ∧
      ∀ i b, represents L v d i b ↔ e b = Finsupp.single i 1

end JointTopology.Homotopy.HHureLayer.Spec
