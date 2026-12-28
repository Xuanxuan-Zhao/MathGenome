import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEMMap

universe u
open P202.Cellular P202Specs.Topology
namespace JointTopology.Homotopy.C5_4
open HUniversal.Spec HLocalData.Spec HEMMap.Spec

/-- Model index r+1 means that the unique possible positive group is in degree r+2. -/
def Changes (B : Type) [CommRing B] {A D : Type u} [AddCommGroup A] [AddCommGroup D]
    (l : A →ₗ[ℤ] D) : Prop :=
  ∀ (r : ℕ) (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (M : Model A (r+1) X) (N : Model D (r+1) Y),
    (∃ f : PointedMap X Y M.point N.point, Label l M N f) ∧
    ∀ f : PointedMap X Y M.point N.point, Label l M N f → homologyEquivalence B f

def localizationSpec : Prop :=
  ∀ (P : Set Nat.Primes) (R : Type) [CommRing R] [IsLocalization (denominators P) R]
    (A : Type u) [AddCommGroup A],
    (∀ x : LinearMap.ker (tensorMap R A), ∃ s : denominators P, s.val • x = 0) ∧
    (∀ x : scalarExtension R A ⧸ LinearMap.range (tensorMap R A),
      ∃ s : denominators P, s.val • x = 0) ∧
    Changes R (tensorMap R A)

def completionSpec : Prop :=
  ∀ (p : Nat.Primes) (A : Type u) [AddCommGroup A],
    (Module.Finite ℤ A ∨ ∃ _ : Module (atPrime p) A, Module.Finite (atPrime p) A) →
    Changes (primeField p) (completionMap p A)

end JointTopology.Homotopy.C5_4
