import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Chains
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Field.ZMod

/-! TOP-04, localization and completion, lines 8726–8738 and 8822–8828. -/
noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology
open scoped TensorProduct
universe u v
namespace JointTopology.Homotopy.HLocalData.Spec

abbrev denominatorsType := Set Nat.Primes → Submonoid ℤ
def denominators (P : Set Nat.Primes) : Submonoid ℤ :=
  Submonoid.closure ((fun q : Nat.Primes => (q.val : ℤ)) '' P)

abbrev localRingType := Set Nat.Primes → Type
abbrev localRing (P : Set Nat.Primes) := Localization (denominators P)

def rationalType : Prop := IsLocalization (denominators Set.univ) ℚ

abbrev atPrimeType := Nat.Primes → Type
abbrev atPrime (p : Nat.Primes) := localRing {q | q ≠ p}

abbrev primeFieldType := Nat.Primes → Type
abbrev primeField (p : Nat.Primes) := ZMod p.val

abbrev fieldStructureType := ∀ p : Nat.Primes, Field (primeField p)
@[instance_reducible] def fieldStructure (p : Nat.Primes) : Field (primeField p) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  inferInstance

/- The tensor construction also accepts any isomorphic model of R. -/
abbrev scalarExtensionType := ∀ (R : Type v) [CommRing R] (A : Type u) [AddCommGroup A],
  Type (max u v)
abbrev scalarExtension (R : Type v) [CommRing R] (A : Type u) [AddCommGroup A] :=
  A ⊗[ℤ] R

abbrev tensorMapType := ∀ (R : Type v) [CommRing R] (A : Type u) [AddCommGroup A],
  A →ₗ[ℤ] scalarExtension R A
def tensorMap (R : Type v) [CommRing R] (A : Type u) [AddCommGroup A] :
    A →ₗ[ℤ] scalarExtension R A :=
  (TensorProduct.mk ℤ A R).flip 1

/-- Compatible residues modulo (p)^j A. The j = 0 quotient is A/A,
so the positive coordinates determine the whole family. -/
abbrev completion (p : Nat.Primes) (A : Type u) [AddCommGroup A] :=
  AdicCompletion (Ideal.span {(p.val : ℤ)}) A
abbrev completionType := ∀ (_ : Nat.Primes) (A : Type u) [AddCommGroup A], Type u

abbrev completionMapType := ∀ (p : Nat.Primes) (A : Type u) [AddCommGroup A],
  A →ₗ[ℤ] completion p A
abbrev completionMap (p : Nat.Primes) (A : Type u) [AddCommGroup A] :
    A →ₗ[ℤ] completion p A :=
  AdicCompletion.of (Ideal.span {(p.val : ℤ)}) A

abbrev padicIntegersType := Nat.Primes → Type
abbrev padicIntegers (p : Nat.Primes) := completion p ℤ

/-- No connectivity restriction unless separately required by a test. -/
abbrev homologyEquivalenceType :=
  ∀ (B : Type v) [CommRing B] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] {x : X} {y : Y}, PointedMap X Y x y → Prop
def homologyEquivalence (B : Type v) [CommRing B] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {x : X} {y : Y} (f : PointedMap X Y x y) : Prop :=
  ∀ n : ℤ, IsIso ((Chains.singularHomologyFunctor_value B B n).map
    (TopCat.ofHom f.map))

abbrev cwApproximationType :=
  ∀ {W X : Type u} [TopologicalSpace W] [TopologicalSpace X] [CWStructure W]
    {w : W} {x : X}, PointedMap W X w x → Prop
def cwApproximation {W X : Type u} [TopologicalSpace W] [TopologicalSpace X]
    [CWStructure W] {w : W} {x : X} (f : PointedMap W X w x) : Prop :=
  HPi.Spec.weakEquivalence f.map

end JointTopology.Homotopy.HLocalData.Spec
