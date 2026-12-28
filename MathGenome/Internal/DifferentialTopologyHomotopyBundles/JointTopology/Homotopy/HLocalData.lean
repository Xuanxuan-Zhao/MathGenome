import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalData

noncomputable section
universe u v
open scoped nonZeroDivisors TensorProduct
open CategoryTheory P202.Cellular P202Specs.Topology
namespace JointTopology.Homotopy.HLocalData

abbrev denominators := Spec.denominators
abbrev localRing := Spec.localRing
abbrev atPrime := Spec.atPrime
abbrev primeField := Spec.primeField
instance fieldStructure (p : Nat.Primes) : Field (primeField p) := Spec.fieldStructure p
abbrev scalarExtension (R : Type v) [CommRing R] (A : Type u) [AddCommGroup A] :=
  A ⊗[ℤ] R
def tensorMap (R : Type v) [CommRing R] (A : Type u) [AddCommGroup A] :
    A →ₗ[ℤ] scalarExtension R A :=
  (TensorProduct.mk ℤ A R).flip 1
abbrev completion := @Spec.completion
abbrev completionMap := @Spec.completionMap
abbrev padicIntegers := Spec.padicIntegers
def homologyEquivalence (B : Type v) [CommRing B] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {x : X} {y : Y} (f : PointedMap X Y x y) : Prop :=
  ∀ n : ℤ, IsIso ((Chains.singularHomologyFunctor_value B B n).map
    (TopCat.ofHom f.map))
abbrev cwApproximation := @Spec.cwApproximation

/-- Each nonzero integer divides its absolute value, a product of positive primes. -/
theorem rational : Spec.rationalType := by
  have hle : denominators Set.univ ≤ ℤ⁰ := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨q, _, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr q.property.ne_zero)
  have hdiv : ∀ z ∈ ℤ⁰, ∃ m ∈ denominators Set.univ, z ∣ m := by
    intro z hz
    refine ⟨(z.natAbs : ℤ), ?_, Int.dvd_natCast.mpr dvd_rfl⟩
    have hn : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz)
    rw [← Nat.prod_primeFactorsList hn, Nat.cast_list_prod]
    apply Submonoid.list_prod_mem
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact Submonoid.subset_closure ⟨⟨q, Nat.prime_of_mem_primeFactorsList hq⟩, trivial, rfl⟩
  exact (IsLocalization.iff_of_le_of_exists_dvd (M := denominators Set.univ)
    (S := ℚ) ℤ⁰ hle hdiv).mpr Rat.isFractionRing

end JointTopology.Homotopy.HLocalData
