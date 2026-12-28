import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBChange

open CategoryTheory P202Specs.CohomologyPairs
open JointTopology.Homotopy.HLocalData.Spec
universe u v w
namespace JointTopology.Homotopy.C5_3.Spec

/-- The assertion holds for all commutative rings, in particular each localRing P. -/
def modules : Prop :=
  ∀ (R : Type u) [CommRing R] {X Y : TopCat.{w}} (f : X ⟶ Y),
    (∀ n : ℤ, IsIso ((P202Specs.SingularChains.homologyFunctor R R n).map f)) →
    ∀ (M : Type v) [AddCommGroup M] [Module R M] (n : ℤ),
      IsIso ((ordinaryCohomologyFunctor R M n).map f.op)

/-- The finite group condition says every element has p-power order.
The two summands are taken as abelian groups. -/
def complete : Prop :=
  ∀ (p : Nat.Primes) {X Y : TopCat.{w}} (f : X ⟶ Y),
    (∀ n : ℤ, IsIso ((P202Specs.SingularChains.homologyFunctor (primeField p)
      (primeField p) n).map f)) →
    ∀ (r : ℕ) (T : Type v) [AddCommGroup T] [Finite T],
      (∀ t : T, ∃ k : ℕ, (p.val ^ k) • t = 0) →
      ∀ n : ℤ, IsIso ((ordinaryCohomologyFunctor ℤ
        ((Fin r → padicIntegers p) × T) n).map f.op)

end JointTopology.Homotopy.C5_3.Spec
