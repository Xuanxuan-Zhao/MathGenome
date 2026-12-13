import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Characters
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace GeoVolumeTwo.SignSpec
open Toric
universe u v w

def finiteSigns : Prop :=
  ∀ {M : Type u} [AddCommGroup M], IsLattice M →
  ∀ {G : Type v} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (f : M →+ G) (s : Finset M), ∃ l : RealDual M, ∀ m ∈ s,
    (0 < l (toReal M m) ↔ 0 < f m) ∧ (l (toReal M m) = 0 ↔ f m = 0) ∧
    (l (toReal M m) < 0 ↔ f m < 0)

/-- A lift of the generic point on the chart is a factorization of its
restriction through V. Multiplicative value ≤ 1 means nonnegative order. -/
def extension : Prop :=
  ∀ {k : Type u} [Field k] {M : Type v} [AddCommGroup M]
    {K : Type w} [Field K] [Algebra k K] (V : ValuationSubring K)
    [Algebra k V] [IsScalarTower k V K] (p : Laurent k M →ₐ[k] K)
    (S : AddSubmonoid M) (s : Finset M), AddSubmonoid.closure (s : Set M) = S →
    ((∃ q : MonoidRing k S →ₐ[k] V, ∀ a, (q a : K) = p (inclusion k S a)) ↔
      ∀ m ∈ s, V.valuation (p (chi k m)) ≤ 1)

end GeoVolumeTwo.SignSpec
