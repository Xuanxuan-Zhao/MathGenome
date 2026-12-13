import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Noetherian.Basic

universe u
namespace Specs.GeoVolumeTwo.ReducedMultiple

/-- The reduced multiple construction in SUR-A06 works without completeness
or restrictions on the characteristic and residue field. -/
def exists_reduced_multiple : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A]
    [IsIntegrallyClosed A] (_hd : ringKrullDim A = 2) (a : A) (_ha : a ≠ 0)
    (_hu : ¬ IsUnit a), ∃ c : A, c ≠ 0 ∧ IsReduced (A ⧸ Ideal.span {c}) ∧
      ∃ n : ℕ, 0 < n ∧ a ∣ c ^ n

end Specs.GeoVolumeTwo.ReducedMultiple
