import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

universe u

namespace SchemeFoundations.Specs

/-- SUR-FACTORIAL. Every regular local ring of Krull dimension at most two
is a unique factorization domain. Regularity includes Noetherianity. -/
def regularLocal_factorial_of_dim_le_twoType : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    ringKrullDim R ≤ 2 → IsDomain R ∧ UniqueFactorizationMonoid R

end SchemeFoundations.Specs
