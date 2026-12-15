import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSieve

open scoped BigOperators

namespace OrdinaryV89.ClassicalOrbitsSpec

def liouvilleSquareDivisorsStatement : Prop :=
  ∀ n : ℕ, 0 < n →
    liouville n = ∑ d ∈ ApSieveSpec.squareDivisors n, moebius (n / d ^ 2)

def moebiusSquareDivisorsStatement : Prop :=
  ∀ n : ℕ, 0 < n →
    moebius n = ∑ d ∈ ApSieveSpec.squareDivisors n, moebius d * liouville (n / d ^ 2)

universe u

def pointwiseOrthogonalityStatement : Prop :=
  O.{u} moebius ↔ O.{u} liouville

end OrdinaryV89.ClassicalOrbitsSpec
