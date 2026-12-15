import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGroups

namespace OrdinaryV89.AffinePartitionSpec

open AffineCentreSpec AffineGroupsSpec
open Filter

/-- For fixed window exponent and number of readings, one can choose partitions
as functions of the lower endpoint, with each part approaching the target mass. -/
def existsBalancedPartitionsStatement : Prop :=
  ∀ (lambda₀ : ℝ) (r : ℕ), 10 < lambda₀ → 0 < r →
    ∃ partitions : ∀ Y : ℝ, PrimePartition (primeWindow lambda₀ Y) r (extraCount lambda₀),
      ∀ i, Tendsto (fun Y => reciprocalSum ((partitions Y).groups i)) atTop
        (nhds (beta lambda₀ r))

/-- A hit after division forces all of the affine arguments to have at least
the centre prime count plus the number of extra slots. -/
def countOfDivisionGateStatement : Prop :=
  ∀ {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (K : ℕ) (T₀ : ℝ) (e : ℕ+)
    (_he : e ∈ divisorSet P K T₀) (z : ProfiniteInt),
    divisionGate partition readings e z = 1 →
      ∀ l, K + h ≤ divisibilityCount P (affineValue (readings l) e z)

/-- Multiplication by the centre divisor can be cancelled at the hit primes. -/
def divisionGateMulLeGateStatement : Prop :=
  ∀ {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (e : ℕ+) (z : ProfiniteInt),
    divisionGate partition readings e (((e : ℕ) : ProfiniteInt) * z) ≤
      gate partition readings z

end OrdinaryV89.AffinePartitionSpec
