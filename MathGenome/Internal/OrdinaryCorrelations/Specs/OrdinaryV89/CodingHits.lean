import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDraws

open scoped BigOperators

namespace OrdinaryV89.CodingHitsSpec

open CodingDrawsSpec

noncomputable section

/-- Pool primes are indexed by the same subtype as the independent marks. -/
abbrev PoolPrime (H : ℕ) (C₀ : ℝ) := ↥(pool H C₀)

/-- The eligible pool primes, with the prime factors of the multiplier removed. -/
def eligiblePrimes (H : ℕ) (C₀ : ℝ) (b : ℕ) : Finset (PoolPrime H C₀) :=
  Finset.univ.filter fun p => ¬ p.val.val ∣ b

/-- The eligible primes hitting the upper residue at offset hbd. -/
def hitPrimes (H : ℕ) (C₀ : ℝ) (b d : ℕ) (z : ProfiniteInt) (h : ℤ) :
    Finset (PoolPrime H C₀) := by
  classical
  exact (eligiblePrimes H C₀ b).filter fun p =>
    ProfiniteInt.Divides p.val.val (z + ((h * (b : ℤ) * (d : ℤ) : ℤ) : ProfiniteInt))

/-- The primes hitting the origin depend only on the upper residue and the multiplier. -/
def originPrimes (H : ℕ) (C₀ : ℝ) (b : ℕ) (z : ProfiniteInt) :
    Finset (PoolPrime H C₀) := by
  classical
  exact (eligiblePrimes H C₀ b).filter fun p => ProfiniteInt.Divides p.val.val z

/-- Average of the normalized positive-mark indicators, with value one on the empty set. -/
def markAverage {H : ℕ} {C₀ : ℝ} (D₀ : ℝ) (w : Marks H C₀)
    (s : Finset (PoolPrime H C₀)) : ℝ :=
  if s = ∅ then 1
  else (∑ p ∈ s, ((if 0 < w p then 1 else 0) : ℝ) / markProbability H D₀) / s.card

/-- The normalized mark weight at one offset. -/
def hitWeight (H : ℕ) (C₀ D₀ : ℝ) (b d : ℕ) (z : ProfiniteInt) (h : ℤ)
    (w : Marks H C₀) : ℝ :=
  markAverage D₀ w (hitPrimes H C₀ b d z h)

/-- The normalized mark weight at zero, expressed without the auxiliary factor. -/
def originWeight (H : ℕ) (C₀ D₀ : ℝ) (b : ℕ) (z : ProfiniteInt)
    (w : Marks H C₀) : ℝ :=
  markAverage D₀ w (originPrimes H C₀ b z)

/-- Product of the weights at nonzero offsets. -/
def offOriginWeight (H : ℕ) (C₀ D₀ : ℝ) (b d : ℕ) (z : ProfiniteInt)
    (F : Finset ℤ) (w : Marks H C₀) : ℝ :=
  ∏ h ∈ F.erase 0, hitWeight H C₀ D₀ b d z h w

/-- Product of the weights at all offsets. -/
def rowWeight (H : ℕ) (C₀ D₀ : ℝ) (b d : ℕ) (z : ProfiniteInt)
    (F : Finset ℤ) (w : Marks H C₀) : ℝ :=
  ∏ h ∈ F, hitWeight H C₀ D₀ b d z h w

abbrev eligiblePrimesType := ∀ (H : ℕ) (C₀ : ℝ), ℕ → Finset (PoolPrime H C₀)
abbrev hitPrimesType := ∀ (H : ℕ) (C₀ : ℝ), ℕ → ℕ → ProfiniteInt → ℤ → Finset (PoolPrime H C₀)
abbrev originPrimesType := ∀ (H : ℕ) (C₀ : ℝ), ℕ → ProfiniteInt → Finset (PoolPrime H C₀)
abbrev markAverageType := ∀ {H : ℕ} {C₀ : ℝ}, ℝ → Marks H C₀ → Finset (PoolPrime H C₀) → ℝ
abbrev hitWeightType := ∀ (H : ℕ) (C₀ _D₀ : ℝ), ℕ → ℕ → ProfiniteInt → ℤ → Marks H C₀ → ℝ
abbrev originWeightType := ∀ (H : ℕ) (C₀ _D₀ : ℝ), ℕ → ProfiniteInt → Marks H C₀ → ℝ
abbrev offOriginWeightType :=
  ∀ (H : ℕ) (C₀ _D₀ : ℝ), ℕ → ℕ → ProfiniteInt → Finset ℤ → Marks H C₀ → ℝ
abbrev rowWeightType := offOriginWeightType

def memHitPrimesStatement : Prop :=
  ∀ (H : ℕ) (C₀ : ℝ) (b d : ℕ) (z : ProfiniteInt) (h : ℤ) (p : PoolPrime H C₀),
    p ∈ hitPrimes H C₀ b d z h ↔
      (¬ p.val.val ∣ b) ∧
        ProfiniteInt.Divides p.val.val (z + ((h * (b : ℤ) * (d : ℤ) : ℤ) : ProfiniteInt))

def hitPrimesZeroStatement : Prop :=
  ∀ (H : ℕ) (C₀ : ℝ) (b d : ℕ) (z : ProfiniteInt),
    hitPrimes H C₀ b d z 0 = originPrimes H C₀ b z

def hitWeightZeroStatement : Prop :=
  ∀ (H : ℕ) (C₀ D₀ : ℝ) (b d : ℕ) (z : ProfiniteInt) (w : Marks H C₀),
    hitWeight H C₀ D₀ b d z 0 w = originWeight H C₀ D₀ b z w

def rowWeightSplitStatement : Prop :=
  ∀ (H : ℕ) (C₀ D₀ : ℝ) (b d : ℕ) (z : ProfiniteInt) (F : Finset ℤ) (w : Marks H C₀),
    0 ∈ F →
      rowWeight H C₀ D₀ b d z F w =
        originWeight H C₀ D₀ b z w * offOriginWeight H C₀ D₀ b d z F w

end

end OrdinaryV89.CodingHitsSpec
