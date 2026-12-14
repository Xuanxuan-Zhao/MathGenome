import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bands
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Geom
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpScale
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Topology.MetricSpace.Lipschitz

open Filter
open scoped NNReal

namespace LocalUniformity.SpecdefSpec

noncomputable section

universe u v w

/-- The entire dyadic prime interval, on which the law can have arbitrary support. -/
def dyadicPrimeBand (P : ℝ) : Finset ℕ :=
  (primesUpTo (2 * P)).filter fun p => P ≤ (p : ℝ)

/-- The full prime band with endpoints open on the left and closed on the right. -/
def logPrimeBand (X b B : ℝ) : Finset ℕ :=
  completePrimeBand (SpScaleSpec.L X ^ b) (SpScaleSpec.L X ^ B)

def logPrimeBandLaw (X b B : ℝ) : ℕ → ℝ :=
  harmonicLaw (logPrimeBand X b B)

def logPrimeBandWeight (X b B : ℝ) : ℕ → ℝ :=
  bandWeight (logPrimeBand X b B)

/-- The moving parameters of the weights in §8, with fixed exponents and draw count.
The optional pair is the pair of exponents of the second full prime band. -/
def IsTerminalWeightData {ι : Type w} (l : Filter ι)
    (a b B : ℝ) (s : ℕ) (secondBand : Option (ℝ × ℝ))
    (X P : ι → ℝ) (ν : ι → ℕ → ℝ) : Prop :=
  0 < a ∧ a < 1 / 10 ∧ 1 < b ∧ b < B ∧ 1 ≤ s ∧
  (match secondBand with
   | none => True
   | some (b', B') => B < b' ∧ b' < B') ∧
  (∀ᶠ i in l, (SpScaleSpec.L (X i)) ^ a ≤ P i ∧
    P i ≤ (SpScaleSpec.L (X i)) ^ (1 / 10 : ℝ) ∧
    IsProbabilityWeight (dyadicPrimeBand (P i)) (ν i)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ i in l, ∀ p ∈ dyadicPrimeBand (P i),
      (p : ℝ) * ν i p ≤ C * (SpScaleSpec.L (X i)) ^ ε

/-- The length and location hypotheses before the selection of windows. -/
def IsTerminalScale {ι : Type w} (l : Filter ι) (B : ℝ) (X Y h : ι → ℝ) : Prop :=
  Tendsto X l atTop ∧ SpScaleSpec.IsLogarithmicScale l X Y ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l,
    (SpScaleSpec.L (X i)) ^ (10 * B + 2) ≤ h i ∧
    h i ≤ (SpScaleSpec.L (X i)) ^ C

def initialWeight (P : ℝ) (ν : ℕ → ℝ) (s : ℕ) : ℕ → ℝ :=
  primeDrawWeight (dyadicPrimeBand P) ν s

def intermediateWeight (X P : ℝ) (ν : ℕ → ℝ) (s : ℕ)
    (secondBand : Option (ℝ × ℝ)) : ℕ → ℝ :=
  match secondBand with
  | none => initialWeight P ν s
  | some (b', B') => fun n => initialWeight P ν s n * logPrimeBandWeight X b' B' n

def terminalWeight (X P : ℝ) (ν : ℕ → ℝ) (s : ℕ)
    (b B : ℝ) (secondBand : Option (ℝ × ℝ)) (n : ℕ) : ℝ :=
  intermediateWeight X P ν s secondBand n * logPrimeBandWeight X b B n

/-- For positive dimension r ≤ D, the lower-central series is stretched by e_r. -/
def filtrationStretch (D k r : ℕ) : ℕ := k * D.factorial / r.factorial

/-- Mathlib's lower-central series starts at index zero. Saturating subtraction also
gives the full group at filtration index zero. -/
def characteristicLayer (N : NilpotentLieGroup.{u, v}) (D k r i : ℕ) :
    Subgroup N.G :=
  (⊤ : Subgroup N.G).lowerCentralSeries ((i ⌈/⌉ filtrationStretch D k r) - 1)

/-- One-bounded smooth mask on the normalized window, with the supremum norm
included in its Lipschitz norm. -/
def IsSmoothMask (Q : ℝ) (b : ℝ → ℂ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖b t‖ ≤ 1) ∧
    ∃ K : ℝ≥0, LipschitzOnWith K b (Set.Icc 0 1) ∧
      (⨆ t : Set.Icc (0 : ℝ) 1, ‖b t‖) + (K : ℝ) ≤ Q

/-- The mask has a positive integral period bounded by the complexity allowance. -/
def IsPeriodicMask (Q : ℝ) (v : IntegerSequence) : Prop :=
  OneBoundedOnIntegers v ∧
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧ Function.Periodic v (q : ℤ)

/-- The nilsequence factor in dimension r. In positive dimension the same
adapted integral basis measures both model height and observable regularity. -/
def IsTerminalNilsequence (D k r : ℕ) (Q : ℝ) (f : IntegerSequence) : Prop :=
  if r = 0 then
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ‖c‖ ≤ Q ∧ ∀ n : ℤ, f n = c
  else
    r ≤ D ∧
    ∃ (N : NilpotentLieGroup.{u, v})
      (M : FilteredNilmanifold N (r * filtrationStretch D k r))
      (basis : AdaptedIntegralBasis M r) (g : ℝ → N.G) (F : M.Quotient → ℂ),
      (∀ i, M.layer i = characteristicLayer N D k r i) ∧
      basis.structureConstantsHeightAtMost Q ∧
      M.IsAdapted g ∧ basis.LipschitzObservable F ∧ basis.lipschitzNorm F ≤ Q ∧
      (∀ x, ‖F x‖ ≤ 1) ∧
      ∀ n : ℤ, f n = F (QuotientGroup.mk (g (n : ℝ)) : M.Quotient)

def terminalAtomValue (I : ShortInterval) (b : ℝ → ℂ) (v f : IntegerSequence)
    (n : ℤ) : ℂ :=
  b (((n : ℝ) - I.v) / I.length) * v n * f n

/-- An enlarged test is prescribed on the integer samples of its own window. -/
def IsTerminalAtom (D k r : ℕ) (Q : ℝ) (I : ShortInterval) (A : IntegerSequence) : Prop :=
  0 < I.length ∧
    ∃ (b : ℝ → ℂ) (v f : IntegerSequence),
      IsSmoothMask Q b ∧ IsPeriodicMask Q v ∧ IsTerminalNilsequence.{u, v} D k r Q f ∧
      ∀ n ∈ I.integers, A n = terminalAtomValue I b v f n

/-- Arithmetic weights are evaluated at positive integers only. -/
def intervalWeight (W : ℕ → ℝ) (n : ℤ) : ℝ :=
  if 0 < n then W n.toNat else 0

def HasTerminalBias (Q : ℝ) (I : ShortInterval) (W : ℕ → ℝ)
    (ρ : ArithmeticSequence) (A : IntegerSequence) : Prop :=
  (I.average (fun _ => 1) (intervalWeight W)).re ≤ 2 ∧
    Q⁻¹ ≤ ‖I.average (fun n => zeroExtend ρ n * conjugate (A n)) (intervalWeight W)‖

/-- The list at a single scale. The left endpoints belong to the fixed multiple range,
and the length comparison uses lengthLo and lengthHi for the common length. -/
def IsBiasedList (D k : ℕ) (Y h Q lo hi lengthLo lengthHi h' : ℝ)
    (W : ℕ → ℝ) (ρ : ArithmeticSequence) {m : ℕ}
    (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence) : Prop :=
  0 < h ∧ 0 < Y ∧ 0 < Q ∧ 0 < lo ∧ lo ≤ hi ∧
    0 < lengthLo ∧ lengthLo * h ≤ h' ∧ h' ≤ lengthHi * h ∧
    (Y / h) / Q ≤ (m : ℝ) ∧
    Pairwise (fun i j => Disjoint (I i).points (I j).points) ∧
    ∀ i, lo * Y ≤ (I i).v ∧ (I i).v ≤ hi * Y ∧ (I i).length = h' ∧
      (∃ r : ℕ, IsTerminalAtom.{u, v} D k r Q (I i) (A i)) ∧
      HasTerminalBias Q (I i) W ρ (A i)

end

/-- The exponent controlling the list size, bias, and complexity, the location
range, and the length comparison constants are fixed across the family. -/
noncomputable def HasBiasedLists.{w, u, v} {ι : Type w} (l : Filter ι) (D k : ℕ)
    (X Y h : ι → ℝ) (W : ι → ℕ → ℝ) (ρ : ι → ArithmeticSequence) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ lo hi lengthLo lengthHi : ℝ,
    ∀ᶠ i in l, ∃ (h' : ℝ) (m : ℕ) (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence),
      IsBiasedList.{u, v} D k (Y i) (h i) (SpScaleSpec.spectralEnvelope C (X i))
        lo hi lengthLo lengthHi h' (W i) (ρ i) I A


def dyadicPrimeBandType := type_of% @dyadicPrimeBand
def logPrimeBandType := type_of% @logPrimeBand
def logPrimeBandLawType := type_of% @logPrimeBandLaw
def logPrimeBandWeightType := type_of% @logPrimeBandWeight
def IsTerminalWeightDataType.{w} := type_of% @IsTerminalWeightData.{w}
def IsTerminalScaleType.{w} := type_of% @IsTerminalScale.{w}
def initialWeightType := type_of% @initialWeight
def intermediateWeightType := type_of% @intermediateWeight
def terminalWeightType := type_of% @terminalWeight
def filtrationStretchType := type_of% @filtrationStretch
def characteristicLayerType.{u, v} := type_of% @characteristicLayer.{u, v}
def IsSmoothMaskType := type_of% @IsSmoothMask
def IsPeriodicMaskType := type_of% @IsPeriodicMask
def IsTerminalNilsequenceType := type_of% @IsTerminalNilsequence.{0, 0}
def terminalAtomValueType := type_of% @terminalAtomValue
def IsTerminalAtomType := type_of% @IsTerminalAtom.{0, 0}
def intervalWeightType := type_of% @intervalWeight
def HasTerminalBiasType := type_of% @HasTerminalBias
def IsBiasedListType := type_of% @IsBiasedList.{0, 0}
def HasBiasedListsType.{w} :=
  ∀ {ι : Type w}, Filter ι → ℕ → ℕ → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) →
    (ι → ℕ → ℝ) → (ι → ArithmeticSequence) → Prop

end LocalUniformity.SpecdefSpec
