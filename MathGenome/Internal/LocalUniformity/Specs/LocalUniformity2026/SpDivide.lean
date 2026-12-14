import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpSeparated
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpGridtests

open Filter
open scoped BigOperators

namespace LocalUniformity.SpDivideSpec

noncomputable section

universe u v

open SpecdefSpec GridDSpec SpScaleSpec

def PrimeRelation (R : Finset ℕ) (ρ α : ArithmeticSequence) : Prop :=
  ∀ p ∈ R, ‖α p‖ ≤ 1 ∧ ∀ n : ℕ, 0 < n → ρ (p * n) = α p * ρ n

def dilateTest (p : ℕ) (A : IntegerSequence) : IntegerSequence :=
  fun n => A ((p : ℤ) * n)

def weightedBias (I : ShortInterval) (W : ℕ → ℝ)
    (ρ : ArithmeticSequence) (A : IntegerSequence) : ℂ :=
  I.average (fun n => zeroExtend ρ n * conjugate (A n)) (intervalWeight W)

def meanWeight (I : ShortInterval) (W : ℕ → ℝ) : ℝ :=
  (I.average (fun _ => 1) (intervalWeight W)).re

/-- The exact identity on a single interval with the two full-band weights of §8.
The explicit disjoint-band inequality holds at all sufficiently large scales of §8. -/
def divideIdentityStatement : Prop :=
  ∀ (X P b B : ℝ) (ν : ℕ → ℝ) (s : ℕ) (second : Option (ℝ × ℝ))
      (I : ShortInterval) (ρ α : ArithmeticSequence) (A : IntegerSequence),
    1 ≤ L X → 1 < b → b < B → 2 * P ≤ L X ^ b →
    (match second with | none => True | some (b', B') => B < b' ∧ b' < B') →
    PrimeRelation (logPrimeBand X b B) ρ α →
    weightedBias I (terminalWeight X P ν s b B second) ρ A =
      ∑ p ∈ logPrimeBand X b B,
        α p / ((p : ℂ) * (harmonicMass (logPrimeBand X b B) : ℂ)) *
          weightedBias (I.divide p) (intermediateWeight X P ν s second) ρ (dilateTest p A)

/-- Common-model data, with the characteristic filtration stretched as in §8. -/
structure WindowTest {G : NilpotentLieGroup.{u, v}} {k : ℕ}
    (M : FilteredNilmanifold G k) where
  window : ShortInterval
  g : ℝ → G.G
  observable : M.Quotient → ℂ
  smoothMask : ℝ → ℂ
  periodicMask : IntegerSequence

def WindowTest.test {G : NilpotentLieGroup.{u, v}} {k : ℕ}
    {M : FilteredNilmanifold G k} (v : WindowTest M) : IntegerSequence :=
  terminalAtomValue v.window v.smoothMask v.periodicMask
    (fun n => v.observable (QuotientGroup.mk (v.g (n : ℝ)) : M.Quotient))

/-- Geometry and bias of the list after renaming the common length as h. -/
def IsEnlargedBiasedList {G : NilpotentLieGroup.{u, v}} {k d m : ℕ}
    {M : FilteredNilmanifold G k} (basis : AdaptedIntegralBasis M d)
    (lo hi Y h Q : ℝ) (W : ℕ → ℝ) (ρ : ArithmeticSequence)
    (V : Fin m → WindowTest M) : Prop :=
  0 < h ∧ 0 < Y ∧ N Y h / Q ≤ (m : ℝ) ∧
  basis.structureConstantsHeightAtMost Q ∧
  Pairwise (fun i j => Disjoint (V i).window.points (V j).window.points) ∧
  ∀ j, lo * Y ≤ (V j).window.v ∧ (V j).window.v ≤ hi * Y ∧ (V j).window.length = h ∧
    M.IsAdapted (V j).g ∧ basis.LipschitzObservable (V j).observable ∧
    basis.lipschitzNorm (V j).observable ≤ Q ∧ (∀ z, ‖(V j).observable z‖ ≤ 1) ∧
    IsSmoothMask Q (V j).smoothMask ∧ IsPeriodicMask Q (V j).periodicMask ∧
    HasTerminalBias Q (V j).window W ρ (V j).test

def badPrimes {G : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold G k}
    (basis : AdaptedIntegralBasis M d) (v : WindowTest M) (R : Finset ℕ) (U : ℝ) :
    Finset ℕ := by
  classical
  exact R.filter fun p =>
    UnitGridObstruction M basis.basis (FilteredNilmanifold.dilate (p : ℝ) v.g)
      (v.window.divide p) U

def badMassStatement.{a, b} : Prop :=
  ∀ {G : NilpotentLieGroup.{a, b}} {k d : ℕ} {M : FilteredNilmanifold G k}
      (basis : AdaptedIntegralBasis M d) (v : WindowTest M) (X b B U : ℝ),
    1 ≤ L X → 1 ≤ U → M.IsAdapted v.g →
    gridConstant k * U * (L X ^ B) ^ 2 ≤ v.window.length →
    ¬ UnitGridObstruction M basis.basis v.g v.window U →
    harmonicMass (badPrimes basis v (logPrimeBand X b B) U) ≤ (2 * U) ^ (4 * d) / L X ^ b

/-- Excess mass discarded in the harmonic average, uniformly for all
disjoint windows of the renamed length on the fixed multiplicative range. -/
def excessMassStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (X P Y h : ι → ℝ) (ν : ι → ℕ → ℝ)
      (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ)) (lo hi hLo : ℝ),
    IsTerminalScale l B X Y h → IsTerminalWeightData l a b B s second X P ν →
    0 < lo → lo ≤ hi → 0 < hLo →
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      ∀ (h' : ℝ), hLo * h i ≤ h' → h' ≤ h i / hLo →
      ∀ (m : ℕ) (I : Fin m → ShortInterval),
        Pairwise (fun j k => Disjoint (I j).points (I k).points) →
        (∀ j, lo * Y i ≤ (I j).v ∧ (I j).v ≤ hi * Y i ∧ (I j).length = h') →
        let R := logPrimeBand (X i) b B
        let W := intermediateWeight (X i) (P i) (ν i) s second
        (∑ p ∈ R, harmonicLaw R p * ∑ j,
          let mass := meanWeight ((I j).divide p) W
          if 2 < mass then mass else 0) / N (Y i) h' ≤
          C * Real.exp (-(tStar (X i) ^ A))

/-- The entire half-open dyadic bin, including any primes outside the original band. -/
def fullBin (T : ℝ) : Finset ℕ :=
  (dyadicPrimeBand T).filter fun p => (p : ℝ) < 2 * T

def overlapProduct (I J : ShortInterval) (A B : IntegerSequence) : ℂ :=
  ∑ n ∈ I.integers ∩ J.integers, A n * conjugate (B n)

def overlapLength (I J : ShortInterval) : ℝ :=
  min (I.v + I.length) (J.v + J.length) - max I.v J.v

/-- Successful comparisons are retained together with their original vertex and
prime labels. The cell of index z is [zℓ,(z+1)ℓ). -/
def HasDividedCells {G : NilpotentLieGroup.{u, v}} {k d m : ℕ}
    {M : FilteredNilmanifold G k} (basis : AdaptedIntegralBasis M d)
    (V : Fin m → WindowTest M) (X Y h b B U Q : ℝ)
    (W : ℕ → ℝ) (ρ : ArithmeticSequence) : Prop :=
  ∃ (j : ℕ), let T := (2 : ℝ) ^ j
    let ell := h / T
    let R := logPrimeBand X b B
    let bin := fullBin T
    let varpi := (bin.card : ℝ)
    let J := fun (ip : Fin m × ℕ) => (V ip.1).window.divide (ip.2 : ℝ)
    let D := fun (ip : Fin m × ℕ) => dilateTest ip.2 (V ip.1).test
    L X ^ b / 2 ≤ T ∧ T ≤ L X ^ B ∧
    ∃ (success : Finset (Fin m × ℕ)),
      N Y h * varpi / Q ≤ (success.card : ℝ) ∧
      (∀ ip ∈ success, ip.2 ∈ R ∧ ip.2 ∈ bin ∧
        meanWeight (J ip) W ≤ 2 ∧ Q⁻¹ ≤ ‖weightedBias (J ip) W ρ (D ip)‖ ∧
        ¬ UnitGridObstruction M basis.basis
          (FilteredNilmanifold.dilate (ip.2 : ℝ) (V ip.1).g) (J ip) U) ∧
      ∃ (cells : Finset ℤ) (members : ℤ → Finset (Fin m × ℕ)),
        N Y h / Q ≤ (cells.card : ℝ) ∧
        ∀ z ∈ cells,
          members z ⊆ success ∧ varpi / Q ≤ ((members z).card : ℝ) ∧
          (∀ ip ∈ members z, (J ip).v ∈ Set.Ico ((z : ℝ) * ell) (((z : ℝ) + 1) * ell)) ∧
          (∀ p : ℕ, ((members z).filter fun ip => ip.2 = p).card ≤ 2) ∧
          ∃ edges : Finset ((Fin m × ℕ) × (Fin m × ℕ)),
            (((members z).card : ℝ) ^ 2) / Q ≤ (edges.card : ℝ) ∧
            ∀ e ∈ edges, e.1 ∈ members z ∧ e.2 ∈ members z ∧
              e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧
              ell / Q ≤ overlapLength (J e.1) (J e.2) ∧
              ell / Q ≤ ‖overlapProduct (J e.1) (J e.2) (D e.1) (D e.2)‖

/-- The exponent controlling retention does not depend on the divided
obstruction threshold. The eventual cutoff may depend on its fixed exponent. -/
def comparisonStatement.{w, a, b} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (X P Y h : ι → ℝ) (ν : ι → ℕ → ℝ)
      (ρ α : ι → ArithmeticSequence) (a b B : ℝ) (s D k d : ℕ)
      (second : Option (ℝ × ℝ)) (lo hi hLo F : ℝ),
    IsTerminalScale l B X Y h → IsTerminalWeightData l a b B s second X P ν →
    (∀ᶠ i in l, OneBounded (ρ i) ∧ PrimeRelation (logPrimeBand (X i) b B) (ρ i) (α i)) →
    0 < lo → lo ≤ hi → 0 < hLo → 0 < F → 0 < d → d ≤ D →
    ∃ C : ℝ, 0 < C ∧ ∀ E : ℝ, 0 < E → ∀ᶠ i in l,
      ∀ (h' : ℝ), hLo * h i ≤ h' → h' ≤ h i / hLo →
      ∀ {G : NilpotentLieGroup.{a, b}}
        (M : FilteredNilmanifold G (d * filtrationStretch D k d))
        (basis : AdaptedIntegralBasis M d) (m : ℕ) (V : Fin m → WindowTest M),
        (∀ j, M.layer j = characteristicLayer G D k d j) →
        IsEnlargedBiasedList basis lo hi (Y i) h' (spectralEnvelope F (X i))
          (terminalWeight (X i) (P i) (ν i) s b B second) (ρ i) V →
        (∀ j, ¬ UnitGridObstruction M basis.basis (V j).g (V j).window
          (spectralEnvelope E (X i))) →
        HasDividedCells basis V (X i) (Y i) h' b B (spectralEnvelope E (X i))
          (spectralEnvelope C (X i)) (intermediateWeight (X i) (P i) (ν i) s second) (ρ i)

end

end LocalUniformity.SpDivideSpec
