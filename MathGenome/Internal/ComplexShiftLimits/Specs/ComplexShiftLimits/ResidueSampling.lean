import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueBasics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits.ResidueSamplingSpec

open ResidueSpec ShiftSpec

noncomputable section

/-- The unit interval law on the real line. Both endpoints have zero mass. -/
def positionMeasure : Measure ℝ := volume.restrict (Icc 0 1)

def residuePositionLaw : ProbabilityMeasure (ProfiniteInt × ℝ) :=
  ⟨residueHaar.prod positionMeasure, by
    letI : IsProbabilityMeasure positionMeasure := ⟨by simp [positionMeasure]⟩
    infer_instance⟩

def residuePositionEmpirical (N : Positive) : ProbabilityMeasure (ProfiniteInt × ℝ) :=
  (uniformPrefix N).map (fun n : ℕ => ((n : ProfiniteInt), (n : ℝ) / (N : ℕ)))

def residuePositionStatement : Prop :=
  ∀ N : ℕ → Positive, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => residuePositionEmpirical (N j)) atTop (𝓝 residuePositionLaw)

def valuationNatCastStatement : Prop :=
  ∀ (p : Nat.Primes) (n : ℕ), valuation p (n : ProfiniteInt) = n.factorization p.val

def characterNatCastStatement : Prop :=
  ∀ (χ : ModelCharacter) {n : ℕ}, 0 < n →
    localCharacter χ (n : ProfiniteInt) = characterStar χ n

/-- At bounded valuation, one prime power reads the valuation exactly. -/
def valuationReadingStatement : Prop :=
  ∀ (p : Nat.Primes) (b : ℕ), ∃ F : ZMod (p.val ^ b) → ℕ,
    ∀ z, ¬ (b : WithTop ℤ) ≤ extendedValuation p z →
      F (residue (p.val ^ b) z) = valuation p z

/-- A single finite quotient suffices on the entire bounded-valuation region. -/
def characterReadingStatement : Prop :=
  ∀ (χ : ModelCharacter) (b : ℕ), ∃ q : Positive, ∃ F : ZMod q.val → Circle,
    ∀ z, (∀ p : (χ.level : ℕ).primeFactors,
      ¬ (b : WithTop ℤ) ≤ extendedValuation (OrdinaryV89.ProfiniteInt.primeIndex p) z) →
      F (residue q.val z) = localCharacter χ z

/-- Add fixed finite lists of shifted valuations and completed characters to any weak
limit recording the actual residues. The other coordinate may already include the
rescaled position. The arithmetic readings use the convention one at nonpositive sites. -/
def adjoinObservationsStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (a : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    {r s : ℕ} (p : Fin r → Nat.Primes) (h : Fin r → ℤ)
    (χ : Fin s → ModelCharacter) (k : Fin s → ℤ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (a j n, (n : ProfiniteInt))))
      atTop (𝓝 μ) →
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((a j n, (n : ProfiniteInt)),
        ((fun i : Fin r => extend (fun m => (m : ℕ).factorization (p i).val) ((n : ℤ) + h i)),
         (fun i : Fin s => extend (fun m => characterStar (χ i) (m : ℕ)) ((n : ℤ) + k i))))))
      atTop (𝓝 (μ.map (fun x =>
        (x, ((fun i : Fin r => valuation (p i) (translate (h i) x.2)),
             (fun i : Fin s => localCharacter (χ i) (translate (k i) x.2)))))))

/-- Sample the residue, position and finite lists of local observations at the same
starting integer. The limiting position is independent of the residue and its readings. -/
def residuePositionObservationsStatement : Prop :=
  ∀ (N : ℕ → Positive)
    {r s : ℕ} (p : Fin r → Nat.Primes) (h : Fin r → ℤ)
    (χ : Fin s → ModelCharacter) (k : Fin s → ℤ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      (((n : ProfiniteInt), (n : ℝ) / (N j : ℕ)),
        ((fun i : Fin r => extend (fun m => (m : ℕ).factorization (p i).val) ((n : ℤ) + h i)),
         (fun i : Fin s => extend (fun m => characterStar (χ i) (m : ℕ)) ((n : ℤ) + k i))))))
      atTop (𝓝 (residuePositionLaw.map (fun x =>
        (x, ((fun i : Fin r => valuation (p i) (translate (h i) x.1)),
             (fun i : Fin s => localCharacter (χ i) (translate (k i) x.1)))))))

end
end ComplexShiftLimits.ResidueSamplingSpec
