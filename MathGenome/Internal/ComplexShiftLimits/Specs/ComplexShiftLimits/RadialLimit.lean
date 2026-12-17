import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RadialSeries
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CentredLocal

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.RadialLimitSpec

open ShiftSpec ResidueSpec RadialSpec

noncomputable section

open Classical in
/-- Prime values of the modulus, with real logarithms indexed by the good primes. -/
def HasRadialData (f : Positive → ℝ) (B : Set Nat.Primes) (a : RadialLogWeights B) : Prop :=
  ∀ p : Nat.Primes, f ⟨p.val, p.property.pos⟩ =
    if hp : p ∈ B then 0 else Real.exp (a ⟨p, hp⟩)

def normalizedObservation (f : Positive → ℝ) (B : Set Nat.Primes)
    (a : RadialLogWeights B) (N : Positive) : Path (ℝ × ℝ) :=
  extend fun m => ((if f m = 0 then 0 else 1), Real.exp (-radialCentre B a N.val) * f m)

def radialObservation (B : Set Nat.Primes) (a : RadialLogWeights B)
    (z : ProfiniteInt) : Path (ℝ × ℝ) :=
  fun h => (radialMask B (translate h z), radialRadius B a (translate h z))

def adjoinRadialStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (f : Positive → ℝ) (B : Set Nat.Primes) (a : RadialLogWeights B),
    IsCompletelyMultiplicative f → HasRadialData f B a → AdmissibleRadial B a →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 μ) →
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((x j n, (n : ProfiniteInt)), fun h : ℤ => normalizedObservation f B a (N j) ((n : ℤ) + h))))
      atTop (𝓝 (μ.map fun y => (y, radialObservation B a y.2)))

/-- Any joint limit that retains the residues is supported on the prescribed
radial observations of those residues. The first marginal retains all other marks. -/
def identifyRadialLimitStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A)
    (ν : ProbabilityMeasure ((A × ProfiniteInt) × Path (ℝ × ℝ)))
    (f : Positive → ℝ) (B : Set Nat.Primes) (a : RadialLogWeights B),
    IsCompletelyMultiplicative f → HasRadialData f B a → AdmissibleRadial B a →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((x j n, (n : ProfiniteInt)), fun h : ℤ => normalizedObservation f B a (N j) ((n : ℤ) + h))))
      atTop (𝓝 ν) →
    ν = (ν.map Prod.fst).map (fun y => (y, radialObservation B a y.2))

def radialLimitStatement : Prop :=
  ∀ (f : Positive → ℝ) (B : Set Nat.Primes) (a : RadialLogWeights B),
    IsCompletelyMultiplicative f → HasRadialData f B a → AdmissibleRadial B a →
    Tendsto (fun N : Positive => (uniformPrefix N).map (fun n : ℕ =>
      ((n : ProfiniteInt), fun h : ℤ => normalizedObservation f B a N ((n : ℤ) + h))))
      atTop (𝓝 ((ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt))
        fun z => (z, radialObservation B a z)))

def unmaskedRadialLimitStatement : Prop :=
  ∀ (f : Positive → ℝ) (a : RadialLogWeights ∅),
    IsCompletelyMultiplicative f → HasRadialData f ∅ a → AdmissibleRadial ∅ a →
    Tendsto (fun N : Positive => (uniformPrefix N).map (fun n : ℕ =>
      ((n : ProfiniteInt), fun h : ℤ =>
        extend (fun m => Real.exp (-radialCentre ∅ a N.val) * f m) ((n : ℤ) + h))))
      atTop (𝓝 ((ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt))
        fun z => (z, unmaskedRadiusPath ∅ a z)))

end
end ComplexShiftLimits.RadialLimitSpec
