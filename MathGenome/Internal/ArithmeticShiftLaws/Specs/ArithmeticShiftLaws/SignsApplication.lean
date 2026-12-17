import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SignsAndCounts

open Filter MeasureTheory
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open scoped Topology NNReal

namespace ArithmeticShiftLaws.SignsApplicationSpec

open IndependentSignsSpec SignedResiduesSpec SignsAndCountsSpec

set_option synthInstance.maxSize 512 in
/-- The marked joint law of the six coordinates at all primitive rational positions. -/
def signsAndCountsApplicationStatement : Prop :=
  ∀ θ : ℝ≥0, 0 < θ → ∀ N : ℕ → ℕ+,
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => observedLaw θ (N j)) atTop (𝓝 (limitingLaw θ))

set_option synthInstance.maxSize 512 in
/-- The ordinary integer-shift law of the Möbius and signed-count pair. -/
def signsPairShiftApplicationStatement : Prop :=
  ∀ N : ℕ → ℕ+, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => ShiftLawSpec.ordinaryEmpiricalLaw (0, 0) (pairRow (N j)) (N j))
      atTop (𝓝 pairLimit)

/-- The residue witness, visible Pinsker mask, and entropy in bits of the pair limit. -/
def signsPairEntropyApplicationStatement : Prop :=
  let p := markedSignedCountsTarget 1
  let P : Measure SignedObservation := p
  Stationary (p.map (fun x => pairPaths (residuePath x) (pairPath x))) ∧
  processEntropy (p.map residuePath) = 0 ∧
  RecoveryBridgeSpecs.RealizationProduct P residuePath pairPath pairKernel ∧
  (∀ x h, visibleMask (pairPath x) h = squarefreeMask (residuePath x h)) ∧
  IsPinskerField pairLimit inferInstance
    (observedField (pairLimit : Measure (Path SignPair)) visibleMask Set.univ) ∧
  processEntropy pairLimit = ENNReal.ofReal (2 * squarefreeDensity)

end ArithmeticShiftLaws.SignsApplicationSpec
