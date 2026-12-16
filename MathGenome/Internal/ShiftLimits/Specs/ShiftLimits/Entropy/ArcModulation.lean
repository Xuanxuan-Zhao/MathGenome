import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.Arc

open MeasureTheory

namespace ShiftLimits.ArcModulationSpec

open ArcSpec EntropySpec ProcessSpec

/-- A finite set of possible phase words carries the induced measurable space.
The joint law can couple the phase word and the input word arbitrarily. -/
def arcWordEntropyModulationDivStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α → ∀ {m : ℕ} (C : Set (Fin m → Circle)) [Finite C]
    (P : ProbabilityMeasure ((Fin m → Circle) × C)),
    |arcWordEntropy α (P.map (fun w i => w.1 i / w.2.val i)) -
      arcWordEntropy α (P.map Prod.fst)| ≤
        letterEntropyBits (P : Measure ((Fin m → Circle) × C)) Prod.snd

def arcWordEntropyModulationMulStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α → ∀ {m : ℕ} (C : Set (Fin m → Circle)) [Finite C]
    (P : ProbabilityMeasure ((Fin m → Circle) × C)),
    |arcWordEntropy α (P.map (fun w i => w.1 i * w.2.val i)) -
      arcWordEntropy α (P.map Prod.fst)| ≤
        letterEntropyBits (P : Measure ((Fin m → Circle) × C)) Prod.snd

/-- On the unit circle, division by the second coordinate multiplies by its
complex conjugate. -/
def arcEntropyRateModulationDivStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α → ∀ (P : ProcessLaw (Circle × Circle)),
    Stationary P → processEntropy (secondProcessMarginal P) = 0 →
    arcEntropyRate α (P.map (symbolCoding (fun z : Circle × Circle => z.1 / z.2))) =
      arcEntropyRate α (firstProcessMarginal P)

def arcEntropyRateModulationMulStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α → ∀ (P : ProcessLaw (Circle × Circle)),
    Stationary P → processEntropy (secondProcessMarginal P) = 0 →
    arcEntropyRate α (P.map (symbolCoding (fun z : Circle × Circle => z.1 * z.2))) =
      arcEntropyRate α (firstProcessMarginal P)

end ShiftLimits.ArcModulationSpec
