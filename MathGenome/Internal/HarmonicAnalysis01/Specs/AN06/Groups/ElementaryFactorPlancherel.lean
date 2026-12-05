import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ElementaryDuality
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! The Haar normalizations and Plancherel formula on the elementary factors of
AN-06, Theorem 4.4. The codomain uses the elementary parameters for the
compact-open dual supplied by the elementary duality specifications. -/

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Groups

namespace ElementaryFactor

/-- The standard Borel measurable spaces of the elementary models. -/
instance carrierMeasurableSpace (m : ElementaryFactor) : MeasurableSpace m.Carrier := by
  cases m with
  | real => exact (inferInstance : MeasurableSpace ℝ)
  | circle => exact (inferInstance : MeasurableSpace (AddCircle (1 : ℝ)))
  | lattice => exact (inferInstance : MeasurableSpace ℤ)
  | cyclic N _ => exact (inferInstance : MeasurableSpace (ZMod N))

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Haar measure on the input factor. A finite cyclic factor has mass one. -/
noncomputable def primalMeasure (m : ElementaryFactor) : Measure m.Carrier := by
  cases m with
  | real => exact (volume : Measure ℝ)
  | circle => exact (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
  | lattice => exact Measure.count
  | cyclic N _ => exact (N : ℝ≥0∞)⁻¹ • Measure.count

/-- The paired measure on the dual parameters. A finite cyclic dual has counting measure. -/
noncomputable def dualMeasure (m : ElementaryFactor) : Measure m.dual.Carrier := by
  cases m with
  | real => exact (volume : Measure ℝ)
  | circle => exact Measure.count
  | lattice => exact (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
  | cyclic _ _ => exact Measure.count

def primalMeasureType := (m : ElementaryFactor) → Measure m.Carrier

def dualMeasureType := (m : ElementaryFactor) → Measure m.dual.Carrier

end ElementaryFactor

/-- Each elementary Fourier transform is a unitary with the prescribed measures
and agrees almost everywhere with the character integral for every representative
in the intersection of L¹ and L². -/
def elementaryFactorPlancherelProp : Prop :=
  ∀ m : ElementaryFactor,
    ∃ U : Lp ℂ 2 m.primalMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 m.dualMeasure,
      ∀ (f : m.Carrier → ℂ) (hf : MemLp f 2 m.primalMeasure),
        Integrable f m.primalMeasure →
        (U (hf.toLp f) : m.dual.Carrier → ℂ) =ᵐ[m.dualMeasure]
          fun t => fourierIntegral m.primalMeasure f (m.character t)

end Specs.AN06.Groups
