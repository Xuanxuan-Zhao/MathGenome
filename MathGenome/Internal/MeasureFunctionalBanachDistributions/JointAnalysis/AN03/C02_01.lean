import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C01_01
import MathGenome.Internal.RealAnalysis.D11.Ch04.SimpleApproximation

import MathGenome.Internal.RealAnalysis.D11.Ch04.AeCommonException

open Set MeasureTheory D11.Ch04
universe u v

namespace JointAnalysis.AN03.C02_01

def isSimple {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) : Prop := Measurable f ∧ (range f).Finite

theorem measurable_iff :
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y),
    Measurable f ↔ ∀ B : Set Y, MeasurableSet B → MeasurableSet (f ⁻¹' B) := by
  intro X Y m n f
  exact MeasurableMapTests.map_iff m n f

theorem preimage_sigma :
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] (f : X → Y),
    ∃ m : MeasurableSpace Y, ∀ B : Set Y, MeasurableSet[m] B ↔ MeasurableSet (f ⁻¹' B) := by
  intro X Y m f
  exact ⟨m.map f, fun _ => Iff.rfl⟩

theorem scalar_borel :
  BorelSpace ℝ ∧ BorelSpace ℂ ∧ BorelSpace EReal := by
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem real_generators :
  borel ℝ = MeasurableSpace.generateFrom (⋃ q : ℚ, {Iio (q : ℝ)}) := by
  exact Real.borel_eq_generateFrom_Iio_rat

theorem real_test :
  ∀ {X : Type u} [MeasurableSpace X] (f : X → ℝ),
    Measurable f ↔ ∀ q : ℚ, MeasurableSet {x | f x < (q : ℝ)} := by
  intro X m f
  exact MeasurableMapTests.real_lower_strict_rat m f

theorem ereal_test :
  ∀ {X : Type u} [MeasurableSpace X] (f : X → EReal),
    Measurable f ↔ ∀ q : ℚ, MeasurableSet {x | f x > ((q : ℝ) : EReal)} := by
  intro X m f
  exact MeasurableMapTests.ereal_upper_strict_rat m f

theorem complex_test :
  ∀ {X : Type u} [MeasurableSpace X] (f : X → ℂ),
    Measurable f ↔ Measurable (fun x => (f x).re) ∧ Measurable (fun x => (f x).im) := by
  intro X m f
  exact CompositionCoordinates.complex_coordinates m f

theorem bundled_iff :
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (f : X → Y),
    isSimple f ↔ ∃ s : SimpleFunc X Y, (s : X → Y) = f := by
  intro X Y m n h f
  unfold isSimple
  exact and_comm.trans (SimpleApproximation.bundled_iff f)

theorem ae_iff_null :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (P : X → Prop),
    (∀ᵐ x ∂μ, P x) ↔ C01_01.nullSet μ {x | ¬ P x} := by
  intro X m μ P
  exact (AeCommonException.almostEverywhere_iff_native μ P).symm.trans
    (AeCommonException.almostEverywhere_iff_negligible μ P)

end JointAnalysis.AN03.C02_01
