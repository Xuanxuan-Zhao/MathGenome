import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C01_01
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch04.SimpleApproximation

open Set MeasureTheory
universe u v

namespace Specs.JointAnalysis.AN03.C02_01

def isSimpleType := ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y],
  (X → Y) → Prop

def isSimpleValue {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) : Prop := Measurable f ∧ (range f).Finite

def measurable_iff : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y),
    Measurable f ↔ ∀ B : Set Y, MeasurableSet B → MeasurableSet (f ⁻¹' B)

def preimage_sigma : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] (f : X → Y),
    ∃ m : MeasurableSpace Y, ∀ B : Set Y, MeasurableSet[m] B ↔ MeasurableSet (f ⁻¹' B)

def scalar_borel : Prop :=
  BorelSpace ℝ ∧ BorelSpace ℂ ∧ BorelSpace EReal

def real_generators : Prop :=
  borel ℝ = MeasurableSpace.generateFrom (⋃ q : ℚ, {Iio (q : ℝ)})

def real_test : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (f : X → ℝ),
    Measurable f ↔ ∀ q : ℚ, MeasurableSet {x | f x < (q : ℝ)}

def ereal_test : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (f : X → EReal),
    Measurable f ↔ ∀ q : ℚ, MeasurableSet {x | f x > ((q : ℝ) : EReal)}

def complex_test : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (f : X → ℂ),
    Measurable f ↔ Measurable (fun x => (f x).re) ∧ Measurable (fun x => (f x).im)

def bundled_iff : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (f : X → Y),
    isSimpleValue f ↔ ∃ s : SimpleFunc X Y, (s : X → Y) = f

def ae_iff_null : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (P : X → Prop),
    (∀ᵐ x ∂μ, P x) ↔ C01_01.nullSetValue μ {x | ¬ P x}

end Specs.JointAnalysis.AN03.C02_01
