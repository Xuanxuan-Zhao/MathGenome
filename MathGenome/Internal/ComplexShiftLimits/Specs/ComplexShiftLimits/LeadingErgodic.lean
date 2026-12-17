import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskStationary
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.IidErgodicProduct
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopLaw

open MeasureTheory
open ShiftLimits.ProcessSpec (circleHaar)

namespace ComplexShiftLimits.LeadingErgodicSpec

open ShiftSpec ResidueSpec AbstractMaskSpec MaskStationarySpec TopLawSpec
noncomputable section

def lowerLaw (k : ℕ) : Measure (ProfiniteInt × (Fin k → Circle)) :=
  residueHaar.prod (Measure.pi fun _ : Fin k => (circleHaar : Measure Circle))

def lowerStep {k : ℕ} (t : Circle) :
    ProfiniteInt × (Fin k → Circle) → ProfiniteInt × (Fin k → Circle) :=
  Prod.map (translate 1) (lowerUpdate t)

def AdmissibleTop (k : ℕ) (t : Circle) : Prop :=
  k = 0 ∨ ¬ IsOfFinOrder t

def residueErgodicStatement : Prop :=
  Ergodic (translate 1) residueHaar

def lowerErgodicStatement : Prop :=
  ∀ (k : ℕ) (t : Circle), AdmissibleTop k t → Ergodic (lowerStep t) (lowerLaw k)

def rawErgodicStatement : Prop :=
  ∀ (I : Type*) [MeasurableSpace I] (ν : ProbabilityMeasure I)
    (k : ℕ) (t : Circle), AdmissibleTop k t →
    Ergodic (IidErgodicProduct.Specs.shift (lowerStep t))
      (IidErgodicProduct.Specs.law (lowerLaw k) (ν : Measure I))

def frozenErgodicStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (t : Circle),
    AdmissibleTop k t →
    Ergodic jointStep (frozenMaskJointKernel M r ρ k t) ∧
      Ergodic shift (frozenMaskLaw M r ρ k t : Measure (Path ℂ))

/-- The leading coefficient law from the common uniform sampling position
and an independent Haar top seed. -/
def modelTopLaw (m : PhaseModel) : Measure Circle :=
  ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (circleHaar : Measure Circle)).map
    (fun x : ℝ × Circle => m.sampleTop x.1 x.2)

def modelErgodicStatement : Prop :=
  ∀ (m : PhaseModel) (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise),
    ∀ᵐ t ∂modelTopLaw m,
      Ergodic jointStep (frozenMaskJointKernel M r ρ m.degree t) ∧
        Ergodic shift (frozenMaskLaw M r ρ m.degree t : Measure (Path ℂ))

def haarErgodicStatement : Prop :=
  ∀ M : ResidueMask,
    Ergodic haarJointStep (haarMaskJointLaw M : Measure (ProfiniteInt × Path ℂ)) ∧
      Ergodic shift (haarMaskLaw M : Measure (Path ℂ))

def zeroErgodicStatement : Prop :=
  Ergodic (shift : Path ℂ → Path ℂ) (Measure.dirac (fun _ : ℤ => (0 : ℂ)))

end
end ComplexShiftLimits.LeadingErgodicSpec
