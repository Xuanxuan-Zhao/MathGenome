import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Hardy.HardyPAtoms

/-!
The atomic Hardy data of AN06-C06-01 on complex Lebesgue classes.
The atomic Hardy space carries the norm of the quotient by the closed synthesis kernel.
-/

open MeasureTheory
open scoped ENNReal lp

namespace Specs.AN06.Hardy

noncomputable section

def l1Type : Type 1 := ℕ → Type
abbrev L1 : l1Type := fun d => Lp ℂ 1 (volume : Measure (Fourier.Euclidean d))

def isAtomType : Type := ∀ {d : ℕ}, L1 d → Prop
abbrev IsAtom : isAtomType :=
  fun {d} a => ExpandedFA.Hardy.AtomicHardySpaceSpec.IsAtomValue (volume : Measure (Fourier.Euclidean d)) a

def atomType : Type 1 := ℕ → Type
abbrev Atom : atomType := fun d => {a : L1 d // IsAtom a}

def coefficientsType : Type 1 := ℕ → Type
abbrev Coefficients : coefficientsType := fun d => ℓ¹(Atom d, ℂ)

def synthesisType : Type := (d : ℕ) → Coefficients d →L[ℂ] L1 d
abbrev synthesis : synthesisType :=
  fun d => ExpandedFA.Hardy.AtomicHardySpaceSpec.SynthesisValue (volume : Measure (Fourier.Euclidean d))

def hardyType : Type 1 := ℕ → Type
abbrev H1 : hardyType := fun d =>
  ExpandedFA.Hardy.AtomicHardySpaceSpec.HardyValue (𝕜 := ℂ)
    (volume : Measure (Fourier.Euclidean d))

def embeddingType : Type := (d : ℕ) → H1 d →L[ℂ] L1 d
def embedding : embeddingType :=
  fun d => ExpandedFA.Hardy.AtomicHardySpaceSpec.EmbeddingValue (volume : Measure (Fourier.Euclidean d))

def isTwoAtomType : Type := ∀ {d : ℕ}, L1 d → Prop
abbrev IsTwoAtom : isTwoAtomType := fun {d} a => ExpandedFA.Hardy.HardyPAtomsSpec.IsPAtom d 2 a

def twoAtomType : Type 1 := ℕ → Type
abbrev TwoAtom : twoAtomType := fun d => {a : L1 d // IsTwoAtom a}

def hasTwoAtomicSeriesType : Type := ∀ {d : ℕ}, L1 d → Prop
def HasTwoAtomicSeries : hasTwoAtomicSeriesType :=
  fun {d} f => ExpandedFA.Hardy.HardyPAtomsSpec.HasPAtomicSeries d 2 f

def twoAtomicNormType : Type := ∀ {d : ℕ}, L1 d → ℝ
/-- The infimum of absolute coefficient sums on the range of two-atom series. -/
def twoAtomicNorm : twoAtomicNormType := fun {d} f => ExpandedFA.Hardy.HardyPAtomsSpec.pAtomicNorm d 2 f

def isAtomIffType : Prop := ∀ {d : ℕ} (a : L1 d),
  IsAtom a ↔ (∫ x, a x) = 0 ∧
    ∃ c : Fourier.Euclidean d, ∃ r : ℝ, 0 < r ∧
      ∀ᵐ x ∂volume, (x ∉ Metric.ball c r → a x = 0) ∧
        ‖a x‖ ≤ (volume.real (Metric.ball c r))⁻¹

def atomNormLeOneType : Prop := ∀ {d : ℕ} (a : Atom d), ‖a.val‖ ≤ 1

def synthesisHasSumType : Prop := ∀ {d : ℕ} (c : Coefficients d),
  HasSum (fun a => c a • a.val) (synthesis d c) ∧
    ‖synthesis d c‖ ≤ ∑' a, ‖c a‖

def isTwoAtomIffType : Prop := ∀ {d : ℕ} (a : L1 d),
  IsTwoAtom a ↔
    ∃ b : Fourier.L2 d, (b : Fourier.Euclidean d → ℂ) =ᵐ[volume] a ∧
      (∫ x, a x) = 0 ∧
      ∃ c : Fourier.Euclidean d, ∃ r : ℝ, 0 < r ∧
        (∀ᵐ x ∂volume, x ∉ Metric.ball c r → a x = 0) ∧
        ‖b‖ ≤ (volume.real (Metric.ball c r)) ^ (-(1 / 2 : ℝ))

end

end Specs.AN06.Hardy
