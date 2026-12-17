import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointTests

open Filter MeasureTheory
open scoped Topology BigOperators
set_option synthInstance.maxSize 256

namespace ComplexShiftLimits.SupportCharactersSpec

open ShiftSpec JointTestSpec

noncomputable section
open Classical

/-- At each site keep the complex letter and one live indicator for each coordinate. -/
def withSupport {ι : Type*} (x : Path (ι → ℂ)) : Path (ι → ℂ) × Path (ι → Fin 2) :=
  (x, fun h i => if x h i = 0 then 0 else 1)

/-- The common support condition applies to the entire letter, including coordinates
whose integer exponent vanishes. -/
def characterWord {ι : Type*} [Fintype ι] (v : ι → ℤ) (x : Path (ι → ℂ)) : Path ℂ :=
  fun h => if ∀ i, x h i ≠ 0 then
    ∏ i, (x h i / (‖x h i‖ : ℂ)) ^ v i
  else 0

def supportAlongStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Positive → ℂ) (N : ℕ → Positive)
    (μ : ProcessLaw (↥(retainedCoordinates f) → ℂ)),
    (∀ i, IsMultiplicative (f i)) → FullModulusWords f →
    IsShiftLimitAlong (fun _ => jointRow (retainedTuple f)) N μ →
    Tendsto (fun j => (empiricalLaw (jointRow (retainedTuple f)) (N j)).map withSupport)
      atTop (𝓝 (μ.map withSupport))

def charactersAlongStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Positive → ℂ) (N : ℕ → Positive)
    (μ : ProcessLaw (↥(retainedCoordinates f) → ℂ)),
    (∀ i, IsMultiplicative (f i)) → FullModulusWords f →
    IsShiftLimitAlong (fun _ => jointRow (retainedTuple f)) N μ →
    ∀ v : ↥(retainedCoordinates f) → ℤ,
      IsOrdinaryShiftLimitAlong (maskedCharacter (retainedTuple f) v) N
        (μ.map (characterWord v))

def fullCharactersStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Positive → ℂ),
    (∀ i, IsMultiplicative (f i)) → FullModulusWords f →
    FullJointWords f → FullMaskedCharacterWords f

end
end ComplexShiftLimits.SupportCharactersSpec
