import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePrediction
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

open scoped BigOperators

namespace OrdinaryV89.ClassicalPhaseSpec

open LocalUniformity (CubeVertex ShortInterval additivePhase conjugate)
open LocalUniformity.CubeSpec (position cornerProduct intervalCubes intervalGowers)

noncomputable section

/-- Multiply a zero-based word by the phase evaluated at its index. -/
def twistWordValue {m : ℕ} (P : Polynomial ℝ) (f : Fin m → ℂ) : Fin m → ℂ :=
  fun j => f j * additivePhase (P.eval (j.val : ℝ))

/-- Read the same word at the integer sites 1 through m. -/
def wordFromOneValue {m : ℕ} (f : Fin m → ℂ) : IntegerSequence :=
  zeroExtend (fun n => if hn : n - 1 < m then f ⟨n - 1, hn⟩ else 0)

/-- Read the word at the integer sites 0 through m - 1. -/
abbrev wordFromZeroValue {m : ℕ} (f : Fin m → ℂ) : IntegerSequence :=
  AffinePredictionSpec.zeroExtendWord f

def twistWordType := ∀ {m : ℕ}, Polynomial ℝ → (Fin m → ℂ) → Fin m → ℂ

def wordExtensionType := ∀ {m : ℕ}, (Fin m → ℂ) → IntegerSequence

def alternatingSumStatement : Prop :=
  ∀ {s : ℕ} (P : Polynomial ℝ), P.degree < s → ∀ (i : ℤ) (h : Fin s → ℤ),
    (∑ ω : CubeVertex s, (-1 : ℝ) ^ ω.card * P.eval ((position i h ω : ℤ) : ℝ)) = 0

def cornerPhaseStatement : Prop :=
  ∀ {s : ℕ} (P : Polynomial ℝ), P.degree < s →
    ∀ (f : IntegerSequence) (i : ℤ) (h : Fin s → ℤ),
      cornerProduct (fun _ j => f j * additivePhase (P.eval (j : ℝ))) i h =
        cornerProduct (fun _ => f) i h

def wordExtensionTranslateStatement : Prop :=
  ∀ {m : ℕ} (f : Fin m → ℂ) (i : ℤ),
    wordFromZeroValue f i = wordFromOneValue f (1 + i)

def wordExtensionStatement : Prop :=
  ∀ {m : ℕ} (f : Fin m → ℂ) (j : Fin m),
    wordFromZeroValue f (j.val : ℤ) = f j ∧ wordFromOneValue f ((j.val : ℤ) + 1) = f j

def wordCornerPhaseStatement : Prop :=
  ∀ {m s : ℕ} (P : Polynomial ℝ), P.degree < s →
    ∀ (f : Fin m → ℂ) (i : ℤ) (h : Fin s → ℤ),
      cornerProduct (fun _ => wordFromZeroValue (twistWordValue P f)) i h =
        cornerProduct (fun _ => wordFromZeroValue f) i h

def wordNormPhaseStatement : Prop :=
  ∀ {m s : ℕ} (P : Polynomial ℝ), P.degree < s → ∀ f : Fin m → ℂ,
    blockGowers s m (wordFromZeroValue (twistWordValue P f)) =
      blockGowers s m (wordFromZeroValue f)

def squareStatement : Prop :=
  ∀ (f : IntegerSequence) (i : ℤ) (h : Fin 2 → ℤ),
    cornerProduct (fun _ => f) i h =
      f i * conjugate (f (i + h 0)) * conjugate (f (i + h 1)) * f (i + h 0 + h 1)

def linearSquareStatement : Prop :=
  ∀ (a b : ℝ) (f : IntegerSequence) (i : ℤ) (h : Fin 2 → ℤ),
    cornerProduct (fun _ j => f j * additivePhase (a * (j : ℝ) + b)) i h =
      f i * conjugate (f (i + h 0)) * conjugate (f (i + h 1)) * f (i + h 0 + h 1)

def wordCubeMembershipStatement : Prop :=
  ∀ {s m : ℕ} (i : ℤ) (h : Fin s → ℤ),
    (i, h) ∈ cubes s m ↔ ∀ ω : CubeVertex s, 0 ≤ position i h ω ∧ position i h ω < (m : ℤ)

def wordCubesNonemptyStatement : Prop :=
  ∀ {s m : ℕ}, 0 < m → (cubes s m).Nonempty

def wordNormStatement : Prop :=
  ∀ {s m : ℕ} (f : Fin m → ℂ),
    blockGowers s m (wordFromZeroValue f) =
      ((∑ c ∈ cubes s m, cornerProduct (fun _ => wordFromZeroValue f) c.1 c.2) /
        ((cubes s m).card : ℂ)).re ^ ((2 ^ s : ℝ)⁻¹)

def wordNormPowerStatement : Prop :=
  ∀ {s m : ℕ}, 2 ≤ s → 0 < m → ∀ f : Fin m → ℂ,
    ((blockGowers s m (wordFromZeroValue f) ^ (2 ^ s : ℕ) : ℝ) : ℂ) =
      (∑ c ∈ cubes s m, cornerProduct (fun _ => wordFromZeroValue f) c.1 c.2) /
        ((cubes s m).card : ℂ)

def translatedWordNormStatement : Prop :=
  ∀ {s m : ℕ} (a : ℤ) (f : Fin m → ℂ),
    let I : ShortInterval := ⟨(a : ℝ) - 1, m⟩
    (intervalCubes s I).card = (cubes s m).card ∧
      intervalGowers s I (fun i => wordFromZeroValue f (i - a)) =
        blockGowers s m (wordFromZeroValue f)

def oneBasedCubeMembershipStatement : Prop :=
  ∀ {s m : ℕ} (i : ℤ) (h : Fin s → ℤ),
    (i, h) ∈ intervalCubes s ⟨0, m⟩ ↔
      ∀ ω : CubeVertex s, 1 ≤ position i h ω ∧ position i h ω ≤ (m : ℤ)

def oneBasedCubeCountStatement : Prop :=
  ∀ s m : ℕ, (intervalCubes s (⟨0, m⟩ : ShortInterval)).card = (cubes s m).card

def oneBasedNormStatement : Prop :=
  ∀ {s m : ℕ} (f : Fin m → ℂ),
    intervalGowers s ⟨0, m⟩ (wordFromOneValue f) = blockGowers s m (wordFromZeroValue f)

def wordNormBoundsStatement : Prop :=
  ∀ {s m : ℕ}, 2 ≤ s → 0 < m → ∀ f : Fin m → ℂ,
    (∀ j, ‖f j‖ ≤ 1) → 0 ≤ blockGowers s m (wordFromZeroValue f) ∧
      blockGowers s m (wordFromZeroValue f) ≤ 1

def localNormStatement : Prop :=
  ∀ {s m n : ℕ}, 0 < n → ∀ b : ArithmeticSequence,
    A s m b n = blockGowers s m (wordFromZeroValue (fun j : Fin m => b (n + j.val)))

def localNormBoundsStatement : Prop :=
  ∀ {s m n : ℕ}, 2 ≤ s → 0 < m → 0 < n → ∀ b : ArithmeticSequence,
    OneBounded b → 0 ≤ A s m b n ∧ A s m b n ≤ 1

end

end OrdinaryV89.ClassicalPhaseSpec
