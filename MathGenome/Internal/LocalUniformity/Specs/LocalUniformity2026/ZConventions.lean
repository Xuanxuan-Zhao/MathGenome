import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace LocalUniformity.Eisenstein

noncomputable section

abbrev Integer := QuadraticAlgebra ℤ (-1) (-1)

def omega : ℂ := additivePhase (1 / 3)

private theorem omega_re : omega.re = -(1 / 2 : ℝ) := by
  unfold omega additivePhase
  rw [Complex.exp_ofReal_mul_I_re, show 2 * Real.pi * (1 / 3) =
    Real.pi / 3 + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem omega_im : omega.im = Real.sqrt 3 / 2 := by
  unfold omega additivePhase
  rw [Complex.exp_ofReal_mul_I_im, show 2 * Real.pi * (1 / 3) =
    Real.pi / 3 + Real.pi / 3 by ring, Real.sin_add, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring

/-- The integral quadratic algebra evaluated at the specified complex root. -/
def embedding : Integer →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨omega, by
    rw [show (-1 : ℤ) • (1 : ℂ) + (-1 : ℤ) • omega = -1 - omega by simp [sub_eq_add_neg]]
    apply Complex.ext
    · simp [Complex.mul_re, omega_re, omega_im]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp [Complex.mul_im, omega_re, omega_im]
      ring⟩

def lattice : Set ℂ := Set.range embedding

def lambda : ℂ := 1 + 2 * omega

def normSquared (z : ℂ) : ℝ := ‖z‖ ^ 2

/-- This function is used on nonzero arguments for the angular factor. -/
def angular (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

def trace (z : ℂ) : ℂ := z + star z

/-- The trace has zero imaginary part, so the real additive phase applies to its real part. -/
def phase (z : ℂ) : ℂ := additivePhase (trace (z / lambda)).re

def checkedPhase (z : ℂ) : ℂ := phase (lambda * z)

def haar : MeasureTheory.Measure ℂ :=
  ENNReal.ofReal (2 / Real.sqrt 3) • MeasureTheory.volume

def fourierKernel (z w : ℂ) : ℂ := phase (-(z * w))

def fourier (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∫ z, f z * fourierKernel z w ∂haar

def IsPrimary (x : Integer) : Prop := x - 1 ∈ Ideal.span ({3} : Set Integer)

/-- The indexing type for sums over nonzero ideals. -/
abbrev NonzeroIdeal := {I : Ideal Integer // I ≠ ⊥}

/-- A finite set of prime ideals containing the primes above 2, 3 and the fixed moduli. -/
def ValidExclusions (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) : Prop :=
  (∀ I ∈ moduli, I ≠ ⊥) ∧ S.Finite ∧ (∀ P ∈ S, P ≠ ⊥ ∧ P.IsPrime) ∧
    ∀ P : Ideal Integer, P ≠ ⊥ → P.IsPrime →
      (2 ∈ P ∨ 3 ∈ P ∨ ∃ I ∈ moduli, I ≤ P) → P ∈ S

def IsGood (S : Set (Ideal Integer)) (I : Ideal Integer) : Prop :=
  ∀ P ∈ S, ¬ I ≤ P

/-- The index carries all moving data. Fixed parameters may enter the constant. -/
def EpsilonBound {ι : Type u} (D A B : ι → ℝ) : Prop :=
  (∀ i, 2 ≤ D i → 0 ≤ A i ∧ 0 ≤ B i) ∧
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ i, 2 ≤ D i → A i ≤ C * D i ^ ε * B i

/-- The polynomial scale condition away from the rapidly converging tails. -/
def InScaleRange (D C x : ℝ) : Prop :=
  2 ≤ D ∧ 0 ≤ C ∧ D ^ (-C) ≤ x ∧ x ≤ D ^ C

/-- A compact range with positive endpoints, fixed as the moving scales vary. -/
structure CompactRatios where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_le_upper : lower ≤ upper

def InCompactBand (R : CompactRatios) (U u : ℝ) : Prop :=
  0 < U ∧ u / U ∈ Set.Icc R.lower R.upper

def InDyadicBand (U u : ℝ) : Prop := u ∈ Set.Ico U (2 * U)

/-- The bounds include the derivative of order zero. -/
def HasCjBound {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (s : Set E) (f : E → F) (B : ℝ) : Prop :=
  ∀ x ∈ s, ContDiffAt ℝ j f x ∧ ∀ k ≤ j, ‖iteratedFDeriv ℝ k f x‖ ≤ B

namespace Spec
universe u v

def integerType := Type
def omegaType := ℂ
def embeddingType := Integer →ₐ[ℤ] ℂ
def latticeType := Set ℂ
def lambdaType := ℂ
def normSquaredType := ℂ → ℝ
def angularType := ℂ → ℂ
def traceType := ℂ → ℂ
def phaseType := ℂ → ℂ
def checkedPhaseType := ℂ → ℂ
def haarType := MeasureTheory.Measure ℂ
def fourierKernelType := ℂ → ℂ → ℂ
def fourierType := (ℂ → ℂ) → ℂ → ℂ
def isPrimaryType := Integer → Prop
def nonzeroIdealType := Type
def validExclusionsType := Finset (Ideal Integer) → Set (Ideal Integer) → Prop
def isGoodType := Set (Ideal Integer) → Ideal Integer → Prop
def epsilonBoundType := ∀ {ι : Type u}, (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Prop
def inScaleRangeType := ℝ → ℝ → ℝ → Prop
def compactRatiosType := Type
abbrev compactRatiosValue := CompactRatios
def inCompactBandType := CompactRatios → ℝ → ℝ → Prop
def inDyadicBandType := ℝ → ℝ → Prop
def hasCjBoundType := ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F],
    ℕ → Set E → (E → F) → ℝ → Prop

def omegaCoordinatesStatement : Prop :=
  omega.re = -(1 / 2 : ℝ) ∧ omega.im = Real.sqrt 3 / 2

def embeddingApplyStatement : Prop :=
  ∀ x : Integer, embedding x = (x.re : ℂ) + (x.im : ℂ) * omega

def embeddingInjectiveStatement : Prop := Function.Injective embedding

def embeddingStarStatement : Prop := ∀ x : Integer, embedding (star x) = star (embedding x)

def embeddingNormStatement : Prop :=
  ∀ x : Integer, normSquared (embedding x) = ((QuadraticAlgebra.norm x : ℤ) : ℝ) ∧
    ((QuadraticAlgebra.norm x : ℤ) : ℝ) = (x.re : ℝ) ^ 2 - (x.re : ℝ) * (x.im : ℝ) +
      (x.im : ℝ) ^ 2

def phaseDualStatement : Prop :=
  ∀ z : ℂ, (∀ w ∈ lattice, phase (z * w) = 1) ↔ z ∈ lattice

end Spec

end

end LocalUniformity.Eisenstein
