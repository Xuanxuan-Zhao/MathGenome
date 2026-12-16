import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeTransfer
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import Mathlib.Topology.Instances.ZMod

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.LocalCharacterSpec

noncomputable section

variable {d : ℕ} [NeZero d]

/-- The negative Fourier frequency, as an additive character. -/
def frequency (k : ZMod d) : AddChar (ZMod d) ℂ :=
  ZMod.stdAddChar.mulShift (-k)

def coefficient (χ : DirichletCharacter ℂ d) (k : ZMod d) : ℂ :=
  (ZMod.dft (fun x ↦ χ x) k) / (d : ℂ)

def twistValue (t : ℝ) (n : ℕ) : ℂ := ((Phase.twist t) n : ℂ)

def twistedCharacter (χ : DirichletCharacter ℂ d) (t : ℝ) :
    OrdinaryV89.ArithmeticSequence :=
  fun n ↦ χ (n : ZMod d) * twistValue t n

/-- The interval Fourier average uses the same frequency as the periodic coefficient. -/
def localCoefficient (b : OrdinaryV89.ArithmeticSequence) (k : ZMod d) (n m : ℕ) : ℂ :=
  (∑ j ∈ Finset.range m, b (n + j) * frequency k ((n + j : ℕ) : ZMod d)) / (m : ℂ)

def twistVariation : Prop :=
  ∀ (t : ℝ) (n m j : ℕ), 0 < n → j < m →
    ‖twistValue t (n + j) / twistValue t n - 1‖ ≤ |t| * ((m : ℝ) / n)

def periodicCoefficientExists : Prop :=
  ∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d), ∃ k, coefficient χ k ≠ 0

def localCoefficientEstimate : Prop :=
  ∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (k : ZMod d)
    (t : ℝ) (n m : ℕ), 0 < n → 0 < m →
    |‖localCoefficient (twistedCharacter χ t) k n m‖ - ‖coefficient χ k‖| ≤
      2 * (d : ℝ) / m + |t| * ((m : ℝ) / n)

def fourierBoundByU2 : Prop :=
  ∀ {d : ℕ} [NeZero d] (b : OrdinaryV89.ArithmeticSequence) (k : ZMod d)
    (n m : ℕ), 0 < n → 0 < m →
    ‖localCoefficient b k n m‖ ≤ (8 + (d : ℝ)) * OrdinaryV89.A 2 m b n

def localU2LowerBound : Prop :=
  ∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ),
    ∃ c > (0 : ℝ), ∀ n m : ℕ → ℕ,
      (∀ i, 0 < n i) → (∀ i, 0 < m i) →
      Tendsto m atTop atTop →
      Tendsto (fun i ↦ (m i : ℝ) / n i) atTop (𝓝 0) →
      ∀ᶠ i in atTop, c ≤ OrdinaryV89.A 2 (m i) (twistedCharacter χ t) (n i)

def rotation (x : ZMod d) : ZMod d := x + 1

def periodicWitness : Prop :=
  ∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d),
    IsCompact (Set.univ : Set (ZMod d)) ∧
    Continuous (rotation (d := d)) ∧
    Continuous (fun x : ZMod d ↦ star (χ x)) ∧
    (∀ n : ℕ, star (χ ((rotation (d := d))^[n] 0)) = star (χ (n : ZMod d))) ∧
    Function.Periodic (fun n : ℕ ↦ star (χ (n : ZMod d))) d ∧
    @Dynamics.coverEntropy (ZMod d) ⊥ (rotation (d := d)) Set.univ = 0

end

end ShiftLimits.LocalCharacterSpec
