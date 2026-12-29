import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! AN-15, Chapter 4. Time is real, including for complex state spaces.
Use real finite-dimensional instances for products and restricted scalars.
The interval and radius positivity hypotheses belong to the estimates. -/

namespace JointExpansions.AN15.ODE

open Set
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative is supplied explicitly, with one-sided conditions at the ends. -/
def C1OnInterval [FiniteDimensional ℝ E] (a b : ℝ) (v dv : ℝ → E) : Prop :=
  ContinuousOn dv (Icc a b) ∧ ∀ t ∈ Icc a b, HasDerivWithinAt v (dv t) (Icc a b) t

/-- The initial time may be any point of the closed interval. -/
def SolvesIVP [FiniteDimensional ℝ E] (a b t₀ : ℝ) (F : ℝ → E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  t₀ ∈ Icc a b ∧ x t₀ = x₀ ∧ C1OnInterval a b x (fun t => F t (x t))

def closedTube [FiniteDimensional ℝ E] (T ρ : ℝ) (v : ℝ → E) : Set (ℝ × E) :=
  {p | p.1 ∈ Icc 0 T ∧ ‖p.2 - v p.1‖ ≤ ρ}

def residual [FiniteDimensional ℝ E] (F : ℝ → E → E) (v dv : ℝ → E) (t : ℝ) : E :=
  dv t - F t (v t)

def initialError [FiniteDimensional ℝ E] (x₀ : E) (v : ℝ → E) : ℝ := ‖x₀ - v 0‖

/-- A single bound on the whole interval, expressed without taking a supremum. -/
def uniformErrorLE [FiniteDimensional ℝ E] (a b : ℝ) (x v : ℝ → E) (δ : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ‖x t - v t‖ ≤ δ

/-- Use the maximum of the two uniform norms for the C¹ error. -/
def c1ErrorLE [FiniteDimensional ℝ E] (a b : ℝ) (x dx v dv : ℝ → E) (δ : ℝ) : Prop :=
  C1OnInterval a b x dx ∧ C1OnInterval a b v dv ∧
    uniformErrorLE a b x v δ ∧ uniformErrorLE a b dx dv δ

def C1OnIntervalType :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ℝ → ℝ → (ℝ → E) → (ℝ → E) → Prop

def SolvesIVPType :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ℝ → ℝ → ℝ → (ℝ → E → E) → E → (ℝ → E) → Prop

def closedTubeType :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ℝ → ℝ → (ℝ → E) → Set (ℝ × E)

def residualType :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    (ℝ → E → E) → (ℝ → E) → (ℝ → E) → ℝ → E

def initialErrorType :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    E → (ℝ → E) → ℝ

def uniformErrorLEType :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ℝ → ℝ → (ℝ → E) → (ℝ → E) → ℝ → Prop

def c1ErrorLEType :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ℝ → ℝ → (ℝ → E) → (ℝ → E) → (ℝ → E) → (ℝ → E) → ℝ → Prop

end JointExpansions.AN15.ODE
