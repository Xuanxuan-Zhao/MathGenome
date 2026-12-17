import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalFactors
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Group.Quotient

namespace ArithmeticShiftLaws.OrbitCoordinatesSpec

open scoped BigOperators

/-- The real and angular coordinates, with angles measured in radians. -/
abbrev GStar (a b : ℕ) :=
  (Fin a → ℝ) × (Fin b → AddCircle (2 * Real.pi))

/-- The covering map that reduces the angular coordinates modulo one revolution. -/
noncomputable def reduce {a b : ℕ} (x : (Fin a → ℝ) × (Fin b → ℝ)) : GStar a b :=
  (x.1, fun i => (x.2 i : AddCircle (2 * Real.pi)))

/-- Use the principal argument in `(-π, π]` in each angular coordinate. -/
noncomputable def principalLift {a b : ℕ} (x : GStar a b) :
    (Fin a → ℝ) × (Fin b → ℝ) :=
  (x.1, fun i => Complex.arg (AddCircle.homeomorphCircle' (x.2 i) : ℂ))

/-- Euclidean length of the principal lift. -/
noncomputable def size {a b : ℕ} (x : GStar a b) : ℝ :=
  Real.sqrt ((∑ i, (principalLift x).1 i ^ 2) + ∑ j, (principalLift x).2 j ^ 2)

def principalLiftLaws : Prop :=
  ∀ (a b : ℕ), Measurable (principalLift (a := a) (b := b)) ∧
    Function.RightInverse principalLift (reduce (a := a) (b := b)) ∧
    ∀ (x : GStar a b) (i : Fin b), (principalLift x).2 i ∈ Set.Ioc (-Real.pi) Real.pi

/-- The image `[A]` of a unit in the chosen additive quotient coordinates. -/
def unitClass {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ}
    {a b : ℕ} (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : Dˣ) : GStar a b :=
  (e (QuotientGroup.mk A)).toAdd

def quotientCoordinates : Prop :=
  ∀ (D : Type*) [CommRing D] [Algebra ℂ D] [FiniteDimensional ℂ D]
    [TopologicalSpace D] [IsModuleTopology ℂ D],
    0 < Module.finrank ℂ D → ∀ (K : Subgroup Dˣ), IsCompact (K : Set Dˣ) →
    letI : MeasurableSpace Dˣ := borel Dˣ
    ∃ (a b : ℕ) (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b))
      (representative : GStar a b → Dˣ),
      Measurable representative ∧ Function.RightInverse representative (unitClass e)

/-- Types of the coordinate definitions for independent declaration checking. -/
def GStarType := ℕ → ℕ → Type

def reduceType :=
  ∀ {a b : ℕ}, (Fin a → ℝ) × (Fin b → ℝ) → GStar a b

def principalLiftType :=
  ∀ {a b : ℕ}, GStar a b → (Fin a → ℝ) × (Fin b → ℝ)

def sizeType := ∀ {a b : ℕ}, GStar a b → ℝ

def unitClassType :=
  ∀ {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ}
    {a b : ℕ}, (Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) → Dˣ → GStar a b

end ArithmeticShiftLaws.OrbitCoordinatesSpec
