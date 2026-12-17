import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Group.Quotient

open Filter MeasureTheory Set Topology

namespace ArithmeticShiftLaws.LawOrbitSpec

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [MeasurableSpace S] [BorelSpace S]
  (D : Subalgebra ℂ (S →L[ℂ] S))

/-- The pushforward of the law on the module by an operator in its image algebra. -/
noncomputable def translate (ν : ProbabilityMeasure S) (a : D) : ProbabilityMeasure S :=
  ν.map (a.val : S → S)

/-- The complex span of the algebra translates of the support is the entire module. -/
def Generates (ν : ProbabilityMeasure S) : Prop :=
  Submodule.span ℂ {y | ∃ a : D, ∃ x ∈ (ν : Measure S).support, a.val x = y} = ⊤

abbrev GeneratingLaw := {ν : ProbabilityMeasure S // Generates D ν}

def Commutes : Prop := ∀ a b : D, a * b = b * a

/-- A weakly convergent sequence of translates has bounded operator norms. -/
def boundedOperators : Prop :=
  ∀ (_ : FiniteDimensional ℂ S) (_ : Nontrivial S), Commutes D →
    ∀ ν : ProbabilityMeasure S, Generates D ν →
    ∀ (g : ℕ → Dˣ) (μ : ProbabilityMeasure S),
      Tendsto (fun n ↦ translate D ν (g n : D)) atTop (𝓝 μ) →
      ∃ R : ℝ, ∀ n, ‖(g n : D).val‖ ≤ R

/-- A generating weak limit is represented by the limit of a subsequence in the unit group. -/
def convergentSubsequence : Prop :=
  ∀ (_ : FiniteDimensional ℂ S) (_ : Nontrivial S), Commutes D →
    ∀ ν : ProbabilityMeasure S, Generates D ν →
    ∀ (g : ℕ → Dˣ) (μ : ProbabilityMeasure S), Generates D μ →
      Tendsto (fun n ↦ translate D ν (g n : D)) atTop (𝓝 μ) →
      ∃ (g₀ : Dˣ) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (g ∘ φ) atTop (𝓝 g₀) ∧ translate D ν (g₀ : D) = μ

/-- Each orbit is closed in the subspace of generating laws. -/
def closedOrbit : Prop :=
  ∀ (_ : FiniteDimensional ℂ S) (_ : Nontrivial S), Commutes D →
    ∀ ν : ProbabilityMeasure S, Generates D ν →
      IsClosed {μ : GeneratingLaw D | ∃ g : Dˣ, translate D ν (g : D) = μ.val}

/-- Cosets of the compact stabilizer parametrize the orbit homeomorphically.
The same units stabilize every law in the orbit. -/
def compactStabilizerAndOrbitHomeomorph : Prop :=
  ∀ (_ : FiniteDimensional ℂ S) (_ : Nontrivial S), Commutes D →
    ∀ ν : ProbabilityMeasure S, Generates D ν →
      ∃ K : Subgroup Dˣ, (∀ g : Dˣ, g ∈ K ↔ translate D ν (g : D) = ν) ∧
        IsCompact (K : Set Dˣ) ∧
        (∀ h g : Dˣ, g ∈ K ↔
          translate D (translate D ν (h : D)) (g : D) = translate D ν (h : D)) ∧
        ∃ e : Dˣ ⧸ K ≃ₜ Set.range (fun g : Dˣ ↦ translate D ν (g : D)),
          ∀ g : Dˣ, (e (QuotientGroup.mk g)).val = translate D ν (g : D)

def boundedOperatorsType : Prop :=
  ∀ {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S] [BorelSpace S]
    (D : Subalgebra ℂ (S →L[ℂ] S)), boundedOperators D

def convergentSubsequenceType : Prop :=
  ∀ {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S] [BorelSpace S]
    (D : Subalgebra ℂ (S →L[ℂ] S)), convergentSubsequence D

def closedOrbitType : Prop :=
  ∀ {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S] [BorelSpace S]
    (D : Subalgebra ℂ (S →L[ℂ] S)), closedOrbit D

def compactStabilizerAndOrbitHomeomorphType : Prop :=
  ∀ {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S] [BorelSpace S]
    (D : Subalgebra ℂ (S →L[ℂ] S)), compactStabilizerAndOrbitHomeomorph D

end ArithmeticShiftLaws.LawOrbitSpec
