import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ComponentFrequencies
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Inadmissible
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RestrictedPhases

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.RestrictedExclusionSpec

open CharacterDataSpec ComponentFrequencySpec InadmissibleSpec
open ComplexShiftLimits.LatticeSpec (ExponentVector)

noncomputable section

/-- The site tuple after passing to the completely multiplicative phase rows. -/
def augmentedRow {s : ℕ} {I : Type*} (v : Fin s → CoreSpec.CompletePhase)
    (t : ℕ → Fin s → ℝ) (l : ℕ → I → CoreSpec.CompletePhase)
    (j : ℕ) : Fin s ⊕ I → CoreSpec.CompletePhase :=
  Sum.elim (removeComponentFrequencies v t j) (l j)

/-- A bounded restricted factor can be removed from any comparison, uniformly
at the original cutoffs. -/
def restrictedComparisonRemovalStatement : Prop :=
  ∀ (N : ℕ → ℕ+) (f l : ℕ → CoreSpec.CompletePhase),
    RestrictedPhasesSpec.IsRestrictedPhaseRow (fun j => (N j : ℕ)) (fun j n => l j n) →
    ∀ C : ℕ, ∃ D : ℕ, 1 ≤ D ∧ ∀ j,
      ComparisonSucceeds (N j) (f j * l j) C → ComparisonSucceeds (N j) (f j) D

set_option synthInstance.maxSize 256 in
/-- The off-lattice mixed moments vanish in every joint limit. The second
conclusion permits any position interval and any bounded Borel test of a
finite list of rotation readings, jointly with a residue weight. -/
def restrictedConditionalMomentStatement : Prop :=
  ∀ {s : ℕ} {I J : Type*} [Countable I] [Countable J] (N : ℕ → ℕ+)
    (v : Fin s → CoreSpec.CompletePhase) (t : ℕ → Fin s → ℝ)
    (Γ : Submodule ℤ (ExponentVector s)) (l : ℕ → I → CoreSpec.CompletePhase)
    (r : ℕ → J → ℝ) (μ : ProbabilityMeasure (JointPoint (Fin s ⊕ I) J)),
    (APhaseEstimatesSpec.PhaseInverseEstimate ∨ Γ = ⊤) →
    (∀ a : CharacterExponent (Fin s), Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin s) a ∉ Γ →
      ∀ C : ℕ, ∀ᶠ j in atTop,
        ¬ ComparisonSucceeds (N j) (characterMonomial (removeComponentFrequencies v t j) a) C) →
    (∀ i, RestrictedPhasesSpec.IsRestrictedPhaseRow (fun j => (N j : ℕ))
      (fun j n => l j i n)) →
    BackgroundSpec.HasPolynomialFrequencyGrowth N r →
    ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
        (jointRow (augmentedRow v t l j) (r j)) (N j)) μ →
    ∀ (k : ℕ) (h : Fin k → ℤ) (a : Fin k → CharacterExponent (Fin s ⊕ I)),
      Function.Injective h →
      (∃ i, Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin s)
        (Finsupp.sumFinsuppEquivProdFinsupp (a i)).1 ∉ Γ) →
      let P : Measure (JointPoint (Fin s ⊕ I) J) := μ
      let B := ComplexShiftLimits.EntropySpec.completedField P
        (MeasurableSpace.comap (@background (Fin s ⊕ I) J) inferInstance)
      (P.completion[moment (J := J) h a | B] =ᵐ[P.completion] 0) ∧
      ∀ (q : ℕ+) (ψ : ZMod (q : ℕ) → ℂ) (A : Set ℝ), MeasurableSet A →
        ∀ (m : ℕ) (coords : Fin m → ℤ × J) (g : (Fin m → Circle) → ℂ),
          Measurable g → (∃ K : ℝ, ∀ z, ‖g z‖ ≤ K) →
          ∫ x, A.indicator (fun _ => (1 : ℂ)) x.2.1 *
            ψ (ResidueSpecs.residueValue (q : ℕ) x.1) *
            g (fun i => (x.2.2 (coords i).1).2 (coords i).2) *
            moment (J := J) h a x ∂P = 0

end

end ArithmeticShiftLaws.RestrictedExclusionSpec
