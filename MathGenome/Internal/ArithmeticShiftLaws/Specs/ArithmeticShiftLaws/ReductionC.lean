import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AffineGroups
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseTransfer

namespace ArithmeticShiftLaws.ReductionCSpec

open CoreSpec ShiftLawSpec PhaseClassSpec FixedProblemSpec ConditionalLawSpec ResidueSpecs
set_option synthInstance.maxSize 1024


/-- The ordinary conditional product assertion for single tight linear observations. -/
def OrdinaryProduct.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
  ∀ (r : ℕ) (N : ℕ → ℕ+) (hN : IsCutoffSequence (fun j => (N j : ℕ)))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
    IsTight _ hN (fun j => observe V (L j)) →
  ∀ (fallback : Fin r → ℂ) (μ : ProcessLaw (Fin r → ℂ)),
    IsOrdinaryShiftLimit fallback (fun j => observe V (L j)) N μ →
    hasConditionalProductValue.{0, 0} μ

/-- Joint limits of a countably indexed family of rows and selected divisibility lifts. -/
def LiftedProduct.{u} : Prop :=
  ∀ {A : ℕ → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
    [∀ i, FiniteDimensional ℂ (A i)]
    (V : (i : ℕ) → ℕ → A i), (∀ i, IsMultiplicative (V i)) →
  ∀ (r : ℕ → ℕ) (N : ℕ → ℕ+) (hN : IsCutoffSequence (fun j => (N j : ℕ)))
    (L : (i : ℕ) → ℕ → A i →ₗ[ℂ] (Fin (r i) → ℂ)),
    (∀ i, IsTight _ hN (fun j => observe (V i) (L i j))) →
  ∀ (d : ℕ → ℕ+ → ℕ+) (fallback : (i : ℕ) → ℕ+ → Fin (r i) → ℂ)
    (μ : ProcessLaw ((i : ℕ) → ℕ+ → Fin (r i) → ℂ)),
    IsOrdinaryShiftLimit fallback
      (fun j n i a => divisibilityLift (d i a) (observe (V i) (L i j)) n) N μ →
    hasConditionalProductValue.{0, 0} μ

/-- The same joint assertion with the compatible residues and rescaled position
of the common sample included in the process. -/
def MarkedLiftedProduct.{u} : Prop :=
  ∀ {A : ℕ → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
    [∀ i, FiniteDimensional ℂ (A i)]
    (V : (i : ℕ) → ℕ → A i), (∀ i, IsMultiplicative (V i)) →
  ∀ (r : ℕ → ℕ) (N : ℕ → ℕ+) (hN : IsCutoffSequence (fun j => (N j : ℕ)))
    (L : (i : ℕ) → ℕ → A i →ₗ[ℂ] (Fin (r i) → ℂ)),
    (∀ i, IsTight _ hN (fun j => observe (V i) (L i j))) →
  ∀ (d : ℕ → ℕ+ → ℕ+) (fallback : (i : ℕ) → ℕ+ → Fin (r i) → ℂ)
    (μ : ProcessLaw (profiniteIntValue × ℝ × ((i : ℕ) → ℕ+ → Fin (r i) → ℂ))),
    IsExpandedMarkedShiftLimit fallback
      (fun j n i a => divisibilityLift (d i a) (observe (V i) (L i j)) n) N μ →
    hasConditionalProductValue.{0, 0} μ

/-- Theorem C, ordinary form. -/
def ordinaryStatement.{u} : Prop :=
  fixedPhaseProductValue ↔ OrdinaryProduct.{u}

/-- Theorem C, joint form with arbitrary fixed divisibility lifts. -/
def liftedStatement.{u} : Prop :=
  fixedPhaseProductValue ↔ LiftedProduct.{u}

/-- Theorem C, joint form with lifts and both marks. -/
def markedStatement.{u} : Prop :=
  fixedPhaseProductValue ↔ MarkedLiftedProduct.{u}

/-- The affine conclusion uses rational position groups and the observed
Pinsker factor. The intercept identity also handles signed offsets. -/
def affineStatement.{u} : Prop :=
  AffineGroupsSpec.affineGroupsStatement.{u} ∧ AffineGroupsSpec.translateAffineStatement

end ArithmeticShiftLaws.ReductionCSpec
