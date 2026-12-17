import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FilterTransfer
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AffineGroups

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.FiltersSpec

open CoreSpec ShiftLawSpec AffineGroupsSpec GroupDescentSpecs

/-- The finite list of convolved inputs, read with a common centre and fixed lifts. -/
noncomputable def affineFilteredRow {l : ℕ} (H f : Fin l → ℕ → ℂ)
    (ab : Fin l → AffineForm) (m : Fin l → ℕ+) (a : Fin l → ℂ) (n : ℕ) (i : Fin l) : ℂ :=
  affineReading (a i) (dirichletConvolution (H i) (f i)) (ab i) (m i) n

/-- The unconditional implication in Corollary 11.3, for a fixed input. -/
def filtersStatement : Prop :=
  FilterTransferSpec.fixedFilterTransferStatement

/-- Under (P), a finite list of fixed inputs in the algebraic class can be
filtered simultaneously. The recovered kernel generates the observed Pinsker
field, and the conditionally independent groups are the rational positions. -/
def affineFiltersStatement.{u} : Prop :=
  FixedProblemSpec.fixedPhaseProductValue →
  ∀ (l : ℕ) {A : Fin l → Type u}
    [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)] [∀ i, FiniteDimensional ℂ (A i)]
    (V : (i : Fin l) → ℕ → A i), (∀ i, IsMultiplicative (V i)) →
  ∀ (L : (i : Fin l) → A i →ₗ[ℂ] ℂ) (C : Fin l → ℝ),
    (∀ i, FilterTailsSpec.AbsolutePrefixMeanBound (fun n => L i (V i n)) (C i)) →
  ∀ (H : Fin l → ℕ → ℂ), (∀ i, Summable (fun d : ℕ => ‖H i d‖ / (d : ℝ))) →
  ∀ (ab : Fin l → AffineForm) (m : Fin l → ℕ+) (a : Fin l → ℂ)
    (N : ℕ → ℕ+) (ν : ProcessLaw (Fin l → ℂ)),
    IsOrdinaryShiftLimit a (fun _ => affineFilteredRow H (fun i n => L i (V i n)) ab m a) N ν →
    ∃ k : Path (Fin l → ℂ) → Path (ProbabilityMeasure (Fin l → ℂ)),
      KernelRecoverySpecs.RecoveredKernel ν k ∧
        GroupProduct ν (groupProjection (fraction ∘ ab)) k ∧
        ConditionalLawSpec.hasConditionalProductValue.{0,0} ν

/-- The ordinary, simultaneous specialization under (P). A coordinate may use
lift one, and repeated inputs allow several kernels and lifts of the same input. -/
def ordinaryFiltersStatement.{u} : Prop :=
  FixedProblemSpec.fixedPhaseProductValue →
  ∀ (l : ℕ) {A : Fin l → Type u}
    [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)] [∀ i, FiniteDimensional ℂ (A i)]
    (V : (i : Fin l) → ℕ → A i), (∀ i, IsMultiplicative (V i)) →
  ∀ (L : (i : Fin l) → A i →ₗ[ℂ] ℂ) (C : Fin l → ℝ),
    (∀ i, FilterTailsSpec.AbsolutePrefixMeanBound (fun n => L i (V i n)) (C i)) →
  ∀ (H : Fin l → ℕ → ℂ), (∀ i, Summable (fun d : ℕ => ‖H i d‖ / (d : ℝ))) →
  ∀ (m : Fin l → ℕ+) (a : Fin l → ℂ) (N : ℕ → ℕ+) (ν : ProcessLaw (Fin l → ℂ)),
    IsOrdinaryShiftLimit a (fun _ => FilterTransferSpec.filteredRow m H (fun i n => L i (V i n))) N ν →
    ConditionalLawSpec.hasConditionalProductValue.{0,0} ν

end ArithmeticShiftLaws.FiltersSpec
