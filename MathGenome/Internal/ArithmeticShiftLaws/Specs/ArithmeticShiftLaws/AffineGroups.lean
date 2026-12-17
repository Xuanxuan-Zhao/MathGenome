import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FixedProblem
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GroupDescent
import Mathlib.Analysis.Normed.Group.Constructions

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.AffineGroupsSpec

open CoreSpec ShiftLawSpec PhaseClassSpec GroupDescentSpecs


/-- The fractional part of a normalized affine form. The integer part is supplied
by the process time index. -/
def fraction (ab : AffineForm) : ℚ :=
  rationalPosition 0 ab

/-- Theorem 11.2. Each selected coordinate has its own fixed algebra, map,
affine form and divisor. All coordinates use the same uniform centre. -/
def affineGroupsStatement.{u} : Prop :=
  FixedProblemSpec.fixedPhaseProductValue →
  ∀ {ι : Type} [Countable ι] {A : ι → Type u}
    [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)] [∀ i, FiniteDimensional ℂ (A i)]
    (V : (i : ι) → ℕ → A i), (∀ i, IsMultiplicative (V i)) →
  ∀ (r : ι → ℕ) (N : ℕ → ℕ+)
    (hN : IsCutoffSequence (fun t => (N t : ℕ)))
    (L : (i : ι) → ℕ → A i →ₗ[ℂ] (Fin (r i) → ℂ)),
    (∀ i, IsTight _ hN (fun t => observe (V i) (L i t))) →
  ∀ (ab : ι → AffineForm) (d : ι → ℕ+) (fallback : (i : ι) → Fin (r i) → ℂ)
    (ν : ProcessLaw ((i : ι) → Fin (r i) → ℂ)),
    IsPrefixLimit N (fun t => ShiftLimits.ProcessSpec.empiricalLaw
      (fun z i => affineReading (fallback i) (observe (V i) (L i t)) (ab i) (d i) z) (N t)) ν →
    ∃ k : Path ((i : ι) → Fin (r i) → ℂ) →
        Path (ProbabilityMeasure ((i : ι) → Fin (r i) → ℂ)),
      KernelRecoverySpecs.RecoveredKernel ν k ∧
        GroupProduct ν (groupProjection (fraction ∘ ab)) k

/-- Euclidean division of an arbitrary signed intercept turns it into a
normalized intercept and an integer translation, with the same reading and
the same rational position. -/
def translateAffineStatement : Prop :=
  ∀ (a : ℕ+) (b : ℤ), ∃ (m : ℤ) (ab : AffineForm), ab.1 = a ∧
    (∀ z : ℤ, affineArgument ab (z + m) = (a : ℕ) * z + b) ∧
    (∀ j : ℤ, rationalPosition (j + m) ab = (j : ℚ) + (b : ℚ) / (a : ℕ)) ∧
    ∀ {E : Type} [Zero E] (fallback : E) (F : ℕ → E) (d : ℕ+) (z : ℤ),
      affineReading fallback F ab d (z + m) =
        signedExtension fallback (divisibilityLift d F) ((a : ℕ) * z + b)

/-- Equal rational positions are exactly equal time indices and equal fractions. -/
def rationalPositionEqStatement : Prop :=
  ∀ (j k : ℤ) (a b : AffineForm),
    rationalPosition j a = rationalPosition k b ↔ j = k ∧ fraction a = fraction b

/-- The positions of the three readings in the sliding-window example. -/
def affinePositionsExamplesStatement : Prop :=
  let a : AffineForm := ⟨1, 0⟩
  let b : AffineForm := ⟨2, 0⟩
  ∀ (j : ℤ),
    rationalPosition j a = rationalPosition j b ∧
    rationalPosition j a ≠ rationalPosition (j + 1) a ∧
    ∀ {E : Type} [Zero E] (fallback : E) (F : ℕ → E) (z : ℤ),
      (affineReading fallback F a 1 (z + j),
        affineReading fallback F a 1 (z + (j + 1))).2 =
      (affineReading fallback F a 1 (z + (j + 1)),
        affineReading fallback F a 1 (z + (j + 2))).1

end ArithmeticShiftLaws.AffineGroupsSpec
