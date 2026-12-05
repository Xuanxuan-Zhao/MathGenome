import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.RealHardyDefinitions
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.Balls

/-! The synthesis direction of the real Hardy atomic characterization. -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Hardy.AtomicSynthesis

open RealHardyDefinitions AN06.Geometry

/-- Pointwise maximal domination for the integrable representative of an atom. -/
def AtomGrandDomination : Prop :=
  ∀ (d : ℕ), 0 < d → ∃ C : ℝ≥0,
    ∀ {p : ℝ} {N : ℕ} {r : ℝ≥0∞} {I : Cube d} {a : Euclidean d → ℂ},
      IsAtom p r (cancellationOrder d p) I a →
      ∀ (ha : Integrable a volume) (x : Euclidean d),
        grandMaximal N (ofIntegrable a ha) x ≤ C * Specs.AN06.Maximal.centeredBallMaximal a x

/-- Off a fixed enlargement of the atom cube, cancellation gives the full decay power. -/
def AtomGrandTail : Prop :=
  ∀ {d : ℕ} {p : ℝ} {N : ℕ}, Admissible d p N →
    ∃ (A : ℝ) (C : ℝ≥0), 1 ≤ A ∧
      ∀ {r : ℝ≥0∞} {I : Cube d} {a : Euclidean d → ℂ},
        IsAtom p r (cancellationOrder d p) I a →
        ∀ (ha : Integrable a volume) (x : Euclidean d),
          A * (I.2 : ℝ) ≤ dist x I.1 →
          grandMaximal N (ofIntegrable a ha) x ≤
            (C : ℝ≥0∞) * volume (cubeSet I) ^ (-p⁻¹) *
              ENNReal.ofReal ((I.2 : ℝ) / dist x I.1) ^ (d + cancellationOrder d p + 1)

/-- One constant works for the two types of atom and all supporting cubes. -/
def AtomHardyBound : Prop :=
  ∀ {d : ℕ} {p : ℝ} {N : ℕ}, Admissible d p N →
    ∃ C : ℝ≥0, ∀ {r : ℝ≥0∞} {I : Cube d} {a : Euclidean d → ℂ},
      IsAtom p r (cancellationOrder d p) I a →
      ∀ ha : Integrable a volume, hardyENorm p N (ofIntegrable a ha) ≤ C

/-- The distributional evaluations of all atoms are bounded by one continuous
Schwartz seminorm. The sesquilinear convention evaluates at the conjugate test. -/
def AtomPairingBound : Prop :=
  ∀ {d : ℕ} {p : ℝ}, 0 < d → 0 < p → p ≤ 1 →
    ∃ S : Seminorm ℂ (Schwartz d), Continuous S ∧
      ∀ {r : ℝ≥0∞} {I : Cube d} {a : Euclidean d → ℂ},
        IsAtom p r (cancellationOrder d p) I a →
        ∀ v : Schwartz d, ‖∫ x, v x * a x ∂volume‖ ≤ S v

/-- Every sequence of atoms with summable coefficient powers has a tempered sum. -/
def AtomicSeriesConverges : Prop :=
  ∀ {d : ℕ} {p : ℝ}, 0 < d → 0 < p → p ≤ 1 →
    ∀ {r : ℝ≥0∞} {c : ℕ → ℂ} {a : ℕ → Euclidean d → ℂ},
      (∀ j, ∃ I : Cube d, IsAtom p r (cancellationOrder d p) I (a j)) →
      coefficientPSum p c < ⊤ →
      ∃ f : Tempered d, DistributionalSum c a f

/-- The estimate applies to every representation, so it can be taken through the infimum. -/
def AtomicSeriesHardyBound : Prop :=
  ∀ {d : ℕ} {p : ℝ} {N : ℕ}, Admissible d p N →
    ∃ C : ℝ≥0, ∀ {r : ℝ≥0∞} {c : ℕ → ℂ} {a : ℕ → Euclidean d → ℂ} {f : Tempered d},
      IsAtomicExpansion p r (cancellationOrder d p) c a f →
      hardyENorm p N f ≤ (C : ℝ≥0∞) * coefficientPSum p c ^ p⁻¹

end Specs.FourierAN06.Hardy.AtomicSynthesis
