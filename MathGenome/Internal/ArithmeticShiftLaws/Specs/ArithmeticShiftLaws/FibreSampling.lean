import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TorusFibre
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeKernel
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

namespace ArithmeticShiftLaws.FibreSamplingSpec

open ComplexShiftLimits.LatticeSpec ComplexShiftLimits.NoiseSpec
open ComplexShiftLimits.LatticeKernelSpec ComplexShiftLimits.TorusFibreSpec

noncomputable section

def compactHaar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] : Measure G :=
  Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts G)

/-- Uniform law on the group of roots of unity. -/
def rootHaar (r : ℕ+) : Measure (circleRoots r) := by
  have hc : IsClosed (circleRoots r : Set Circle) :=
    isClosed_singleton.preimage (continuous_id.pow (r : ℕ))
  letI : CompactSpace (circleRoots r) := isCompact_iff_compactSpace.mp hc.isCompact
  exact compactHaar

/-- Independent roots of unity and independent Haar circles in the free coordinates. -/
def diagonalTagLaw {s m : ℕ} (r : Fin m → ℕ+) :
    Measure ((∀ i, circleRoots (r i)) × Torus (s - m)) :=
  (Measure.pi fun i => rootHaar (r i)).prod (Measure.pi fun _ => compactHaar (G := Circle))

def uniformRootsStatement : Prop :=
  ∀ (r : ℕ+) (w : Circle),
    ∃ e : Fin (r : ℕ) ≃ {z : Circle // z ^ (r : ℕ) = w},
      (rootHaar r).map (fun z : circleRoots r => ShiftLimits.LiftingSpec.rootSection r w * (z : Circle)) =
        (↑(r : ℕ) : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (e j : Circle)

def measurableSectionStatement : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L),
    Function.Surjective (torusProjection b) ∧ IsMeasurableTorusSection b (torusSection b)

/-- The diagonal product construction is the translated Haar fibre law. The
    prefix coordinates select roots of the transformed target and the tail
    coordinates are unchanged free circles. -/
def productFibreSamplingStatement : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L),
    ∃ (h : m ≤ s) (r : Fin m → ℕ+)
      (c : Basis (Fin s) ℤ (ExponentVector s))
      (a : Basis (Fin m) ℤ (ExponentVector m))
      (E : Torus s ≃ₜ* Torus s) (D : Torus m ≃ₜ* Torus m)
      (σ : Torus m → Torus s) (hσ : Measurable σ)
      (F : torusKernel b ≃ₜ* ((∀ i, circleRoots (r i)) × Torus (s - m))),
      Function.RightInverse σ (torusProjection b) ∧
      (∀ z j, E z j = torusCharacter (c j) z) ∧
      (∀ y i, D y i = torusCharacter (a i) y) ∧
      (∀ z i, D (torusProjection b z) i = (E z (Fin.castLE h i)) ^ (r i : ℕ)) ∧
      let draw := fun (y : Torus m) p => σ y * ((F.symm p : torusKernel b) : Torus s)
      (∀ y p i, E (draw y p) (Fin.castLE h i) =
        ShiftLimits.LiftingSpec.rootSection (r i) (D y i) * (p.1 i : Circle)) ∧
      (∀ y p j, E (draw y p) (Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd m j)) = p.2 j) ∧
      (∀ y, torusFibreKernel b y = torusFibreKernelWithSection b σ hσ y ∧
        torusFibreKernel b y = (diagonalTagLaw (s := s) r).map (draw y))

def fibreSupportStatement : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L) (y : Torus m),
    IsProbabilityMeasure (torusFibreKernel b y) ∧
    ∀ᵐ z ∂torusFibreKernel b y, torusProjection b z = y

def fibreCharacterStatement : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L) (y : Torus m),
    (∀ u : ExponentVector m,
      (∫ z, (torusCharacter (latticeRowMap b u) z : ℂ) ∂torusFibreKernel b y) =
        (torusCharacter u y : ℂ)) ∧
    (∀ v : ExponentVector s, v ∉ L →
      (∫ z, (torusCharacter v z : ℂ) ∂torusFibreKernel b y) = 0)

end

end ArithmeticShiftLaws.FibreSamplingSpec
