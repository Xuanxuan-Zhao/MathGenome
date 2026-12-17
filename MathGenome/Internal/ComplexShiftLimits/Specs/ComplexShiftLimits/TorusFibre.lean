import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeBases
import Mathlib.LinearAlgebra.FreeModule.Int
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

namespace ComplexShiftLimits.TorusFibreSpec

open LatticeSpec NoiseSpec

noncomputable section

/-- The finite subgroup of the circle with the indicated positive order. -/
def circleRoots (r : ℕ+) : Subgroup Circle :=
  (powMonoidHom (r : ℕ) : Circle →* Circle).ker

abbrev circleRootsType := type_of% circleRoots

/-- Normalized Haar measure on the closed kernel of the ordered projection. -/
def kernelHaar {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) : Measure (torusKernel b) := by
  have hc : Continuous (torusProjection b) := by
    apply continuous_pi
    intro i
    change Continuous fun z : Torus s => ∏ j, z j ^ (b i : ExponentVector s) j
    exact continuous_finsetProd _ fun j _ =>
      (continuous_apply j).zpow _
  have hclosed : IsClosed (torusKernel b : Set (Torus s)) :=
    isClosed_singleton.preimage hc
  letI : CompactSpace (torusKernel b) := isCompact_iff_compactSpace.mp hclosed.isCompact
  exact Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts (torusKernel b))

abbrev kernelHaarType := type_of% @kernelHaar

/-- Change the ambient and row coordinates by the characters of integer bases.
In these coordinates the projection takes the first m powers and forgets
the remaining coordinates. Its section takes the principal roots and sets
the unused coordinates to one. -/
def torusProjectionDiagonal : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L),
    ∃ (h : m ≤ s) (r : Fin m → ℕ+)
      (c : Basis (Fin s) ℤ (ExponentVector s))
      (a : Basis (Fin m) ℤ (ExponentVector m))
      (E : Torus s ≃ₜ* Torus s) (D : Torus m ≃ₜ* Torus m)
      (sectionMap : Torus m → Torus s),
      (∀ i, latticeRowMap b (a i) = (r i : ℤ) • c (Fin.castLE h i)) ∧
      (∀ z j, E z j = torusCharacter (c j) z) ∧
      (∀ y i, D y i = torusCharacter (a i) y) ∧
      (∀ z i, D (torusProjection b z) i = (E z (Fin.castLE h i)) ^ (r i : ℕ)) ∧
      (∀ y i, E (sectionMap y) (Fin.castLE h i) =
        ShiftLimits.LiftingSpec.rootSection (r i) (D y i)) ∧
      (∀ y (j : Fin s), m ≤ j.val → E (sectionMap y) j = 1) ∧
      Measurable sectionMap ∧ Function.RightInverse sectionMap (torusProjection b)

def torusProjectionSurjective : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L),
    Function.Surjective (torusProjection b)

/-- The compact kernel is a product of the indicated root groups and a free
torus. The pivots also compute the additive index, with zero denoting infinite
index. -/
def torusKernelProduct : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L),
    ∃ (h : m ≤ s) (r : Fin m → ℕ+)
      (c : Basis (Fin s) ℤ (ExponentVector s))
      (F : torusKernel b ≃ₜ* ((∀ i : Fin m, circleRoots (r i)) × Torus (s - m))),
      (∀ z i, (F z).1 i = torusCharacter (c (Fin.castLE h i)) z.val) ∧
      (∀ z j, (F z).2 j =
        torusCharacter (c (Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd m j))) z.val) ∧
      L.toAddSubgroup.index = if m = s then ∏ i, (r i : ℕ) else 0

def kernelHaarProbability : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L),
    (kernelHaar b).IsHaarMeasure ∧ IsProbabilityMeasure (kernelHaar b)

def kernelHaarNonatomic : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L),
    m < s → NullSingletonClass (kernelHaar b)

def kernelHaarUniform : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L),
    m = s → ∃ e : Fin L.toAddSubgroup.index ≃ torusKernel b,
      kernelHaar b = (L.toAddSubgroup.index : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (e j)

def torusKernelAnnihilator : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L)
    (v : ExponentVector s),
    (∀ z ∈ torusKernel b, torusCharacter v z = 1) ↔ v ∈ L

def torusStabilizerAnnihilator : Prop :=
  ∀ {s : ℕ} (ρ : ProbabilityMeasure (Torus s)),
    torusStabilizer ρ = {z | ∀ v ∈ Submodule.span ℤ {v | torusFourierMoment ρ v ≠ 0},
      torusCharacter v z = 1}

def torusStabilizerTrivial : Prop :=
  ∀ {s : ℕ} (ρ : ProbabilityMeasure (Torus s)),
    torusStabilizer ρ = {1} ↔ Submodule.span ℤ {v | torusFourierMoment ρ v ≠ 0} = ⊤

end
end ComplexShiftLimits.TorusFibreSpec
