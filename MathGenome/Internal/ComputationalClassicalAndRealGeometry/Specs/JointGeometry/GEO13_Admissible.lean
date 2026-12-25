import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Admissible sequences and Hilbert products

The source numbers entries starting at one. Coordinate `k` in a list or a
finitely supported function below corresponds to entry `k + 1` of the source.
-/

namespace Specs.JointGeometry.GEO13

open scoped BigOperators

abbrev PaddedEntryType := List ℕ → ℕ → ℕ

/-- Read the index of a list of square indices with zero padding on the right. -/
def paddedEntry : PaddedEntryType := fun i k => i.getD k 0

abbrev IsAdmissibleType := List ℕ → Prop

/-- All genuine entries are positive, and each entry is at least twice the next. -/
def isAdmissible : IsAdmissibleType := fun i =>
  (∀ x ∈ i, 0 < x) ∧ ∀ k : ℕ, 2 * paddedEntry i (k + 1) ≤ paddedEntry i k

abbrev AdmissibleSequenceType := Type

/-- The empty list is included among the admissible sequences. -/
abbrev AdmissibleSequence : AdmissibleSequenceType :=
  {i : List ℕ // isAdmissible i}

abbrev WeightType := AdmissibleSequence → ℕ

def weight : WeightType := fun i => i.val.sum

abbrev ExcessType := AdmissibleSequence → ℕ

/-- Admissibility ensures that the tail sum is at most the first entry. -/
def excess : ExcessType := fun i => paddedEntry i.val 0 - i.val.tail.sum

abbrev DifferencesType := AdmissibleSequence → (ℕ →₀ ℕ)

/-- The padded differences `a_{k+1} = i_{k+1} - 2 i_{k+2}`. -/
noncomputable def differences : DifferencesType := fun i =>
  Finsupp.onFinset (Finset.range i.val.length)
    (fun k => paddedEntry i.val k - 2 * paddedEntry i.val (k + 1)) (by
      intro k hk
      apply Finset.mem_range.mpr
      by_contra! h
      have hz : paddedEntry i.val k = 0 := by
        simp [paddedEntry, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
      exact hk (by simp [hz]))

abbrev PartitionType := ℕ → Type

/-- A multiset of positive parts with sum equal to the specified degree. -/
abbrev Partition : PartitionType := Nat.Partition

abbrev RestrictedPartitionType := Set ℕ → ℕ → Type

/-- Partitions whose parts all lie in a specified set of degrees. -/
abbrev RestrictedPartition : RestrictedPartitionType := fun allowed d =>
  {p : Partition d // ∀ i ∈ p.parts, i ∈ allowed}

abbrev SteenrodPartType := ℕ → ℕ

/-- The part (2^j - 1) at zero-based index `j - 1`. -/
def steenrodPart : SteenrodPartType := fun k => 2 ^ (k + 1) - 1

abbrev SteenrodPartsType := Set ℕ

def steenrodParts : SteenrodPartsType := Set.range steenrodPart

abbrev BordismPartsType := Set ℕ

/-- The positive degrees remaining after removal of the Steenrod degrees. -/
def bordismParts : BordismPartsType := {i | 0 < i ∧ i ∉ steenrodParts}

abbrev GeometricFactorType := ℕ → PowerSeries ℤ

/-- The factor `(1 - X^i)⁻¹` for a positive part `i`. -/
noncomputable def geometricFactor : GeometricFactorType := fun i =>
  PowerSeries.invOfUnit (1 - PowerSeries.X ^ i) 1

abbrev HilbertPartialProductType := Set ℕ → ℕ → PowerSeries ℤ

/-- The finite product over allowed positive degrees at most the cutoff. -/
noncomputable def hilbertPartialProduct : HilbertPartialProductType := fun allowed cutoff => by
  classical
  exact ∏ i ∈ (Finset.Icc 1 cutoff).filter (· ∈ allowed), geometricFactor i

abbrev HilbertProductType := Set ℕ → PowerSeries ℤ

/-- The infinite product, taken degree by degree in the formal series ring. -/
noncomputable def hilbertProduct : HilbertProductType := fun allowed =>
  PowerSeries.mk fun d => PowerSeries.coeff d (hilbertPartialProduct allowed d)

/-- Every sufficiently large finite product computes the same coefficient. -/
def CoeffHilbertProduct : Prop :=
  ∀ (allowed : Set ℕ) (d cutoff : ℕ), d ≤ cutoff →
    PowerSeries.coeff d (hilbertProduct allowed) =
      PowerSeries.coeff d (hilbertPartialProduct allowed cutoff)

end Specs.JointGeometry.GEO13
