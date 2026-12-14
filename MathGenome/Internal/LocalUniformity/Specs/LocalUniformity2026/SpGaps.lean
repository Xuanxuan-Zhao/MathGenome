import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpScale
import Mathlib.Order.Filter.AtTopBot.Defs

open Filter

namespace LocalUniformity.SpGapsSpec

abbrev primeBandType := ℝ → Finset ℕ

/-- The complete prime band in the terminal graph, including T and excluding 2T. -/
noncomputable def primeBand : primeBandType := fun T =>
  (LocalUniformity.primesUpTo (2 * T)).filter
    (fun p => T ≤ (p : ℝ) ∧ (p : ℝ) < 2 * T)

abbrev primeCountType := ℝ → ℕ

noncomputable def primeCount : primeCountType := fun T => (primeBand T).card

/-- A directed record (v,w,p,q). The positions can coincide as real numbers
while the vertex labels remain distinct. A finset of records counts each tuple once. -/
abbrev recordType := ℕ → Type

abbrev Record : recordType := fun n => Fin n × Fin n × ℕ × ℕ

abbrev recordUniverseType := (n : ℕ) → ℝ → Finset (Record n)

/-- All tuples of two vertex labels and two prime labels from the full band. -/
noncomputable def recordUniverse : recordUniverseType := fun _ T =>
  Finset.univ ×ˢ (Finset.univ ×ˢ (primeBand T ×ˢ primeBand T))

abbrev gapType := {n : ℕ} → ℝ → (Fin n → ℝ) → Record n → ℝ

/-- The rescaled logarithmic gap in the orientation of Appendix F. -/
noncomputable def gap : gapType := fun N z (v, w, p, q) =>
  N * Real.log (((q : ℝ) * z w) / ((p : ℝ) * z v))

abbrev unitOccupancyType := {n : ℕ} → (Fin n → ℝ) → ℝ → ℕ

/-- Count labels, including multiplicities of equal positions, in a unit interval. -/
noncomputable def unitOccupancy : unitOccupancyType := fun z x =>
  (Finset.univ.filter (fun v => x ≤ z v ∧ z v ≤ x + 1)).card

abbrev retainedListType :=
  {n : ℕ} → ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → Finset (Record n) → Prop

/-- The pointwise geometric bounds for an unselected list. The constant C is
fixed uniformly across the family of scales. The arguments are C, N, T, r,
the labelled positions and the distinct retained records. -/
def IsRetainedList : retainedListType := fun {n} C N T r z E =>
  1 ≤ C ∧ 1 < N ∧ 0 < T ∧ 0 < n ∧
  1 ≤ r ∧ r ≤ C * Real.log N ∧
  (n : ℝ) ≤ C * N ∧
  (∀ v, N / C ≤ z v ∧ z v ≤ C * N) ∧
  (∀ x, (unitOccupancy z x : ℝ) ≤ C * r) ∧
  E ⊆ recordUniverse n T ∧ (∀ e ∈ E, |gap N z e| ≤ C * r)

abbrev retainedFamilyType :=
  ∀ {ι : Type*}, Filter ι → ℕ → ℝ → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) →
    (n : ι → ℕ) → ((i : ι) → Fin (n i) → ℝ) →
    ((i : ι) → Finset (Record (n i))) → Prop

/-- A family of lists at scales N tending to infinity, with fixed dimension
bound D, fixed strip width Δ and the prime Gram requirement.
The real scale families after Δ are N, T and r. -/
def IsRetainedFamily : retainedFamilyType := fun l D Δ N T r _ z E =>
  1 ≤ D ∧ 0 < Δ ∧ Tendsto N l atTop ∧
  SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T ∧
  ∃ C : ℝ, ∀ᶠ i in l, IsRetainedList C (N i) (T i) (r i) (z i) (E i)

abbrev smallGapCutoffType := ℕ → ℝ → ℝ

/-- The radius S^(-K₀) of the deleted interval about the centre. -/
noncomputable def smallGapCutoff : smallGapCutoffType := fun D N =>
  Real.log N ^ (-(SpScaleSpec.K0 D : ℝ))

abbrev selectionScaleType := ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop

/-- Admissible parameters c, ε, U for the signed rescaling, with a fixed
constant C in the bounds relative to r. -/
def IsSelectionScale : selectionScaleType := fun D C N r c ε U =>
  |c| ≤ C * r ∧ (ε = 1 ∨ ε = -1) ∧ smallGapCutoff D N / 2 ≤ U ∧ U ≤ C * r

abbrev normalizedGapType := {n : ℕ} → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Record n → ℝ

/-- The normalized gap σₑ = ε(sₑ - c)/U, with parameters c, ε, U. -/
noncomputable def normalizedGap : normalizedGapType := fun N z c ε U e =>
  ε * (gap N z e - c) / U

abbrev densityThresholdType := ℕ → ℝ → ℝ → ℕ → ℝ

/-- The absolute record-count threshold S^(-a₀) n₀ ϖ². -/
noncomputable def densityThreshold : densityThresholdType := fun D N T n =>
  Real.log N ^ (-(SpScaleSpec.a0 D : ℝ)) * (n : ℝ) * (primeCount T : ℝ) ^ 2

abbrev characterTestListType :=
  {n : ℕ} → ℕ → ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Finset (Record n) → Prop

/-- The retained list for the character tests of Appendix F. The geometric and
selection bounds use a fixed C, and the Gram assumption is imposed on the
underlying family by IsRetainedFamily. -/
def IsCharacterTestList : characterTestListType := fun {n} D C N T r z c ε U E =>
  IsRetainedList C N T r z E ∧ IsSelectionScale D C N r c ε U ∧
  densityThreshold D N T n ≤ (E.card : ℝ) ∧
  ∀ e ∈ E, normalizedGap N z c ε U e ∈ Set.Icc (1 : ℝ) 2

end LocalUniformity.SpGapsSpec
