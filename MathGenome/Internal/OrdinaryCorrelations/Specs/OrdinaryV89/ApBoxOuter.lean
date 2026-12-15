import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! The box-cover construction in Appendix A, "Integration and limits". -/

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace Specs.OrdinaryV89.ApBoxOuter

abbrev Coordinates (d : ℕ) := Fin d → ℝ

abbrev BoxType := ℕ → Type

/-- A box is specified by its two finite real endpoint vectors. -/
abbrev Box (d : ℕ) : Type := Coordinates d × Coordinates d

abbrev BoxSetType := ∀ {d : ℕ}, Box d → Set (Coordinates d)

/-- The half-open convention is left-closed and right-open in every coordinate. -/
def boxSet : BoxSetType := fun b => Set.pi Set.univ fun i => Ico (b.1 i) (b.2 i)

abbrev BoxContentType := ∀ {d : ℕ}, Box d → ℝ≥0∞

/-- Clipping each side length at zero gives zero content for an empty box.
In dimension zero the empty product is one. -/
noncomputable def boxContent : BoxContentType := fun b =>
  ∏ i, ENNReal.ofReal (b.2 i - b.1 i)

abbrev BoxCoverType := ℕ → Type

/-- A countable family of boxes with unused slots allowed. This includes finite
families and the empty family, even in dimension zero. -/
abbrev BoxCover (d : ℕ) : Type := ℕ → Option (Box d)

abbrev CoveredSetType := ∀ {d : ℕ}, BoxCover d → Set (Coordinates d)

def coveredSet : CoveredSetType := fun c =>
  ⋃ n, (c n).elim ∅ boxSet

abbrev CoverCostType := ∀ {d : ℕ}, BoxCover d → ℝ≥0∞

noncomputable def coverCost : CoverCostType := fun c =>
  ∑' n, (c n).elim 0 boxContent

abbrev BoxOuterContentType := ∀ {d : ℕ}, Set (Coordinates d) → ℝ≥0∞

/-- The infimum is over exactly those countable box families covering the set. -/
noncomputable def boxOuterContent : BoxOuterContentType := fun {d} E =>
  ⨅ (c : BoxCover d) (_ : E ⊆ coveredSet c), coverCost c

abbrev BoxCaratheodoryType := ∀ {d : ℕ}, Set (Coordinates d) → Prop

def BoxCaratheodory : BoxCaratheodoryType := fun A =>
  ∀ E, boxOuterContent E = boxOuterContent (E ∩ A) + boxOuterContent (E \ A)

abbrev BorelVolumeType := ∀ d : ℕ, Measure (Coordinates d)

/-- The usual product Lebesgue measure on the Borel space of coordinate vectors. -/
noncomputable def borelVolume : BorelVolumeType := fun _ => volume

abbrev CompletedVolumeType :=
  ∀ d : ℕ, Measure (NullMeasurableSpace (Coordinates d) (borelVolume d))

noncomputable def completedVolume : CompletedVolumeType := fun d => (borelVolume d).completion

end Specs.OrdinaryV89.ApBoxOuter
