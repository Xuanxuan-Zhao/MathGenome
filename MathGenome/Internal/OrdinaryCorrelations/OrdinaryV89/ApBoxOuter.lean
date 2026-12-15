import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApBoxOuter

/-! Shared definitions for the box-cover and completed-volume results. -/

namespace OrdinaryV89.ApBoxOuter

open scoped ENNReal
open MeasureTheory

abbrev Box (d : ℕ) : Type := Specs.OrdinaryV89.ApBoxOuter.Box d

def boxSet {d : ℕ} (b : Box d) : Set (Fin d → ℝ) :=
  Specs.OrdinaryV89.ApBoxOuter.boxSet b

noncomputable def boxContent {d : ℕ} (b : Box d) : ℝ≥0∞ :=
  Specs.OrdinaryV89.ApBoxOuter.boxContent b

abbrev BoxCover (d : ℕ) : Type := Specs.OrdinaryV89.ApBoxOuter.BoxCover d

def coveredSet {d : ℕ} (c : BoxCover d) : Set (Fin d → ℝ) :=
  Specs.OrdinaryV89.ApBoxOuter.coveredSet c

noncomputable def coverCost {d : ℕ} (c : BoxCover d) : ℝ≥0∞ :=
  Specs.OrdinaryV89.ApBoxOuter.coverCost c

noncomputable def boxOuterContent {d : ℕ} (E : Set (Fin d → ℝ)) : ℝ≥0∞ :=
  Specs.OrdinaryV89.ApBoxOuter.boxOuterContent E

def BoxCaratheodory {d : ℕ} (A : Set (Fin d → ℝ)) : Prop :=
  Specs.OrdinaryV89.ApBoxOuter.BoxCaratheodory A

noncomputable def borelVolume (d : ℕ) : Measure (Fin d → ℝ) :=
  Specs.OrdinaryV89.ApBoxOuter.borelVolume d

noncomputable def completedVolume (d : ℕ) :
    Measure (NullMeasurableSpace (Fin d → ℝ) (borelVolume d)) :=
  Specs.OrdinaryV89.ApBoxOuter.completedVolume d

end OrdinaryV89.ApBoxOuter
