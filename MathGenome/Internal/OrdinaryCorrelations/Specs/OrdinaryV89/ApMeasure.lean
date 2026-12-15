import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApBoxOuter

/-! Carathéodory measurability for the countable box cover in Appendix A. -/

namespace Specs.OrdinaryV89.ApMeasure

open ApBoxOuter MeasureTheory Set
open scoped ENNReal Function

def BoxesCaratheodory : Prop :=
  ∀ (d : ℕ) (b : Box d), BoxCaratheodory (boxSet b)

def CaratheodorySigmaField : Prop :=
  ∀ d : ℕ, BoxCaratheodory (∅ : Set (Coordinates d)) ∧
    (∀ A : Set (Coordinates d), BoxCaratheodory A → BoxCaratheodory Aᶜ) ∧
    (∀ A : ℕ → Set (Coordinates d), (∀ j, BoxCaratheodory (A j)) →
      BoxCaratheodory (⋃ j, A j))

def CaratheodoryCountablyAdditive : Prop :=
  ∀ (d : ℕ) (A : ℕ → Set (Coordinates d)), (∀ j, BoxCaratheodory (A j)) →
    Pairwise (Disjoint on A) → boxOuterContent (⋃ j, A j) = ∑' j, boxOuterContent (A j)

def BorelCaratheodory : Prop :=
  ∀ (d : ℕ) (A : Set (Coordinates d)), MeasurableSet A → BoxCaratheodory A

def SubsetsOfNullCaratheodory : Prop :=
  ∀ (d : ℕ) (A N : Set (Coordinates d)), A ⊆ N →
    boxOuterContent N = 0 → BoxCaratheodory A

def OpenSupersetSmallExcess : Prop :=
  ∀ (d : ℕ) (A : Set (Coordinates d)), BoxCaratheodory A →
    boxOuterContent A < ∞ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ U, A ⊆ U ∧ IsOpen U ∧ boxOuterContent (U \ A) ≤ ε

def BorelSupersetNullExcess : Prop :=
  ∀ (d : ℕ) (A : Set (Coordinates d)), BoxCaratheodory A →
    ∃ B, A ⊆ B ∧ MeasurableSet B ∧ boxOuterContent (B \ A) = 0

def CaratheodoryIffCompletionMeasurable : Prop :=
  ∀ (d : ℕ) (A : Set (Coordinates d)), BoxCaratheodory A ↔
    NullMeasurableSet A (borelVolume d)

def BoxOuterContentEqLebesgueOuterMeasure : Prop :=
  ∀ (d : ℕ) (A : Set (Coordinates d)), boxOuterContent A = (borelVolume d).toOuterMeasure A

def BoxOuterContentEqCompletedVolume : Prop :=
  ∀ (d : ℕ) (A : Set (Coordinates d)), boxOuterContent A = completedVolume d A

end Specs.OrdinaryV89.ApMeasure
