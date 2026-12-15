import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApBoxOuter

/-! Outer measure axioms, box content, and compactness in Appendix A, “Integration and limits”. -/

namespace Specs.OrdinaryV89.ApBoxCover

open ApBoxOuter
open Set
open scoped ENNReal

def BoxOuterContentEmpty : Prop :=
  ∀ d : ℕ, boxOuterContent (∅ : Set (Coordinates d)) = 0

def BoxOuterContentMono : Prop :=
  ∀ d : ℕ, Monotone (boxOuterContent (d := d))

def BoxOuterContentIUnionLe : Prop :=
  ∀ (d : ℕ) (E : ℕ → Set (Coordinates d)),
    boxOuterContent (⋃ n, E n) ≤ ∑' n, boxOuterContent (E n)

def BoxOuterContentBox : Prop :=
  ∀ (d : ℕ) (b : Box d), boxOuterContent (boxSet b) = boxContent b

def ClosedBoxCompact : Prop :=
  ∀ (d : ℕ) (a b : Coordinates d), IsCompact (univ.pi fun i => Icc (a i) (b i))

end Specs.OrdinaryV89.ApBoxCover
