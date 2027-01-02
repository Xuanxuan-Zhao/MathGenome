import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ImageModulus

namespace PC2D1.FND05.D02_05
open MetricNames CompactData RationalCodes
universe u v

def imagesSpec : Prop := ImageModulus.imageSpec.{u,v}

def extremaSpec : Prop :=
  ∀ {X : Type u} [MetricSpace X] (a : ℕ → X) (f : X → ℝ),
    ComputablyCompact a → ComputableMap a center ∅ f →
    (∃ y, IsGreatest (Set.range f) y ∧ ComputablePoint center y) ∧
    (∃ y, IsLeast (Set.range f) y ∧ ComputablePoint center y)

def counterexampleSpec : Prop :=
  ∃ x : ℝ, 0 < x ∧ ¬ ComputablePoint center x ∧
    ∃ a : ℕ → Set.Icc (0 : ℝ) x, Presentation a ∧
      CompactSpace (Set.Icc (0 : ℝ) x) ∧
      ComputableMap a center ∅ Subtype.val ∧
      IsGreatest (Set.range (Subtype.val : Set.Icc (0 : ℝ) x → ℝ)) x ∧
      ¬ ComputablyCompact a

end PC2D1.FND05.D02_05
