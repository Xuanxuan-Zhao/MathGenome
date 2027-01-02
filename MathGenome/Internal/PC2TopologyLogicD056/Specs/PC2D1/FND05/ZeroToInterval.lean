import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Weihrauch

namespace PC2D1.FND05.ZeroToInterval
open MetricNames RationalCodes Weihrauch

def opposite (f : UnitSeg → ℝ) : Prop :=
  Continuous f ∧ f ⟨0, by simp⟩ < 0 ∧ 0 < f ⟨1, by simp⟩

def zeros : Problem :=
  represented (FunctionName unitCenter center) (Valid unitCenter)
    opposite (fun f x => f x = 0)

def forwardSpec : Prop :=
  ∃ K, Reduction zeros (intervalChoice unitCenter) K (fun _ q => q) ∧
    ∀ p f, FunctionName unitCenter center p f → opposite f →
      ∃ a b : UnitSeg, a ≤ b ∧ NegativeName unitCenter (K p) (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b, f x = 0

def instanceSpec : Prop :=
  ∀ f, opposite f →
    (ComputableMap unitCenter center ∅ f ∨
      ∃ p, FunctionName unitCenter center p f ∧ Computable p) →
    ∃ x, ComputablePoint unitCenter x ∧ f x = 0

end PC2D1.FND05.ZeroToInterval
