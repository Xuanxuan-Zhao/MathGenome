import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Weihrauch
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_04
import Mathlib.Analysis.SpecificLimits.Basic

namespace PC2D1.FND05.IntervalToZero
open MetricNames RationalCodes Weihrauch
noncomputable section

def zeros : Problem :=
  represented (FunctionName unitCenter center) (Valid unitCenter)
    (fun f => Continuous f ∧ f 0 < 0 ∧ 0 < f 1) (fun f x => f x = 0)

def term (c d : ℕ → ℚ) (x : UnitSeg) (s : ℕ) : ℝ :=
  error (s+1) * (max 0 (x.val - d s) - max 0 ((c s : ℝ) - x.val))

def construction : Prop :=
  ∃ (K : Name → Name) (H : Name → Name → Name) (c d : Name → ℕ → ℚ),
    Reduction (intervalChoice unitCenter) zeros K H ∧
    UniformOn id (fun p n => code (c p n)) ∧
    UniformOn id (fun p n => code (d p n)) ∧
    ∀ (p : Name) (a b : UnitSeg), a ≤ b → NegativeName unitCenter p (Set.Icc a b) →
      Monotone (c p) ∧ Antitone (d p) ∧
      (∀ n, c p n ∈ Set.Icc (1/3 : ℚ) (2/3) ∧ d p n ∈ Set.Icc (1/3 : ℚ) (2/3)) ∧
      (∀ x : ℝ, (∀ n, x ∈ Set.Icc (c p n : ℝ) (d p n)) ↔
        x ∈ Set.Icc ((1+a.val)/3) ((1+b.val)/3)) ∧
      ∃ g : UnitSeg → ℝ, FunctionName unitCenter center (K p) g ∧ Continuous g ∧
        g 0 < 0 ∧ 0 < g 1 ∧
        (∀ x, HasSum (term (c p) (d p) x) (g x) ∧
          (∀ N, |g x - ∑ s ∈ Finset.range N, term (c p) (d p) x s| ≤ error N) ∧
          (g x = 0 ↔ x.val ∈ Set.Icc ((1+a.val)/3) ((1+b.val)/3))) ∧
        ∀ x q, g x = 0 → Valid unitCenter q x →
          ∃ y ∈ Set.Icc a b, y.val = 3*x.val-1 ∧ Valid unitCenter (H p q) y
end
end PC2D1.FND05.IntervalToZero
