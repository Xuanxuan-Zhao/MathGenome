import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Weihrauch
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Thirds

namespace PC2D1.FND05.IntervalClosedChoice
open Weihrauch SequenceTrees MetricNames RationalCodes CompactExamples Thirds
noncomputable section
attribute [local instance] PiNat.metricSpace

def ternary (x : Cantor) (h : embed x ∈ Set.Icc (0 : ℝ) 1) : UnitSeg := ⟨embed x,h⟩

def middle (w : List Bool) : Set UnitSeg :=
  {z | (low w : ℝ) + (width w.length : ℝ)/3 < z.val ∧
    z.val < (low w : ℝ) + 2*(width w.length : ℝ)/3}

def enlarged (w : List Bool) : Set UnitSeg :=
  {z | (low w : ℝ) - (width w.length : ℝ)/3 < z.val ∧
    z.val < (low w : ℝ) + 4*(width w.length : ℝ)/3}

def deleted (p : Name) : Set UnitSeg :=
  {z | (∃ w, z ∈ middle w) ∨
    ∃ t k w, p t = k+1 ∧ basic point k = cylinder w ∧ z ∈ enlarged w}

def binarySpec : Prop :=
  ∃ f : Cantor → UnitSeg,
    (∀ x, HasSum (fun i : ℕ => if x i then (2^(i+1) : ℝ)⁻¹ else 0) (f x).val) ∧
    Function.Surjective f ∧
    ∃ K H, Reduction (closedChoice unitCenter) (closedChoice point) K H ∧
      (∀ p F, NegativeName unitCenter p F → NegativeName point (K p) (f ⁻¹' F)) ∧
      ∀ p q x, Valid point q x → Valid unitCenter (H p q) (f x)

def thirdsSpec : Prop :=
  ∃ K H, Reduction (closedChoice point) (closedChoice unitCenter) K H ∧
    (∀ p, OpenName unitCenter (K p) (deleted p)) ∧
    (∀ p F, NegativeName point p F → ∀ z, z ∉ deleted p ↔
      ∃ x ∈ F, embed x = z.val) ∧
    ∀ p q x h, Valid unitCenter q (ternary x h) → Valid point (H p q) x

def equivalenceSpec : Prop := Equivalent (closedChoice unitCenter) (closedChoice point)
end
end PC2D1.FND05.IntervalClosedChoice
