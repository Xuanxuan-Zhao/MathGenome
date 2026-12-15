import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSeam
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Trees

open Metric Set

namespace Geo05.GlueExampleSpec

theorem pointEmbedding (p : ℝ) : Isometry (fun _ : PUnit.{1} => p) :=
  Isometry.of_dist_eq fun ⟨⟩ ⟨⟩ => by simp

/-- Two real lines with their marked points identified, with the quotient metric. -/
abbrev Cross (p q : ℝ) : Type := GlueSpace (pointEmbedding p) (pointEmbedding q)

def CrossType := ℝ → ℝ → Type

noncomputable section

/-- The coordinate on each line is measured from its marked point. -/
abbrev left {p q : ℝ} (x : ℝ) : Cross p q :=
  toGlueL (pointEmbedding p) (pointEmbedding q) (x + p)

abbrev right {p q : ℝ} (x : ℝ) : Cross p q :=
  toGlueR (pointEmbedding p) (pointEmbedding q) (x + q)

/-- The first bit selects a line and the second selects the negative half-line. -/
def arms (p q : ℝ) : Bool × Bool → Ici (0 : ℝ) → Cross p q
  | (false, false), r => left r
  | (false, true), r => left (-(r : ℝ))
  | (true, false), r => right r
  | (true, true), r => right (-(r : ℝ))

def ArmsType := ∀ p q : ℝ, Bool × Bool → Ici (0 : ℝ) → Cross p q

def fourArms : Prop :=
  ∀ p q : ℝ,
    (∀ i, arms p q i ⟨0, by simp⟩ = left 0) ∧
    (∀ z : Cross p q, ∃ i r, arms p q i r = z) ∧
    ∀ i j (r s : Ici (0 : ℝ)), dist (arms p q i r) (arms p q j s) =
      if i = j then dist r s else (r : ℝ) + (s : ℝ)

def realTree : Prop := ∀ p q : ℝ, TreeSpec.IsRealTree (Cross p q)

end

end Geo05.GlueExampleSpec
