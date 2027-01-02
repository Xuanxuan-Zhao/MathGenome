import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleRimLocal

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData Topology Set

def plane_strip_smoothingSpec : Prop :=
  ∀ (l r a b : ℝ), l < r → a < b →
    let U : Set Plane := Ioo l r ×ˢ Ioo a b
    ∀ (B : Set Plane) (f : U → B), IsEmbedding f →
    ∀ (p : Plane → ℝ) (c v w : ℝ), 0 < w → w < v →
      ((p = Prod.fst ∧ l = c - v ∧ r = c + v) ∨
       (p = Prod.snd ∧ a = c - v ∧ b = c + v)) →
      (∀ x : U, w ≤ |p x.val - c| →
        matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) →
      ∃ (g : U ≃ₜ U) (u : ℝ), w < u ∧ u < v ∧
        (∀ x : U, u ≤ |p x.val - c| → g x = x) ∧
        ∀ x : U, matchesAt (ambient Subtype.val) (ambient Subtype.val) (f ∘ g) x

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
