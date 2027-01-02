import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleStripReduction

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData

def strip_cancelSpec : Prop :=
  ∀ (l r a b : ℝ), l < r → a < b →
    let U : Set Plane := Ioo l r ×ˢ Ioo a b
    ∀ (B : Set Plane) (f : U → B), IsEmbedding f →
    ∀ (p : Plane → ℝ) (c v w u : ℝ), 0 < w → w < u → u < v →
      ((p = Prod.fst ∧ l = c - v ∧ r = c + v) ∨
       (p = Prod.snd ∧ a = c - v ∧ b = c + v)) →
      let d := fun x : U => |p x.val - c|
      (∀ x : U, w ≤ d x → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) →
      ∀ (C : BandChart U d v) (A : BandMap f C u),
      Tilt.MorseOn A.level (range (Subtype.val ∘ f)) →
      Tilt.Distinct A.level (range (Subtype.val ∘ f)) →
      (∀ x : U, u ≤ d x → A.map (f x).val = C.toBand x.val) →
      ∃ D : BandMap f C u, ∀ x : Core d u, x ∉ D.critical

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
