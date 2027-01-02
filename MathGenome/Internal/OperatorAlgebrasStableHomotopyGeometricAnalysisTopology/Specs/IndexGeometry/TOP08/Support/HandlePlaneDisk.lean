import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleRimLocal

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData Topology Set

def plane_disk_smoothingSpec : Prop :=
  ∀ (l r a b : ℝ), l < r → a < b →
    let U : Set Plane := Ioo l r ×ˢ Ioo a b
    ∀ (B : Set Plane) (f : U → B), IsEmbedding f →
      ∀ (S : Set Plane), IsCompact S → S ⊆ U →
        (∀ x : U, x.val ∉ S →
          matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) →
        ∃ (g : U ≃ₜ U) (K : Set Plane), IsCompact K ∧ K ⊆ U ∧
          (∀ x : U, x.val ∉ K → g x = x) ∧
          ∀ x : U, matchesAt (ambient Subtype.val) (ambient Subtype.val) (f ∘ g) x

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
