import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CoordinateDegree

namespace Specs.FourVolumeAnalysis.AN17.Brouwer
universe u

/-- AN17-C04-07. Values of T outside the closure are arbitrary. -/
def finiteDegree_stabilization : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : Set X} (E G : Submodule ℝ X) [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (h : E ≤ G) (T : X → E), IsOpen U → Bornology.IsBounded U →
    ContinuousOn T (closure U) → (∀ x ∈ frontier U, x ≠ (T x : X)) →
    finiteDegreeValue (fun x : E => x - T x) (Subtype.val ⁻¹' U) 0 =
    finiteDegreeValue (fun x : G => x - Submodule.inclusion h (T x)) (Subtype.val ⁻¹' U) 0

end Specs.FourVolumeAnalysis.AN17.Brouwer
