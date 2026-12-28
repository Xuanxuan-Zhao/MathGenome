import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CoordinateDegree

noncomputable section
namespace Specs.FourVolumeAnalysis.AN17.Brouwer
open _root_.D04 Set

def degree_product : Prop :=
  ∀ {m n k : ℕ} (S : (E m × E n) ≃L[ℝ] E k)
    {F : E m → E m} {G : E n → E n} {U : Set (E m)} {V : Set (E n)}
    {y : E m} {z : E n}, admissibleValue F U y → admissibleValue G V z →
    admissibleValue (S ∘ Prod.map F G ∘ S.symm) (S '' (U ×ˢ V)) (S (y,z)) ∧
    degreeValue (S ∘ Prod.map F G ∘ S.symm) (S '' (U ×ˢ V)) (S (y,z)) =
      degreeValue F U y * degreeValue G V z

end Specs.FourVolumeAnalysis.AN17.Brouwer
