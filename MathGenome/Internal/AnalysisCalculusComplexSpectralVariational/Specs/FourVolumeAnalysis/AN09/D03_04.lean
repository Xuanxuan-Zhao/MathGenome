import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ResolventRange

namespace Specs.FourVolumeAnalysis.AN09
universe u

def monotoneRelation_iff_accretiveType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : Set (H × H)}, MonotoneRelation B ↔ Accretive B

def maximalMonotone_iff_mAccretiveType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : Set (H × H)}, MaximalMonotone B ↔ MAccretive B

def resolvent_firmType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : Set (H × H)}, MaximalMonotone B → ∀ {h : ℝ}, 0 < h → ∀ z w : H,
    ‖resolvent B h z - resolvent B h w‖ ^ 2 ≤
      inner ℝ (resolvent B h z - resolvent B h w) (z - w)

end Specs.FourVolumeAnalysis.AN09
