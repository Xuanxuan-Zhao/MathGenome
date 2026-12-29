import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CompareNormalization
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.NormalizationImage
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Branches

open TopologicalSpace
universe u
namespace FourVolumes.AN05.Expected

/-- Theorem 7.9. Count branches in any embedded chart about the point.
The comparison and direct-image conclusions apply to every normalization. -/
def finiteNormalization : Prop :=
  (∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A →
    ∃ (Y : TopCat.{u}) (B : ComplexSpace Y) (ν : HolomorphicMorphism B A),
      IsNormalization ν ∧ (SecondCountableTopology X → SecondCountableTopology Y)) ∧
  compareNormalization.{u} ∧ normalizationImage.{u} ∧
  (∀ {X Y : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y}
    (ν : HolomorphicMorphism B A), IsNormalization ν →
    ∀ (x : X) (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain),
      Nonempty ({y : Y // ν.map y = x} ≃
        {T // GermBranch (ChartSetGerm e ⟨x,hx⟩) T}))

end FourVolumes.AN05.Expected
