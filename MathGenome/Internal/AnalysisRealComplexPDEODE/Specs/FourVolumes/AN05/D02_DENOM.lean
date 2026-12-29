import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.IntegralWeak
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_NULLSTELLENSATZ

open Filter Topology TopologicalSpace
universe u
namespace FourVolumes.AN05.Expected

/-- Proposition 7.7, last assertion. The chart image is recentered by translation.
We also allow the intrinsic domain criterion. Values are read in the residue field,
and the regular locus includes the center when regular. -/
def weakUniqueLimit : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A → ∀ x : X,
    (_root_.IsDomain (LocalAnalyticRing A x) ∨
      ∃ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain)
        (S : OriginGerm n), IrreducibleGerm S ∧
          RepresentsGerm S {z | z + e.coord ⟨x,hx⟩ ∈ Set.range e.coord}) →
    ∀ U : Opens X, x ∈ U → ∀ f : weakSections A U,
      ∃! c : ℂ, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ regPart A U,
        ∃ b : ℂ, sectionResidue A _ y hy f.val = constantResidue A y b ∧ dist b c < ε

end FourVolumes.AN05.Expected
