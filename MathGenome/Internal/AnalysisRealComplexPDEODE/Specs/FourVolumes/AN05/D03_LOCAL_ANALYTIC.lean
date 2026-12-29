import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.AnalyticPaths
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.DimensionDrop
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Identity

open Filter Topology
universe u
namespace FourVolumes.AN05.Expected

def localAnalyticPaths : Prop := complexSpaceLocallyPathConnected.{u}

def localAnalyticDimension : Prop := dimensionDrop

/-- Constancy on the entire reduced germ, hence on every branch through a. -/
def analyticSubsetMaximum : Prop :=
  ∀ {n : ℕ} {U Z : Set (Cn n)} {a : Cn n} {f : Cn n → ℂ},
    IsAnalyticSubset U Z → a ∈ Z → HolomorphicOn f U →
    IsLocalMaxOn (fun z => ‖f z‖) Z a → ∀ᶠ z in 𝓝[Z] a, f z = f a

/-- Point values of holomorphic functions on a complex space are locally
restrictions of ambient holomorphic functions in analytic charts. -/
def spaceMaximum : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X) (f : X → ℂ) (x : X),
    (∃ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (h : x ∈ e.domain)
      (U : Set (Cn n)) (g : Cn n → ℂ), IsOpen U ∧ e.coord ⟨x,h⟩ ∈ U ∧
      HolomorphicOn g U ∧ ∀ᶠ y in 𝓝 (⟨x,h⟩ : e.domain), f y.val = g (e.coord y)) →
    IsLocalMax (fun y => ‖f y‖) x → ∀ᶠ y in 𝓝 x, f y = f x

def compactReducedConstant : Prop :=
  ∀ {X : TopCat.{u}} [CompactSpace X] [ConnectedSpace X] (A : ComplexSpace X),
    SpaceReduced A → ∀ f : X → ℂ,
    (∀ x : X, ∃ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (h : x ∈ e.domain)
      (U : Set (Cn n)) (g : Cn n → ℂ), IsOpen U ∧ e.coord ⟨x,h⟩ ∈ U ∧
      HolomorphicOn g U ∧ ∀ᶠ y in 𝓝 (⟨x,h⟩ : e.domain), f y.val = g (e.coord y)) →
    ∃ c : ℂ, ∀ x, f x = c

end FourVolumes.AN05.Expected
