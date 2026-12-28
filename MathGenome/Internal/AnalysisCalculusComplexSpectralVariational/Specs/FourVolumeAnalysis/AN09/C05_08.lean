import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Unbounded.UnboundedSpectralCommutation

open ExpandedFA.Unbounded
open ExpandedFA.Unbounded.OperatorDomainsSpec ExpandedFA.Unbounded.UnboundedSpectralCommutation
namespace FourVolumeAnalysis.AN09.CommutationSpec
open NormalSpectralSpec
universe u

/-- AN09-C05-08. The inclusions use composition of partial maps.
The witness for membership of S x allows evaluation on the exact domain. -/
def statement : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Operator ℂ H H) (h : SymmetricSpec.normal N) (S : H →L[ℂ] H),
    let P := ∀ A : Set ℂ, MeasurableSet A → Commute S (measureValue N h A)
    (P ↔ productValue (boundedOperator S) N ≤ productValue N (boundedOperator S) ∧
      productValue (boundedOperator S) N.adjoint ≤ productValue N.adjoint (boundedOperator S)) ∧
    (P → ∀ f : ℂ → ℂ, Measurable f →
      let T := calculusValue N h f
      ∀ x : T.domain, ∃ hx : S x ∈ T.domain, S (T x) = T ⟨S x, hx⟩)

end FourVolumeAnalysis.AN09.CommutationSpec
