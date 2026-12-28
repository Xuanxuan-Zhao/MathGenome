import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Surfaces

open D12Complex.Surfaces FourVolumeAnalysis.AN04
namespace Specs.FourVolumeAnalysis.AN04
universe u v w

def existsPointedUniversalCover_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (R : RiemannSurface X) (x : X),
    ∃ (E : Type u) (_t : TopologicalSpace E) (S : RiemannSurface E) (p : E → X) (a : E),
      PointedUniversalCovering S R p a x

def uniquePointedComparison_type : Prop :=
  ∀ {X : Type u} {E : Type v} {F : Type w}
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]
    {R : RiemannSurface X} {S : RiemannSurface E} {T : RiemannSurface F}
    {p : E → X} {q : F → X} {x : X} {a : E} {b : F},
    PointedUniversalCovering S R p a x → PointedUniversalCovering T R q b x →
      ∃! e : E ≃ F, Biholomorphism S T e ∧ q ∘ e = p ∧ e a = b

end Specs.FourVolumeAnalysis.AN04
