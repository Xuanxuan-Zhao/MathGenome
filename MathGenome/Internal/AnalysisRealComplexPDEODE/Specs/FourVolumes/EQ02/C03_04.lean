import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.VariationPartitions

noncomputable section
open D13Unified
open scoped ContDiff
namespace FourVolumes.EQ02.C03_04Spec
universe u v

/-- The two directions are ordered as in the initial-state derivative.
For an augmented state this includes mixed state and parameter directions. -/
def Second {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g b : ℝ → X → X) (t : ℝ) (x : X) : Prop :=
  let Y := fderiv ℝ (g t) x
  let A := fderiv ℝ (b t) (g t x)
  ∀ v w : X,
    HasDerivAt (fun r => iteratedFDeriv ℝ 2 (g r) x ![v,w])
      (A (iteratedFDeriv ℝ 2 (g t) x ![v,w]) +
        iteratedFDeriv ℝ 2 (b t) (g t x) ![Y v,Y w]) t

def twoDirections : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P),
    ContDiffOn ℝ 2 (fun z => F.eval z.1.1 z.1.2 z.2) F.domain →
    ∀ (s t : ℝ) (ξ : E) (p : P), (t,((s,ξ),p)) ∈ solutionDomain F →
    Second (fun r y => solutionValue F r s y p) (fun r y => F.eval r y p) t ξ ∧
    Second (fun r y => (solutionValue F r s y.1 y.2,y.2))
      (fun r y => (F.eval r y.1 y.2,0)) t (ξ,p)

/-- Joint dependence at finite and infinite orders, the initial values,
one-block term and time equations on both slices, and the order-two expansion. -/
def smoothDependence : Prop :=
  SmoothDataSpec.finiteOrder.{u,v} ∧ SmoothDataSpec.smooth.{u,v} ∧
  VariationSpec.equations.{u,v} ∧ twoDirections.{u,v}

end FourVolumes.EQ02.C03_04Spec
