import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section
open Set MeasureTheory ExpandedFA ExpandedFA.Semigroups
open scoped NNReal ContDiff
namespace FourVolumes.EQ01.C02_07.Expected
open Evolution.Expected

def Mild : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (S : C0Semigroup 𝕜 X) (b : ℝ≥0), 0 < (b : ℝ) →
    ∀ (x : X) (f : ℝ → X), IntegrableOn f (Icc 0 (b : ℝ)) →
      (∀ t ∈ Icc 0 (b : ℝ),
        IntervalIntegrable (fun s => S.operators (t - s).toNNReal (f s)) volume 0 t) ∧
      ContinuousOn (mildSolutionValue S x f) (Icc 0 (b : ℝ)) ∧
      mildSolutionValue S x f 0 = x

def Classical : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (S : C0Semigroup 𝕜 X) (b : ℝ≥0), 0 < (b : ℝ) →
    ∀ (x : X) (f u : ℝ → X), ContinuousOn f (Icc 0 (b : ℝ)) →
      IsClassicalSolutionValue S b x f u →
      EqOn u (mildSolutionValue S x f) (Icc 0 (b : ℝ))

abbrev Space := Lp ℝ 2 (volume : Measure ℝ)

def SpatialExample : Prop :=
  ∃ (S : C0Semigroup ℝ Space) (x : Space),
    (∀ t, S.operators t = ContinuousLinearMap.id ℝ Space) ∧
    (⇑x =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) ∧
    (∀ b : ℝ≥0, 0 < (b : ℝ) →
      IsClassicalSolutionValue S b x (fun _ => 0) (fun _ => x)) ∧
    ContDiff ℝ ∞ (fun _ : ℝ => x) ∧
    (∃ y : Unbounded.GraphDomain (GeneratorValue S),
      (Unbounded.GraphDomain.toDomain _ y : Space) = x ∧
      ContDiff ℝ ∞ (fun _ : ℝ => y)) ∧
    ¬ ∃ g : ℝ → ℝ, Continuous g ∧ g =ᵐ[volume] ⇑x

end FourVolumes.EQ01.C02_07.Expected
