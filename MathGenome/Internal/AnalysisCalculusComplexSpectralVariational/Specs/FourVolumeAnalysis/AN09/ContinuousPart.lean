import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_09
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure ExpandedFA.Semigroups.Stone MeasureTheory
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09.ContinuousPartSpec
universe u

abbrev spaceType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H], Operator ℂ H H → Submodule ℂ H

def purePointValue : spaceType.{u} := fun {H} _ _ _ A =>
  (Submodule.span ℂ {x : H | ∃ w : ℂ, ∃ hx : x ∈ A.domain, A ⟨x,hx⟩ = w • x}).topologicalClosure

def continuousValue : spaceType.{u} := fun A => (purePointValue A)ᗮ

def projections : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H), SymmetricSpec.selfAdjoint A →
    ∀ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = A →
    (∀ x, x ∈ continuousValue A ↔ ∀ r : ℝ, E {r} x = 0) ∧
    (∀ B, MeasurableSet B →
      Set.MapsTo (E B) (purePointValue A) (purePointValue A) ∧
      Set.MapsTo (E B) (continuousValue A) (continuousValue A)) ∧
    ∀ x ∈ continuousValue A, ∀ y : H,
      (∀ B, MeasurableSet B → E.coefficientMeasure y x B = ⟪y, E B x⟫_ℂ) ∧
      NullSingletonClass (E.coefficientMeasure y x).variation ∧
      (E.coefficientMeasure y x).variation Set.univ ≤ ENNReal.ofReal (‖x‖ * ‖y‖)

def evolution : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H), SymmetricSpec.selfAdjoint A →
    ∀ U : UnitaryGroup H, StoneSpec.formula A U → ∀ t : ℝ,
      Set.MapsTo (U.operators t) (purePointValue A) (purePointValue A) ∧
      Set.MapsTo (U.operators t) (continuousValue A) (continuousValue A)

end FourVolumeAnalysis.AN09.ContinuousPartSpec
