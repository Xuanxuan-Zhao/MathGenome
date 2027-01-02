import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.StoneTheorem

noncomputable section
open Filter Topology ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.Semigroups.Stone FourVolumeAnalysis.AN09
namespace IndexGeometry.AN10.UnboundedSpectral
universe u v

def Cutoffs {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E) : Prop :=
  ∀ f : ℝ → ℂ, Measurable f →
    let A := measurableIntegral C f
    let P := fun n : ℕ => E {r | ‖f r‖ ≤ (n : ℝ)}
    let T := fun n => C.integral (truncation f n)
    (∀ x, Tendsto (fun n => P n x) atTop (𝓝 x)) ∧
    (∀ n x, (P n x, T n x) ∈ A.graph) ∧
    (∀ x : A.domain, Tendsto (fun n => (P n x, T n x)) atTop (𝓝 ((x : H), A x)))

namespace Spec

def spectral : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H), SymmetricSpec.selfAdjoint A →
    A.IsClosed ∧ A.adjoint = A ∧
    ∃ (E : ProjectionValuedMeasure ℝ H) (C : BoundedRealization E),
      measurableIntegral C Complex.ofReal = A ∧
      (∀ f, Measurable f → measurableIntegral C f = PVMSpec.pvmIntegralValue E f) ∧
      MeasurableSpectralCalculus.Spec.MeasurableCalculus C ∧ Cutoffs C ∧
      ∃ U : UnitaryGroup H, DerivativeGraph U A ∧
        ∀ t, (U.operators t).toLinearIsometry.toContinuousLinearMap =
          C.integral (fun r => Complex.exp (Complex.I * (t : ℂ) * (r : ℂ)))

def covariance : Prop :=
  ∀ {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : ProjectionValuedMeasure ℝ H) (F : ProjectionValuedMeasure ℝ K)
    (U : H ≃ₗᵢ[ℂ] K),
    (∀ x y, (x,y) ∈ (PVMSpec.pvmIntegralValue E Complex.ofReal).graph ↔
      (U x,U y) ∈ (PVMSpec.pvmIntegralValue F Complex.ofReal).graph) →
    (∀ B, MeasurableSet B → ∀ x, U (E B x) = F B (U x)) ∧
    (∀ f, ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f →
      ∀ x, U (E.spectralIntegral f x) = F.spectralIntegral f (U x)) ∧
    ∀ f : ℝ → ℂ, Measurable f → ∀ x y,
      (x,y) ∈ (PVMSpec.pvmIntegralValue E f).graph ↔
      (U x,U y) ∈ (PVMSpec.pvmIntegralValue F f).graph

end Spec
end IndexGeometry.AN10.UnboundedSpectral
