import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmLocal
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_02

open ExpandedFA.SpectralMeasure Filter Topology
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u v

def integralCongr : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (f g : Ω → ℂ), Measurable f → Measurable g →
    pvmAEValue E (fun s => f s = g s) → pvmIntegralValue E f = pvmIntegralValue E g

def exhaustionCore : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (f : Ω → ℂ), Measurable f →
    ∀ C : ℕ → Set Ω, (∀ n, MeasurableSet (C n)) → Monotone C →
    pvmAEValue E (fun s => s ∈ ⋃ n, C n) →
    (∀ n, ∃ M : ℝ, ∀ s ∈ C n, ‖f s‖ ≤ M) →
    let T := pvmIntegralValue E f
    ∃ h : ∀ n (y : H), E (C n) y ∈ T.domain,
      (∀ x : T.domain, Tendsto (fun n => E (C n) x) atTop (𝓝 (x : H)) ∧
        Tendsto (fun n => T ⟨E (C n) x, h n x⟩) atTop (𝓝 (T x))) ∧
      ∃ D : Submodule ℂ H, (D : Set H) = ⋃ n, Set.range (E (C n)) ∧
        GraphSpec.IsCore T D

/-- AN09-C05-01. The last clause of truncationLaws identifies the two calculi
on bounded symbols, with full domain. -/
def spectralIntegrals : Prop :=
  boundedIntegral.{u,v} ∧ boundedCalculus.{u,v} ∧ boundedStrong.{u,v} ∧
  boundedLimit.{u,v} ∧ truncationLaws.{u,v} ∧ projectionMeasure.{u,v} ∧
  localLaws.{u,v} ∧ integralCongr.{u,v} ∧ exhaustionCore.{u,v}

end FourVolumeAnalysis.AN09.PVMSpec
