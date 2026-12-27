import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PullbackCharts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C01_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SmoothApprox

open TopologicalSpace Set MeasureTheory P102.U4 Filter
open scoped ContDiff Topology
namespace JointAnalysis.AN11.Submersion
open PullbackCharts

variable {d m : ℕ} (U : Opens (Space d)) (V : Opens (Space m))

abbrev Operator := DistributionSpace ℂ V →ₗ[ℂ] DistributionSpace ℂ U

def Extends (F : Space d → Space m) (T : Operator U V) : Prop :=
  (∀ f : Space m → ℂ, ContDiffOn ℝ ∞ f V →
    T (regularDistribution V f) = regularDistribution U (f ∘ F)) ∧
  ∀ (u : ℕ → DistributionSpace ℂ V) (v : DistributionSpace ℂ V),
    (∀ ψ : TestSpace ℂ V, Tendsto (fun n => u n ψ) atTop (𝓝 (v ψ))) →
    ∀ φ : TestSpace ℂ U, Tendsto (fun n => T (u n) φ) atTop (𝓝 (T v φ))

def General : Prop :=
  ∀ (d m : ℕ) (U : Opens (Space d)) (V : Opens (Space m)) (F : Space d → Space m),
    MapsTo F U V → ContDiffOn ℝ ∞ F U →
    (∀ x ∈ U, Function.Surjective (fderiv ℝ F x)) →
    ∃ T : Operator U V, Extends U V F T ∧
      (∀ S, Extends U V F S → S = T) ∧
      (∀ u, relativeSupport (T u) = (U : Set _) ∩ F ⁻¹' relativeSupport u) ∧
      ∀ φ : TestSpace ℂ U, ∃ ψ : TestSpace ℂ V, ∀ u, T u φ = u ψ

def Projections : Prop :=
  ∀ (d m k : ℕ) (e : Split d m k), MeasurePreserving e →
    ∀ (U : Opens (Space d)) (V : Opens (Space m)), MapsTo (base e) U V →
    ∃ (T : Operator U V) (A : TestSpace ℂ U →L[ℂ] TestSpace ℂ V),
      Extends U V (base e) T ∧ (∀ S, Extends U V (base e) S → S = T) ∧
      FiberGraph e A ∧ ∀ u, T u = u.comp A

def Diffeomorphisms : Prop :=
  ∀ (d : ℕ) (U V : Opens (Space d)) (g : SmoothChart V U),
    ∃ (T : Operator U V) (A : TestSpace ℂ U →L[ℂ] TestSpace ℂ V),
      Extends U V g.toFun T ∧ (∀ S, Extends U V g.toFun S → S = T) ∧
      g.HasTestTransportGraph A ∧ ∀ u, T u = u.comp A

end JointAnalysis.AN11.Submersion
