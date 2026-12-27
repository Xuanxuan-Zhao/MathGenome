import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakToStrong

open TopologicalSpace Topology Filter P102.U4 ExpandedFA.P1

namespace JointAnalysis.AN11.C01_03.Spec

def Weak : Prop :=
  ∀ (d : ℕ) (U : Opens (Space d)) {ι : Type*} (l : Filter ι)
    (u : ι → DistributionSpace ℂ U) (v : DistributionSpace ℂ U),
    Tendsto (fun i => StrongDual.toWeakDual (u i)) l (𝓝 (StrongDual.toWeakDual v)) ↔
      ∀ φ : TestSpace ℂ U, Tendsto (fun i => u i φ) l (𝓝 (v φ))

def Strong : Prop :=
  ∀ (d : ℕ) (U : Opens (Space d)) {ι : Type*} (l : Filter ι)
    (u : ι → DistributionSpace ℂ U) (v : DistributionSpace ℂ U),
    Tendsto u l (𝓝 v) ↔ ∀ A : Set (TestSpace ℂ U), Bounded A →
      TendstoUniformlyOn (fun i φ => u i φ) (fun φ => v φ) l A

def Transpose : Prop :=
  ∀ (d e : ℕ) (U : Opens (Space d)) (V : Opens (Space e))
    (T : TestSpace ℂ U →L[ℂ] TestSpace ℂ V),
    Continuous (fun v : WeakDual ℂ (TestSpace ℂ V) =>
      StrongDual.toWeakDual (v.toStrongDual.comp T)) ∧
    Continuous (fun v : DistributionSpace ℂ V => v.comp T)

def Sequence : Prop :=
  ∀ (d : ℕ) (U : Opens (Space d))
    (u : ℕ → DistributionSpace ℂ U) (v : DistributionSpace ℂ U),
    Tendsto (fun j => StrongDual.toWeakDual (u j)) atTop (𝓝 (StrongDual.toWeakDual v)) →
      Tendsto u atTop (𝓝 v)

end JointAnalysis.AN11.C01_03.Spec
