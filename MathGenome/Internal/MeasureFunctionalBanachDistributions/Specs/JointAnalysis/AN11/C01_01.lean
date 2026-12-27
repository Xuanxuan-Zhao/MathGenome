import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_08

open TopologicalSpace Topology Filter P102.U4 ExpandedFA.P1 JointAnalysis.AN07

namespace JointAnalysis.AN11.C01_01Spec

def TestTopology : Prop :=
  ∀ (d : ℕ) (U : Opens (Space d)),
    CompleteSpace (TestSpace ℂ U) ∧
    (∀ K : Compacts (Space d), (K : Set (Space d)) ⊆ U →
      FrechetSpace ℂ (FixedSupport d ℂ K) ∧
      WithSeminorms (coordinateSupSeminorm ℂ K) ∧
      ∀ (m : ℕ) (f : FixedSupport d ℂ K) (C : ℝ), 0 ≤ C →
        (coordinateSupSeminorm ℂ K m f ≤ C ↔
          ∀ α : MultiIndex d, α.card ≤ m → ∀ x ∈ U, ‖multiPartial f α x‖ ≤ C)) ∧
    ∀ e : TestExhaustion U,
      IsStrictSystem (fun n => (stageInclusion ℂ (e.subset_open n)).toLinearMap) ∧
      TestFunction.topologicalSpace U ℂ ⊤ = exhaustionTopology ℂ e ∧
      (∀ e' : TestExhaustion U, exhaustionTopology ℂ e = exhaustionTopology ℂ e') ∧
      (∀ K : Compacts (Space d), (K : Set (Space d)) ⊆ U →
        ∃ n, (K : Set (Space d)) ⊆ interior (e.compact n : Set (Space d))) ∧
      ∀ B : Set (TestSpace ℂ U), Bounded B ↔
        ∃ n, B ⊆ Set.range (stageInclusion ℂ (e.subset_open n)) ∧
          Bounded (stageInclusion ℂ (e.subset_open n) ⁻¹' B)

def Convergence : Prop :=
  ∀ (d : ℕ) (U : Opens (Space d)) (u : ℕ → TestSpace ℂ U) (f : TestSpace ℂ U),
    Tendsto u atTop (𝓝 f) ↔
      ∃ (K : Compacts (Space d)) (h : (K : Set (Space d)) ⊆ U)
        (v : ℕ → FixedSupport d ℂ K) (g : FixedSupport d ℂ K),
        u = stageInclusion ℂ h ∘ v ∧ stageInclusion ℂ h g = f ∧
        ∀ m, Tendsto (fun n => coordinateSupSeminorm ℂ K m (v n - g)) atTop (𝓝 0)

end JointAnalysis.AN11.C01_01Spec
