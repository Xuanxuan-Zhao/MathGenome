import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory
universe u
namespace JointAnalysis.AN08.StateMeasure

def states (K : Type u) [TopologicalSpace K] [CompactSpace K] :
    Set (WeakDual ℝ C(K, ℝ)) :=
  {L | ‖WeakDual.toStrongDual L‖ ≤ 1 ∧ L 1 = 1 ∧
    ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f}

namespace Spec

def compactStates : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K],
    IsCompact (states K)

def emptyStates : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] [IsEmpty K],
    states K = ∅

def representState : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (L : WeakDual ℝ C(K, ℝ)), L ∈ states K →
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ.InnerRegular ∧
      ∀ f : C(K, ℝ), Integrable f μ ∧ L f = ∫ x, f x ∂μ

end Spec
end JointAnalysis.AN08.StateMeasure
