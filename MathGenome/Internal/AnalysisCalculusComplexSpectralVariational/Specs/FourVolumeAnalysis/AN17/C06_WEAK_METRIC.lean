import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Weak

open Topology TopologicalSpace
noncomputable section
universe u
namespace FourVolumeAnalysis.AN17

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev DualBall (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ↥(Metric.closedBall (0 : X →L[ℝ] ℝ) 1)

/-- Index n corresponds to k = n+1 in the series. -/
def weakDist (e : ℕ → DualBall X) (x y : X) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n+1) *
    (|(e n).val (x-y)| / (1 + |(e n).val (x-y)|))

abbrev weakOn (K : Set X) : TopologicalSpace K :=
  TopologicalSpace.induced (fun x : K => toWeakSpace ℝ X x.val) inferInstance

namespace Specs

def denseDualBallSeq : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeparableSpace (X →L[ℝ] ℝ)], ∃ e : ℕ → DualBall X, DenseRange e

def weakDist_metric : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ℕ → DualBall X), DenseRange e →
    ∃ m : MetricSpace X, ∀ x y : X, @dist X m.toDist x y = weakDist e x y

def weakDist_bounded : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ℕ → DualBall X), DenseRange e → ∀ K : Set X, Bornology.IsBounded K →
    (∃ m : MetricSpace K, m.toUniformSpace.toTopologicalSpace = weakOn K ∧
      ∀ x y : K, @dist K m.toDist x y = weakDist e x.val y.val) ∧
    @IsEmbedding K (ℕ → ℝ) (weakOn K) inferInstance (fun x n => (e n).val x.val) ∧
    @SecondCountableTopology K (weakOn K) ∧ @SeparableSpace K (weakOn K)

end Specs
end FourVolumeAnalysis.AN17
