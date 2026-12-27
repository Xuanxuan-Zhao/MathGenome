import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Attainment
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace JointAnalysis.AN08.BM.Spec
universe u v w

def metricType : Prop := ∀ (K : Type u) [RCLike K] (n : ℕ) [NeZero n],
    ∃ m : MetricSpace (classesValue K n),
      ∀ p q : CoordinateNorm K n,
        @dist _ m.toDist (Quotient.mk (CoordinateNorm.isometrySetoid K n) p)
          (Quotient.mk (CoordinateNorm.isometrySetoid K n) q) =
        Real.log (distanceValue K p.Space q.Space)

def invariantType : Prop := ∀ {K : Type u} [RCLike K]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [Nontrivial E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F] [Nontrivial F]
    {n : ℕ} [NeZero n] (p q : CoordinateNorm K n),
    (p.Space ≃ₗᵢ[K] E) → (q.Space ≃ₗᵢ[K] F) →
    distanceValue K p.Space q.Space = distanceValue K E F

def dualType : Prop := ∀ {K : Type u} [RCLike K]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [Nontrivial E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F] [Nontrivial F],
    Module.finrank K E = Module.finrank K F →
    distanceValue K (E →L[K] K) (F →L[K] K) = distanceValue K E F

end JointAnalysis.AN08.BM.Spec
