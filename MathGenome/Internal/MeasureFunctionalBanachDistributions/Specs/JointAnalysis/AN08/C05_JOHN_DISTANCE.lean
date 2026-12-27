import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.LpDistance

open scoped ENNReal
namespace JointAnalysis.AN08.BM.Spec
universe u

def johnDistanceType : Prop :=
  ∀ (n : ℕ) [NeZero n] (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X], Module.finrank ℝ X = n →
      distanceValue ℝ X (EuclideanSpace ℝ (Fin n)) ≤ Real.sqrt n

def sharpLpDistanceType : Prop :=
  ∀ (n : ℕ) [NeZero n] (p : ℝ≥0∞) [Fact (1 ≤ p)],
    distanceValue ℝ (PiLp p (fun _ : Fin n => ℝ)) (EuclideanSpace ℝ (Fin n)) =
      (n : ℝ) ^ |1 / p.toReal - 1 / 2|

def endpointDistancesType : Prop :=
  ∀ (n : ℕ) [NeZero n],
    distanceValue ℝ (PiLp ∞ (fun _ : Fin n => ℝ)) (EuclideanSpace ℝ (Fin n)) = Real.sqrt n ∧
    distanceValue ℝ (PiLp 1 (fun _ : Fin n => ℝ)) (EuclideanSpace ℝ (Fin n)) = Real.sqrt n

end JointAnalysis.AN08.BM.Spec
