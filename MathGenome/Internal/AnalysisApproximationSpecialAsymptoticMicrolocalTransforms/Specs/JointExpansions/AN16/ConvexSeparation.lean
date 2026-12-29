import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SupportData

namespace JointExpansions.AN16.Expected
open JointExpansions.AN19 (E dot)

def continuousSupport : Prop :=
  ∀ {n : ℕ} {K : Set (E n)}, IsSupportSet K → Continuous (supportFunction K)

def projectionImage : Prop :=
  ∀ {n : ℕ} {K : Set (E n)}, IsSupportSet K → ∀ ω : E n,
    (fun p => dot p ω) '' K = supportInterval K ω

def nearestSeparation : Prop :=
  ∀ {n : ℕ} {K : Set (E n)}, IsSupportSet K → ∀ y : E n, y ∉ K →
    ∃ x ∈ K, (∀ p ∈ K, ‖y - x‖ ≤ ‖y - p‖) ∧
      let e := ‖y - x‖⁻¹ • (y - x)
      ‖e‖ = 1 ∧ supportFunction K e = dot x e ∧ supportFunction K e < dot y e

def separatingBall : Prop :=
  ∀ {n : ℕ} {K : Set (E n)}, IsSupportSet K → ∀ y : E n, y ∉ K →
    ∃ x ∈ K, (∀ p ∈ K, ‖y - x‖ ≤ ‖y - p‖) ∧
      ∃ M : ℝ, IsGreatest ((fun p => ‖p - x‖ ^ 2) '' K) M ∧
        ∃ t : ℝ, 0 < t ∧
          let e := ‖y - x‖⁻¹ • (y - x)
          let B := Metric.closedBall (x - t • e) (Real.sqrt (t ^ 2 + M))
          K ⊆ B ∧ y ∉ B

def closedBallIntersection : Prop :=
  ∀ {n : ℕ} {K : Set (E n)}, IsSupportSet K →
    K = ⋂₀ {B | ∃ (c : E n) (r : ℝ), B = Metric.closedBall c r ∧ K ⊆ B}

end JointExpansions.AN16.Expected
