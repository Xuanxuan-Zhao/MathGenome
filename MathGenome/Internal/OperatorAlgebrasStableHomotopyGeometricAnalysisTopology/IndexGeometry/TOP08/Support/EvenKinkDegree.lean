import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.EvenKinkDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.EvenNormalTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KinkLocalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KinkEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KinkOrientation

namespace IndexGeometry.TOP08.EvenKinkDegree
open EvenNormalTransition JointTopology Transport Obstruction
open IndexGeometry.TOP08.EvenKinkDegree.Localization

/-- The source disk and the tangent-first normal coordinates each give a
sign on the fixed patch. Their product applies to both choices of kink. -/
theorem compare : Spec.compare := by
  intro m hk he Z A R S n a pos i P p L
  obtain ⟨b, η, hb, hη, loc⟩ := localize hk he R S n a pos i P p L
  obtain ⟨τ, hτ, orient⟩ := orientation hk he R S n a pos i P p L b hb
  refine ⟨η * τ, ?_, ?_⟩
  · rcases hη with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
  intro s hs D
  have hpos := D.position.1 i
  simp only [Function.update_self] at hpos
  obtain ⟨B⟩ := presentation hk he R S D.b hpos.1 hpos.2
  refine ⟨B, ?_⟩
  obtain ⟨F, G, δ, compat⟩ := evaluation hk he R S n a pos i P p L b hb s hs D B
  have chart := orient s hs D B F G δ compat
  -- The chart sign times the local degree is the signed zero index.
  have value (x : Kink.X (m+1)) (hx : x ∈ zeroSet (m+1))
      (v : (H (m+1)).obj (normalPair R S D.b)) (hv : Contribution D B b η s x v) :
      G v = η * τ * s := by
    obtain ⟨hx', hd, d, hsign, rfl⟩ := hv
    rw [map_zsmul, map_zsmul, Int.zsmul_eq_mul, Int.zsmul_eq_mul]
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_mul]
    rw [chart x hx hx' hd, mul_comm (d : ℝ), mul_assoc (τ : ℝ), hsign, mul_assoc]
  obtain ⟨w, x, y, v, u, hx, hy, _, hv, hu, hP, hB⟩ := loc s hs D B
  obtain ⟨hδ, hF, hG, agree⟩ := compat
  -- Both evaluations assign the same integer to the exterior class w.
  have old := congrArg F hP
  rw [map_zsmul, hF, Int.zsmul_eq_mul, mul_one, agree] at old
  have new := congrArg G hB
  rw [map_zsmul, hG, Int.zsmul_eq_mul, map_add, map_add, ← old,
    value x hx v hv, value y hy u hu] at new
  calc
    |B.euler p| = |B.euler p * δ| := by rcases hδ with rfl | rfl <;> simp
    _ = |P.euler p + η * τ * 2 * s| := by rw [new, mul_two (η * τ), add_mul]

end IndexGeometry.TOP08.EvenKinkDegree
