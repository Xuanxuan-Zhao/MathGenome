import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.CompactLocalDetection
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation

namespace Top03.CompactLocalDetection

/-- TOP03 Lemma 2.8, vanishing above the dimension. -/
theorem aboveDimension : Top03Specs.CompactLocalDetection.aboveDimension.{u} := by
  intro n N _ A K hK j hj
  have hdegree : (j.toNat : ℤ) = j :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg n).trans hj.le)
  have hnat : n < j.toNat := Int.ofNat_lt.mp (by simpa only [hdegree] using hj)
  rw [← hdegree]
  exact P202.CompactOrientation.aboveDimension ℤ n N A K hK j.toNat hnat

/-- TOP03 Lemma 2.8, injectivity of the product of point restrictions. -/
theorem localDetection : Top03Specs.CompactLocalDetection.localDetection.{u} := by
  intro n N _ A K hK
  exact P202.CompactOrientation.localDetection ℤ n N A K hK

end Top03.CompactLocalDetection
