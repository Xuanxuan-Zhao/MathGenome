import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestSphere

noncomputable section
namespace IndexGeometry.TOP08.TestMarkedBirth
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology TestSphere
universe u
variable {d k r : ℕ} {C : Region.{u} d} {H : Height C}
  {W : Window H k (r+1)} {F : Sheet C (r+2) k}

structure MarkedBirth (T : Test W F) where
  J : Height C
  b : ℝ
  c : ℝ
  t : ℝ
  u : ℝ
  lowGraph : Rel C
  highGraph : Rel C
  feet : Set (Sheet C k (r+2))
  faces : Set (Sheet C (r+2) k)
  nextFeet : Set (Sheet C (k+1) (r+1))
  nextFaces : Set (Sheet C (r+1) (k+1))
  low : Layer J k (r+2) 0 b W.n lowGraph feet faces
  high : Layer J (k+1) (r+1) b c W.m highGraph nextFeet nextFaces
  first : Piece J c t (k+1) (r+1)
  second : Piece J t u (k+2) r
  tail : Runs J u 1 W.tail
  chart : HandleData.V d → level J.h c
  ball : openProduct (ambient id) (plotsOn C _) chart
  inside : range first.foot ⊆ range (Subtype.val ∘ chart)
  link : ∀ p, second.foot p ∈ range first.free ∨ ∃ x, first.graph (chart x).val (second.foot p)
  once : Once first second
  top : level H.h W.c ≃ₜ level J.h c
  topId : Identifies H J W.c c top
  attaching : Sends top T.late first.foot
  middle : level H.h W.b ≃ₜ level J.h b
  midId : Identifies H J W.b b middle
  chosen : Sheet C (r+2) k
  mem : chosen ∈ faces
  belt : Sends middle F chosen
  test : Sheet C (k+1) (r+1)
  early : Sends middle T.early test
  carried : Through highGraph test first.foot

def birthType : Prop :=
  ∀ {d k r : ℕ} {C : Region.{u} d} {H : Height C} {W : Window H k (r+1)}
    {F : Sheet C (r+2) k} (T : Test W F), 6 ≤ d+1 → 1 ≤ k → k ≤ d+1-4 →
    Nonempty (MarkedBirth T)

end IndexGeometry.TOP08.TestMarkedBirth
