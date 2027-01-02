import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamLeftMatrix

noncomputable section
open JointTopology unitInterval SmoothManifolds.CollarData Set
open scoped ContinuousMap Manifold ContDiff
namespace IndexGeometry.TOP08.SeamNormalGlue
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec SeamSpec SeamFrames
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open TOP05.CollarSpec TOP05.PlaneBundle TOP05.Transport

def rightMatrixType : Prop :=
  ∀ {P M : Manifold}
     {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {J : Joined T F C} (G : Geometric J)
  [ConnectedSpace P] (hm : Even m) (hu : Embedded s.W u)
    (y : S.M) (hy : s.shift y = y),
  ∀ (c : Frame s.W (s.j y)) (b : Frame S.M y)
        (g : V S.b.ambient ≃ₗ[ℝ] V S.b.ambient),
      (∀ k : Fin n, tangentMap S.M.model s.W.model s.j ⟨y,b (Fin.cast S.dim.symm k)⟩ =
        ⟨s.j y,c (Fin.cast (s.dim.trans R.dim).symm k)⟩) →
      Columns S T.E T.b y b g →
      MatrixTest G (s.j y) c (S.f y).1 (rightFrame T y) g.toLinearMap.det

end IndexGeometry.TOP08.SeamNormalGlue
