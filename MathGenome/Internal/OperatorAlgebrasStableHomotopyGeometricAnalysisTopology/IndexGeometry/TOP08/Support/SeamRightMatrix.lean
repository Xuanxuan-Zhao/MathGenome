import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamRightMatrix
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamLeftMatrix

noncomputable section
open JointTopology unitInterval SmoothManifolds.CollarData Set
open scoped ContinuousMap Manifold ContDiff
namespace IndexGeometry.TOP08.SeamNormalGlue
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec SeamSpec SeamFrames
open TOP05.CollarSpec TOP05.Collars
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P M : Manifold}
open Matrix Filter Topology Bundle TOP05.PlaneBundle
open Transport
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {J : Joined T F C} (G : Geometric J) [ConnectedSpace P]

lemma fixedRight (y : S.M) (hy : s.shift y = y) (l : normal s.W u (s.j y))
    (r : V R.b.ambient) (q : Tangent S.M y) (w : normal S.M S.b.emb y) (z : V n) :
    see T F (J.iso (s.j y)) l r (splitVec S.M S.b.emb y q w) z =
      ⟨(S.f y).1,(((T.E.equiv (S.f y) (S.b.iso y w),r),z),
        splitVec s.W u (s.j y) (push s.j y q) l)⟩ := by
  have h := J.right y
  have fix : s.shift (s.shift y) = s.shift y := congrArg s.shift hy
  have e (l' : normal s.W u (s.j (s.shift y))) :=
    (h l' r q w z).trans (congrArg (fun v : V m =>
      (⟨(S.f y).1,(((T.E.equiv (S.f y) (S.b.iso y w),r),z),
        derivative s.W u (s.j y) (push s.j y q) + v)⟩ : (extended T m).Total))
      (C.stationary 1 _ fix l'))
  rw [hy] at e
  exact e l

private lemma readRight (y : S.M) (hy : s.shift y = y)
    {f : (model T).F ≃ₗ[ℝ] (model T).E (F (s.j y)).1}
    (hf : MatchesFrame (T := T) (F := F) (m := m) (s.j y) (S.f y).1 (rightFrame T y) f)
    (H : V m ≃ₗ[ℝ] V m) (i : Fin (totalRank T m))
    (l : normal s.W u (s.j y)) (r : V R.b.ambient) (t : Tangent S.M y)
    (w : normal S.M S.b.emb y) (z : V n)
    (h₁ : rightFrame T y (fullFrame T m i).1 =
      ((T.E.equiv (S.f y) (S.b.iso y w),r),z))
    (h₂ : H (fullFrame T m i).2 = splitVec s.W u (s.j y) (push s.j y t) l) :
    (adjustedFrame G (s.j y) f H i).val =
      combine l.val r (splitVec S.M S.b.emb y t w) z := by
  apply readColumn G hf
  rw [h₁,h₂]
  exact fixedRight y hy l r t w z

/-- At a stationary point the right comparison permutes the six blocks
of the tangent-first frame by an even permutation. -/
theorem rightMatrix : rightMatrixType := by
  intro P M n m A B R S a b c d inst h s T F u C J G conn hm hu y hy e b₀ g ht hg f hf
  let _ := s.compact
  obtain ⟨k,hk,l,H,hH⟩ := auxiliaryFrame hu (s.j y) e
  refine ⟨H,?_⟩
  have hw := s.dim.trans R.dim
  have hd := orderedSize S T.E T.b y
  have hkn : Even (n+k) := by rwa [← hw,← hk]
  let U := LinearEquiv.refl ℝ (V R.b.ambient)
  let L := ordered (uniformSize T m)
    (derivative s.W (padded R S (W := s.W) u) (s.j y)) e (adjustedFrame G (s.j y) f H)
  have eq : L.det = (fourMatrix H U g n).det := by
    apply sixRightDet (actualIndex (r := T.b.r) (j := R.b.ambient) hw hk rfl (uniformSize T m))
      (rightIndex hw hk hd rfl) (actualIndexVal hw hk rfl (uniformSize T m))
      (rightIndexVal hw hk hd rfl) _ _ (orderedEven S T.E T.b (S.f y)) T.evenR hkn
    intro α
    suffices he : (fun i => L i (actualIndex hw hk rfl (uniformSize T m) α)) =
        (fun i => fourMatrix H U g n i (rightIndex hw hk hd rfl α)) from
      fun i => congrFun he i
    rw [fourCol]
    rcases α with i|i|i|i|i|i <;>
      simp [L,ordered,actualIndex,actualOrder,catIndex,rightIndex,rightOrder,
        Fin.append_left,Fin.append_right,U,-Fin.cast_natAdd_left,-Pi.basisFun_apply]
    · unfold padded paddedEmbedding
      erw [NormalBundles.orientedPadding.2 s.W m u hu]
      simp [-Pi.basisFun_apply,hH,combine,zeros]
      rfl
    · erw [hg.2 i]
      simpa only [splitVec,map_zero,zero_add,Submodule.coe_zero] using
        readRight G y hy hf H
          (Fin.castAdd m (Fin.castAdd n (Fin.castAdd R.b.ambient i)))
          0 0 0 (nc S y (Fin.cast (T.b.size (S.f y)).symm i)) 0
          (by simp only [fullFrame,prodLeft,rightFrame,padBasis]
              exact Prod.ext (Prod.ext (normalCol S T.E T.b y i) rfl) rfl)
          (by simp [fullFrame,prodLeft,splitVec,push])
    · simpa only [splitVec,map_zero,zero_add,Submodule.coe_zero] using
        readRight G y hy hf H
          (Fin.castAdd m (Fin.castAdd n (Fin.natAdd T.b.r i))) 0 (Pi.basisFun ℝ _ i) 0 0 0
          (by simp [fullFrame,prodLeft,prodRight,rightFrame,padBasis]
              exact Prod.ext (Prod.ext (map_zero (normalFrame S T.E T.b (S.f y))) rfl) rfl)
          (by simp [fullFrame,prodLeft,splitVec,push])
    · simpa only [splitVec,map_zero,zero_add,Submodule.coe_zero] using
        readRight G y hy hf H
          (Fin.castAdd m (Fin.natAdd (T.b.r+R.b.ambient) i)) 0 0 0 0 (Pi.basisFun ℝ _ i)
          (by simp [fullFrame,prodLeft,prodRight,rightFrame,padBasis]
              exact Prod.ext (Prod.ext (map_zero (normalFrame S T.E T.b (S.f y))) rfl) rfl)
          (by simp [fullFrame,prodLeft,splitVec,push])
    · erw [hg.1 i]
      have hp := pushedFrame s.j y _ _ (ht i)
      simpa only [splitVec,Submodule.coe_zero,add_zero] using
        readRight G y hy hf H
          (Fin.natAdd (T.b.r+R.b.ambient+n) (Fin.cast hk.symm (Fin.castAdd k (Fin.cast hw.symm i))))
          0 0 (b₀ (Fin.cast S.dim.symm i)) 0 0
          (by simp [fullFrame,prodRight]; rfl)
          (by simp [fullFrame,prodRight,-Pi.basisFun_apply,hH,splitVec,push] at hp ⊢
              exact congrArg _ hp.symm)
    · erw [hH,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_right]
      simpa only [splitVec,map_zero,zero_add,Submodule.coe_zero] using
        readRight G y hy hf H
          (Fin.natAdd (T.b.r+R.b.ambient+n) (Fin.cast hk.symm (Fin.natAdd s.W.dim i)))
          (l i) 0 0 0 0
          (by simp [fullFrame,prodRight]; rfl)
          (by simp [fullFrame,prodRight,-Pi.basisFun_apply,hH,splitVec,push])
  change polarity L.det = _
  rw [eq,fourDet]
  change polarity (H.toLinearMap.det * ((LinearMap.id (R := ℝ)
    (M := V R.b.ambient)).det * g.toLinearMap.det)) = _
  rw [LinearMap.det_id,one_mul,NormalBundles.pol_mul (det_nonzero H) (det_nonzero g)]

end IndexGeometry.TOP08.SeamNormalGlue
