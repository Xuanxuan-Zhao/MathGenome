import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamNormalGlue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamFrames

noncomputable section
open JointTopology unitInterval SmoothManifolds.CollarData Set
open scoped ContinuousMap Manifold ContDiff
namespace IndexGeometry.TOP08.SeamNormalGlue
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec SeamSpec SeamFrames
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P M : Manifold}
open TOP05.CollarSpec TOP05.PlaneBundle TOP05.Transport
def tangentTurn (U : Type) [AddCommGroup U] [Module ℝ U] (t : I) :
    (U × U) ≃ₗ[ℝ] (U × U) := by
  let θ := Real.pi*t.val/2
  let a := Real.cos θ
  let b := Real.sin θ
  have he : b*b + a*a = 1 := by simpa only [sq] using Real.sin_sq_add_cos_sq θ
  have cancel (x y : U) :
      b • (b • x + a • y) - a • (b • y - a • x) = x := by
    calc
      _ = (b*b+a*a) • x := by
        rw [smul_add,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul,add_smul,mul_comm a b]
        abel
      _ = x := by rw [he,one_smul]
  have cancel' (x y : U) :
      a • (b • x + a • y) + b • (b • y - a • x) = y := by
    calc
      _ = (b*b+a*a) • y := by
        rw [smul_add,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul,add_smul,mul_comm a b]
        abel
      _ = y := by rw [he,one_smul]
  refine { toFun := fun p => (b • p.1 + a • p.2,b • p.2 - a • p.1)
           invFun := fun p => (b • p.1 - a • p.2,a • p.1 + b • p.2)
           map_add' := ?_
           map_smul' := ?_
           left_inv := ?_
           right_inv := ?_ }
  · intro p q
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,smul_add] <;> abel
  · intro r p
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,
      smul_add,smul_sub,smul_comm a r,smul_comm b r]
  · rintro ⟨x,y⟩
    exact Prod.ext (cancel x y) (cancel' x y)
  · rintro ⟨x,y⟩
    apply Prod.ext
    · change b • (b • x - a • y) + a • (a • x + b • y) = x
      rw [add_comm (a • x),add_comm]
      exact cancel' y x
    · change b • (a • x + b • y) - a • (b • x - a • y) = y
      rw [add_comm (a • x)]
      exact cancel y x

section Joined
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h)
  (F : C(s.W,P × I)) {u : s.W → V m} (C : Collapse s u)

abbrev Input (R : Representative n A) (S : Representative n B) {W : Manifold}
    (u : W → V m) (p : W) :=
  normal W u p × V R.b.ambient × V S.b.ambient × V n

abbrev Comparison (u : s.W → V m) (p : s.W) :=
  Input R S (W := s.W) u p ≃ₗ[ℝ] (extended T m).E (F p).1

def see {p : s.W} (e : Comparison T F u p) (l : normal s.W u p)
    (r : V R.b.ambient) (q : V S.b.ambient) (z : V n) : (extended T m).Total :=
  ⟨(F p).1,e (l,r,q,z)⟩

def IsLeft (x : R.M) (e : Comparison T F u (s.i x)) : Prop :=
  ∀ (l : normal s.W u (s.i x)) (r : Tangent R.M x)
      (v : normal R.M R.b.emb x) (q : V S.b.ambient) (z : V n),
    see T F e l (splitVec R.M R.b.emb x r v) q z =
      ⟨(R.f x).1,(T.d.equiv (R.f x).1 ((T.D.equiv (R.f x) (R.b.iso x v),q),z),
        splitVec s.W u (s.i x) (-(push s.i x r)) l)⟩

def IsRight (y : S.M) (e : Comparison T F u (s.j (s.shift y))) : Prop :=
  ∀ (l : normal s.W u (s.j (s.shift y))) (r : V R.b.ambient)
      (q : Tangent S.M y) (w : normal S.M S.b.emb y) (z : V n),
    see T F e l r (splitVec S.M S.b.emb y q w) z =
      ⟨(S.f y).1,(((T.E.equiv (S.f y) (S.b.iso y w),r),z),
        derivative s.W u (s.j y) (push s.j y q) + (C.move (1,s.shift y) l).val)⟩

def IsStrip (t : I) (x : M) (e : Comparison T F u (s.j (s.strip (t,x)))) : Prop :=
  ∀ (l : normal s.W u (s.j (s.strip (t,x))))
      (r : Tangent R.M (edge a x)) (q : Tangent S.M (edge b x))
      (v : normal R.M R.b.emb (edge a x)) (w : normal S.M S.b.emb (edge b x)) (z : V n)
      (r' : Tangent S.M (edge b x)),
    tangentMap R.M.model s.W.model s.i ⟨edge a x,r⟩ =
      tangentMap S.M.model s.W.model s.j ⟨edge b x,r'⟩ →
    let turn := tangentTurn _ t (r',q)
    see T F e l (splitVec R.M R.b.emb (edge a x) r v) (splitVec S.M S.b.emb (edge b x) q w) z =
      ⟨sweep h (t,x),(T.u.equiv (t,x)
        ((T.D.equiv (R.f (edge a x)) (R.b.iso (edge a x) v),
          splitVec S.M S.b.emb (edge b x) turn.1 w),z),
        derivative s.W u (s.j (edge b x)) (push s.j (edge b x) turn.2) +
          (C.move (1,s.strip (t,x)) l).val)⟩

structure Joined where
  iso : ∀ p, Comparison T F u p
  left : ∀ x, IsLeft T F x (iso (s.i x))
  right : ∀ y, IsRight T F C y (iso (s.j (s.shift y)))
  strip : ∀ t x, IsStrip T F C t x (iso (s.j (s.strip (t,x))))

end Joined
section Pad
variable {W : Manifold} {m d j n : ℕ}
def paddedEmbedding (u : W → V m) (k : ℕ) (w : W) := Fin.append (u w) (0 : V k)
end Pad
section Geometric
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {X : Type} [TopologicalSpace X]

abbrev padded (R : Representative n A) (S : Representative n B)
    {W : Manifold} (u : W → V m) := paddedEmbedding (W := W) u (padSize R S)

structure Geometric (J : Joined T F C) where
  iso : ∀ p, normal s.W (padded R S (W := s.W) u) p ≃ₗ[ℝ] (extended T m).E (F p).1
  reads : ∀ p l r q z, ((iso p).symm (J.iso p (l,r,q,z))).val = combine l.val r q z
  families : ∀ {X : Type} [TopologicalSpace X] (x : C(X,s.W))
    (v : ∀ z, normal s.W (padded R S (W := s.W) u) (x z)),
    Continuous (fun z => (v z).val) ↔
    Continuous (fun z => (⟨(F (x z)).1,iso (x z) (v z)⟩ : (extended T m).Total))

end Geometric
section Signs
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {J : Joined T F C} (G : Geometric J) (D : Target T m)
  [ConnectedSpace P] (hm : Even m) (o : GEO12.Orientation s.W)

open Transport
abbrev totalRank (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h) (m : ℕ) :=
  T.b.r + R.b.ambient + n + m

abbrev fullFrame (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h) (m : ℕ) :=
  orderedProd (padBasis S T.E T.b R.b.ambient) (Pi.basisFun ℝ (Fin m))

abbrev FrameAt (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h)
    (u : s.W → V m) (p : s.W) :=
  Module.Basis (Fin (totalRank T m)) ℝ (normal s.W (padded R S (W := s.W) u) p)

lemma uniformSize (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h)
    (m : ℕ) [ConnectedSpace P] :
    m + padSize R S = s.W.dim + totalRank T m := by
  have := modelSize S T.E T.b
  unfold padSize totalRank
  rw [s.dim,R.dim]
  omega

def adjustedFrame (p : s.W) (g : (model T).F ≃ₗ[ℝ] (model T).E (F p).1)
    (H : V m ≃ₗ[ℝ] V m) : FrameAt T u p :=
  (fullFrame T m).map ((g.prodCongr H).trans (G.iso p).symm)

end Signs
section MatrixChecks
open Transport
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {J : Joined T F C} (G : Geometric J) (D : Target T m)
  [ConnectedSpace P] (hm : Even m) (o : GEO12.Orientation s.W)

def MatchesFrame (p : s.W) (y : P) (g : (model T).F ≃ₗ[ℝ] (model T).E y)
    (f : (model T).F ≃ₗ[ℝ] (model T).E (F p).1) : Prop :=
  ∀ v w, (⟨(F p).1,(f v,w)⟩ : (extended T m).Total) = ⟨y,(g v,w)⟩

def MatrixTest (p : s.W) (c : Frame s.W p) (y : P)
    (g : (model T).F ≃ₗ[ℝ] (model T).E y) (d : ℝ) : Prop :=
  ∀ f, MatchesFrame (T := T) (F := F) (m := m) p y g f →
    ∃ H : V m ≃ₗ[ℝ] V m, polarity (ordered (uniformSize T m)
      (derivative s.W (padded R S (W := s.W) u) p) c (adjustedFrame G p f H)).det =
        polarity H.toLinearMap.det * polarity d

def leftFrame (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h) (x : R.M) :
    (model T).F ≃ₗ[ℝ] (model T).E (R.f x).1 :=
  (((padBasis S T.E T.b R.b.ambient).equiv (padBasis R T.D T.a S.b.ambient)
    (finCongr T.size)).trans (((normalFrame R T.D T.a (R.f x)).prodCongr
      (LinearEquiv.refl ℝ _)).prodCongr (LinearEquiv.refl ℝ _))).trans (T.d.equiv (R.f x).1)

def rightFrame (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h) (y : S.M) :
    (model T).F ≃ₗ[ℝ] (model T).E (S.f y).1 :=
  ((normalFrame S T.E T.b (S.f y)).prodCongr
      (LinearEquiv.refl ℝ _)).prodCongr (LinearEquiv.refl ℝ _)

def Columns (R : Representative n A) (D : Red R) (a : Ordered R D)
    (x : R.M) (b : Frame R.M x) (g : V R.b.ambient ≃ₗ[ℝ] V R.b.ambient) : Prop :=
  let hd := orderedSize R D a x
  (∀ k : Fin n, g (Pi.basisFun ℝ _ (Fin.cast hd.symm (Fin.castAdd a.r k))) =
    derivative R.M R.b.emb x (b (Fin.cast R.dim.symm k))) ∧
  (∀ k : Fin a.r, g (Pi.basisFun ℝ _ (Fin.cast hd.symm (Fin.natAdd n k))) =
    (nc R x (Fin.cast (a.size (R.f x)).symm k)).val)

def leftMatrixType : Prop :=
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
    (x : R.M)
    , ∀ (c : Frame s.W (s.i x)) (b : Frame R.M x)
        (g : V R.b.ambient ≃ₗ[ℝ] V R.b.ambient),
      (∀ k : Fin n, tangentMap R.M.model s.W.model s.i ⟨x,b (Fin.cast R.dim.symm k)⟩ =
        ⟨s.i x,c (Fin.cast (s.dim.trans R.dim).symm k)⟩) →
      Columns R T.D T.a x b g →
      MatrixTest G (s.i x) c (R.f x).1 (leftFrame T x) g.toLinearMap.det
end MatrixChecks
end IndexGeometry.TOP08.SeamNormalGlue
