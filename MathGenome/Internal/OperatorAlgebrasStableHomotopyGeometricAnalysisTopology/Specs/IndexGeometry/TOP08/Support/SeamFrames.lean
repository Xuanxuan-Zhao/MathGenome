import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatchSeam

noncomputable section
open JointTopology unitInterval
open scoped ContinuousMap
namespace IndexGeometry.TOP08.SeamFrames
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec SeamSpec TOP05.PlaneBundle TOP05.Transport
open scoped Manifold ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {P W : Manifold} {n : ℕ} {A B : Oriented (cylinder P)}
  {X : Type} [TopologicalSpace X]

def Agrees (R : Representative n A) (i : C(R.M,W)) (o : GEO12.Orientation W)
    (hw : W.dim = n) : Prop :=
  ∀ (x : R.M) (b : Frame R.M x) (c : Frame W (i x)),
    (∀ k, mfderiv R.M.model W.model i x (b k) = c (Fin.cast (R.dim.trans hw.symm) k)) →
    R.o.sign x b = o.sign (i x) c

def orderedProd {U T : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {r d : ℕ} (b : Module.Basis (Fin r) ℝ U) (c : Module.Basis (Fin d) ℝ T) :=
  (b.prod c).reindex finSumFinEquiv

abbrev Red (R : Representative n A) := Reduction (Y := P) (stabilized A R.b.extra)

def refFrame (R : Representative n A) (D : Red R) (p : cylinder P) :=
  ((blockFrame A R.b.extra p).map (D.equiv p)).reindex finSumFinEquiv

structure Ordered (R : Representative n A) (D : Red R) where
  r : ℕ
  size : ∀ p : cylinder P, (A.bundle.part (A.bundle.rank p)).rank + R.b.extra = r
  basis : Module.Basis (Fin r) ℝ D.model.F
  ori : FrameOrientation D.model
  sign : ∀ p : cylinder P, Positive ori p.1
    (basis.equiv ((refFrame R D p).reindex (finCongr (size p))) (Equiv.refl _)) ↔
      chartSign A p = 1

def padBasis (R : Representative n A) (D : Red R) (a : Ordered R D) (d : ℕ) :=
  orderedProd (orderedProd a.basis (Pi.basisFun ℝ (Fin d))) (Pi.basisFun ℝ (Fin n))

def Padded (R : Representative n A) (D : Red R) (a : Ordered R D) (d : ℕ)
    (o : FrameOrientation (paddedModel D.model d n)) : Prop :=
  ∀ y (f : D.model.F ≃ₗ[ℝ] D.model.E y),
    Positive o y ((f.prodCongr (LinearEquiv.refl ℝ _)).prodCongr (LinearEquiv.refl ℝ _)) ↔
      Positive a.ori y f

/-- The stable identifications act on ((stabilized fiber, ambient), final)
by D.equiv then d on the left and E.equiv on the right. -/
structure TransportData (R : Representative n A) (S : Representative n B)
    (x : C(X,R.M)) (y : C(X,S.M)) (i : C(R.M,W)) (j : C(S.M,W))
    [CompactSpace X] [T2Space X] (h : Path (baseMap R x) (baseMap S y)) where
  evenR : Even (R.b.ambient + n)
  evenS : Even (S.b.ambient + n)
  D : Red R
  E : Red S
  a : Ordered R D
  b : Ordered S E
  left : FrameOrientation (paddedModel D.model S.b.ambient n)
  right : FrameOrientation (paddedModel E.model R.b.ambient n)
  leftSign : Padded R D a S.b.ambient left
  rightSign : Padded S E b R.b.ambient right
  size : b.r + R.b.ambient + n = a.r + S.b.ambient + n
  d : (paddedModel D.model S.b.ambient n).Iso (paddedModel E.model R.b.ambient n)
  u : ((paddedModel (D.model.pullback (baseMap R x)) S.b.ambient n).pullback
    (projection X)).Iso ((paddedModel E.model R.b.ambient n).pullback (sweep h))
  initial : ∀ z (v : (paddedModel D.model S.b.ambient n).E (baseMap R x z)),
    (⟨sweep h (0,z),u.equiv (0,z) v⟩ : (paddedModel E.model R.b.ambient n).Total) =
      ⟨baseMap R x z,d.equiv (baseMap R x z) v⟩
  final : ∀ z (v₁ : Tangent R.M (x z)) (v₂ : Tangent S.M (y z)),
    tangentMap R.M.model W.model i ⟨x z,v₁⟩ = tangentMap S.M.model W.model j ⟨y z,v₂⟩ →
    ∀ (v : normal R.M R.b.emb (x z)) (w : normal S.M S.b.emb (y z)) (c : V n),
      (⟨sweep h (1,z),u.equiv (1,z) ((D.equiv (R.f (x z)) (R.b.iso (x z) v),
        derivative S.M S.b.emb (y z) v₂ + w.val),c)⟩ : (paddedModel E.model R.b.ambient n).Total) =
          ⟨baseMap S y z,((E.equiv (S.f (y z)) (S.b.iso (y z) w),
            derivative R.M R.b.emb (x z) v₁ + v.val),c)⟩
  transitionSign : ∀ p f, Positive left p f ↔ Positive right p
    ((((padBasis S E b R.b.ambient).equiv (padBasis R D a S.b.ambient)
      (finCongr size)).trans f).trans (d.equiv p))
  stripSign : ∀ t z f, Positive left (baseMap R x z) f ↔ Positive right (sweep h (t,z))
    ((((padBasis S E b R.b.ambient).equiv (padBasis R D a S.b.ambient)
      (finCongr size)).trans f).trans (u.equiv (t,z)))
  productOri : FrameOrientation ((paddedModel E.model R.b.ambient n).pullback
    (ContinuousMap.fst : C(P × I,P)))
  productSign : ∀ p f, Positive productOri p f ↔ Positive right p.1 f

def transportType : Prop :=
  stableComparison → orientedTransition →
  ∀ {P W : Manifold} [ConnectedSpace P] [CompactSpace P] [CompactSpace W]
    {n : ℕ} {A B : Oriented (cylinder P)} (R : Representative n A) (S : Representative n B)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : C(X,R.M)) (y : C(X,S.M)) (i : C(R.M,W)) (j : C(S.M,W)),
    Embedding R.M W i → Embedding S.M W j → ∀ hw : W.dim = n,
    i.comp x = j.comp y → (∃ e : X ≃ₕ P, baseMap R x = e.toFun) →
    ∀ o : GEO12.Orientation W, Agrees R i o hw → Agrees S j o hw →
    ∀ h : Path (baseMap R x) (baseMap S y), Nonempty (TransportData R S x y i j h)
end IndexGeometry.TOP08.SeamFrames
