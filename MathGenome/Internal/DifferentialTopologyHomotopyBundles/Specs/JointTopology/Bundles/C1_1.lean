import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BAssociated
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOrtho

namespace JointTopology.Bundles.Operations
open Specs.Geo0702.Core.Principal Frames
universe u

def generalStatement : Prop :=
  Expected.uniqueActionType.{u} ∧
  (∀ {G X P Z : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace P] [TopologicalSpace Z] (B : PrincipalBundle G X P) (p q : Z → P),
    Continuous p → Continuous q → (∀ z, B.proj (p z) = B.proj (q z)) →
    ∃ g : C(Z,G), ∀ z, B.action.act (p z) (g z) = q z) ∧
  Associated.Expected.charts.{u} ∧ Associated.Expected.coordinates.{u} ∧
  Associated.Expected.changeBase.{u} ∧ Associated.Expected.sections.{u} ∧
  BaseChange.charts.{u} ∧ BaseChange.products.{u} ∧ BaseChange.projections.{u} ∧
  BaseChange.universal.{u} ∧ BaseChange.induced.{u} ∧ BaseChange.successive.{u} ∧
  BaseChange.productIso.{u} ∧ BaseChange.principal.{u} ∧ BaseChange.principalSuccessive.{u}

def vectorStatement : Prop :=
  ∀ {K : Type} [RCLike K] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (V W : JointTopology.VBundle K X) (f : C(Y,X)),
    (∃ e : (V.pullback f).Total ≃ₜ BundlePullbackTotal V.proj f,
      ∀ y v, (e ⟨y,v⟩).val = (y,⟨f y,v⟩)) ∧
    (∀ {D Z : Type u} [TopologicalSpace D] [TopologicalSpace Z]
      (U : JointTopology.VBundle K D) (g : C(Z,D)) (a : C(Y,Z)) (k : C(X,D))
      (b : V.MapOver U k) (h : ∀ y, g (a y) = k (f y)),
      ∃ l : (V.pullback f).MapOver (U.pullback g) a,
        ∀ y v, (⟨g (a y),l.linear y v⟩ : U.Total) = ⟨k (f y),b.linear (f y) v⟩) ∧
    (∀ {Z : Type u} [TopologicalSpace Z] (g : C(Z,Y)),
      ∃ i : ((V.pullback f).pullback g).Iso (V.pullback (f.comp g)),
        ∀ z v, i.equiv z v = v) ∧
    (∃ i : ((V.sum W).pullback f).Iso ((V.pullback f).sum (W.pullback f)),
      ∀ y v, i.equiv y v = v) ∧
    (∃ i : (V.dual.pullback f).Iso (V.pullback f).dual,
      ∀ y v, i.equiv y v = v) ∧
    (∃ i : ((V.tensor W).pullback f).Iso ((V.pullback f).tensor (W.pullback f)),
      ∀ y v, i.equiv y v = v)

def geometricStatement : Prop :=
  LinearChartsStatement.{u} ∧ MetricChartsStatement.{u} ∧ ActionsStatement ∧
  ∀ {K : Type} [RCLike K] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (V : JointTopology.VBundle K X) (f : C(Y,X)),
    (∃ e : Projective (V.pullback f) ≃ₜ BundlePullbackTotal (@Projective.base _ _ _ _ V) f,
      ∀ y l, (e ⟨y,l⟩).val = (y,⟨f y,l⟩)) ∧
    (∃ e : Flag (V.pullback f) ≃ₜ BundlePullbackTotal (@Flag.base _ _ _ _ V) f,
      ∀ y l, (e ⟨y,l⟩).val = (y,⟨f y,l⟩)) ∧
    ∀ m : V.Metric, ∃ n : (V.pullback f).Metric,
      (∀ y v w, n.inner y v w = m.inner (f y) v w) ∧
      ∀ P : ℝ → Prop, ∃ e : {a : (V.pullback f).Total // P (normSq _ n a)} ≃ₜ
        BundlePullbackTotal (fun a : {a : V.Total // P (normSq V m a)} => a.val.1) f,
        ∀ a, (e a).val.1 = a.val.1 ∧ (e a).val.2.val = ⟨f a.val.1,a.val.2⟩

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [RCLike K] {X Y Z D : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace D]
  {I : Type}

abbrev Part (r : X → I) (i : I) := {x // r x = i}

def partMap (r : X → I) (f : C(Y,X)) (i : I) :
    C(Part (r ∘ f) i, Part r i) :=
  ⟨fun y => ⟨f y.val,y.property⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩

def unionProj (r : X → I) {T : I → Type u} (p : ∀ i, T i → Part r i)
    (a : Σ i, T i) : X := (p a.1 a.2).val

def Assembled (r : X → I) (f : C(Y,X)) {T A : I → Type u}
    [∀ i, TopologicalSpace (T i)] [∀ i, TopologicalSpace (A i)]
    (p : ∀ i, T i → Part r i) (q : ∀ i, A i → Part (r ∘ f) i)
    (L : ∀ i, A i → T i) : Prop :=
  ∃ H : (Σ i, A i) ≃ₜ BundlePullbackTotal (unionProj r p) f,
    ∀ i a, (H ⟨i,a⟩).val = ((q i a).val,⟨i,L i a⟩)

def change (V : RankPieces K X) (f : C(Y,X)) : RankPieces K Y where
  rank := V.rank ∘ f
  clopen n := (V.clopen n).preimage f.continuous
  piece n := (V.piece n).pullback (partMap V.rank f n)
  rank_piece := V.rank_piece

abbrev UnionTotal (V : RankPieces K X) := onPieces V (fun _ B => B.Total)

abbrev fiberAtRank (V : RankPieces K X) (x : X) :=
  (V.piece (V.rank x)).E ⟨x,rfl⟩

def insertVec (V : RankPieces K X) (x : X) (v : fiberAtRank V x) : UnionTotal V :=
  ⟨V.rank x,⟨⟨x,rfl⟩,v⟩⟩

def LinearOver (V : RankPieces K X) (U : RankPieces K D) (k : C(X,D))
    (b : C(UnionTotal V,UnionTotal U)) : Prop :=
  ∀ x, ∃ l : fiberAtRank V x →ₗ[K] fiberAtRank U (k x),
    ∀ v, b (insertVec V x v) = insertVec U (k x) (l v)

def forgetBase (V : RankPieces K X) (f : C(Y,X))
    (a : UnionTotal (change V f)) : UnionTotal V :=
  ⟨a.1,⟨partMap V.rank f a.1 a.2.1,a.2.2⟩⟩

def rankMapsStatement : Prop :=
  ∀ {K : Type} [RCLike K] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (V : RankPieces K X) (f : C(Y,X)),
    Assembled V.rank f (fun i => (V.piece i).proj) (fun i => ((change V f).piece i).proj)
      (fun i a => ⟨partMap V.rank f i a.1,a.2⟩) ∧
    ∀ {D Z : Type u} [TopologicalSpace D] [TopologicalSpace Z]
      (U : RankPieces K D) (g : C(Z,D)) (a : C(Y,Z)) (k : C(X,D))
      (b : C(UnionTotal V,UnionTotal U)), LinearOver V U k b →
      (∀ y, g (a y) = k (f y)) →
      ∃ l : C(UnionTotal (change V f),UnionTotal (change U g)),
        LinearOver (change V f) (change U g) a l ∧
        ∀ t, forgetBase U g (l t) = b (forgetBase V f t)

def pairRank (V W : RankPieces K X) (x : X) := (V.rank x,W.rank x)

def leftPart (V W : RankPieces K X) (i : ℕ × ℕ) : VBundle K (Part (pairRank V W) i) :=
  (V.piece i.1).pullback (⟨fun x => ⟨x.val,congrArg Prod.fst x.property⟩,
    continuous_subtype_val.subtype_mk _⟩ : C(Part (pairRank V W) i,Part V.rank i.1))

def rightPart (V W : RankPieces K X) (i : ℕ × ℕ) : VBundle K (Part (pairRank V W) i) :=
  (W.piece i.2).pullback (⟨fun x => ⟨x.val,congrArg Prod.snd x.property⟩,
    continuous_subtype_val.subtype_mk _⟩ : C(Part (pairRank V W) i,Part W.rank i.2))

def rankAlgebraStatement : Prop :=
  ∀ {K : Type} [RCLike K] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (V W : RankPieces K X) (f : C(Y,X)),
    let A := change V f
    let B := change W f
    (∀ i, IsClopen {x | pairRank V W x = i}) ∧
    Assembled V.rank f (fun i => (V.piece i).dual.proj) (fun i => (A.piece i).dual.proj)
      (fun i a => ⟨partMap V.rank f i a.1,a.2⟩) ∧
    Assembled (pairRank V W) f
      (fun i => ((leftPart V W i).sum (rightPart V W i)).proj)
      (fun i => ((leftPart A B i).sum (rightPart A B i)).proj)
      (fun i a => ⟨partMap (pairRank V W) f i a.1,a.2⟩) ∧
    Assembled (pairRank V W) f
      (fun i => ((leftPart V W i).tensor (rightPart V W i)).proj)
      (fun i => ((leftPart A B i).tensor (rightPart A B i)).proj)
      (fun i a => ⟨partMap (pairRank V W) f i a.1,a.2⟩)

def rankGeometryStatement : Prop :=
  ∀ {K : Type} [RCLike K] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (V : RankPieces K X) (f : C(Y,X)),
    let A := change V f
    Assembled V.rank f (fun i => @Projective.base _ _ _ _ (V.piece i))
      (fun i => @Projective.base _ _ _ _ (A.piece i))
      (fun i a => ⟨partMap V.rank f i a.base,a.line⟩) ∧
    Assembled V.rank f (fun i => @Flag.base _ _ _ _ (V.piece i))
      (fun i => @Flag.base _ _ _ _ (A.piece i))
      (fun i a => ⟨partMap V.rank f i a.base,a.flag⟩) ∧
    ∀ m : ∀ i, (V.piece i).Metric, ∃ n : ∀ i, (A.piece i).Metric,
      ∃ hn : ∀ i y v w, (n i).inner y v w = (m i).inner (partMap V.rank f i y) v w,
      ∀ P : ℝ → Prop, Assembled V.rank f
        (fun i (a : {a : (V.piece i).Total // P (normSq _ (m i) a)}) => a.val.1)
        (fun i (a : {a : (A.piece i).Total // P (normSq _ (n i) a)}) => a.val.1)
        (fun i a => ⟨⟨partMap V.rank f i a.val.1,a.val.2⟩,by
          have h := a.property
          unfold normSq at h
          rw [hn] at h
          exact h⟩)
end
end JointTopology.Bundles.Operations
