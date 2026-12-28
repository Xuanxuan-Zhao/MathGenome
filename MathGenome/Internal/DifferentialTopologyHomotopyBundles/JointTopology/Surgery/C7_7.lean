import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C7_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDoubleTangent
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C7_4
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.BoundaryNormal
open SmoothManifolds ModelData AtlasData DifferentialData BundleData BundleOperationsData
  TangentData TangentBundleData StableNormalDefs HandleData DoubleTangent BoundaryOrientationData
  Set Topology OrientationData C3_1 BundleOperations SStabilize FrameData Filter
open private tangentChange from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DSubbundles
set_option maxHeartbeats 500000


private lemma quotientBijective {U V F : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup F] [Module ℝ F]
    (e : (U × V) ≃ₗ[ℝ] F) (d : U →ₗ[ℝ] F) (hd : ∀ x, d x = e (x,0)) :
    Function.Bijective (d.range.mkQ.comp (e.toLinearMap.comp (LinearMap.inr ℝ U V))) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero d.range).mp
      (show d.range.mkQ (e (0,v)) = 0 from hv)
    rw [hd] at hx
    exact congrArg Prod.snd (e.injective hx.symm)
  · intro z
    obtain ⟨w,rfl⟩ := d.range.mkQ_surjective z
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective w
    refine ⟨v,?_⟩
    have h : d.range.mkQ (e (u,0)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨u,hd u⟩
    change d.range.mkQ (e (0,v)) = d.range.mkQ (e (u,v))
    conv_rhs => rw [show (u,v) = (u,0) + (0,v) by simp, map_add, map_add, h, zero_add]

private lemma quotientSmooth {m p r : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
    {S : Manifold m a X} {ι κ : Type} {E F U : X → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean p) E)]
    [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean r) F)]
    (B : BundleData.SmoothVectorBundle S p ι E) (H : BundleData.SmoothVectorBundle S r κ F)
    (d : ∀ x, U x →ₗ[ℝ] F x)
    (Q : QuotientData.SmoothQuotient.{0,0,0,0,0} H (fun x => (d x).range) m)
    (e : ∀ x, (U x × E x) ≃ₗ[ℝ] F x) (hd : ∀ x v, d x v = e x (v,0))
    (hs : IsSmooth B.totalManifold H.totalManifold (fun z => ⟨z.proj,e z.proj (0,z.snd)⟩)) :
    letI := Q.topology
    ∃ h : BundleDefs.Isomorphism B Q.bundle,
      ∀ x v, h.val x v = (d x).range.mkQ (e x (0,v)) := by
  let := Q.topology
  let L := fun x => (d x).range.mkQ.comp ((e x).toLinearMap.comp (LinearMap.inr ℝ _ _))
  let g := fun x => LinearEquiv.ofBijective (L x) (quotientBijective (e x) (d x) (hd x))
  have hq : IsSmooth B.totalManifold Q.bundle.totalManifold
      (fun z => ⟨z.proj,g z.proj z.snd⟩) := compose hs Q.projection_smooth
  exact ⟨⟨g,NormalSplit.columns B Q.bundle ⟨L,hq⟩,
    NormalSplit.columns Q.bundle B ⟨fun x => (g x).symm.toLinearMap,
      MetricSplittings.inverse_smooth B Q.bundle g hq⟩⟩,fun _ _ => rfl⟩
set_option maxHeartbeats 1100000 in
theorem quotient : quotientType := by
  intro m r p a X _ S A ι E _ _ _ i hi B e he N
  obtain ⟨hd,V,T,ht⟩ := he
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  have hs : IsSmooth B.totalManifold N.pullback.space.bundle.totalManifold
      (fun z => ⟨z.proj,e z.proj (0,z.snd)⟩) := by
    refine pullback_smooth_lift N.ambientRealization.space.bundle N.pullback B.totalManifold
      Bundle.TotalSpace.proj (fun z => e z.proj (0,z.snd)) B.projection_smooth ?_
    intro z
    let := T.space.topology
    exact @manifoldContDiffAt_comp _ _ _ _ _ _ _ _ _ _ T.space.topology
      N.ambientRealization.space.topology _ _ _ _
      T.space.bundle.totalManifold.smoothStructure.property.1.1 _ _ _
      (ht z) (tangentChange T N.ambientRealization _)
  have aux := quotientSmooth (U := TangentData.TangentSpace S)
    (F := fun x => TangentData.TangentSpace A (i x)) B N.pullback.space.bundle
    N.differential N.quotient e (fun x v => LinearMap.congr_fun
      ((differential_exists S A i hi.1 x).unique (N.isDifferential x) (hd x)) v) hs
  exact aux

theorem independence : independenceType := by
  rintro m p q a X _ S ι κ E F _ _ _ _ _ _ B C ⟨r,A,ha,i,hi,e,he⟩ ⟨s,D,hb,j,hj,f,hf⟩
  obtain ⟨I⟩ := (NormalSplit.split ha hi).1
  obtain ⟨J⟩ := (NormalSplit.split hb hj).1
  let := I.ambientRealization.space.topology
  let := I.pullback.space.topology
  let := I.quotient.topology
  let := J.ambientRealization.space.topology
  let := J.pullback.space.topology
  let := J.quotient.topology
  obtain ⟨u,_⟩ := quotient hi B e he I
  obtain ⟨v,_⟩ := quotient hj C f hf J
  exact stableTrans B I.quotient.bundle C (StableData.stableOfIso _ _ u)
    (stableTrans I.quotient.bundle J.quotient.bundle C
      (StableData.independence (ha := ha) (hb := hb) (hi := hi) (hj := hj) I J)
      (stableSymm C J.quotient.bundle (StableData.stableOfIso _ _ v)))

open ConstantRankData in
private lemma liftNormal {m r : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
    {S : Manifold m a X} {ι κ : Type} {E F : X → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean m) E)]
    [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean r) F)]
    (B : BundleData.SmoothVectorBundle S m ι E) (H : BundleData.SmoothVectorBundle S r κ F)
    (L : ∀ x, E x →ₗ[ℝ] F x)
    (hL : IsSmooth B.totalManifold H.totalManifold (fun z => ⟨z.proj,L z.proj z.snd⟩))
    (hinj : ∀ x, Function.Injective (L x))
    (Q : QuotientData.SmoothQuotient.{0,0,0,0,0} H (fun x => (L x).range) m) :
    letI := Q.topology
    ∃ e : ∀ x, (E x × QuotientData.QuotientFiber (E := F) (fun y => (L y).range) x)
      ≃ₗ[ℝ] F x,
      (∀ x v, e x (v,0) = L x v) ∧
      (∀ x v, (L x).range.mkQ (e x (0,v)) = v) ∧
      IsSmooth Q.bundle.totalManifold H.totalManifold (fun z => ⟨z.proj,e z.proj (0,z.snd)⟩) := by
  let := Q.topology
  let q : SmoothBundleMorphism H Q.bundle :=
    ⟨QuotientData.quotientProjection (E := F) (fun y => (L y).range),Q.projection_smooth⟩
  obtain ⟨t,ht,hs⟩ := MetricSplittings.shortExact_splitting B H Q.bundle ⟨L,hL⟩ q hinj
    (fun x => (L x).range.mkQ_surjective) (fun x => (Submodule.ker_mkQ _).symm)
  obtain ⟨V⟩ := exists_directSum B Q.bundle
  let := V.space.topology
  obtain ⟨u,hu⟩ := hs V
  have eq (x) (v) : u.equiv x (0,v) = t.linearMap x v := by rw [hu]; simp
  refine ⟨u.equiv,fun x v => by rw [hu]; simp,fun x v => ?_,?_⟩
  · rw [eq]
    exact LinearMap.congr_fun (ht x) v
  · simp only [eq]
    exact t.smooth

private lemma alongCopy {m r p : ℕ} {W Y : Body.{0} m} [CompactSpace W.X]
    {l : W.X → Y.X} (hl : IsSmoothEmbedding W.smooth Y.smooth l)
    {A : Manifold r .euclidean (ModelData.Euclidean r)}
    {i : Y.X → ModelData.Euclidean r} (hi : IsSmoothEmbedding Y.smooth A i)
    {ι : Type} {E : Y.X → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean p) E)]
    (B : BundleData.SmoothVectorBundle Y.smooth p ι E)
    (P : PullbackBundle B W.smooth l)
    (q : ∀ x, TangentData.TangentSpace A (i x) → E x)
    (u : ∀ x, (TangentData.TangentSpace Y.smooth x × E x) ≃ₗ[ℝ] TangentData.TangentSpace A (i x))
    (d : ∀ x, TangentData.TangentSpace Y.smooth x →ₗ[ℝ] TangentData.TangentSpace A (i x))
    (hd : ∀ x, IsDifferential Y.smooth A i x (d x))
    (hu : ∀ x v, u x (v,0) = d x v)
    {T : TangentBundleStructure A} (R : TangentRealization T)
    (hs : letI := R.space.topology
          IsSmooth B.totalManifold R.space.bundle.totalManifold (fun z => ⟨i z.proj,u z.proj (0,z.snd)⟩))
    (hq : ∀ x v, q x (u x (0,v)) = v) :
    letI := P.space.topology
    ∃ h : IsSmoothEmbedding W.smooth A (i ∘ l), ∃ e, Splits h P.space.bundle e ∧
      ∀ x v, q (l x) (e x (0,v)) = v := by
  let := P.space.topology
  let := R.space.topology
  obtain ⟨_,L,hL,_⟩ := restrictEmbedding W.smooth Y.smooth l hl
  let e := fun x => ((L x).prodCongr (LinearEquiv.refl ℝ (E (l x)))).trans (u (l x))
  have eq (x) (v) : e x (0,v) = u (l x) (0,v) := by
    change u (l x) (L x 0,v) = _
    rw [map_zero]
  refine ⟨((paramEmb hl).comp (paramEmb hi)).embedding,e,⟨?_,T,R,?_⟩,?_⟩
  · intro x
    have h : (e x).toLinearMap.comp (LinearMap.inl ℝ _ _) =
        (d (l x)).comp (L x).toLinearMap := LinearMap.ext fun v => hu (l x) (L x v)
    rw [h]
    exact differential_comp _ _ _ l i hl.1 hi.1 x _ _ (hL x) (hd _)
  · simp only [eq]
    exact compose P.canonical_smooth hs
  · intro x v
    rw [eq]
    exact hq (l x) v

open ConstantRankData in
set_option maxHeartbeats 500000 in
theorem restriction : restrictionType := by
  intro m W Y hw l hl
  let := hw
  refine ⟨StableData.existence Y.smooth,?_⟩
  intro r A std i hi N
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  let := N.sourceRealization.space.topology
  refine ⟨exists_pullback N.quotient.bundle W.smooth l hl.1,?_⟩
  intro P
  let := P.space.topology
  let H := N.pullback.space.bundle
  let D := N.sourceRealization.space.bundle
  obtain ⟨u,hu,hq,hs⟩ := liftNormal D H N.differential N.differential_smooth N.injective N.quotient
  have sm := compose hs N.pullback.canonical_smooth
  have a1 := alongCopy (W := W) (Y := Y) hl hi N.quotient.bundle P
  let proj := fun (x : Y.X) (v : TangentData.TangentSpace A (i x)) => (N.differential x).range.mkQ v
  have a2 := a1 proj
  have a3 := a2 u N.differential N.isDifferential hu (T := N.ambientTangent) N.ambientRealization
  have aux := a3 sm hq
  exact aux

theorem collars : collarsType := by
  intro n W
  obtain ⟨B,h,J,_⟩ := DCollar.full W
  exact ⟨B,h,⟨J⟩⟩

open DGlue GlueData BoundaryOrientations

theorem emptySeam : emptySeamType := by
  intro W hw
  obtain ⟨c,S,b,l,r,h⟩ := DGlue.zero W W hw hw
  refine ⟨S,⟨c,b⟩,embeddingOfMatches l.1.isEmbedding (smoothOfMatches l.1.continuous l.2) l.2,
    embeddingOfMatches r.1.isEmbedding (smoothOfMatches r.1.continuous r.2) r.2,?_⟩
  intro o
  obtain ⟨q,u,v⟩ := h o (opposite o)
  exact ⟨opposite o,q,oppositeVal o,u,v⟩

private lemma signedId {n : ℕ} {X : Type} [TopologicalSpace X]
    {B : Manifold n .euclidean X} (o : Orientation B) : signed o o id false :=
  fun x => ⟨LinearEquiv.refl ℝ _,differential_id _ _,detId (o.val x)⟩

theorem orientedDouble : orientedDoubleType := by
  intro n W hw B hb J
  let := hw
  have cb := isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary W.smooth).isCompact
  let A : HandleData.Closed n := ⟨⟨_,.euclidean,B⟩,cb,intrinsicBoundary_euclidean B⟩
  have idEmb : IsSmoothEmbedding B B id :=
    embeddingOfMatches IsEmbedding.id (identitySmooth B) (fun _ _ _ _ _ _ => Iff.rfl)
  let F : Face W A := ⟨id,B,hb,idEmb,by rw [range_id]; exact isClopen_univ⟩
  let D : Input n := ⟨W,W,hw,hw,A,A,F,F,J,J,id,
    identitySmooth B,id,identitySmooth B,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨Q⟩ := DGlue.topology D
  obtain ⟨k,S,hl,hr,_,_,hs,bd,orient⟩ := DGlue.glue D Q
  refine ⟨⟨Q.Y,k,S⟩,Q.i,Q.j,Q.seam,⟨Q.compact,?_⟩,Q.quotient,?_,hl,hr,hs,
    Q.minus,Q.plus,restrictEmbedding _ _ _ hl,restrictEmbedding _ _ _ hr,?_⟩
  · have he : boundary W.smooth \ range F.map = ∅ :=
      sdiff_eq_empty.mpr (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    change boundary S = ∅
    rw [bd]
    change Q.i '' (boundary W.smooth \ range F.map) ∪ Q.j '' (boundary W.smooth \ range F.map) = ∅
    rw [he,image_empty,image_empty,union_empty]
  · intro x y
    refine (Q.meet x y).trans ?_
    change (∃ a : boundary W.smooth, a.val = x ∧ a.val = y) ↔ _
    simp [and_comm]
  · intro o
    obtain ⟨b,hb'⟩ := getInduced F o
    have rev : reverses D o (opposite o) :=
      ⟨b,opposite b,b,opposite b,hb',oppositeBoundary hb',signedId b,signedId (opposite b),
        changeSign (signedId b) _ (oppositeVal b)⟩
    obtain ⟨q,u,v⟩ := orient o _ rev
    exact ⟨opposite o,q,oppositeVal o,u,v⟩

section
variable {m p : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
  {S : Manifold m a X} {ι : Type} {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean p) E)]
  (C : BundleData.SmoothVectorBundle S p ι E)

private lemma projections (R : TrivialBundle S 1)
    (V : letI := R.val.topology; DirectSumBundle R.val.bundle C) :
    letI := R.val.topology
    letI := V.space.topology
    IsSmooth V.space.bundle.totalManifold R.val.bundle.totalManifold
      (fun z => ⟨z.proj,z.snd.1⟩) ∧
    IsSmooth V.space.bundle.totalManifold C.totalManifold (fun z => ⟨z.proj,z.snd.2⟩) := by
  let := R.val.topology
  let := V.space.topology
  let B := V.space.bundle
  constructor
  · apply MetricSplittings.smooth_of_columns B R.val.bundle (fun x => LinearMap.fst ℝ _ _)
    intro x
    obtain ⟨i,hi⟩ := B.covers x
    obtain ⟨j,hj⟩ := R.val.bundle.covers x
    exact ⟨i,j,hi,hj,fun k => ((regularSum R.val.bundle C V x _).mp
      (regularFrame B x i hi (Pi.single k 1))).1 j hj⟩
  · apply MetricSplittings.smooth_of_columns B C (fun x => LinearMap.snd ℝ _ _)
    intro x
    obtain ⟨i,hi⟩ := B.covers x
    obtain ⟨j,hj⟩ := C.covers x
    exact ⟨i,j,hi,hj,fun k => ((regularSum R.val.bundle C V x _).mp
      (regularFrame B x i hi (Pi.single k 1))).2 j hj⟩

private lemma addAlong {k : ℕ} {b : ModelKind} {Z : Type} [TopologicalSpace Z]
    {G : Manifold k b Z} {f : Z → X} (hf : IsSmooth G S f)
    {u v : ∀ z, E (f z)}
    (hu : IsSmooth G C.totalManifold (fun z => ⟨f z,u z⟩))
    (hv : IsSmooth G C.totalManifold (fun z => ⟨f z,v z⟩)) :
    IsSmooth G C.totalManifold (fun z => ⟨f z,u z + v z⟩) := by
  intro z
  obtain ⟨j,hj⟩ := C.covers (f z)
  have coord (w : ∀ z, E (f z)) (h : IsSmooth G C.totalManifold (fun z => ⟨f z,w z⟩)) :=
    (Frames.trivializationCoordinates_smoothAt C j ⟨f z,w z⟩ hj).comp
      (g := fun y => ⟨f y,w y⟩) (x := z) C.totalManifold.smoothStructure.property.1.1 (h z)
  apply Frames.smoothAt_from_trivialization C G.smoothStructure.property.1 j hj (hf z)
    (((coord u hu).prod (coord v hv)).postcomp (contDiff_fst.add contDiff_snd)) (fun _ => rfl)
  filter_upwards [(hf z).1.eventually (((bundlePresentation C).isOpen_domain j).eventually_mem hj)]
    with y hy
  exact map_add (C.fiberCoordinates j (f y) hy) _ _

end

private lemma lineCoord {n : ℕ} {X : Type} [TopologicalSpace X]
    {B : Manifold n .euclidean X} (R : TrivialBundle B 1) :
    letI := R.val.topology
    ∀ z : Bundle.TotalSpace (ModelData.Euclidean 1) (fun _ : X => ModelData.Euclidean 1),
      VectorSmoothAt R.val.bundle.totalManifold.smoothStructure.val (fun y => y.snd 0) z := by
  let := R.val.topology
  intro z
  have h := Frames.trivializationCoordinates_smoothAt R.val.bundle () z
    (by rw [R.property.1]; trivial)
  apply (h.postcomp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff).congr
  exact Eventually.of_forall fun y => congrFun (R.property.2 y.proj y.snd) 0

private lemma vertical {n : ℕ} {X : Type} [TopologicalSpace X]
    {B : Manifold n .euclidean X} {W : Body.{0} (n+1)} {i : X → W.X}
    {J : Collar B W i} {D} (hd : CollarFrame B W i J D)
    (R : TrivialBundle B 1) {U : TangentBundleStructure W.smooth} (H : TangentRealization U) :
    letI := R.val.topology
    letI := H.space.topology
    IsSmooth R.val.bundle.totalManifold H.space.bundle.totalManifold
      (fun z => ⟨i z.proj,D z.proj (0,z.snd 0)⟩) := by
  obtain ⟨r,g,S,_,_,hz,hf,L,hL,P,_,⟨eq,hD,_⟩,hc⟩ := hd
  let z := fun x : X => (x,(0 : unitInterval))
  let f := fun p : X × unitInterval => J.j (p.1,g p.2)
  obtain ⟨T⟩ := SmoothManifolds.TangentBundle.exists_bundle S
  obtain ⟨Q⟩ := exists_tangentRealization S T
  let := Q.space.topology
  let := R.val.topology
  let := H.space.topology
  have hp : IsSmooth R.val.bundle.totalManifold Q.space.bundle.totalManifold
      (fun y => ⟨z y.proj,P y.proj (0,y.snd 0)⟩) := by
    intro y
    obtain ⟨c,hc',hy⟩ := B.smoothStructure.property.1.1 y.proj
    obtain ⟨d,hd,hs,_,he⟩ := hc c hc'
    let j : TangentIndex S := ⟨d,hd⟩
    have hj : z y.proj ∈ Q.space.bundle.baseSet j := by
      rw [Q.baseSet]
      exact hs _ hy zero_lt_one
    have hb := compose R.val.bundle.projection_smooth hz
    let axis : ModelData.Euclidean (n+1) := Pi.single (Fin.last n) (1 : ℝ)
    apply Frames.smoothAt_from_trivialization Q.space.bundle
      R.val.bundle.totalManifold.smoothStructure.property.1 j hj (hb y)
      ((lineCoord R y).postcomp (h := fun t => t • axis) (contDiff_id.smul contDiff_const))
      (fun _ => rfl)
    filter_upwards [(R.val.bundle.projection_smooth y).1.eventually
      (c.open_source.eventually_mem hy)] with w hw
    have hw' : z w.proj ∈ d.source := hs _ hw zero_lt_one
    rw [Q.coordinates j _ hw']
    have key := he w.proj hw _ _
      (coordinateDerivationEquiv_isChartCoordinates B _ c hc' hw)
      (T.fiberCoordinates.isCoordinates d hd _ hw') 0 (w.snd 0)
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · exact key.2.trans (by simp [axis])
    · exact (key.1 l).trans (by simp [axis,Fin.castSucc_ne_last])
  obtain ⟨M,hM,_,hm⟩ := TangentResults.differential Q H f hf
  have same : M = fun x => (L x).toLinearMap := funext fun x =>
    (differential_exists S W.smooth f hf x).unique (hM x) (hL.1 x)
  rw [same] at hm
  have transport (k l : X → W.X) (h : k = l)
      (F : ∀ x, (TangentData.TangentSpace B x × ℝ) ≃ₗ[ℝ] TangentData.TangentSpace W.smooth (k x))
      (G : ∀ x, (TangentData.TangentSpace B x × ℝ) ≃ₗ[ℝ] TangentData.TangentSpace W.smooth (l x))
      (e : G = h ▸ F) :
      IsSmooth R.val.bundle.totalManifold H.space.bundle.totalManifold
        (fun y => ⟨k y.proj,F y.proj (0,y.snd 0)⟩) →
      IsSmooth R.val.bundle.totalManifold H.space.bundle.totalManifold
        (fun y => ⟨l y.proj,G y.proj (0,y.snd 0)⟩) := by
    subst l; subst G; exact id
  exact transport (f ∘ z) i eq (fun x => (P x).trans (L (z x))) D hD (compose hp hm)

private lemma addLine {n p : ℕ} {X : Type} [TopologicalSpace X]
    {B : Manifold n .euclidean X} {ι : Type} {E : X → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean p) E)]
    (C : BundleData.SmoothVectorBundle B p ι E) (R : TrivialBundle B 1)
    (V : letI := R.val.topology; DirectSumBundle R.val.bundle C) :
    letI := R.val.topology
    letI := V.space.topology
    StablyEquivalent C V.space.bundle := by
  let := R.val.topology
  let := V.space.topology
  obtain ⟨Z⟩ := trivialExists B 0
  let := Z.val.topology
  obtain ⟨L⟩ := exists_directSum C R.val.bundle
  obtain ⟨K⟩ := exists_directSum V.space.bundle Z.val.bundle
  let := L.space.topology
  let := K.space.topology
  let e (x : X) : (E x × ModelData.Euclidean 1) ≃ₗ[ℝ] ((ModelData.Euclidean 1 × E x) × ModelData.Euclidean 0) :=
    { toFun := fun z => ((z.2,z.1),0)
      invFun := fun z => (z.1.2,z.1.1)
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  refine ⟨1,0,R,Z,L,K,isoOfRegular L.space.bundle K.space.bundle e ?_⟩
  intro x f
  rw [regularSum C R.val.bundle L,regularSum V.space.bundle Z.val.bundle K,
    regularSum R.val.bundle C V,regularTrivial Z]
  exact ⟨fun h => ⟨h.1.2,h.1.1⟩,fun h => ⟨⟨h.2,h.1⟩,VectorSmoothAt.const _ 0 x⟩⟩

set_option maxHeartbeats 1700000 in
theorem boundaryFormula : boundaryType := by
  intro n p r W hw B hb J A std i hi ι E _ _ _ C e he
  let := hw
  let := isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary W.smooth).isCompact
  have inc := boundaryParam (W := W) hb
  refine ⟨exists_pullback C B Subtype.val inc.sm,?_⟩
  intro P
  let := P.space.topology
  have h := (inc.comp (paramEmb hi)).embedding
  obtain ⟨s,b,S,hs,hb',hz,hf,L,hL,K,hK,⟨eq,D,hD,dD⟩,hc⟩ :=
    DoubleTangent.split B W Subtype.val J
  have frame : CollarFrame B W Subtype.val J D :=
    ⟨s,b,S,hs,hb',hz,hf,L,hL,K,hK,⟨eq,hD,dD⟩,hc⟩
  obtain ⟨R⟩ := trivialExists B 1
  let := R.val.topology
  obtain ⟨V⟩ := exists_directSum R.val.bundle P.space.bundle
  let := V.space.topology
  let g := fun x : boundary W.smooth =>
    (LinearEquiv.prodAssoc ℝ (TangentData.TangentSpace B x) (ModelData.Euclidean 1) (E x.val)).symm ≪≫ₗ
    ((((LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.funUnique (Fin 1) ℝ ℝ)).trans
      (D x)).prodCongr (LinearEquiv.refl ℝ _)) ≪≫ₗ (e x.val)
  have sp : Splits h V.space.bundle g := by
    obtain ⟨de,T,Q,hq⟩ := he
    let := Q.space.topology
    refine ⟨fun x => differential_comp B W.smooth A Subtype.val i inc.sm hi.1 x _ _
      (dD x) (de x.val),T,Q,?_⟩
    obtain ⟨U⟩ := SmoothManifolds.TangentBundle.exists_bundle W.smooth
    obtain ⟨H⟩ := exists_tangentRealization W.smooth U
    let := H.space.topology
    obtain ⟨M,hM,_,hm⟩ := TangentResults.differential H Q i hi.1
    have same : M = fun x => (e x).toLinearMap.comp (LinearMap.inl ℝ _ _) :=
      funext fun x => (differential_exists W.smooth A i hi.1 x).unique (hM x) (de x)
    rw [same] at hm
    obtain ⟨pr,ps⟩ := projections P.space.bundle R V
    let Z := V.space.bundle.totalManifold
    let f := (i ∘ Subtype.val) ∘ (Bundle.TotalSpace.proj (F := ModelData.Euclidean (1+p))
      (E := fun x : boundary W.smooth => ModelData.Euclidean 1 × E x.val))
    have tf : IsSmooth Z A f := compose V.space.bundle.projection_smooth h.1
    let u := fun z : Bundle.TotalSpace (ModelData.Euclidean (1+p))
      (fun x : boundary W.smooth => ModelData.Euclidean 1 × E x.val) =>
        e z.proj.val (D z.proj (0,z.snd.1 0),0)
    let v := fun z : Bundle.TotalSpace (ModelData.Euclidean (1+p))
      (fun x : boundary W.smooth => ModelData.Euclidean 1 × E x.val) =>
        e z.proj.val (0,z.snd.2)
    have ha := addAlong Q.space.bundle tf (u := u) (v := v)
      (compose pr (compose (vertical frame R H) hm))
      (compose ps (compose P.canonical_smooth hq))
    simp only [u,v,← map_add,Prod.mk_add_mk,add_zero,zero_add] at ha
    exact ha
  refine ⟨h,D,frame,R,V,g,sp,fun _ _ _ _ => rfl,(NormalSplit.split std h).1,?_⟩
  intro N
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  obtain ⟨a,ha⟩ := quotient h V.space.bundle g sp N
  exact ⟨stableTrans P.space.bundle V.space.bundle N.quotient.bundle
    (addLine P.space.bundle R V) (StableData.stableOfIso _ _ a),a,fun x t w => ha x (t,w)⟩

end JointTopology.BoundaryNormal
