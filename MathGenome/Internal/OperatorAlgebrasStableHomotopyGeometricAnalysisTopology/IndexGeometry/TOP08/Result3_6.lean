import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.WhiteheadSubcomplexRetraction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_5

noncomputable section
namespace IndexGeometry.TOP08.Marked
open P202.Cellular P202Specs.Topology JointTopology.Homotopy
open MarkedSpec
open SimpleSpec (SmoothPair relative)
open Subdivision (ofSmooth)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {B : IncomingManifold}

theorem baseCover (b : B.M) :
    P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 B.M b))) := by
  have := B.connected
  exact ((Covering.manifold B.M.model B.M).2.2.2 b).2.1.1

theorem inverseTrack {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv X Y)
    (d : ContinuousMap.HomotopyEquiv X Z) (f : C(Y,Z))
    (h : ∀ x, f (e.toFun x) = d.toFun x) :
    (d.invFun.comp f).Homotopic e.invFun := by
  have a := ContinuousMap.Homotopic.comp (.refl (d.invFun.comp f)) e.right_inv.symm
  have c : f.comp e.toFun = d.toFun := ContinuousMap.ext h
  change (d.invFun.comp f).Homotopic ((d.invFun.comp (f.comp e.toFun)).comp e.invFun) at a
  rw [c] at a
  exact a.trans (d.left_inv.comp (.refl e.invFun))

/-- Any fixed smooth pair and any inverse of the marking compute the same graph. -/
theorem compute (W : HCobordism B) (e : ContinuousMap.HomotopyEquiv B.M W.val.W)
    (he : ∀ x, e.toFun x = W.val.incoming.incl x)
    (P : SmoothPair W.val.W (Set.range W.val.incoming.incl)) (b : B.M) (t : Wh (Pi1 B.M b)) :
    torsion W b t ↔ (letI := P.cw; relative P.sub e.invFun b t) := by
  let := P.cw
  have := (ofSmooth P).finiteCells
  constructor
  · rintro ⟨d,hd,Q,hq⟩
    have cmp := (Subdivision.independence (incomingEnds W.val) P Q).2.1 d.invFun b (baseCover (B := B) b) t
    have h := inverseTrack e d (ContinuousMap.id _) (fun x => (he x).trans (hd x).symm)
    exact Subdivision.relativeTrack h (baseCover (B := B) b)
      (cmp.mpr hq)
  · exact fun ht => ⟨e,he,P,ht⟩

theorem unique (W : HCobordism B) (b : B.M) {t u : Wh (Pi1 B.M b)}
    (ht : torsion W b t) (hu : torsion W b u) : t = u := by
  obtain ⟨e,he,P,h⟩ := ht
  let := P.cw
  let F : SimpleMaps.Transport.Over e.invFun e.invFun b b (MonoidHom.id _) :=
    ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩
  simpa [Wh.map_id] using SimpleMaps.Transport.relativeMap F (baseCover (B := B) b)
    h ((compute W e he P b u).mp hu)

theorem invariance : GluingSpec.invariance := by
  intro B W V f hf b t
  have := W.val.compact
  have := V.val.compact
  obtain ⟨e,he⟩ := W.property.1
  obtain ⟨d,hd⟩ := V.property.1
  obtain ⟨P⟩ := Subdivision.existence _ _ (incomingEnds W.val)
  obtain ⟨Q⟩ := Subdivision.existence _ _ (incomingEnds V.val)
  have eq : Set.range W.val.incoming.incl = f ⁻¹' Set.range V.val.incoming.incl := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,(hf y).symm⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,f.injective ((hf y).trans hy)⟩
  have cmp := (Subdivision.diffeomorphism (incomingEnds W.val) (incomingEnds V.val) P Q f eq).2.1 d.invFun b (baseCover (B := B) b) t
  have h := inverseTrack e d ⟨f,f.continuous⟩
    (fun x => (congrArg f (he x)).trans ((hf x).trans (hd x).symm))
  let := P.cw
  have := (ofSmooth P).finiteCells
  have hp := baseCover (B := B) b
  refine (compute W e he P b t).trans (Iff.trans ?_
    (cmp.trans (compute V d hd Q b t).symm))
  exact ⟨Subdivision.relativeTrack h.symm hp,Subdivision.relativeTrack h hp⟩

theorem product : GluingSpec.product := by
  intro B W f hf sf sg b t
  have := W.val.compact
  obtain ⟨e,he⟩ := W.property.1
  obtain ⟨P⟩ := Subdivision.existence _ _ (incomingEnds W.val)
  have eq : Set.range W.val.incoming.incl = {x | (f x).2 = 0} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact congrArg Prod.snd (hf y)
    · intro hx
      exact ⟨(f x).1,f.injective ((hf _).trans (Prod.ext rfl (Eq.symm hx)))⟩
  rw [compute W e he P]
  suffices ∀ Q : SmoothPair W.val.W (Set.range W.val.incoming.incl),
      (letI := Q.cw; relative Q.sub e.invFun b t ↔ t = 0) from this P
  rw [eq]
  intro Q
  let := Q.cw
  exact Subdivision.ZeroRelative.iff_zero (Subdivision.product B.M _ B.closed f Q sf sg) e.invFun b
    (baseCover (B := B) b) t

open JointTopology.CellChains SimpleMaps SimpleMaps.GeometryRows SimpleMaps.Transport
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem exactRows {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [CWStructure X]
    {p : C(X,Z)} {b : Z} [CWStructure (DeckSpec.Space p b)] {A : Subcomplex X}
    {ω : ∀ n, DiskOrientation.{0} n} {l : DeckSpec.Choices p b A}
    {F : DeckSpec.Frame p b A ω l} {U : Chains (Pi1 Z b)}
    (d : Enumeration F U) (ac : ∀ n, (complex F.B ℤ ℤ).ExactAt n) :
    ∀ i, LinearMap.ker (U.d i) = LinearMap.range (U.d (i+1)) := by
  have lift (n : ℕ) (x : U.V n)
      (hx : ∀ m (h : n = m+1), boundary F.B ℤ ℤ m (h ▸ (coord d n).symm x) = 0) :
      ∃ y, U.d n y = x := by
    obtain ⟨y,hy⟩ := Subdivision.Prisms.fill F.B ac n _ hx
    exact ⟨coord d (n+1) y,by rw [coordBoundary,hy,AddEquiv.apply_symm_apply]⟩
  intro i
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hx
    match i with
    | .ofNat n =>
      apply lift (n+1) x
      intro m hm
      obtain rfl := Nat.succ.inj hm
      apply (coord d n).injective
      change coord d n (boundary F.B ℤ ℤ n ((coord d (n+1)).symm x)) = _
      rw [← coordBoundary,AddEquiv.apply_symm_apply,map_zero]
      exact hx
    | .negSucc 0 => exact lift 0 x (by intro m h; omega)
    | .negSucc (n+1) =>
      refine ⟨0,?_⟩
      funext j
      have h := d.negative (Int.negSucc (n+1)+1) (by omega)
      have := j.isLt
      omega
  · rintro ⟨y,rfl⟩
    exact U.dd _ _

theorem liftedExact {D : IncomingManifold} (W : HCobordism D) (e : ContinuousMap.HomotopyEquiv B.M W.val.W)
    (b : B.M) [CWStructure (DeckSpec.Space e.invFun b)]
    (A : Subcomplex (DeckSpec.Space e.invFun b))
    (ha : A.carrier = DeckSpec.projection e.invFun b ⁻¹' Set.range W.val.incoming.incl) :
    ∀ n, (complex A ℤ ℤ).ExactAt n := by
  have := B.connected
  have hc := (Covering.manifold B.M.model B.M).2.2.2 b
  have := hc.1
  obtain ⟨hp,E,_⟩ := Covering.transport e.symm _ hc.2.1.1
  have : SimplyConnectedSpace (DeckSpec.Space e.invFun b) := E.simplyConnectedSpace
  have z : LiftedTest.zeroH A.carrier := by
    rw [ha,LiftedTest.allDegrees]
    exact markedLiftedAcyclic W _ hp
  obtain ⟨iso,_⟩ := JointTopology.CellChains.comparison.{0,0,0} ℤ ℤ
  intro n
  rw [exactAt_iff_isZero_homology]
  apply IsZero.of_iso _ (iso A n)
  exact ModuleCat.isZero_iff_subsingleton.mpr (z n)

theorem wellDefined : GluingSpec.wellDefined := by
  intro B W b
  have := W.val.compact
  obtain ⟨e,he⟩ := W.property.1
  obtain ⟨P⟩ := Subdivision.existence _ _ (incomingEnds W.val)
  let := P.cw
  have := (ofSmooth P).finiteCells
  have hp := baseCover (B := B) b
  obtain ⟨ω,_⟩ := DeckChains.coneCoordinates.{0}
  obtain ⟨C,l,⟨F⟩⟩ := frameExists e.invFun b P.sub hp ω
  obtain ⟨U,⟨d⟩⟩ := enumerate F
  have ac := liftedExact (B := B) W e b F.B (F.carrier.trans (by rw [P.carrier]))
  let K := BasedComplex.ofBounded U.r U.bounded U.d (exactRows d ac)
  obtain ⟨L⟩ := BasedComplex.hasSplit K
  obtain ⟨T⟩ := BasedComplex.hasPresentation L
  have ht : MarkedSpec.torsion W b (BasedComplex.value L T) :=
    (compute W e he P b _).mpr ((Subdivision.relativeIffInitial d hp _).mpr
      ⟨K,Subdivision.initialCone K,L,T,rfl⟩)
  exact ⟨_,ht,fun _ hu => unique W b hu ht⟩

open scoped unitInterval

/-- Extend a deformation of one piece by the identity on the other. -/
theorem retractUnion {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space Z]
    (i : X → Z) (j : Y → Z) (hi : Topology.IsEmbedding i) (hj : Topology.IsEmbedding j)
    (cover : Set.range i ∪ Set.range j = Set.univ)
    [CWStructure Y] (A : Subcomplex Y) (seam : A.carrier = j ⁻¹' Set.range i)
    (weak : IsWeakHomotopyEquivalenceInclusion A.carrier) :
    ∃ E : ContinuousMap.HomotopyEquiv X Z, ∀ x, E.toFun x = i x := by
  obtain ⟨r,H,_,h0,h1,hfix⟩ := P202.Topology.whiteheadSubcomplexRetraction A weak
  have casesZ (z : Z) : (∃ x, i x = z) ∨ (∃ y, j y = z) :=
    show z ∈ Set.range i ∪ Set.range j from cover.symm ▸ Set.mem_univ z
  let q : C((I × X) ⊕ (I × Y),I × Z) :=
    ⟨Sum.elim (fun p => (p.1,i p.2)) (fun p => (p.1,j p.2)),
      (continuous_fst.prodMk (hi.continuous.comp continuous_snd)).sumElim
        (continuous_fst.prodMk (hj.continuous.comp continuous_snd))⟩
  have sur : Function.Surjective q := by
    rintro ⟨t,z⟩
    rcases casesZ z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨.inl (t,x),rfl⟩
    · exact ⟨.inr (t,y),rfl⟩
  have quot := Topology.IsQuotientMap.of_surjective_continuous sur q.continuous
  let g : C((I × X) ⊕ (I × Y),Z) :=
    ⟨Sum.elim (fun p => i p.2) (fun p => j (H (p.2,p.1))),
      (hi.continuous.comp continuous_snd).sumElim
        (hj.continuous.comp (H.continuous.comp (continuous_snd.prodMk continuous_fst)))⟩
  have fixed (x y t) (h : i x = j y) : i x = j (H (y,t)) := by
    have hy : y ∈ A.carrier := by rw [seam]; exact ⟨x,h⟩
    exact h.trans (congrArg j (hfix ⟨y,hy⟩ t).symm)
  have fac : Function.FactorsThrough g q := by
    rintro (⟨t,x⟩|⟨t,y⟩) (⟨u,a⟩|⟨u,b⟩) h
    · exact congrArg Prod.snd h
    · exact fixed x b u (congrArg Prod.snd h)
    · exact (fixed a y t (congrArg Prod.snd h.symm)).symm
    · have e : t = u := congrArg Prod.fst h
      have d : y = b := hj.injective (congrArg Prod.snd h)
      subst u b
      rfl
  let K := quot.lift g fac
  have kl (t x) : K (t,i x) = i x := DFunLike.congr_fun (quot.lift_comp g fac) (.inl (t,x))
  have kr (t y) : K (t,j y) = j (H (y,t)) :=
    DFunLike.congr_fun (quot.lift_comp g fac) (.inr (t,y))
  have stop (z) : K (1,z) ∈ Set.range i := by
    rcases casesZ z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · rw [kl]; exact ⟨x,rfl⟩
    · rw [kr,h1]
      exact seam.le (r y).property
  let R : C(Z,X) := ⟨fun z => hi.toHomeomorph.symm ⟨K (1,z),stop z⟩,by fun_prop⟩
  have er (z) : i (R z) = K (1,z) :=
    congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply ⟨_,stop z⟩)
  let f : C(X,Z) := ⟨i,hi.continuous⟩
  have left : R.comp f = ContinuousMap.id X :=
    ContinuousMap.ext fun x => hi.injective ((er (i x)).trans (kl 1 x))
  have right : (ContinuousMap.id Z).Homotopic (f.comp R) := by
    refine ⟨⟨K,?_,fun z => (er z).symm⟩⟩
    intro z
    rcases casesZ z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact kl _ _
    · exact (kr _ _).trans (congrArg j (h0 _))
  exact ⟨⟨f,R,by rw [left],right.symm⟩,fun _ => rfl⟩

theorem weakRange {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsEmbedding f)
    (e : ContinuousMap.HomotopyEquiv X Y) (he : ∀ x, e.toFun x = f x) :
    IsWeakHomotopyEquivalenceInclusion (Set.range f) := by
  let g := hf.toHomeomorph.symm.toHomotopyEquiv.trans e
  have h : g.toFun = subspaceInclusion (Set.range f) :=
    ContinuousMap.ext fun x => (he _).trans (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply x))
  have w := LiftedTest.equivWeak g
  rw [h] at w
  exact w

theorem sameRange {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Z} {g : Y → Z} (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g)
    (h : Set.range f = Set.range g)
    (e : ContinuousMap.HomotopyEquiv X Z) (he : ∀ x, e.toFun x = f x) :
    ∃ d : ContinuousMap.HomotopyEquiv Y Z, ∀ y, d.toFun y = g y := by
  let k := hg.toHomeomorph.trans (Homeomorph.setCongr h.symm)
  exact ⟨(k.trans hf.toHomeomorph.symm).toHomotopyEquiv.trans e,fun y =>
    (he _).trans (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply (k y)))⟩

variable {D : IncomingManifold} {W : HCobordism B} {V : HCobordism D}
    {s : Geometry.Diffeo D.M W.val.M₁} {U : MarkedCobordism B}

theorem unionEquivalences (a : GluingSpec.UnionData W V s U) :
    (∃ E : ContinuousMap.HomotopyEquiv W.val.W U.W, ∀ x, E.toFun x = a.left x) ∧
    (∃ E : ContinuousMap.HomotopyEquiv V.val.W U.W, ∀ y, E.toFun y = a.right y) := by
  have := W.val.compact
  have := V.val.compact
  constructor
  · obtain ⟨P⟩ := Subdivision.existence _ _ (incomingEnds V.val)
    let := P.cw
    apply retractUnion _ _ a.embL.2 a.embR.2 a.cover P.sub
    · rw [P.carrier]
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨_,(a.seam _ _).mpr ⟨z,rfl,rfl⟩⟩
      · rintro ⟨x,h⟩
        obtain ⟨z,_,hz⟩ := (a.seam _ _).mp h
        exact ⟨z,hz.symm⟩
    · rw [P.carrier]
      obtain ⟨e,he⟩ := V.property.1
      exact weakRange V.val.incoming.embedding.2 e he
  · have ends : Subdivision.Ends W.val.W (Set.range W.val.outgoing.incl) := by
      have := W.val.closed₁.1
      obtain ⟨O,hO,h⟩ := W.val.outgoing.face
      refine ⟨h.trans_le Set.inter_subset_right,
        (isCompact_range W.val.outgoing.embedding.2.continuous).isClosed.preimage
          continuous_subtype_val,?_⟩
      rw [h,Set.preimage_inter,Subtype.coe_preimage_self,Set.inter_univ]
      exact hO.preimage continuous_subtype_val
    obtain ⟨P⟩ := Subdivision.existence _ _ ends
    let := P.cw
    apply retractUnion _ _ a.embR.2 a.embL.2 ((Set.union_comm _ _).trans a.cover) P.sub
    · rw [P.carrier]
      ext x
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨_,((a.seam _ _).mpr ⟨s.symm z,congrArg _ (s.apply_symm_apply z).symm,rfl⟩).symm⟩
      · rintro ⟨y,h⟩
        obtain ⟨z,hz,_⟩ := (a.seam _ _).mp h.symm
        exact ⟨_,hz.symm⟩
    · rw [P.carrier]
      obtain ⟨e,he⟩ := W.property.2
      exact weakRange W.val.outgoing.embedding.2 e he

theorem unionIsH (a : GluingSpec.UnionData W V s U) : IsHCobordism U := by
  obtain ⟨⟨E,hE⟩,⟨F,hF⟩⟩ := unionEquivalences a
  obtain ⟨e,he⟩ := W.property.1
  obtain ⟨d,hd⟩ := V.property.2
  refine ⟨⟨e.trans E,fun x => (hE _).trans ((congrArg a.left (he x)).trans (a.bottom x))⟩,?_⟩
  exact sameRange (a.embR.2.comp V.val.outgoing.embedding.2) U.outgoing.embedding.2
    a.top (d.trans F) (fun x => (hF _).trans (congrArg a.right (hd x)))


/-- The geometric step for gluing. All three matrices use the same cover
of the union, restricted to the two pieces by the actual embeddings. -/
def HasTriple (a : GluingSpec.UnionData W V s U) (p : C(U.W,B.M)) (b : B.M) : Prop :=
  ∃ (P : SmoothPair W.val.W (Set.range W.val.incoming.incl))
    (Q : SmoothPair V.val.W (Set.range V.val.incoming.incl))
    (R : SmoothPair U.W (Set.range U.incoming.incl))
    (K T L : BasedComplex (Pi1 B.M b)),
    (letI := P.cw; SimpleSpec.Presents P.sub (p.comp ⟨a.left,a.embL.2.continuous⟩) b K) ∧
    (letI := Q.cw; SimpleSpec.Presents Q.sub (p.comp ⟨a.right,a.embR.2.continuous⟩) b L) ∧
    (letI := R.cw; SimpleSpec.Presents R.sub p b T) ∧
    ∃ E : BasedComplex.Extension K T L, E.Based

theorem postValue {X : Type} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X)
    (q : C(X,D.M)) (p : C(X,B.M)) (f : C(D.M,B.M)) (b : D.M)
    (h : (f.comp q).Homotopic p) {v w}
    (hv : relative A q b v) (hw : relative A p (f b) w) :
    Wh.map (DeckSpec.inducedAt f b) v = w := by
  have := D.closed.1
  have := D.connected
  obtain ⟨Q⟩ := Subdivision.existence D.M ∅ ⟨Set.empty_subset _,by simp [isClopen_empty]⟩
  let := Q.cw
  have hp := baseCover (B := B) (f b)
  obtain ⟨F⟩ := SimpleMaps.Transport.post (p := q) (b := b) f
  obtain ⟨G⟩ := SimpleMaps.Transport.track h hp
  apply SimpleMaps.Transport.relativeMap (φ := DeckSpec.inducedAt f b) _ hp hv hw
  refine ⟨G.map.comp F.map,fun z => (G.base _).trans (F.base z),?_⟩
  intro g z
  simp only [ContinuousMap.comp_apply,F.equiv,G.equiv,MonoidHom.id_apply]

theorem gluingOfTriple (a : GluingSpec.UnionData W V s U)
    (e : ContinuousMap.HomotopyEquiv B.M W.val.W)
    (he : ∀ x, e.toFun x = W.val.incoming.incl x)
    (d : ContinuousMap.HomotopyEquiv B.M U.W) (hd : ∀ x, d.toFun x = U.incoming.incl x)
    (b : D.M) (tr : HasTriple a d.invFun (GluingSpec.back W s e b))
    {t u} (ht : MarkedSpec.torsion W (GluingSpec.back W s e b) t)
    (hu : MarkedSpec.torsion V b u) :
    MarkedSpec.torsion ⟨U,unionIsH a⟩ (GluingSpec.back W s e b)
      (t + Wh.map (DeckSpec.inducedAt (GluingSpec.back W s e) b) u) := by
  let i : C(W.val.W,U.W) := ⟨a.left,a.embL.2.continuous⟩
  let j : C(V.val.W,U.W) := ⟨a.right,a.embR.2.continuous⟩
  let k : C(D.M,W.val.W) := ⟨fun x => W.val.outgoing.incl (s x),
    W.val.outgoing.embedding.2.continuous.comp s.continuous⟩
  let f := GluingSpec.back W s e
  obtain ⟨g,hg⟩ := V.property.1
  have left := inverseTrack e d i (fun x =>
    (congrArg a.left (he x)).trans ((a.bottom x).trans (hd x).symm))
  have eq : i.comp k = j.comp g.toFun := ContinuousMap.ext fun x =>
    (a.seam _ _).mpr ⟨x,rfl,hg x⟩
  have right : (f.comp g.invFun).Homotopic (d.invFun.comp j) := by
    have h := left.symm.comp (.refl (k.comp g.invFun))
    change (f.comp g.invFun).Homotopic ((d.invFun.comp (i.comp k)).comp g.invFun) at h
    rw [eq] at h
    exact h.trans (ContinuousMap.Homotopic.comp (.refl (d.invFun.comp j)) g.right_inv)
  obtain ⟨P,Q,R,K,T,L,hK,hL,hT,E,hE⟩ := tr
  obtain ⟨l⟩ := BasedComplex.hasSplit K
  obtain ⟨m⟩ := BasedComplex.hasSplit T
  obtain ⟨r⟩ := BasedComplex.hasSplit L
  obtain ⟨x⟩ := BasedComplex.hasPresentation l
  obtain ⟨y⟩ := BasedComplex.hasPresentation m
  obtain ⟨z⟩ := BasedComplex.hasPresentation r
  have hl : t = BasedComplex.value l x := by
    let := P.cw
    have := (ofSmooth P).finiteCells
    apply unique W (f b) ht
    apply (compute W e he P _ _).mpr
    exact Subdivision.relativeTrack left (baseCover (B := B) (f b)) ⟨K,hK,l,x,rfl⟩
  have hr : Wh.map (DeckSpec.inducedAt f b) u = BasedComplex.value r z := by
    let := Q.cw
    exact postValue (D := D) (B := B) Q.sub g.invFun _ f b right
      ((compute V g hg Q b u).mp hu) ⟨L,hL,r,z,rfl⟩
  exact ⟨d,hd,R,T,hT,m,y,(BasedComplex.AdditionProof E hE l m r x y z).trans
    (congrArg₂ (· + ·) hl.symm hr.symm)⟩


section Cellular
open DeckSpec JointTopology.CellComparison P202.Topology
open private liftMap liftAlong from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
open scoped MonoidAlgebra
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y] {A : Subcomplex X} {C : Subcomplex Y}
  {q : C(Y,Z)} {b : Z} {ω : ∀ n, DiskOrientation.{0} n} {k : Choices q b C}

/-- A cellular inclusion that uses the very same characteristic disks. -/
structure DiskMap (A : Subcomplex X) (C : Subcomplex Y) (f : C(X,Y)) where
  cellular : ∀ n, Set.MapsTo f (skeletonLT X n) (skeletonLT Y n)
  stable : Set.MapsTo f A.carrier C.carrier
  index : ∀ n, RelCell A n ↪ RelCell C n
  disk : ∀ n i z, f (characteristic X n i.val z) =
    characteristic Y n (index n i).val z

variable {f : C(X,Y)} (a : DiskMap A C f)

def pullChoices (k : Choices q b C) : Choices (q.comp f) b A :=
  fun n i => liftAlong (q.comp f) i.val (k n (a.index n i)) (ContinuousMap.id _)
    (fun z => congrArg q (a.disk n i z))

/-- The lifted differential on a piece is the restriction of the ambient
one. Pulling back the lifts keeps all the nonzero entries unchanged. -/
theorem diskDifferential [CWStructure (DeckSpec.Space q b)]
    [CWStructure (DeckSpec.Space (q.comp f) b)]
    (P : Frame (q.comp f) b A ω (pullChoices a k)) (R : Frame q b C ω k)
    (n : ℕ) (i : RelCell A (n+1)) :
    R.diff n (Finsupp.single (a.index (n+1) i) 1) =
      Finsupp.mapDomain (a.index n) (P.diff n (Finsupp.single i 1)) := by
  let F := liftMap P R f (fun _ => rfl) a.cellular
  have hs : Set.MapsTo F.map P.B.carrier R.B.carrier := by
    rw [P.carrier,R.carrier]
    exact fun _ hx => a.stable hx
  obtain ⟨m,hm,eq⟩ := DeckChains.Assembly.map_rows P R f F hs (fun _ => rfl)
  have gen (r) (j : RelCell A r) :
      m r (Finsupp.single j 1) = Finsupp.single (a.index r j) 1 := by
    let u := P.idx r ⟨j,pullChoices a k r j⟩
    let v := R.idx r ⟨a.index r j,k r (a.index r j)⟩
    have e : P.coord r (diskClass P.B r u (ω r)) = Finsupp.single j 1 := P.gen r j
    rw [← e,eq,DeckChains.push_disk _ _ F hs u v _ (ω r)]
    · exact R.gen _ _
    · intro z
      unfold u v
      rw [P.chart,R.chart]
      exact Subtype.ext (Prod.ext ((a.disk r j z).trans ((k r (a.index r j)).property z).symm) rfl)
  have mat : m n = Finsupp.lmapDomain ℤ[Pi1 Z b] ℤ[Pi1 Z b] (a.index n) := by
    apply Finsupp.lhom_ext
    intro j x
    have e : Finsupp.single j x = x • (Finsupp.single j 1 : Rows b A n) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul,gen,map_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rw [← gen,hm.2,mat,Finsupp.lmapDomain_apply]

end Cellular

section Rows
open private joinRows joinBasis Double.stdStack from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
open scoped MonoidAlgebra
variable {G : Type} [Group G] {K T L : BasedComplex G}

/-- Reading a degreewise partition of the generators as a based extension. -/
theorem extensionOfPartition
    (perm : ∀ i, (Fin (K.r i) ⊕ Fin (L.r i)) ≃ Fin (T.r i))
    (neg : ∀ i, i < 0 → T.r i = 0)
    (ll : ∀ (n : ℕ) j k, T.d n (Pi.single (perm (n+1) (.inl j)) 1) (perm n (.inl k)) =
      K.d n (Pi.single j 1) k)
    (lr : ∀ (n : ℕ) j k, T.d n (Pi.single (perm (n+1) (.inl j)) 1) (perm n (.inr k)) = 0)
    (rr : ∀ (n : ℕ) j k, T.d n (Pi.single (perm (n+1) (.inr j)) 1) (perm n (.inr k)) =
      L.d n (Pi.single j 1) k) :
    ∃ E : BasedComplex.Extension K T L, E.Based := by
  let e := fun i => joinRows (G := G) (perm i)
  let inc : BasedComplex.Graded K T := fun i =>
    (e i).toLinearMap.comp (LinearMap.inl _ _ _)
  let sec : BasedComplex.Graded L T := fun i =>
    (e i).toLinearMap.comp (LinearMap.inr _ _ _)
  let proj : BasedComplex.Graded T L := fun i =>
    (LinearMap.snd _ _ _).comp (e i).symm.toLinearMap
  have read (i : ℤ) z k : proj i z k = z (perm i (.inr k)) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (e i).surjective z
    change ((e i).symm (e i _)).2 k = _
    rw [LinearEquiv.symm_apply_apply]
    simp [e,joinRows]
  have ci : BasedComplex.Chain inc := by
    intro i x
    suffices (T.d i).comp (inc (i+1)) = (inc i).comp (K.d i) from DFunLike.congr_fun this x
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    rw [Pi.basisFun_apply]
    change T.d i (inc (i+1) (Pi.single j 1)) = inc i (K.d i (Pi.single j 1))
    have hj : inc (i+1) (Pi.single j 1) = Pi.single (perm (i+1) (.inl j)) 1 :=
      (joinBasis (perm (i+1))).1 j
    rw [hj]
    funext k
    cases i with
    | negSucc m =>
      have h := neg (.negSucc m) (by omega)
      have := k.isLt
      omega
    | ofNat n =>
      obtain ⟨a,rfl⟩ := (perm (.ofNat n)).surjective k
      cases a with
      | inl a => simpa [inc,e,joinRows] using ll n j a
      | inr a => simpa [inc,e,joinRows] using lr n j a
  have cq : BasedComplex.Chain proj := by
    intro i x
    suffices (L.d i).comp (proj (i+1)) = (proj i).comp (T.d i) from DFunLike.congr_fun this x
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    obtain ⟨a,rfl⟩ := (perm (i+1)).surjective j
    rw [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.comp_apply]
    cases a with
    | inl a =>
      have zero (m) y : proj m (inc m y) = 0 := congrArg Prod.snd ((e m).symm_apply_apply (y,0))
      rw [← (joinBasis (G := G) (perm (i+1))).1]
      change L.d i (proj (i+1) (inc (i+1) _)) = proj i (T.d i (inc (i+1) _))
      rw [ci,zero,zero,map_zero]
    | inr a =>
      rw [← (joinBasis (G := G) (perm (i+1))).2]
      have ha : proj (i+1) (e (i+1) (0,Pi.single a 1)) = Pi.single a 1 :=
        congrArg Prod.snd ((e (i+1)).symm_apply_apply (0,Pi.single a 1))
      erw [ha,(joinBasis (G := G) (perm (i+1))).2]
      funext k
      rw [LinearMap.comp_apply,read]
      cases i with
      | negSucc m =>
        have h := neg (.negSucc m) (by omega)
        have := (perm (.negSucc m) (.inr k)).isLt
        omega
      | ofNat n => exact (rr n a k).symm
  let E : BasedComplex.Extension K T L := {
    incl := inc
    sec := sec
    ret := fun i => (LinearMap.fst _ _ _).comp (e i).symm.toLinearMap
    quot := proj
    ci := ci
    cq := cq
    ri := fun i x => congrArg Prod.fst ((e i).symm_apply_apply (x,0))
    qi := fun i x => congrArg Prod.snd ((e i).symm_apply_apply (x,0))
    qs := fun i x => congrArg Prod.snd ((e i).symm_apply_apply (0,x))
    rs := fun i x => congrArg Prod.fst ((e i).symm_apply_apply (0,x))
    decomp := by
      intro i z
      change e i (((e i).symm z).1,0) + e i (0,((e i).symm z).2) = z
      rw [← map_add]
      simp
      }
  exact ⟨E,Double.stdStack inc sec (fun i => ⟨perm i,joinBasis _⟩)⟩
end Rows

open DeckSpec Subdivision.Prisms

/-- Geometric compatibility of the smooth triangulations on the pieces
and union. No lift, acyclicity or torsion hypotheses occur here. -/
structure Compatible (a : GluingSpec.UnionData W V s U) where
  P : SmoothPair W.val.W (Set.range W.val.incoming.incl)
  Q : SmoothPair V.val.W (Set.range V.val.incoming.incl)
  R : SmoothPair U.W (Set.range U.incoming.incl)
  middle : letI := R.cw; Subcomplex U.W
  middle_eq : letI := R.cw; middle.carrier = Set.range a.left
  nested : letI := R.cw; R.sub.carrier ⊆ middle.carrier
  left : letI := R.cw; letI := P.cw
         DiskMap P.sub R.sub ⟨a.left,a.embL.2.continuous⟩
  right : letI := R.cw; letI := Q.cw
          DiskMap Q.sub middle ⟨a.right,a.embR.2.continuous⟩
  partition : letI := P.cw; letI := Q.cw; letI := R.cw
              ∀ n, Function.Bijective (Sum.elim (left.index n)
                (fun j => survivor nested (right.index n j)))

theorem basedRows (V : HCobordism D) (Q : SmoothPair V.val.W (Set.range V.val.incoming.incl))
    (p : C(V.val.W,B.M)) (b : B.M) (hp : ∃ e : ContinuousMap.HomotopyEquiv V.val.W B.M, e.toFun = p)
    [CWStructure (DeckSpec.Space p b)]
    {ω : ∀ n, DiskOrientation.{0} n}
    {k : letI := Q.cw; Choices p b Q.sub}
    (F : letI := Q.cw; Frame p b Q.sub ω k) :
    ∃ K : BasedComplex (Pi1 B.M b),
      (letI := Q.cw; SimpleSpec.Presents Q.sub p b K) ∧
      letI := Q.cw; Nonempty (Enumeration F (Subdivision.forgetExact K)) := by
  obtain ⟨e,rfl⟩ := hp
  let := Q.cw
  have := (ofSmooth Q).finiteCells
  obtain ⟨T,⟨d⟩⟩ := enumerate F
  let : CWStructure (DeckSpec.Space e.symm.invFun b) := inferInstanceAs (CWStructure (DeckSpec.Space e.toFun b))
  have ac := liftedExact (B := B) V e.symm b F.B (F.carrier.trans (by rw [Q.carrier]; rfl))
  let K := BasedComplex.ofBounded T.r T.bounded T.d (exactRows d ac)
  refine ⟨K,⟨d.negative,ω,k,_,F,d.index,fun _ _ => 1,?_⟩,⟨d⟩⟩
  intro n i j
  simp only [inv_one,Units.val_one,one_smul]
  exact d.diff n i j

theorem restrictionEquiv {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (d : ContinuousMap.HomotopyEquiv Z Y)
    (f : C(X,Y)) (h : ∃ e : ContinuousMap.HomotopyEquiv X Y, ∀ x, e.toFun x = f x) :
    ∃ E : ContinuousMap.HomotopyEquiv X Z, E.toFun = d.invFun.comp f := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.trans d.symm,ContinuousMap.ext fun x => congrArg d.invFun (he x)⟩

theorem tripleOfCompatible (a : GluingSpec.UnionData W V s U) (c : Compatible a)
    (d : ContinuousMap.HomotopyEquiv B.M U.W) (b : B.M) : HasTriple a d.invFun b := by
  let := c.P.cw
  let := c.Q.cw
  let := c.R.cw
  let p := d.invFun
  let i : C(W.val.W,U.W) := ⟨a.left,a.embL.2.continuous⟩
  let j : C(V.val.W,U.W) := ⟨a.right,a.embR.2.continuous⟩
  have hp := baseCover (B := B) b
  obtain ⟨el,er⟩ := unionEquivalences a
  obtain ⟨ω,_⟩ := DeckChains.coneCoordinates.{0}
  obtain ⟨M,k,⟨F⟩⟩ := frameExists p b c.R.sub hp ω
  obtain ⟨H⟩ := Subdivision.ConeComparison.onLargerPair F c.nested hp
  obtain ⟨N,fn⟩ := DeckChains.frames (p.comp i) b hp
  obtain ⟨P⟩ := fn c.P.sub ω (pullChoices c.left k)
  obtain ⟨O,fo⟩ := DeckChains.frames (p.comp j) b hp
  obtain ⟨Q⟩ := fo c.Q.sub ω (pullChoices c.right (Subdivision.ConeComparison.restricted c.nested k))
  obtain ⟨K,hK,⟨x⟩⟩ := basedRows (B := B) W c.P _ b (restrictionEquiv d i el) P
  obtain ⟨L,hL,⟨y⟩⟩ := basedRows (B := B) V c.Q _ b (restrictionEquiv d j er) Q
  obtain ⟨T,hT,⟨z⟩⟩ := basedRows (B := B) ⟨U,unionIsH a⟩ c.R p b ⟨d.symm,rfl⟩ F
  refine ⟨c.P,c.Q,c.R,K,T,L,hK,hL,hT,?_⟩
  let perm : ∀ n : ℤ, (Fin (K.r n) ⊕ Fin (L.r n)) ≃ Fin (T.r n)
    | .ofNat n => ((Equiv.sumCongr (x.index n) (y.index n)).trans
        (Equiv.ofBijective _ (c.partition n))).trans (z.index n).symm
    | .negSucc n => by
      have kn : K.r (.negSucc n) = 0 := x.negative _ (by omega)
      have ln : L.r (.negSucc n) = 0 := y.negative _ (by omega)
      have tn : T.r (.negSucc n) = 0 := z.negative _ (by omega)
      rw [kn,ln,tn]
      exact finSumFinEquiv
  have left (n : ℕ) u : z.index n (perm n (.inl u)) = c.left.index n (x.index n u) :=
    (z.index n).apply_symm_apply _
  have right (n : ℕ) u : z.index n (perm n (.inr u)) =
      survivor c.nested (c.right.index n (y.index n u)) := (z.index n).apply_symm_apply _
  apply extensionOfPartition perm z.negative
  · intro n u v
    exact (z.diff n _ _).trans (Eq.trans (by
      erw [left (n+1),left n,diskDifferential c.left P F]
      exact Finsupp.mapDomain_apply_of_injective (c.left.index n).injective _ _)
      (x.diff n u v).symm)
  · intro n u v
    refine (z.diff n _ _).trans ?_
    erw [left (n+1),right n,diskDifferential c.left P F]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨w,hw⟩
    have bad : Sum.inl w = Sum.inr (y.index n v) := (c.partition n).1 hw
    contradiction
  · intro n u v
    refine (z.diff n _ _).trans (Eq.trans ?_ (y.diff n u v).symm)
    erw [right (n+1),right n,dropBoundary F c.nested H,dropGenerator F c.nested H]
    let w := c.right.index (n+1) (y.index (n+1) u)
    rw [dite_eq_right (show (survivor c.nested w).val ∉ c.middle.cells (n+1) from w.property)]
    change H.diff n (Finsupp.single (c.right.index (n+1) _) 1) _ = _
    rw [diskDifferential c.right Q H]
    exact Finsupp.mapDomain_apply_of_injective (c.right.index n).injective _ _

theorem gluingOfCompatibility (triangulate :
    ∀ {B D : IncomingManifold} {W : HCobordism B} {V : HCobordism D}
      {s : Geometry.Diffeo D.M W.val.M₁} {U : MarkedCobordism B}
      (a : GluingSpec.UnionData W V s U), Nonempty (Compatible a)) :
    GluingSpec.gluing := by
  intro B D W V s U a
  obtain ⟨c⟩ := triangulate a
  have h := unionIsH a
  obtain ⟨d,hd⟩ := h.1
  exact ⟨h,fun e he b _ _ ht hu =>
    gluingOfTriple a e he d hd b (tripleOfCompatible a c d _) ht hu⟩

end IndexGeometry.TOP08.Marked
noncomputable section
namespace IndexGeometry.TOP08.Marked
open P202.Cellular P202Specs.Topology
open SimpleSpec (SmoothPair)
open scoped Manifold ContDiff
open Filter Topology Set SmoothManifolds.ModelData TOP05.Collars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma inverseChange {M N : Geometry.Space} {j : M → N} (hj : GEO12.Embedding M N j)
    (dim : N.dim = M.dim) : Triangulations.Restriction.LocalInverse M N j := by
  intro x
  let e := extChartAt M.model x
  let a := extChartAt N.model (j x)
  refine ⟨chartAt (CSpace N) (j x),chart_mem_atlas _ _,mem_chart_source _ _,?_⟩
  rw [← show ⇑a = coords (chartAt (CSpace N) (j x)) from funext (ext_value _)]
  have h : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ,Euclidean N.dim) ∞ (a ∘ j) y := by
    filter_upwards [hj.2.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (CSpace N) (j x)).open_source.mem_nhds (mem_chart_source _ _))] with y hy
    exact (contMDiffAt_extChartAt' (I := N.model) hy).comp y (hj.1.1 y)
  obtain ⟨S,os,hs,g,cg,eq⟩ := Subdivision.ambientChange h
  have cgx := cg.contDiffAt (os.mem_nhds hs)
  have inj : Function.Injective (fderiv ℝ g (e x)) := by
    have agree : g ∘ e =ᶠ[𝓝 x] a ∘ j := eq
    have H := agree.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,Euclidean N.dim))
    have dg := cgx.differentiableAt (by simp)
    unfold e a at *
    rw [mfderiv_comp x dg.mdifferentiableAt (mdifferentiableAt_extChartAt (mem_chart_source _ _)),
      mfderiv_comp x (mdifferentiableAt_extChartAt (mem_chart_source _ _)) ((hj.1.1 x).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,mfderiv_extChartAt_self,mfderiv_extChartAt_self,
      ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp] at H
    intro u v huv
    apply hj.1.2 x
    exact (DFunLike.congr_fun H u).symm.trans (huv.trans (DFunLike.congr_fun H v))
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ g (e x)).toLinearMap) (by simp [Euclidean,dim])).mp inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ g (e x))
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur)
  have hL : HasFDerivAt g L.toContinuousLinearMap (e x) :=
    (cgx.differentiableAt (by simp)).hasFDerivAt
  let b := cgx.toOpenPartialHomeomorph g hL (by simp)
  have bx : e x ∈ b.source := cgx.mem_toOpenPartialHomeomorph_source hL (by simp)
  have bt : a (j x) ∈ b.target := by
    rw [← show g (e x) = a (j x) from eq.eq_of_nhds]
    exact b.map_source bx
  have hd : ∀ᶠ y in 𝓝 (e x), fderiv ℝ g y ∈
      range ((↑) : (Euclidean M.dim ≃L[ℝ] Euclidean N.dim) → _) :=
    ((cg.continuousOn_fderiv_of_isOpen os (by simp)).continuousAt
      (os.mem_nhds hs)).eventually L.nhds
  have hi : ∀ᶠ y in 𝓝 (a (j x)), ContDiffAt ℝ ∞ b.symm y := by
    have m : Tendsto b.symm (𝓝 (a (j x))) (𝓝 (e x)) := by
      rw [← show g (e x) = a (j x) from eq.eq_of_nhds]
      have hh := (b.continuousAt_symm (b.map_source bx)).tendsto
      rw [b.left_inv bx] at hh
      exact hh
    filter_upwards [b.open_target.mem_nhds bt,m.eventually hd,m (os.mem_nhds hs)] with y hy dy sy
    obtain ⟨u,hu⟩ := dy
    have hgy := cg.contDiffAt (os.mem_nhds sy)
    apply b.contDiffAt_symm (f₀' := u) hy _ hgy
    rw [hu]
    exact (hgy.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨T,hT,oT,t⟩ := mem_nhds_iff.mp hi
  refine ⟨T,oT,t,b.symm,fun y hy => (show ContDiffAt ℝ ∞ b.symm y from hT hy).contDiffWithinAt,?_⟩
  filter_upwards [eq,(continuousAt_extChartAt x).preimage_mem_nhds
    (b.open_source.mem_nhds bx)] with y hy ys
  rw [← hy]
  exact b.left_inv ys

open KTheoryFoundations.RelativeObstructionStages P202.Topology
open Subdivision (ofSmooth)
open private subcomplexOpenCell from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages
open private cell_selected from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

/-- Transport the CW structure while recording equality on the entire disks. -/
lemma carryCW {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [CWStructure Y] (p : X ≃ₜ Y) :
    ∃ (cw : CWStructure X) (idx : ∀ n, cw.toCellStructure.Cell n ≃ Cell Y n),
      let := cw
      ∀ n i z, p (characteristic X n i z) = characteristic Y n (idx n i) z := by
  let cs : CellStructure X := ⟨Cell Y,fun n i =>
    (⟨p.symm,p.symm.continuous⟩ : C(Y,X)).comp (characteristic Y n i)⟩
  have oc (n : ℕ) (i : Cell Y n) : openCell X n i = p ⁻¹' openCell Y n i := by
    ext x
    exact exists_congr fun z => p.symm_apply_eq
  refine ⟨cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_,fun _ => Equiv.refl _,fun n i z => p.apply_symm_apply _⟩
  · exact fun n i => p.symm.isEmbedding.comp (CWStructure.interior_embedding n i)
  · intro u _ v _ h
    change Disjoint (openCell X u.1 u.2) (openCell X v.1 v.2)
    rw [oc,oc]
    exact Disjoint.preimage p (CWStructure.disjoint_interiors (mem_univ u) (mem_univ v) h)
  · simp only [oc,← preimage_iUnion]
    erw [CWStructure.cover (X := Y),preimage_univ]
  · intro n i x hx
    obtain ⟨m,hm,r⟩ := mem_iUnion₂.mp (CWStructure.boundary_lands n i hx)
    obtain ⟨j,z,hz⟩ := mem_iUnion.mp r
    exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨j,z,congrArg p.symm hz⟩⟩
  · intro n i
    obtain ⟨s,hs⟩ := CWStructure.closure_finite n i
    refine ⟨s,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨j,hj,z,hz⟩ := mem_iUnion₂.mp (hs (mem_range_self x))
    exact mem_iUnion₂.mpr ⟨j,hj,z,congrArg p.symm hz⟩
  · exact fun A => p.symm.isClosed_preimage.symm.trans (CWStructure.weak_topology (p.symm ⁻¹' A))

open Subdivision.Common DeckSpec
lemma restrictSide {X Y : Geometry.Space} [CompactSpace X] {T : Set Y}
    (R : SmoothPair Y T) (i : X → Y) (hi : GEO12.Embedding X Y i) (dim : Y.dim = X.dim)
    (S A : letI := R.cw; Subcomplex Y) (hs : letI := R.cw; S.carrier = range i)
    (D : Set X) (hd : letI := R.cw; D = i ⁻¹' A.carrier) :
    ∃ P : SmoothPair X D, letI := P.cw; letI := R.cw
      ∃ a : DiskMap P.sub A ⟨i,hi.2.continuous⟩,
        ∀ n j, j ∈ range (a.index n) ↔ j.val ∈ S.cells n := by
  let := R.cw
  let := subcomplexCWStructure S
  let p : X ≃ₜ S := hi.2.toHomeomorph.trans (Homeomorph.setCongr hs.symm)
  have pi (x) : (p x).val = i x := rfl
  obtain ⟨cw,idx,hidx⟩ := carryCW p
  let := cw
  let label (n) : Cell X n ≃ ↥(S.cells n) := idx n
  have chart (n) (j : Cell X n) z : i (characteristic X n j z) =
      characteristic Y n (label n j).val z := congrArg Subtype.val (hidx n j z)
  have interiorEq (n) (j : Cell X n) z : i (interiorMap X n j z) =
      interiorMap Y n (label n j).val z := chart _ _ _
  have oc (n) (j : Cell X n) : openCell X n j = i ⁻¹' openCell Y n (label n j).val := by
    ext x
    exact exists_congr fun z => hi.2.injective.eq_iff.symm.trans (by rw [interiorEq])
  obtain ⟨B,hB⟩ := Subdivision.carrierOfCells D
    (hd.symm ▸ (subcomplexClosed A).preimage hi.2.continuous) (by
      intro n j
      rw [oc,hd]
      rintro ⟨x,hx,ha⟩ y hy
      exact mem_iUnion₂.mpr ⟨n,⟨_,cell_selected ha hx⟩,hy⟩)
  let L := ofSmooth R
  obtain ⟨g,hg⟩ := part_homeo L S
  let f := g.trans p.symm
  have agree (x : X) : (f.symm x).val = (R.h.symm (i x)).val := hg (p x)
  have reg := Triangulations.regular_restriction f i R.h ⟨R.finite,R.smooth⟩
    (fun _ h => h.1) (fun z => (agree (f z)).symm.trans
      (congrArg Subtype.val (f.symm_apply_apply z)))
    (Triangulations.Restriction.inverse_charts dim hi (inverseChange hi dim))
  let cells := fun n => (label n).trans (labels L S n)
  have interior (n) (j : Cell X n) : openCell X n j =
      {x | (f.symm x).val ∈ Structures.faceSet (cells n j).val ∧
        ∀ v ∈ (cells n j).val, 0 < (f.symm x).val v} := by
    rw [oc,R.interiors]
    ext x
    simp only [mem_preimage,mem_ofPred_eq,agree]
    rfl
  let P : SmoothPair X D :=
    ⟨inferInstance,L.V,part L S,reg.1,f,reg.2,cw,cells,interior,B,hB⟩
  have selected (n) (j : Cell X n) : j ∈ B.cells n ↔ (label n j).val ∈ A.cells n := by
    let z : OpenDisk n := ⟨0,by simp⟩
    rw [DeckChains.cell_mem B j z,DeckChains.cell_mem A _ z,hB,hd,mem_preimage,interiorEq]
  let ind (n) : RelCell B n ↪ RelCell A n :=
    ⟨fun j => ⟨(label n j.val).val,mt (selected n j.val).mpr j.property⟩,by
      intro j k h
      exact Subtype.ext ((label n).injective (Subtype.ext
        (congrArg (fun t : RelCell A n => t.val) h)))⟩
  have sk (n) : MapsTo i (skeletonLT X n) (skeletonLT Y n) := by
    intro x hx
    obtain ⟨m,hm,r⟩ := mem_iUnion₂.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp r
    exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨_,(oc m j).subset hj⟩⟩
  refine ⟨P,⟨sk,(hB.trans hd).le,ind,fun n j => chart n j.val⟩,?_⟩
  intro n j
  constructor
  · rintro ⟨u,rfl⟩
    exact (label n u.val).property
  · intro hj
    obtain ⟨u,hu⟩ := (label n).surjective ⟨j.val,hj⟩
    have hu' : (label n u).val = j.val := congrArg Subtype.val hu
    exact ⟨⟨u,mt (selected n u).mp (hu'.symm ▸ j.property)⟩,Subtype.ext hu'⟩

variable {B D : IncomingManifold} {W : HCobordism B} {V : HCobordism D}
    {s : Geometry.Diffeo D.M W.val.M₁} {U : MarkedCobordism B}

lemma compatibleOfSides (a : GluingSpec.UnionData W V s U)
    (R : SmoothPair U.W (range U.incoming.incl))
    (S T : letI := R.cw; Subcomplex U.W)
    (hs : letI := R.cw; S.carrier = range a.left)
    (ht : letI := R.cw; T.carrier = range a.right) :
    Nonempty (Compatible a) := by
  let := R.cw
  have := W.val.compact
  have := V.val.compact
  have dl := U.incoming.dim.trans W.val.incoming.dim.symm
  have dm : W.val.M₁.dim = D.M.dim := by
    obtain ⟨x⟩ := D.connected.toNonempty
    have e := (s.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finrank_eq
    change Module.finrank ℝ (Euclidean D.M.dim) = Module.finrank ℝ (Euclidean W.val.M₁.dim) at e
    simpa [Euclidean] using e.symm
  have dr : U.W.dim = V.val.W.dim := by
    rw [dl,W.val.outgoing.dim,dm,V.val.incoming.dim]
  obtain ⟨P,l,hl⟩ := restrictSide R _ a.embL dl S R.sub hs (range W.val.incoming.incl) (by
    rw [R.carrier]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,(a.bottom z).symm⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,a.embL.2.injective ((a.bottom z).trans hz)⟩)
  obtain ⟨Q,r,hr⟩ := restrictSide R _ a.embR dr T S ht (range V.val.incoming.incl) (by
    rw [hs]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,(a.seam _ _).mpr ⟨z,rfl,rfl⟩⟩
    · rintro ⟨z,hz⟩
      obtain ⟨y,_,hy⟩ := (a.seam z x).mp hz
      exact ⟨y,hy.symm⟩)
  let := P.cw
  let := Q.cw
  have h : R.sub.carrier ⊆ S.carrier := by
    rw [R.carrier,hs]
    rintro _ ⟨z,rfl⟩
    exact ⟨_,a.bottom z⟩
  refine ⟨⟨P,Q,R,S,hs,h,l,r,?_⟩⟩
  intro n
  have surv : Function.Injective (Subdivision.Prisms.survivor (n := n) h) :=
    fun _ _ e => Subtype.ext (congrArg (fun t : RelCell R.sub n => t.val) e)
  have dis (x y) : l.index n x ≠ Subdivision.Prisms.survivor h (r.index n y) := by
    intro e
    have mem := (hl n _).mp (mem_range_self x)
    rw [e] at mem
    exact (r.index n y).property mem
  constructor
  · rintro (x|x) (y|y) e
    · exact congrArg Sum.inl ((l.index n).injective e)
    · exact (dis _ _ e).elim
    · exact (dis _ _ e.symm).elim
    · exact congrArg Sum.inr ((r.index n).injective (surv e))
  · intro u
    by_cases hu : u.val ∈ S.cells n
    · obtain ⟨x,hx⟩ := (hl n u).mpr hu
      exact ⟨.inl x,hx⟩
    · let w : OpenDisk n := ⟨0,by simp⟩
      have mem : u.val ∈ T.cells n := by
        rw [DeckChains.cell_mem T u.val w,ht]
        rw [DeckChains.cell_mem S u.val w,hs] at hu
        exact (show interiorMap U.W n u.val w ∈ range a.left ∪ range a.right from
          a.cover.symm.subset trivial).resolve_left hu
      obtain ⟨y,hy⟩ := (hr n ⟨u.val,hu⟩).mpr mem
      exact ⟨.inr y,congrArg (Subdivision.Prisms.survivor h) hy⟩

end IndexGeometry.TOP08.Marked

noncomputable section
namespace IndexGeometry.TOP08.Marked
open Classical Set Filter Topology SmoothManifolds.ModelData
open Structures Refinement PolyMetric Admissibility Comparison
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma rankComp {S : Set E} {x : E} {v : E → G} {u : E → F} {k : F → G}
    (hx : x ∈ S) (hu : RegularAt S u x)
    (hk : ∀ᶠ y in 𝓝 (u x), ContDiffAt ℝ ∞ k y)
    (hi : Function.Injective (fderiv ℝ k (u x)))
    (he : ∀ᶠ y in 𝓝[S] x, k (u y) = v y) : RegularAt S v x := by
  obtain ⟨g,⟨hg,eg⟩,ig⟩ := hu
  rw [eg.eq_of_nhdsWithin hx] at hk hi
  refine ⟨k ∘ g,⟨?_,?_⟩,?_⟩
  · filter_upwards [hg,hg.self_of_nhds.continuousAt.eventually hk] with y hy h
    exact h.comp y hy
  · filter_upwards [he,eg] with y hy h
    exact hy.symm.trans (congrArg k h)
  · rw [fderiv_comp x (hk.self_of_nhds.differentiableAt (by simp))
      (hg.self_of_nhds.differentiableAt (by simp))]
    exact fun _ hv _ hw e => ig hv hw (hi e)

variable {X Y Z : Geometry.Space} {K : Mesh E} {f : E → X}
lemma embedRank {i : X → Y} (hi : GEO12.Embedding X Y i)
    (hf : Admissible (Comparison.charts X) K f) {s : Finset E} (hs : s ∈ K.faces)
    {x} (hx : x ∈ hull s) {b : Patch Y (Euclidean Y.dim)}
    (hb : b ∈ patches Y.presentation.smoothStructure.val) (h : i (f x) ∈ b.dom) :
    RegularAt (hull s) (b.coord ∘ i ∘ f) x := by
  let a := extChartAt X.model (f x)
  let c := extChartAt Y.model (i (f x))
  have cf := (continuousOn_iff_continuous_domRestrict.mpr hf.1.continuous).mono (in_space hs)
  obtain ⟨k,hk,ik,ek⟩ := IndexGeometry.TOP08.Subdivision.Product.Cylinder.changePatch hb h
  apply rankComp (u := c ∘ i ∘ f) hx _ hk ik
    ((hi.2.continuous.continuousAt.tendsto.comp (cf x hx)).eventually ek)
  have hci : ∀ᶠ y in 𝓝 (f x), ContMDiffAt X.model 𝓘(ℝ,Euclidean Y.dim) ∞ (c ∘ i) y := by
    filter_upwards [hi.2.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (TOP05.Collars.CSpace Y) (i (f x))).open_source.mem_nhds
        (mem_chart_source _ _))] with y hy
    exact (contMDiffAt_extChartAt' (I := Y.model) hy).comp y (hi.1.1 y)
  obtain ⟨S,os,ms,g,cg,eg⟩ := IndexGeometry.TOP08.Subdivision.ambientChange hci
  have hg : ∀ᶠ y in 𝓝 (a (f x)), ContDiffAt ℝ ∞ g y := by
    filter_upwards [os.mem_nhds ms] with y hy using cg.contDiffAt (os.mem_nhds hy)
  apply rankComp (u := a ∘ f) hx _ hg _ ((cf x hx).tendsto.eventually eg)
  · let d := chartAt (TOP05.Collars.CSpace X) (f x)
    have m : (⟨d.source,a⟩ : Patch X (Euclidean X.dim)) ∈ Comparison.charts X :=
      ⟨d.open_source,d,chart_mem_atlas _ _,Subset.rfl,funext (TOP05.Collars.ext_value _)⟩
    exact (hf.2 _ m).2 s hs x hx (mem_chart_source _ _)
  · have agree : g ∘ a =ᶠ[𝓝 (f x)] c ∘ i := eg
    have H := agree.mfderiv_eq (I := X.model) (I' := 𝓘(ℝ,Euclidean Y.dim))
    have dg := hg.self_of_nhds.differentiableAt (by simp)
    unfold a c at H
    rw [mfderiv_comp _ dg.mdifferentiableAt (mdifferentiableAt_extChartAt (mem_chart_source _ _)),
      mfderiv_comp _ (mdifferentiableAt_extChartAt (mem_chart_source _ _))
        ((hi.1.1 _).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,mfderiv_extChartAt_self,mfderiv_extChartAt_self,
      ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp] at H
    intro u v huv
    apply hi.1.2 (f x)
    exact (DFunLike.congr_fun H u).symm.trans (huv.trans (DFunLike.congr_fun H v))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
open Assembly (eval eval_space eval_hull baryMap bary_face bary_dir bary_apply)
lemma realizeMesh (K : Mesh E) (f : E → X)
    (emb : IsEmbedding ((space K).domRestrict f)) (onto : SurjOn f (space K) univ)
    (reg : ∀ s ∈ K.faces, ∀ x ∈ hull s, ∀ a ∈ patches X.presentation.smoothStructure.val,
      f x ∈ a.dom → RegularAt (hull s) (a.coord ∘ f) x) :
    ∃ h : Triangulation K.toComplex X, Assembly.RegularTri X K.toComplex h ∧
      ∀ z, h z = f (eval K z.val) := by
  have : CompactSpace ↥(realization K.toComplex) :=
    isCompact_iff_compactSpace.mp (Assembly.compact_real K.fin)
  have ce : Continuous (eval K) := by
    change Continuous (fun x => eval K x)
    simp only [eval,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    fun_prop
  let g : ↥(realization K.toComplex) → ↥(space K) :=
    fun z => ⟨_,(eval_space K).subset ⟨_,z.property,rfl⟩⟩
  have bg : Function.Bijective g := by
    refine ⟨fun x y e => Subtype.ext (Assembly.eval_inj K x.property y.property
      (congrArg Subtype.val e)),fun y => ?_⟩
    obtain ⟨x,hx,e⟩ := (eval_space K).symm.subset y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  have cg : Continuous (Equiv.ofBijective g bg) := (ce.comp continuous_subtype_val).subtype_mk _
  have sur : Function.Surjective ((space K).domRestrict f) := by
    intro x
    obtain ⟨y,hy,e⟩ := onto (mem_univ x)
    exact ⟨⟨y,hy⟩,e⟩
  refine ⟨cg.homeoOfEquivCompactToT2.trans (emb.toHomeomorphOfSurjective sur),
    ⟨K.fin,?_⟩,fun _ => rfl⟩
  intro s hs a ha x hx mx
  have hit {z} (hz : z ∈ faceSet s) : baryMap s (Admissibility.coords s z) ∈ hull s := by
    rw [bary_face hs hz,← eval_hull hs]
    exact mem_image_of_mem _ hz
  let v := Admissibility.coords s x.val
  change f (eval K x.val) ∈ a.dom at mx
  rw [← bary_face hs hx] at mx
  obtain ⟨u,⟨hu,eu⟩,iu⟩ := reg s hs _ (hit hx) a ha mx
  have cf := (continuousOn_iff_continuous_domRestrict.mpr emb.continuous).mono (in_space hs)
  have agree := eventually_nhdsWithin_iff.mp (eu.and
    ((cf _ (hit hx)).tendsto.eventually ((Assembly.base_chart ha).1.eventually_mem mx)))
  obtain ⟨V,hv,o,m⟩ := mem_nhds_iff.mp
    ((baryMap s).continuous.continuousAt.eventually (hu.and agree))
  refine ⟨V,o,m,u ∘ baryMap s,fun y hy =>
    ((hv hy).1.comp y (baryMap s).contDiff.contDiffAt).contDiffWithinAt,?_,?_⟩
  · erw [fderiv_comp _ ((hv m).1.differentiableAt (by simp)) (baryMap s).differentiableAt,
      (baryMap s).fderiv]
    intro y hy z hz e
    have he := iu (bary_dir s hy) (bary_dir s hz) e
    rw [bary_apply,bary_apply] at he
    exact funext fun t => (K.indep s hs).eq_of_sum_eq_sum
      (show ∑ j, y j = ∑ j, z j from Eq.trans hy (Eq.symm hz)) he t (Finset.mem_univ _)
  · intro y hy my
    have h := (hv my).2 (hit hy)
    erw [bary_face hs hy] at h
    change f (eval K y.val) ∈ a.dom ∧ u (baryMap s (Admissibility.coords s y.val)) = _
    rw [bary_face hs hy]
    exact ⟨h.2,h.1.symm⟩

lemma sideRank {i : X → Y} (hi : GEO12.Embedding X Y i)
    (hf : Admissible (Comparison.charts X) K f)
    {j : E → G} {m : G → Y} (p : G →L[ℝ] E) (lp : LeftInvOn p j (space K))
    (aj : OnFaces K j) (eq : EqOn (m ∘ j) (i ∘ f) (space K))
    {s : Finset E} (hs : s ∈ K.faces) {D : Set G} (sub : D ⊆ j '' hull s)
    {x} (hx : x ∈ D) {b : Patch Y (Euclidean Y.dim)}
    (hb : b ∈ patches Y.presentation.smoothStructure.val) (h : m x ∈ b.dom) :
    RegularAt D (b.coord ∘ m) x := by
  obtain ⟨z,hz,rfl⟩ := sub hx
  have e : m (j z) = i (f z) := eq (in_space hs hz)
  rw [e] at h
  have eq' : ∀ y ∈ hull s, (b.coord ∘ m) (j y) = (b.coord ∘ i ∘ f) y :=
    fun _ hy => congrArg b.coord (eq (in_space hs hy))
  exact (CubeExtension.rankGraph p (fun _ hy => lp (in_space hs hy)) (aj s hs)
    eq' hz (embedRank hi hf hs hz hb h)).restrict sub EventuallyEq.rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] in
lemma familyImage {j : E → G} (aj : OnFaces K j) {D : Set G} (pd : Refinement.Poly D)
    (sub : j '' space K ⊆ D) : Family D ((fun s => j '' hull s) '' K.faces) := by
  refine ⟨pd,K.fin.image _,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨by dsimp only; rw [aj.image hs]; exact poly_hull _,(image_mono (in_space hs)).trans sub⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] in
lemma coverPiece {j : E → G} {M : Mesh G}
    (res : ∀ s ∈ K.faces, Full M (j '' hull s)) {t : Finset G} (ht : t ∈ M.faces)
    (hn : t.Nonempty) (hm : t.centroid ℝ id ∈ j '' space K) :
    ∃ s ∈ K.faces, hull t ⊆ j '' hull s := by
  obtain ⟨x,hx,e⟩ := hm
  obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp hx
  exact ⟨s,hs,hull_of_centroid_mem (res s hs).1 ht hn ⟨x,h,e⟩⟩

/-- A simultaneous triangulation with both pieces as subcomplexes.
The linear projection retains the coordinates of the first piece. -/
lemma mergeMesh {J : Mesh F} {g : F → Y}
    (hf : Admissible (Comparison.charts X) K f) (hg : Admissible (Comparison.charts Y) J g)
    (sf : SurjOn f (space K) univ) (sg : SurjOn g (space J) univ)
    {i : X → Z} {l : Y → Z} (hi : GEO12.Embedding X Z i) (hl : GEO12.Embedding Y Z l)
    (cov : range i ∪ range l = univ)
    {P : Set E} {R : Set F} {u : E → F}
    (p : P ⊆ space K) (r : R ⊆ space J)
    (matchU : Joined P R (i ∘ f) (l ∘ g) u)
    (all : ∀ x ∈ space K, i (f x) ∈ range l → x ∈ P) :
    ∃ (M : Mesh (E × F × ℝ)) (h : Triangulation M.toComplex Z),
      Assembly.RegularTri Z M.toComplex h ∧
      (∀ x ∈ space K, (eval M (h.symm (i (f x))).val).1 = x) ∧
      (∃ S : Structures.Complex (E × F × ℝ), ∀ z : ↥(realization M.toComplex),
        z.val ∈ realization S ↔ h z ∈ range i) ∧
      (∃ T : Structures.Complex (E × F × ℝ), ∀ z : ↥(realization M.toComplex),
        z.val ∈ realization T ↔ h z ∈ range l) := by
  obtain ⟨L,N,j,k,sl,sn,a,b,e,cross⟩ :=
    glue_lifts (B := univ) (by simpa using poly_space K) (by simpa using poly_space J) p r matchU
  have al := admissible_sub hf sl
  have an := admissible_sub hg sn
  have same : ∀ x ∈ space L, ∀ y ∈ space N, j x = k y ↔ i (f x) = l (g y) := by
    intro x hx y hy
    refine ⟨cross x hx y hy,fun h => ?_⟩
    have xp := all x (sl.1.subset hx) ⟨g y,h.symm⟩
    have eq : u x = y := inj hg.1 (matchU.2.1.mapsTo xp |> r) (sn.1.subset hy)
      (hl.2.injective ((matchU.2.2 xp).symm.trans h))
    exact (e xp).trans (congrArg k eq)
  let D := j '' space L ∪ k '' space N
  have pj := Refinement.Poly.image a.pl
  have pk := Refinement.Poly.image b.pl
  have pd : Refinement.Poly D := poly_union pj pk
  have fa := familyImage a.aff pd subset_union_left
  have fb := familyImage b.aff pd subset_union_right
  obtain ⟨M,em,res⟩ := Refinement.common _ _ _
    (((fa.union fb).insert pj subset_union_left).insert pk subset_union_right)
  have emb : Admissible (∅ : Set (Patch Z F)) L (i ∘ f) :=
    ⟨hi.2.comp al.1,fun _ h => h.elim⟩
  have cg := hl.2.continuous.comp_continuousOn
    (continuousOn_iff_continuous_domRestrict.mpr an.1.continuous)
  obtain ⟨m,me,ej,ek⟩ := CubeExtension.glueEmbedding
    (ContinuousLinearMap.fst ℝ E (F × ℝ))
    ((ContinuousLinearMap.fst ℝ F ℝ).comp (ContinuousLinearMap.snd ℝ E (F × ℝ)))
    (fun _ h => a.left h) (fun _ h => b.left h) a.pl b.pl em emb cg
    (hl.2.injective.injOn.comp (inj an.1) (mapsTo_univ _ _)) same
  have left : m '' (j '' space L) = range i := by
    rw [image_image,show (fun x => m (j x)) '' space L = (i ∘ f) '' space L from
      (show EqOn (m ∘ j) (i ∘ f) (space L) from fun _ h => ej _ h).image_eq,
      image_comp,sl.1,show f '' space K = univ from eq_univ_of_univ_subset sf,image_univ]
  have right : m '' (k '' space N) = range l := by
    rw [image_image,show (fun x => m (k x)) '' space N = (l ∘ g) '' space N from
      (show EqOn (m ∘ k) (l ∘ g) (space N) from fun _ h => ek _ h).image_eq,
      image_comp,sn.1,show g '' space J = univ from eq_univ_of_univ_subset sg,image_univ]
  have sm : SurjOn m (space M) univ := by
    unfold SurjOn
    rw [em, image_union,left,right,cov]
  obtain ⟨h,rh,eh⟩ := realizeMesh M m me sm (by
    intro s hs x hx t ht htx
    have ne : s.Nonempty := by
      by_contra! emp
      simp [emp,hull] at hx
    have mem : s.centroid ℝ id ∈ D :=
      em.subset (in_space hs (s.centroid_mem_convexHull ne))
    rcases mem with mem|mem
    · obtain ⟨w,hw,sub⟩ := coverPiece (K := L) (j := j)
        (fun w hw => res _ (.inr (.inr (.inl ⟨w,hw,rfl⟩)))) hs ne mem
      exact sideRank hi al _ a.left a.aff (fun _ h => ej _ h) hw sub hx ht htx
    · obtain ⟨w,hw,sub⟩ := coverPiece (K := N) (j := k)
        (fun w hw => res _ (.inr (.inr (.inr ⟨w,hw,rfl⟩)))) hs ne mem
      exact sideRank hl an _ b.left b.aff (fun _ h => ek _ h) hw sub hx ht htx)
  have ev (z : ↥(realization M.toComplex)) : eval M z.val ∈ space M :=
    (eval_space M).subset ⟨_,z.property,rfl⟩
  have region (A : Set (E × F × ℝ)) (ha : Respects M A) (z : ↥(realization M.toComplex)) :
      z.val ∈ realization (Assembly.subcomplex M A) ↔ h z ∈ m '' A := by
    rw [Assembly.mem_subcomplex ha,eh]
    exact ⟨fun hx => mem_image_of_mem m hx,fun ⟨x,hx,eq⟩ =>
      (inj me (ha.subset hx) (ev z) eq) ▸ hx⟩
  refine ⟨M,h,rh,?_,⟨_,by rw [← left]; exact region _ (res _ (.inr (.inl rfl))).1⟩,
    ⟨_,by rw [← right]; exact region _ (res _ (.inl rfl)).1⟩⟩
  intro x hx
  have hxl := sl.1.symm.subset hx
  have eq := inj me (ev (h.symm (i (f x)))) (em.symm.subset (Or.inl (mem_image_of_mem j hxl)))
    ((eh _).symm.trans ((h.apply_symm_apply _).trans (ej x hxl).symm))
  rw [eq]
  exact a.left hxl
end
end IndexGeometry.TOP08.Marked
noncomputable section
namespace IndexGeometry.TOP08.Marked
open Classical Set Filter Topology SmoothManifolds.ModelData
open Structures Refinement PolyMetric Admissibility Comparison
open TOP05.CollarSpec SmoothManifolds.CollarData
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

structure Param (X : Geometry.Space) where
  E : Type
  [ng : NormedAddCommGroup E]
  [ns : NormedSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  K : Mesh E
  f : E → X
  adm : Admissible (Comparison.charts X) K f
  sur : SurjOn f (space K) univ

attribute [instance] Param.ng Param.ns Param.fd
variable {X Y Z : Geometry.Space}

lemma closedParam [Nonempty X] (h : Geometry.ClosedSpace X) : Nonempty (Param X) := by
  have := h.1
  obtain ⟨V,K,f,fin,sm⟩ := Assembly.closed X h
  obtain ⟨S,L,u,a⟩ := encode fin sm
  exact ⟨⟨_,L,u,a.adm,a.surj⟩⟩

open TOP05.Collars (faceMap CSpace horizontal horizontal_regular smooth_lift ext_value)
lemma faceFactor (a : Face Y Z) (hy : Geometry.ClosedSpace Y)
    (sur : Function.Surjective a.incl) (c : Collar Z)
    {i : X → Z} (hi : GEO12.Embedding X Z i) (h : range i ⊆ Boundary Z) :
    ∃ e : X → Y, GEO12.Embedding X Y e ∧ ∀ x, faceMap a (e x) = i x := by
  choose e he using fun x => sur ⟨i x,h (mem_range_self x)⟩
  have eq : faceMap a ∘ e = i := funext fun x => congrArg Subtype.val (he x)
  have emb : IsEmbedding e := (IsEmbedding.of_comp_iff (g := faceMap a) a.embed.2).mp
    (eq.symm ▸ hi.2)
  have sm : GEO12.Smooth X Y e := by
    intro x
    let d := chartAt (CSpace Z) (faceMap a (e x))
    obtain ⟨reg,inj⟩ := horizontal_regular a c (e x)
    apply smooth_lift hy (d := Z.dim - 1) (by rw [a.dim]; omega)
      reg inj emb.continuous.continuousAt rfl
    have H : ContMDiffAt X.model 𝓘(ℝ,Euclidean Z.dim) ∞
        (extChartAt Z.model (i x) ∘ i) x :=
      contMDiffAt_extChartAt.comp x (hi.1.1 x)
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    have hh := contMDiffAt_pi_module_iff.mp H
      (⟨j.val,lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩ : Fin Z.dim)
    have ee (y) : (a.incl (e y)).val = i y := congrArg Subtype.val (he y)
    simp only [Function.comp_apply,ext_value] at hh
    simp only [horizontal,Function.comp_apply,ee]
    exact hh
  refine ⟨e,⟨⟨sm,?_⟩,emb⟩,fun x => congrArg Subtype.val (he x)⟩
  intro x u v ev
  have inj := hi.1.2 x
  erw [← eq,mfderiv_comp x ((a.embed.1.1 _).mdifferentiableAt (by simp))
    ((sm x).mdifferentiableAt (by simp))] at inj
  apply inj
  exact congrArg (mfderiv Y.model Z.model (faceMap a) (e x)) ev

lemma splitFace (a : Face Y Z) (hy : Geometry.ClosedSpace Y)
    (sur : Function.Surjective a.incl) (c : Collar Z)
    {D : Geometry.Space} {i : X → Z} {j : D → Z}
    (hi : GEO12.Embedding X Z i) (hj : GEO12.Embedding D Z j)
    (dis : Disjoint (range i) (range j)) (cov : Boundary Z = range i ∪ range j)
    (P : Param X) (Q : Param D) :
    ∃ (V : Type) (K : Structures.Complex V) (f : Triangulation K Y)
      (read : (V → ℝ) →ₗ[ℝ] P.E),
      Assembly.RegularTri Y K f ∧ ∀ x ∈ space P.K, ∀ y : ↥(realization K),
        faceMap a (f y) = i (P.f x) → read y.val = x := by
  obtain ⟨l,el,hl⟩ := faceFactor a hy sur c hi (subset_union_left.trans cov.symm.subset)
  obtain ⟨r,er,hr⟩ := faceFactor a hy sur c hj (subset_union_right.trans cov.symm.subset)
  have cover : range l ∪ range r = univ := by
    apply eq_univ_of_forall
    intro y
    have m : faceMap a y ∈ range i ∪ range j := cov.subset (a.incl y).property
    rcases m with ⟨x,hx⟩|⟨z,hz⟩
    · exact Or.inl ⟨x,a.embed.2.injective ((hl x).trans hx)⟩
    · exact Or.inr ⟨z,a.embed.2.injective ((hr z).trans hz)⟩
  have empty : Joined ∅ ∅ (l ∘ P.f) (r ∘ Q.f) (0 : P.E → Q.E) :=
    ⟨⟨∅,finite_empty,by simp,by simp⟩,by simp [BijOn],by simp⟩
  obtain ⟨M,f,reg,read,_⟩ := mergeMesh P.adm Q.adm P.sur Q.sur el er cover
    (empty_subset _) (empty_subset _) empty (by
      rintro x _ ⟨y,h⟩
      exact (disjoint_left.mp dis (mem_range_self (P.f x))
        ⟨y,(hr y).symm.trans ((congrArg (faceMap a) h).trans (hl _))⟩).elim)
  refine ⟨_,_,f,(LinearMap.fst _ _ _).comp (Assembly.eval M),reg,?_⟩
  intro x hx y h
  have eq : f y = l (P.f x) := a.embed.2.injective (h.trans (hl _).symm)
  have g := read x hx
  rw [← eq,f.symm_apply_apply] at g
  exact g

open P202.Cellular
open private cell_selected from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
lemma seamFaces {V : Type} {K : Structures.Complex V} {h : Triangulation K Z}
    (fin : K.faces.Finite) {B : Set Z} (ends : IndexGeometry.TOP08.Subdivision.Ends Z B) :
    ∃ L : Structures.Complex V, L.faces ⊆ K.faces ∧
      ∀ z : ↥(realization K), z.val ∈ realization L ↔ h z ∈ B := by
  obtain ⟨cw,idx,oc⟩ := IndexGeometry.TOP08.Subdivision.realizeTri K fin h
  let P : IndexGeometry.TOP08.Subdivision.Tri Z := ⟨V,K,fin,h,idx,oc⟩
  obtain ⟨N,_,hn⟩ := boundary_complex h
  obtain ⟨A,ha⟩ := P.subcomplex _ (Z.model.isClosed_boundary (n := ∞) (by simp))
    N hn _ ends.1 ends.2
  refine ⟨IndexGeometry.TOP08.Subdivision.Common.part P A,fun _ hs => hs.1,?_⟩
  intro z
  have eq : IndexGeometry.TOP08.Subdivision.Common.coord P (h z) = z.val :=
    congrArg Subtype.val (h.symm_apply_apply z)
  rw [← ha]
  constructor
  · intro hz
    obtain ⟨s,hs,hz⟩ := mem_iUnion₂.mp hz
    exact (IndexGeometry.TOP08.Subdivision.Common.in_region P A (h z)).mp (eq.symm ▸ hs.2 hz)
  · intro hz
    exact eq ▸ IndexGeometry.TOP08.Subdivision.Common.in_part P A ⟨h z,hz⟩

lemma faceIncluded {V : Type} {K L : Structures.Complex V}
    (incl : realization K ⊆ realization L) : K.faces ⊆ L.faces := by
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl|hn
  · exact L.empty
  obtain ⟨z,hz,hpos⟩ := bary hn
  obtain ⟨t,ht,hzt⟩ := mem_iUnion₂.mp (incl (mem_iUnion₂.mpr ⟨s,hs,hz⟩))
  exact L.down ht (fun v hv => by_contra fun h => (hpos v hv).ne' (hzt.2.1 v h))

lemma linearOnSeam {V : Type} {K : Structures.Complex V} {h : Triangulation K Z}
    {S : Finset V} {L : Mesh (↥S → ℝ)} {f : (↥S → ℝ) → Z}
    (enc : Encoding h S L f) (fin : K.faces.Finite)
    {B : Set Z} (ends : IndexGeometry.TOP08.Subdivision.Ends Z B)
    {H : Structures.Complex V}
    (near : ∀ z : ↥(realization K), h z ∈ B → z.val ∈ realization H)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (u : (↥S → ℝ) → G)
    (aff : ∀ s ∈ H.faces, ∃ g : (V → ℝ) →ᵃ[ℝ] G,
      ∀ z : ↥(realization K), z.val ∈ faceSet s → h z ∈ B → u (R S z) = g z.val) :
    Piecewise (space L ∩ f ⁻¹' B) u := by
  obtain ⟨T,sub,mem⟩ := seamFaces (h := h) fin ends
  have inc : realization T ⊆ realization K := by
    intro x hx
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨s,sub hs,hx⟩
  have th := faceIncluded (K := T) (L := H) (fun x hx =>
    near ⟨x,inc hx⟩ ((mem _).mp hx))
  let v : V → ↥S → ℝ := fun j => Admissibility.coords S (Pi.single j 1)
  have proj (s : Finset V) : hull (s.image v) = Admissibility.coords S '' faceSet s := by
    rw [face_hull]
    change _ = (restrictLin S).toAffineMap '' _
    rw [AffineMap.image_convexHull,image_image,hull,Finset.coe_image]
    rfl
  refine ⟨_,(fin.subset sub).image (fun s => s.image v),?_,?_⟩
  · rw [biUnion_image]
    simp_rw [proj,← image_iUnion]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let z : ↥(realization K) := ⟨x,inc hx⟩
      exact ⟨enc.mem z,show f (R S z) ∈ B by rw [enc.eq]; exact (mem z).mp hx⟩
    · rintro ⟨hy,hb⟩
      obtain ⟨z,rfl⟩ := enc.carrier.subset hy
      exact ⟨z.val,(mem z).mpr (by rw [← enc.eq]; exact hb),rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    obtain ⟨g,hg⟩ := aff _ (th hs)
    refine ⟨g.comp (pad S).toAffineMap,?_⟩
    rw [proj]
    rintro _ ⟨x,hx,rfl⟩
    let z : ↥(realization K) := ⟨x,mem_iUnion₂.mpr ⟨s,sub hs,hx⟩⟩
    change u (R S z) = g (pad S (R S z))
    rw [enc.pad_eq]
    exact hg z hx ((mem z).mp (mem_iUnion₂.mpr ⟨s,hs,hx⟩))

def Adapted (P : Param X) (i : X → Z) (Q : Param Z) :=
  ∃ u : Q.E → P.E, Joined (space Q.K ∩ Q.f ⁻¹' range i) (space P.K) Q.f (i ∘ P.f) u

lemma adapt {V J : Type} {K : Structures.Complex V} {L : Structures.Complex J}
    {h : Triangulation K Z} (fin : K.faces.Finite)
    {S : Finset V} {M : Mesh (↥S → ℝ)} {f : (↥S → ℝ) → Z}
    (enc : Encoding h S M f) {i : X → Z} (hi : GEO12.Embedding X Z i)
    (ends : IndexGeometry.TOP08.Subdivision.Ends Z (range i))
    (a : Face Y Z) (sur : Function.Surjective a.incl) (c : Collar Z)
    (b : Triangulation L Y) (strip : Specs.IndexGeometry.TOP08.Triangulations.strip a b c h)
    (P : Param X) (read : (J → ℝ) →ₗ[ℝ] P.E)
    (er : ∀ x ∈ space P.K, ∀ y : ↥(realization L), faceMap a (b y) = i (P.f x) →
      read y.val = x) : Adapted P i ⟨_,M,f,enc.adm,enc.surj⟩ := by
  let A := space M ∩ f ⁻¹' range i
  have lift (x) (hx : x ∈ A) : ∃ y ∈ space P.K, f x = i (P.f y) := by
    obtain ⟨z,hz⟩ := hx.2
    obtain ⟨y,hy,e⟩ := P.sur (mem_univ z)
    exact ⟨y,hy,hz.symm.trans (congrArg i e.symm)⟩
  choose! u hu eu using lift
  have bij : BijOn u A (space P.K) := by
    refine ⟨fun _ hx => hu _ hx,fun x hx y hy e =>
      inj enc.adm.1 hx.1 hy.1 ((eu x hx).trans ((congrArg (i ∘ P.f) e).trans (eu y hy).symm)),?_⟩
    intro z hz
    obtain ⟨x,hx,e⟩ := enc.surj (mem_univ (i (P.f z)))
    have m : x ∈ A := ⟨hx,⟨_,e.symm⟩⟩
    exact ⟨x,m,inj P.adm.1 (hu x m) hz (hi.2.injective ((eu x m).symm.trans e))⟩
  refine ⟨u,?_,bij,fun _ hx => eu _ hx⟩
  obtain ⟨r,hr,H,_,mem,aff⟩ := strip
  apply linearOnSeam enc fin ends (H := H)
  · intro z hz
    have m : h z ∈ Boundary Z := (Assembly.boundary_eq Z).subset (ends.1 hz)
    obtain ⟨y,hy⟩ := sur ⟨_,m⟩
    apply (mem z).mpr
    refine ⟨y,timeZero,hr.1.le,?_⟩
    rw [hy]
    exact (c.zero_section ⟨h z,m⟩).symm
  intro s hs
  obtain ⟨t,_,g,hg⟩ := aff s hs
  refine ⟨(read.comp (LinearMap.fst ℝ (J → ℝ) ℝ)).toAffineMap.comp g,?_⟩
  intro z hz hzi
  obtain ⟨y,_,v,_,eq,ev⟩ := hg z hz
  have m : R S z ∈ A := ⟨enc.mem z,show f (R S z) ∈ range i by rw [enc.eq]; exact hzi⟩
  have mb : h z ∈ Boundary Z := (Assembly.boundary_eq Z).subset (ends.1 hzi)
  have same : (⟨h z,mb⟩,timeZero) = (a.incl (b y),v) :=
    c.toHomeomorph.injective (Subtype.ext ((c.zero_section ⟨h z,mb⟩).trans ev))
  change u (R S z) = read (g z.val).1
  rw [eq]
  apply (er _ (hu _ m) y _).symm
  exact (congrArg (fun w : ↥(Boundary Z) × CollarTime => w.1.val) same.symm).trans
    ((enc.eq z).symm.trans (eu _ m))

lemma chooseSide [CompactSpace Z] [Nonempty Z] {D : Geometry.Space}
    {i : X → Z} {j : D → Z} (hi : GEO12.Embedding X Z i) (hj : GEO12.Embedding D Z j)
    (dim : Z.dim = X.dim+1)
    (ends : IndexGeometry.TOP08.Subdivision.Ends Z (range i))
    (dis : Disjoint (range i) (range j)) (cov : Z.model.boundary Z = range i ∪ range j)
    (P : Param X) (Q : Param D) : ∃ T : Param Z, Adapted P i T := by
  obtain ⟨Y,hy,a,sur⟩ := Triangulations.BoundaryPresentation.face_exists Z dim
  obtain ⟨c⟩ := TOP05.Collars.collars Z
  rw [Assembly.boundary_eq] at cov
  obtain ⟨V,K,b,read,hb,er⟩ := splitFace a hy sur c hi hj dis cov P Q
  obtain ⟨J,L,h,reg,st⟩ := Triangulations.relative Z Y hy a sur V K b hb c
  obtain ⟨S,M,f,enc⟩ := encode reg.1.1 reg.1.2
  exact ⟨_,adapt reg.1.1 enc hi ends a sur c b st P read er⟩

open MarkedSpec
variable {B D : IncomingManifold} {W : HCobordism B} {V : HCobordism D}
    {s : Geometry.Diffeo D.M W.val.M₁} {U : MarkedCobordism B}

lemma compatibleOfAdapted (a : GluingSpec.UnionData W V s U)
    (P : Param D.M) (H : Param W.val.W) (J : Param V.val.W)
    (wh : Adapted P (W.val.outgoing.incl ∘ s) H) (vj : Adapted P V.val.incoming.incl J) :
    Nonempty (Compatible a) := by
  let A := space H.K ∩ H.f ⁻¹' range (W.val.outgoing.incl ∘ s)
  let C := space J.K ∩ J.f ⁻¹' range V.val.incoming.incl
  obtain ⟨u,pu,bu,eu⟩ := wh
  obtain ⟨v,pv,bv,ev⟩ := vj
  let w := Function.invFunOn v C
  have pw : Piecewise (space P.K) w := inverse_pl pv bv
  have bw : BijOn w (space P.K) C := ⟨bv.surjOn.mapsTo_invFunOn,
    bv.invOn_invFunOn.2.injOn,bv.invOn_invFunOn.1.surjOn bv.mapsTo⟩
  have join : Joined A C (a.left ∘ H.f) (a.right ∘ J.f) (w ∘ u) := by
    refine ⟨compose_pl pu pw bu.mapsTo,bw.comp bu,?_⟩
    intro x hx
    apply (a.seam _ _).mpr
    refine ⟨P.f (u x),eu hx,?_⟩
    have m := bu.mapsTo hx
    exact (ev (bw.mapsTo m)).trans (congrArg (V.val.incoming.incl ∘ P.f) (bv.invOn_invFunOn.2 m))
  obtain ⟨M,h,⟨fin,sm⟩,_,⟨S,hs⟩,⟨T,ht⟩⟩ := mergeMesh H.adm J.adm H.sur J.sur a.embL a.embR a.cover inter_subset_left inter_subset_left join (by
    rintro x hx ⟨y,hy⟩
    obtain ⟨z,e,_⟩ := (a.seam _ _).mp hy.symm
    exact ⟨hx,z,e.symm⟩)
  obtain ⟨cw,idx,oc⟩ := IndexGeometry.TOP08.Subdivision.realizeTri M.toComplex fin h
  let G : IndexGeometry.TOP08.Subdivision.Tri U.W := ⟨_,M.toComplex,fin,h,idx,oc⟩
  obtain ⟨N,_,hn⟩ := Admissibility.boundary_complex h
  have ends := incomingEnds U
  obtain ⟨L,ha⟩ := G.subcomplex _ (U.W.model.isClosed_boundary (n := ∞) (by simp))
    N hn _ ends.1 ends.2
  let R : SimpleSpec.SmoothPair U.W (range U.incoming.incl) :=
    ⟨U.compact,_,M.toComplex,fin,h,sm,cw,idx,oc,L,ha⟩
  have := W.val.compact
  have := V.val.compact
  have cl := (isCompact_range a.embL.2.continuous).isClosed
  have cr := (isCompact_range a.embR.2.continuous).isClosed
  obtain ⟨S',hs'⟩ := G.subcomplex _ cl S hs _ (Subset.refl _) (by rw [Subtype.coe_preimage_self]; exact isClopen_univ)
  obtain ⟨T',ht'⟩ := G.subcomplex _ cr T ht _ (Subset.refl _) (by rw [Subtype.coe_preimage_self]; exact isClopen_univ)
  exact compatibleOfSides a R S' T' hs' ht'

theorem gluing : GluingSpec.gluing := by
  apply gluingOfCompatibility
  intro B D W V s U a
  have := W.val.compact
  have := V.val.compact
  have := B.connected
  have := D.connected
  have : Nonempty W.val.W := Nonempty.map W.val.incoming.incl inferInstance
  have : Nonempty V.val.W := Nonempty.map V.val.incoming.incl inferInstance
  obtain ⟨d,_⟩ := V.property.2
  have : Nonempty V.val.M₁ := Nonempty.map d.invFun inferInstance
  obtain ⟨P⟩ := closedParam D.closed
  obtain ⟨P₀⟩ := closedParam B.closed
  obtain ⟨P₂⟩ := closedParam V.val.closed₁
  let i : D.M → W.val.W := W.val.outgoing.incl ∘ s
  have hi : GEO12.Embedding D.M W.val.W i :=
    ⟨⟨(W.val.outgoing.embedding.1.1).comp s.contMDiff, fun x => by
       unfold i
       rw [mfderiv_comp x ((W.val.outgoing.embedding.1.1 _).mdifferentiableAt (by simp)) ((s.contMDiff _).mdifferentiableAt (by simp))]
       exact (W.val.outgoing.embedding.1.2 _).comp (s.mfderivToContinuousLinearEquiv (by simp) x).injective⟩,
       W.val.outgoing.embedding.2.comp s.toHomeomorph.isEmbedding⟩
  have ri : range i = range W.val.outgoing.incl := by
    unfold i
    rw [range_comp,(show range (⇑s) = univ from s.surjective.range_eq),image_univ]
  have dm : W.val.M₁.dim = D.M.dim := by
    obtain ⟨x⟩ := D.connected.toNonempty
    have e := (s.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finrank_eq
    change Module.finrank ℝ (Euclidean D.M.dim) = Module.finrank ℝ (Euclidean W.val.M₁.dim) at e
    simpa [Euclidean] using e.symm
  have dim : W.val.W.dim = D.M.dim + 1 := by rw [W.val.outgoing.dim,dm]
  have ends : IndexGeometry.TOP08.Subdivision.Ends W.val.W (range i) := by
    rw [ri]
    have := W.val.closed₁.1
    obtain ⟨O,hO,h⟩ := W.val.outgoing.face
    refine ⟨h.trans_le Set.inter_subset_right,
      (isCompact_range W.val.outgoing.embedding.2.continuous).isClosed.preimage
        continuous_subtype_val,?_⟩
    rw [h,Set.preimage_inter,Subtype.coe_preimage_self,Set.inter_univ]
    exact hO.preimage continuous_subtype_val
  obtain ⟨H,hH⟩ := chooseSide hi W.val.incoming.embedding dim ends
    (by rw [ri]; exact W.val.disjoint.symm) (by rw [ri,union_comm]; exact W.val.boundary) P P₀
  obtain ⟨J,hJ⟩ := chooseSide V.val.incoming.embedding V.val.outgoing.embedding V.val.incoming.dim
    (incomingEnds V.val) V.val.disjoint V.val.boundary P P₂
  exact compatibleOfAdapted a P H J hH hJ

end IndexGeometry.TOP08.Marked
