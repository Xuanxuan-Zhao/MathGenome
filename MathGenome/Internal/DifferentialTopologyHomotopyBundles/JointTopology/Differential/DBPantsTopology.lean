import Mathlib.Topology.Compactification.OnePoint.Basic
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBPantsTopology

noncomputable section
namespace JointTopology.Bands.Pants
open HandleData GlueData Cap SmoothManifolds ModelData Set Topology DGlue Polar DiskAtlas Rims
universe u

/-- Fill exactly one specified boundary component. -/
theorem fillOne (Y : Body.{u} 2) (cy : CompactSpace Y.X)
    (s : Set (boundary Y.smooth)) (op : IsOpen s) (co : IsConnected s)
    (cp : IsCompact s) :
    ∃ (D : Input.{u} 1) (e : Y.X ≃ₜ D.M.X),
      IsDiffeomorphism Y.smooth D.M.smooth e ∧
      e '' boundary Y.smooth = boundary D.M.smooth ∧
      range D.F.map = e '' (Subtype.val '' s) ∧
      Disks D.N 1 ∧ range D.G.map = boundary D.N.smooth ∧
      ∃ (Z : Space D) (k : ModelKind) (S : Manifold 2 k Z.Y),
        IsSmoothEmbedding D.M.smooth S Z.i ∧ IsSmoothEmbedding D.N.smooth S Z.j ∧
        openProduct (pair (charts D.A.smooth) (ambient Subtype.val)) (charts S) Z.seam ∧
        boundary S = Z.i '' (boundary D.M.smooth \ range D.F.map) := by
  obtain ⟨T,nt,J,_⟩ := DCollar.full Y
  obtain ⟨R,_,eq,sm⟩ := exists_openSubset_smoothManifold T s op
  have : CompactSpace s := isCompact_iff_compactSpace.mp cp
  have : ConnectedSpace s := Subtype.connectedSpace co
  have := T.topologicalManifold.hausdorff
  have emb : IsSmoothEmbedding R T Subtype.val := by
    apply embeddingOfMatches IsEmbedding.subtypeVal sm
    intro p d V f x _
    obtain ⟨c,hc,hp⟩ := T.smoothStructure.property.1.1 (f x).val
    let b := c.subtypeRestr (s := ⟨s,op⟩) ⟨f x⟩
    have hb : b ∈ R.smoothStructure.val := by
      rw [eq]
      exact subset_maximalExtension
        (openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _ T.smoothStructure.property.1 s op)
        ⟨⟨f x⟩,c,hc,rfl⟩
    rw [testChart R hb V f x (by simpa [b] using hp),testChart T hc V _ x hp]
    exact and_congr IsInducing.subtypeVal.continuousAt_iff Iff.rfl
  let A : Closed.{u} 1 := ⟨⟨_,.euclidean,R⟩,inferInstance,intrinsicBoundary_euclidean R⟩
  let F : Face Y A := ⟨Subtype.val,T,nt,emb,by rw [Subtype.range_val]; exact ⟨cp.isClosed,op⟩⟩
  obtain ⟨L,_⟩ := DCollar.restrict J A.toBody F.incl F.embedding F.components.2
  obtain ⟨a,ha⟩ := Rims.connected R
  let w := (Homeomorph.uniqueProd (Fin 1) U).trans a
  have ma : SmoothRims A w := fun _ => ha
  obtain ⟨N,cn,⟨M⟩⟩ := diskBody.{u} 1
  obtain ⟨H,nh,K,_⟩ := DCollar.full N
  have cb : CompactSpace (boundary N.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary N.smooth).isCompact
  let B : Closed.{u} 1 := ⟨⟨_,.euclidean,H⟩,cb,intrinsicBoundary_euclidean H⟩
  have p := C3_1.boundaryParam (W := N) nh
  let G : Face N B := ⟨id,H,nh,(p.lift (f := id) p continuous_id).embedding,
    by simpa using (isClopen_univ (X := boundary N.smooth))⟩
  obtain ⟨b,hb⟩ := rimEquiv G Subtype.range_val M
  have mb := rimPlots G M b hb
  let D : Input.{u} 1 := ⟨Y,N,cy,cn,A,B,F,G,L,K,b ∘ w.symm,
    rimSmooth ma mb,_,rimSmooth mb ma,fun x => by simp,fun x => by simp⟩
  obtain ⟨Z⟩ := DGlue.topology D
  obtain ⟨k,S,l,r,_,_,seam,bd,_⟩ := DGlue.glue D Z
  have full : range D.G.map = boundary D.N.smooth := Subtype.range_val
  rw [full,sdiff_self,image_empty,union_empty] at bd
  have hi := C3_1.identitySmooth Y.smooth
  refine ⟨D,Homeomorph.refl _,⟨hi,id,hi,fun _ => rfl,fun _ => rfl⟩,image_id _,?_,
    ⟨M.d,M.plots,M.bd⟩,full,Z,k,S,l,r,seam,bd⟩
  change range (Subtype.val ∘ (Subtype.val : s → _)) = id '' (Subtype.val '' s)
  rw [range_comp,Subtype.range_val,image_id]

variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X}

def incoming (W : Body.{u} 2) (a : Wall 1 1 → W.X) : Set W.X :=
  {x | x ∈ boundary W.smooth ∧ ¬ ∃ s, IsPreconnected s ∧ s ⊆ boundary W.smooth ∧
    x ∈ s ∧ (s ∩ range a).Nonempty}

lemma incoming_iff {x : W.X} (h : x ∈ boundary W.smooth) :
    x ∈ incoming W a ↔ Disjoint (connectedComponentIn (boundary W.smooth) x) (range a) := by
  rw [disjoint_iff_inter_eq_empty,← not_nonempty_iff_eq_empty]
  constructor
  · exact fun hx e => hx.2 ⟨_,isPreconnected_connectedComponentIn,
      connectedComponentIn_subset _ _,mem_connectedComponentIn h,e⟩
  · rintro hd
    refine ⟨h,?_⟩
    rintro ⟨s,c,b,m,y,hy,ey⟩
    exact hd ⟨y,c.subset_connectedComponentIn m b hy,ey⟩

lemma incoming_misses {x : W.X} (hx : x ∈ incoming W a) : x ∉ range a :=
  Set.disjoint_left.mp ((incoming_iff hx.1).mp hx) (mem_connectedComponentIn hx.1)

lemma left_misses (A : Attachment W Y a) (z : Rim 1 1)
    (p : leftHalf A.rounding.radius) :
    A.rounding.left (z,p) ∉ incoming W a := by
  intro hx
  let R := A.rounding
  have hr := R.pos.trans R.small
  let I := Ioo (-R.radius) R.radius
  let j : I → leftHalf R.radius := fun t =>
    ⟨(0,t.val),⟨by simpa using hr,abs_lt.mpr t.property⟩,le_rfl⟩
  let f : I → W.X := fun t => R.left (z,j t)
  have cj : Continuous j := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have cf : Continuous f := R.leftProduct.1.continuous.comp (continuous_const.prodMk cj)
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have u : p.val.1 = 0 := (R.leftFace _).mp hx.1
  let t : I := ⟨0,neg_lt_zero.mpr hr,hr⟩
  have e : f t = a (rim z) := by
    apply A.oldEmb.injective
    have E := (A.meet (a (rim z)) (wall (rim z))).mpr ⟨_,rfl,rfl⟩
    rw [E,← R.center (z,⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩) rfl]
    exact (R.oldChart (z,j t)).trans (R.blockChart (z,⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩)).symm
  apply hx.2
  refine ⟨range f,isPreconnected_range cf,?_,?_,f t,mem_range_self _,⟨_,e.symm⟩⟩
  · rintro _ ⟨v,rfl⟩
    exact (R.leftFace _).mpr rfl
  · let v : I := ⟨p.val.2,abs_lt.mp p.property.1.2⟩
    have q : j v = p := Subtype.ext (Prod.ext u.symm rfl)
    exact ⟨v,congrArg (fun w => R.left (z,w)) q⟩

lemma outside (A : Attachment W Y a) {x : W.X} (hx : x ∈ incoming W a) :
    A.old x ∉ range A.rounding.chart := by
  rintro ⟨⟨z,d⟩,e⟩
  let R := A.rounding
  obtain ⟨p,rfl⟩ := R.change.surjective d
  by_cases hu : 0 ≤ p.val.1
  · let q : leftHalf R.radius := ⟨p.val,p.property.1,hu⟩
    have eq : R.left (z,q) = x := A.oldEmb.injective ((R.oldChart (z,q)).trans e)
    exact left_misses A z q (eq.symm ▸ hx)
  · let q : quadrant R.radius :=
      ⟨p.val,p.property.1,le_of_not_ge hu,p.property.2.resolve_left hu⟩
    obtain ⟨w,hw,_⟩ := (A.meet x (R.right (z,q))).mp
      ((R.blockChart (z,q)).trans e).symm
    exact incoming_misses hx ⟨w,hw⟩

lemma incoming_plots (A : Attachment W Y a) {x : W.X} (hx : x ∈ incoming W a) :
    matchesAt (charts W.smooth) (charts Y.smooth) A.old x :=
  A.original x (fun ⟨q,_,e⟩ => outside A hx ⟨q,e⟩) (incoming_misses hx)

lemma incoming_clopen (W : Body.{u} 2) (a : Wall 1 1 → W.X) :
    IsClopen (Subtype.val ⁻¹' incoming W a : Set (boundary W.smooth)) := by
  obtain ⟨T,_⟩ := DCollar.full W
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace T.topologicalManifold
  have eq (x y : boundary W.smooth) (h : y ∈ connectedComponent x) :
      x.val ∈ incoming W a ↔ y.val ∈ incoming W a := by
    rw [incoming_iff x.property,incoming_iff y.property,connectedComponentIn_eq_image x.property,
      connectedComponentIn_eq_image y.property,connectedComponent_eq h]
  refine And.intro ?_ ?_
  swap
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      (fun y hy => (eq x y hy).mp hx)
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      (fun y hy => mt (eq x y hy).mpr hx)

lemma compact_source (h : Annuli W 2) : CompactSpace W.X := by
  have : CompactSpace (HandleData.Sphere 2) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1
  obtain ⟨e,_⟩ := h
  exact e.compactSpace

lemma compact_target (A : Attachment W Y a) (cw : CompactSpace W.X) : CompactSpace Y.X := by
  have : CompactSpace (Disk 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 1) 1
  exact A.quotientMap.surjective.compactSpace A.quotientMap.continuous

def outgoing (A : Attachment W Y a) : Set (boundary Y.smooth) :=
  Subtype.val ⁻¹' (A.old '' incoming W a)ᶜ

lemma outgoing_open (A : Attachment W Y a) (cw : CompactSpace W.X) : IsOpen (outgoing A) := by
  have := Y.smooth.topologicalManifold.hausdorff
  have : CompactSpace (boundary W.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary W.smooth).isCompact
  have cp := (incoming_clopen W a).1.isCompact.image continuous_subtype_val
  rw [image_preimage_eq_of_subset (show incoming W a ⊆ range (Subtype.val : boundary W.smooth → W.X) by
    rw [Subtype.range_val]; exact fun _ h => h.1)] at cp
  exact (cp.image A.oldEmb.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val

lemma zone_cover (A : Attachment W Y a) :
    ∃ K : Set Y.X, IsCompact K ∧ A.rounding.zone ⊆ K ∧ K ⊆ range A.rounding.chart := by
  let R := A.rounding
  let B := Icc (-R.support) R.support
  let K : Set Plane := (B ×ˢ B) ∩ {p | 0 ≤ p.1 ∨ 0 ≤ p.2}
  have ck : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd))
  have : CompactSpace K := isCompact_iff_compactSpace.mp ck
  have : CompactSpace (HandleData.Sphere 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 1) 1
  let j : K → angle R.radius := fun p => ⟨p.val,
    ⟨(abs_le.mpr p.property.1.1).trans_lt R.small,
      (abs_le.mpr p.property.1.2).trans_lt R.small⟩,p.property.2⟩
  let f : Rim 1 1 × K → Rim 1 1 × R.domain := fun p => (p.1,R.change (j p.2))
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have cf : Continuous f := continuous_fst.prodMk (R.change.continuous.comp (cj.comp continuous_snd))
  refine ⟨range (R.chart ∘ f),isCompact_range (R.product.1.continuous.comp cf),?_,
    range_comp_subset_range _ _⟩
  rintro _ ⟨⟨z,d⟩,h,rfl⟩
  let p := R.change.symm d
  have hp : p.val ∈ K :=
    ⟨⟨abs_le.mp h.1.le,abs_le.mp h.2.le⟩,p.property.2⟩
  exact ⟨(z,⟨p.val,hp⟩),congrArg (fun y => R.chart (z,y)) (R.change.apply_symm_apply d)⟩

lemma old_open (A : Attachment W Y a) (U : Set W.X) (o : IsOpen U)
    (h : Disjoint U (range a)) : IsOpen (A.old '' U) := by
  apply A.quotientMap.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen (A.old ⁻¹' (A.old '' U))
    rwa [preimage_image_eq _ A.oldEmb.injective]
  · change IsOpen (A.block ⁻¹' (A.old '' U))
    have e : A.block ⁻¹' (A.old '' U) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro p ⟨x,hx,he⟩
      obtain ⟨z,hz,_⟩ := (A.meet _ _).mp he
      exact disjoint_left.mp h hx ⟨z,hz⟩
    rw [e]
    exact isOpen_empty

open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

lemma preserved (A : Attachment W Y a) (U : Set W.X) (o : IsOpen U)
    (h : Disjoint U (range a)) (hz : ∀ x ∈ U, A.old x ∉ A.rounding.zone)
    (x : W.X) (hx : x ∈ U) :
    A.old x ∈ boundary Y.smooth ↔ x ∈ boundary W.smooth := by
  obtain ⟨R,er,br⟩ := BoundaryRegularLevels.open_subset_embedding_boundary W.smooth U o
  obtain ⟨S,es,bs⟩ := BoundaryRegularLevels.open_subset_embedding_boundary Y.smooth _
    (old_open A U o h)
  let e := A.oldEmb.homeomorphImage U
  have m : ∀ p, matchesAt (charts R) (charts S) e p := by
    intro p d s f t _
    have mr : charts R s f t ↔ charts W.smooth s (Subtype.val ∘ f) t :=
      ⟨smoothPlots er.1,recoverPlot IsEmbedding.subtypeVal er⟩
    have ms : charts S s (e ∘ f) t ↔ charts Y.smooth s (Subtype.val ∘ (e ∘ f)) t :=
      ⟨smoothPlots es.1,recoverPlot IsEmbedding.subtypeVal es⟩
    exact mr.trans ((A.original _ (hz _ (f t).property)
      (disjoint_left.mp h (f t).property) d s _ t rfl).trans ms.symm)
  have mi : ∀ p, matchesAt (charts S) (charts R) e.symm p := by
    intro p d s f t _
    simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using
      (m _ d s (e.symm ∘ f) t rfl).symm
  let D : Diffeomorph R.smoothStructure.val S.smoothStructure.val :=
    ⟨e.toEquiv,smoothOfMatches e.continuous m,smoothOfMatches e.symm.continuous mi⟩
  have b := diffeomorph_boundary_iff R S D ⟨x,hx⟩
  rw [br,bs] at b
  exact b

lemma untouched_neighborhood (A : Attachment W Y a) :
    ∃ U : Set W.X, IsOpen U ∧ Disjoint U (range a) ∧
      incoming W a ⊆ U ∧ ∀ x, x ∈ U → (A.old x ∈ boundary Y.smooth ↔ x ∈ incoming W a) := by
  obtain ⟨K,ck,zk,kr⟩ := zone_cover A
  have := Y.smooth.topologicalManifold.hausdorff
  have := W.smooth.topologicalManifold.hausdorff
  have : CompactSpace (HandleData.Sphere 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 1) 1
  have : CompactSpace (Disk 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 1) 1
  obtain ⟨V,vo,v⟩ := (incoming_clopen W a).2
  let U := V ∩ (range a)ᶜ ∩ A.old ⁻¹' Kᶜ
  have op : IsOpen U := (vo.inter (isCompact_range A.foot.2.2.1.continuous).isClosed.isOpen_compl).inter
    (ck.isClosed.isOpen_compl.preimage A.oldEmb.continuous)
  have hd : Disjoint U (range a) := disjoint_left.mpr fun _ hx => hx.1.2
  refine ⟨U,op,hd,?_,?_⟩
  · intro x hx
    exact ⟨⟨(Set.ext_iff.mp v ⟨x,hx.1⟩).mpr hx,incoming_misses hx⟩,
      fun h => outside A hx (kr h)⟩
  · intro x hx
    rw [preserved A U op hd (fun _ hy e => hy.2 (zk e)) x hx]
    exact ⟨fun b => (Set.ext_iff.mp v ⟨x,b⟩).mp hx.1.1,fun h => h.1⟩

lemma outgoing_compact (A : Attachment W Y a) (cw : CompactSpace W.X) :
    IsCompact (outgoing A) := by
  have := compact_target A cw
  have : CompactSpace (boundary Y.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary Y.smooth).isCompact
  obtain ⟨U,o,h,m,b⟩ := untouched_neighborhood A
  have E : (outgoing A)ᶜ = Subtype.val ⁻¹' (A.old '' U) := by
    ext y
    simp only [outgoing,mem_compl_iff,mem_preimage,not_not]
    constructor
    · exact fun hy => image_mono (f := A.old) m hy
    · rintro ⟨x,hx,e⟩
      exact ⟨x,(b x hx).mp (e.symm ▸ y.property),e⟩
  exact (isOpen_compl_iff.mp (E.symm ▸ (old_open A U o h).preimage continuous_subtype_val)).isCompact

/-- The partial gluing misses exactly the old circles not touched by a foot. -/
theorem fillOutgoing (A : Attachment W Y a) (hw : Annuli W 2)
    (hc : IsConnected (outgoing A)) :
    ∃ (D : Input.{u} 1) (e : Y.X ≃ₜ D.M.X),
      IsDiffeomorphism Y.smooth D.M.smooth e ∧
      range D.F.map = boundary D.M.smooth \ e '' (A.old '' incoming W a) ∧
      Disks D.N 1 ∧ range D.G.map = boundary D.N.smooth ∧
      ∃ (Z : Space D) (k : ModelKind) (S : Manifold 2 k Z.Y),
        IsSmoothEmbedding D.M.smooth S Z.i ∧ IsSmoothEmbedding D.N.smooth S Z.j ∧
        openProduct (pair (charts D.A.smooth) (ambient Subtype.val)) (charts S) Z.seam ∧
        boundary S = Z.i '' (boundary D.M.smooth \ range D.F.map) ∧
        boundary S = Z.i '' (e '' (A.old '' incoming W a)) := by
  have cw := compact_source hw
  obtain ⟨D,e,de,be,fe,dn,gn,Z,k,S,l,r,seam,bd⟩ :=
    fillOne Y (compact_target A cw) _ (outgoing_open A cw) hc (outgoing_compact A cw)
  have eq : Subtype.val '' outgoing A = boundary Y.smooth \ A.old '' incoming W a := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · exact fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩
  rw [eq,image_sdiff e.injective,be] at fe
  refine ⟨D,e,de,fe,dn,gn,Z,k,S,l,r,seam,bd,?_⟩
  obtain ⟨U,_,_,m,b⟩ := untouched_neighborhood A
  have sub : e '' (A.old '' incoming W a) ⊆ boundary D.M.smooth := by
    rw [← be]
    apply image_mono
    rintro _ ⟨x,hx,rfl⟩
    exact (b x (m hx)).mpr hx
  rw [bd,fe,sdiff_sdiff_cancel_left sub]

open HandleData
open SmoothManifolds hiding Sphere

abbrev Model := Fin 2 × HandleData.Sphere 2 × unitInterval

lemma circle_preconnected : PreconnectedSpace (HandleData.Sphere 2) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  have hr : 1 < Module.rank ℝ (V 2) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  simpa [Metric.sphere,dist_zero_right] using! isPreconnected_sphere hr (0 : V 2) 1

lemma disk_preconnected : PreconnectedSpace (Disk 1) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  simpa [Metric.closedBall,dist_zero_right] using!
    (Metric.isPreconnected_closedBall (x := (0 : V 1)) (r := (1 : ℝ)))

lemma label_constant (d : Model ≃ₜ W.X)
    (bd : ∀ i p, d (i,p) ∈ boundary W.smooth ↔ p.2 = 0 ∨ p.2 = 1)
    {s : Set W.X} (c : IsPreconnected s) (b : s ⊆ boundary W.smooth)
    {x y : W.X} (hx : x ∈ s) (hy : y ∈ s) :
    (d.symm x).1 = (d.symm y).1 ∧ (d.symm x).2.2 = (d.symm y).2.2 := by
  refine ⟨c.constant (continuous_fst.comp d.symm.continuous).continuousOn hx hy,?_⟩
  apply c.constant_of_mapsTo (T := ({0,1} : Set unitInterval))
    (Set.finite_insert.mpr (Set.finite_singleton _)).isDiscrete
    (continuous_snd.comp (continuous_snd.comp d.symm.continuous)).continuousOn _ hx hy
  intro z hz
  obtain ⟨⟨i,p⟩,rfl⟩ := d.surjective z
  simpa using (bd i p).mp (b hz)

lemma both_hit (d : Model ≃ₜ W.X)
    (sep : ¬ ∃ s, IsPreconnected s ∧ range a ⊆ s) (i : Fin 2) :
    ∃ z, (d.symm (a z)).1 = i := by
  have := circle_preconnected
  by_contra! hn
  let j : Fin 2 := if i = 0 then 1 else 0
  let f := fun p : HandleData.Sphere 2 × unitInterval => d (j,p)
  have cf : Continuous f := d.continuous.comp (continuous_const.prodMk continuous_id)
  apply sep
  refine ⟨range f,isPreconnected_range cf,?_⟩
  rintro _ ⟨z,rfl⟩
  have hi := hn z
  have hj : (d.symm (a z)).1 = j := by unfold j; split <;> omega
  refine ⟨(d.symm (a z)).2,?_⟩
  unfold f
  rw [← hj]
  exact d.apply_symm_apply _

lemma feet_labels (A : Attachment W Y a) (d : Model ≃ₜ W.X)
    (bd : ∀ i p, d (i,p) ∈ boundary W.smooth ↔ p.2 = 0 ∨ p.2 = 1)
    (sep : ¬ ∃ s, IsPreconnected s ∧ range a ⊆ s) :
    ∃ t : Fin 2 → unitInterval, (∀ i, t i = 0 ∨ t i = 1) ∧
      ∀ z, (d.symm (a z)).2.2 = t (d.symm (a z)).1 := by
  have := disk_preconnected
  have same (x y : Wall 1 1) (e : x.1 = y.1) :
      (d.symm (a x)).1 = (d.symm (a y)).1 ∧ (d.symm (a x)).2.2 = (d.symm (a y)).2.2 := by
    let f : Disk 1 → W.X := fun u => a (x.1,u)
    have cf : Continuous f := A.foot.2.2.1.continuous.comp (continuous_const.prodMk continuous_id)
    refine label_constant d bd (isPreconnected_range cf) ?_ ⟨x.2,rfl⟩ ⟨y.2,?_⟩
    · rintro _ ⟨u,rfl⟩
      exact A.foot.2.1 (mem_range_self (x.1,u))
    · unfold f
      rw [e]
  choose z hz using both_hit (a := a) d sep
  have distinct : (z 0).1 ≠ (z 1).1 := by
    intro h
    have e := (same _ _ h).1
    rw [hz,hz] at e
    exact zero_ne_one e
  have two (x : HandleData.Sphere 1) : x.val 0 = 1 ∨ x.val 0 = -1 := by
    have h := x.property
    have e : x.val = EuclideanSpace.single 0 (x.val 0) := by
      ext i
      rw [Subsingleton.elim i 0]
      simp
    rw [e] at h
    exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa [Real.norm_eq_abs] using h)
  have inj (x y : HandleData.Sphere 1) (e : x.val 0 = y.val 0) : x = y := by
    ext i
    rw [Subsingleton.elim i 0]
    exact e
  refine ⟨fun i => (d.symm (a (z i))).2.2,?_,?_⟩
  · intro i
    apply (bd _ _).mp
    rw [Prod.mk.eta,d.apply_symm_apply]
    exact A.foot.2.1 (mem_range_self _)
  · intro x
    have h : x.1 = (z 0).1 ∨ x.1 = (z 1).1 := by
      have hn := mt (inj _ _) distinct
      rcases two x.1 with h|h <;> rcases two (z 0).1 with h0|h0 <;>
        rcases two (z 1).1 with h1|h1 <;> first
          | exact Or.inl (inj _ _ (h.trans h0.symm))
          | exact Or.inr (inj _ _ (h.trans h1.symm))
          | exact (hn (h0.trans h1.symm)).elim
    rcases h with h|h <;> obtain ⟨e,r⟩ := same _ _ h <;> rw [e,hz] <;> exact r

lemma incoming_model (A : Attachment W Y a) (d : Model ≃ₜ W.X)
    (bd : ∀ i p, d (i,p) ∈ boundary W.smooth ↔ p.2 = 0 ∨ p.2 = 1)
    (sep : ¬ ∃ s, IsPreconnected s ∧ range a ⊆ s) :
    ∃ r : Fin 2 → unitInterval, (∀ i, r i = 0 ∨ r i = 1) ∧
      incoming W a = range (fun p : Fin 2 × HandleData.Sphere 2 => d (p.1,p.2,r p.1)) := by
  have := circle_preconnected
  obtain ⟨t,ht,ft⟩ := feet_labels A d bd sep
  let r : Fin 2 → unitInterval := fun i => if t i = 0 then 1 else 0
  have diff (i) : r i ≠ t i := by
    rcases ht i with h|h <;> simp [r,h]
  refine ⟨r,fun i => by unfold r; split <;> simp,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨⟨i,u,s⟩,rfl⟩ := d.surjective x
    have ne : s ≠ t i := by
      intro e
      obtain ⟨z,hz⟩ := both_hit (a := a) d sep i
      let g : HandleData.Sphere 2 → W.X := fun v => d (i,v,s)
      have cg : Continuous g := d.continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      apply hx.2
      refine ⟨range g,isPreconnected_range cg,?_,⟨u,rfl⟩,a z,?_,mem_range_self _⟩
      · rintro _ ⟨v,rfl⟩
        exact (bd i (v,s)).mpr (by rw [show (v,s).2 = t i from e]; exact ht i)
      · refine ⟨(d.symm (a z)).2.1,?_⟩
        unfold g
        rw [e,← hz,← ft]
        exact d.apply_symm_apply _
    have hs : s = 0 ∨ s = 1 := (bd _ _).mp hx.1
    have h : r i = s := by
      rcases ht i with h|h <;> rcases hs with hs|hs <;> simp [r,h,hs] at ne ⊢
    exact ⟨(i,u),congrArg (fun v => d (i,u,v)) h⟩
  · rintro ⟨⟨i,u⟩,rfl⟩
    refine ⟨(bd i (u,r i)).mpr (by unfold r; split <;> simp),?_⟩
    rintro ⟨s,c,b,hx,y,hy,z,rfl⟩
    obtain ⟨e,q⟩ := label_constant d bd c b hx hy
    simp only [Homeomorph.symm_apply_apply] at e q
    exact diff i (q.trans ((ft z).trans (congrArg t e.symm)))

/-- Both untouched circles survive as a smoothly parametrized disjoint pair. -/
theorem two_incoming (A : Attachment W Y a) (hw : Annuli W 2)
    (sep : ¬ ∃ s, IsPreconnected s ∧ range a ⊆ s) :
    ∃ f : Fin 2 × HandleData.Sphere 2 → Y.X, IsEmbedding f ∧
      range f = A.old '' incoming W a ∧ range f ⊆ boundary Y.smooth ∧
      ∀ i p, matchesAt (ambient Subtype.val) (charts Y.smooth)
        (fun z : HandleData.Sphere 2 => f (i,z)) p := by
  obtain ⟨d,md,bd⟩ := hw
  obtain ⟨r,_,hr⟩ := incoming_model A d bd sep
  let g : Fin 2 × HandleData.Sphere 2 → Model := fun p => (p.1,p.2,r p.1)
  have cg : Continuous g := continuous_fst.prodMk
    (continuous_snd.prodMk (continuous_of_discreteTopology.comp continuous_fst))
  have inj : Function.Injective g := fun _ _ e =>
    congrArg (fun p : Model => (p.1,p.2.1)) e
  have : CompactSpace (HandleData.Sphere 2) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1
  have eg := (cg.isClosedEmbedding inj).isEmbedding
  have mem (p) : d (g p) ∈ incoming W a := hr.symm ▸ mem_range_self p
  refine ⟨A.old ∘ d ∘ g,A.oldEmb.comp (d.isEmbedding.comp eg),?_,?_,?_⟩
  · rw [range_comp,hr]
    rfl
  · obtain ⟨U,_,_,m,b⟩ := untouched_neighborhood A
    rintro _ ⟨p,rfl⟩
    exact (b _ (m (mem p))).mpr (mem p)
  · intro i p k s f x _
    let v := fun y => (f y,r i)
    let w := fun y => d (i,v y)
    have h := incoming_plots A (mem (i,f x)) k s w x rfl
    refine Iff.trans ?_ ((md i _ k s v x rfl).trans h)
    exact ⟨fun t => ⟨t,univ,isOpen_univ,mem_univ _,fun _ => (r i).val,
      contDiffOn_const,Filter.Eventually.of_forall fun _ => rfl⟩,fun t => t.1⟩

theorem connected_attachment (A : Attachment W Y a) (hw : Annuli W 2)
    (sep : ¬ ∃ s, IsPreconnected s ∧ range a ⊆ s) : ConnectedSpace Y.X := by
  have := circle_preconnected
  have := disk_preconnected
  obtain ⟨d,_⟩ := hw
  let f (i : Fin 2) (x : HandleData.Sphere 2 × unitInterval) := A.old (d (i,x))
  have cf (i) : Continuous (f i) := A.oldEmb.continuous.comp
    (d.continuous.comp (continuous_const.prodMk continuous_id))
  have meet (i) : (range A.block ∩ range (f i)).Nonempty := by
    obtain ⟨z,hz⟩ := both_hit (a := a) d sep i
    refine ⟨A.old (a z),⟨wall z,((A.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩,
      (d.symm (a z)).2,?_⟩
    unfold f
    rw [← hz]
    exact congrArg A.old (d.apply_symm_apply _)
  have c := (isPreconnected_range A.blockEmb.continuous).union' (meet 0)
    (isPreconnected_range (cf 0))
  have c' := c.union' (show ((range A.block ∪ range (f 0)) ∩ range (f 1)).Nonempty by
    obtain ⟨x,h,k⟩ := meet 1
    exact ⟨x,Or.inl h,k⟩) (isPreconnected_range (cf 1))
  have cov : range A.block ∪ range (f 0) ∪ range (f 1) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := A.quotientMap.surjective y
    rcases x with x|p
    · obtain ⟨⟨i,z⟩,rfl⟩ := d.surjective x
      fin_cases i
      · exact Or.inl (Or.inr ⟨z,rfl⟩)
      · exact Or.inr ⟨z,rfl⟩
    · exact Or.inl (Or.inl ⟨p,rfl⟩)
  rw [cov] at c'
  obtain ⟨x,_⟩ := meet 0
  exact connectedSpace_iff_univ.mpr ⟨⟨x,mem_univ _⟩,c'⟩

end JointTopology.Bands.Pants

noncomputable section
namespace JointTopology.Bands.Pants
open Set Topology Metric
universe u v

/-- A punctured open planar neighborhood cannot be simply connected. -/
lemma puncture_plane (s : Set ℂ) (o : IsOpen s) (x : ℂ) (hx : x ∈ s) :
    ¬ IsSimplyConnected (s \ {x}) := by
  intro h
  obtain ⟨f,cf,hf⟩ := Complex.exists_continuousOn_pow_eq h (o.sdiff isClosed_singleton)
    (g := fun z => z - x) (continuous_id.sub continuous_const).continuousOn
    (by rintro ⟨_,⟨_,hn⟩,e⟩; exact hn (sub_eq_zero.mp e)) (by decide : (2:ℕ) ≠ 0)
  let g : ℂ → ℂ := fun z => z^2 + x
  have cg : Continuous g := by unfold g; fun_prop
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (o.preimage cg) 0 (by simpa [g] using hx)
  let S := Metric.sphere (0:ℂ) (r/2)
  have nz (z : ℂ) (hz : z ∈ S) : z ≠ 0 := by
    intro e
    rw [e] at hz
    simp [S] at hz
    linarith
  have map : MapsTo g S (s \ {x}) := by
    intro z hz
    refine ⟨sub (show z ∈ ball (0:ℂ) r from (Metric.mem_sphere.mp hz).trans_lt (by linarith)),?_⟩
    simpa [g] using nz z hz
  have rank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have conn : IsPreconnected S := isPreconnected_sphere rank _ _
  let q := fun z => f (g z) / z
  have cq : ContinuousOn q S := (cf.comp cg.continuousOn map).div continuous_id.continuousOn nz
  have m : MapsTo q S ({1,-1} : Set ℂ) := by
    intro z hz
    have eq : (q z)^2 = (1:ℂ)^2 := by
      unfold q
      rw [div_pow,hf (g z),one_pow]
      simp [g,nz z hz]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp eq
  let z : ℂ := r/2
  have hz : z ∈ S := by
    simp [S,z,Complex.norm_real,abs_of_pos hr]
  have hn : -z ∈ S := by simpa [S] using hz
  have eq := conn.constant_of_mapsTo (Set.finite_insert.mpr (Set.finite_singleton _)).isDiscrete
    cq m hz hn
  have neg : q (-z) = -q z := by simp [q,g,div_neg]
  rw [neg] at eq
  rcases (show q z = 1 ∨ q z = -1 from m hz) with e|e <;> rw [e] at eq <;> norm_num at eq

def PlaneAt {X : Type u} [TopologicalSpace X] (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source

lemma plane_chart {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {x} (h : x ∈ e.source) :
    PlaneAt (e x) ↔ PlaneAt x := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨e.trans f,h,hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨e.symm.trans f,e.map_source h,by simpa [e.left_inv h] using hf⟩

lemma plane_embedding {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (h : IsOpenEmbedding f) (x : X) : PlaneAt (f x) ↔ PlaneAt x := by
  have : Nonempty X := ⟨x⟩
  exact plane_chart (h.toOpenPartialHomeomorph f) (x := x) (mem_univ _)

lemma plane_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₜ ℂ) {s : Set E} (cs : Convex ℝ s) (ne : (interior s).Nonempty) (x : s) :
    PlaneAt x ↔ x.val ∈ interior s := by
  constructor
  · rintro ⟨c,hc⟩
    by_contra b
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp c.open_source x hc
    let V := ball x r
    have vx : x ∈ V := mem_ball_self hr
    have cl : x.val ∈ closure (interior s) := by
      rw [cs.closure_interior_eq_closure_of_nonempty_interior ne]
      exact subset_closure x.property
    obtain ⟨z,hz,iz⟩ := Metric.mem_closure_iff.mp cl r hr
    let B := ball x.val r
    have bz : z ∈ B := by rw [mem_ball,dist_comm]; exact iz
    have bz' : z ∈ (B ∩ s) \ {x.val} :=
      ⟨⟨bz,interior_subset hz⟩,fun h => b ((show z = x.val from h) ▸ hz)⟩
    have star : StarConvex ℝ z ((B ∩ s) \ {x.val}) := by
      intro y hy a d ha hd he
      refine ⟨(convex_ball _ _ |>.inter cs) bz'.1 hy.1 ha hd he,?_⟩
      rcases ha.eq_or_lt with h|h
      · have : d = 1 := by linarith
        simpa [← h,this] using hy.2
      · intro hxy
        apply b
        rw [← show a • z + d • y = x.val from hxy]
        exact cs.combo_interior_self_mem_interior hz hy.1.2 h hd he
    have sc : IsSimplyConnected (V \ {x}) := by
      rw [← IsEmbedding.subtypeVal.isSimplyConnected_image]
      have eq : Subtype.val '' (V \ {x}) = (B ∩ s) \ {x.val} := by
        ext y
        constructor
        · rintro ⟨w,⟨hw,hn⟩,rfl⟩
          exact ⟨⟨hw,w.property⟩,fun h => hn (Subtype.ext h)⟩
        · rintro ⟨⟨hy,ys⟩,hn⟩
          exact ⟨⟨y,ys⟩,⟨hy,fun h => hn (congrArg Subtype.val (show (⟨y,ys⟩ : s) = x from h))⟩,rfl⟩
      rw [eq]
      have := star.contractibleSpace ⟨z,bz'⟩
      unfold IsSimplyConnected
      infer_instance
    apply puncture_plane _ (c.isOpen_image_of_subset_source isOpen_ball sub) (c x)
      (mem_image_of_mem _ vx)
    have eq : c '' (V \ {x}) = c '' V \ {c x} := by
      ext y
      constructor
      · rintro ⟨w,⟨hw,hn⟩,rfl⟩
        exact ⟨⟨_,hw,rfl⟩,fun h => hn (c.injOn (sub hw) hc h)⟩
      · rintro ⟨⟨w,hw,rfl⟩,hn⟩
        exact ⟨w,⟨hw,fun h => hn (congrArg c (show w = x from h))⟩,rfl⟩
    exact (c.homeomorphOfImageSubsetSource (sdiff_subset.trans sub) eq).toHomotopyEquiv.simplyConnectedSpace_iff.mp sc
  · intro hx
    let V : Set s := Subtype.val ⁻¹' interior s
    let i : V → E := fun p => p.val.val
    have emb : IsEmbedding i := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have ri : range i = interior s := by
      ext y
      exact ⟨by rintro ⟨w,rfl⟩; exact w.property,fun h => ⟨⟨⟨y,interior_subset h⟩,h⟩,rfl⟩⟩
    have io : IsOpenEmbedding i := ⟨emb,by rw [ri]; exact isOpen_interior⟩
    have ov : IsOpen V := isOpen_interior.preimage continuous_subtype_val
    apply (plane_embedding ov.isOpenEmbedding_subtypeVal (⟨x,hx⟩ : V)).mpr
    apply (plane_embedding (e.isOpenEmbedding.comp io) (⟨x,hx⟩ : V)).mp
    exact ⟨OpenPartialHomeomorph.refl _,trivial⟩

open HandleData SmoothManifolds ModelData

def complexPlane : Plane ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.symm

lemma plane_body (W : Body.{u} 2) (x : W.X) : PlaneAt x ↔ x ∉ boundary W.smooth := by
  obtain ⟨c,hc,hx⟩ := W.smooth.smoothStructure.property.1.1 x
  have b := intrinsicBoundary_iff_chart W.smooth c hc x hx
  rw [← plane_chart c hx,b,mem_modelFace_iff_not_mem_interior,not_not]
  apply plane_convex (Homeomorph.finTwoArrow.trans complexPlane)
  · cases W.kind
    · exact convex_halfSpace_ge (LinearMap.proj (Fin.last 1) (R := ℝ)
        (φ := fun _ : Fin 2 => ℝ)).isLinear 0
    · exact convex_univ
  · cases W.kind
    · refine ⟨fun _ => 1,mem_interior_iff_mem_nhds.mpr ?_⟩
      exact Filter.mem_of_superset ((isOpen_lt continuous_const (continuous_apply (Fin.last 1))).mem_nhds
        (show (0:ℝ) < (fun _ : Fin 2 => (1:ℝ)) (Fin.last 1) from zero_lt_one)) (fun y h => show 0 ≤ y (Fin.last 1) from le_of_lt h)
    · exact ⟨0,by simp [ModelData.modelSet]⟩

def flatten : Plane ≃ₜ Plane where
  toFun p := (p.1 - p.2,max p.1 p.2)
  invFun p := (p.2 + min p.1 0,p.2 - max p.1 0)
  left_inv p := by
    ext <;> dsimp <;> simp only [max_def,min_def] <;> split_ifs <;> linarith
  right_inv p := by
    ext <;> dsimp <;> simp only [max_def,min_def] <;> split_ifs <;> linarith
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma plane_angle {r : ℝ} (p : angle r) : PlaneAt p ↔ 0 < max p.val.1 p.val.2 := by
  let H := (univ : Set ℝ) ×ˢ Ici (0:ℝ)
  let f : angle r → H := fun z => ⟨flatten z.val,trivial,le_max_iff.mpr z.property.2⟩
  have hf : IsOpenEmbedding f := by
    have emb := flatten.isEmbedding.comp (IsEmbedding.subtypeVal (p := fun x => x ∈ angle r))
    refine ⟨IsEmbedding.of_comp (emb.continuous.subtype_mk _) continuous_subtype_val emb,?_⟩
    have e : range f = Subtype.val ⁻¹' (flatten '' square r) := by
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨z.val,z.property.1,rfl⟩
      · rintro ⟨x,hx,e⟩
        have h : flatten x ∈ H := e.symm ▸ y.property
        exact ⟨⟨x,hx,le_max_iff.mp h.2⟩,Subtype.ext e⟩
    rw [e]
    apply IsOpen.preimage continuous_subtype_val
    exact flatten.isOpenMap _ ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const))
  have hi : interior H = (univ : Set ℝ) ×ˢ Ioi (0:ℝ) := by
    rw [show H = _ from rfl,interior_prod_eq,interior_univ,interior_Ici]
  rw [← plane_embedding hf,plane_convex complexPlane (convex_univ.prod (convex_Ici _))
    (by rw [hi]; exact ⟨(0,1),trivial,(zero_lt_one : (0:ℝ) < 1)⟩),hi]
  exact and_iff_right trivial

abbrev Ends := HandleData.Sphere 1

def line : V 1 ≃ₜ ℝ := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph

lemma ends_finite : Finite Ends := by
  let f : Ends → ({-1,1} : Set ℝ) := fun x => ⟨x.val 0,by
    have e : x.val = EuclideanSpace.single 0 (x.val 0) := by
      ext i
      rw [Subsingleton.elim i 0]
      simp
    have h := x.property
    rw [e] at h
    have he : |x.val 0| = 1 := by simpa [Real.norm_eq_abs] using h
    exact ((abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he).symm⟩
  apply Finite.of_injective f
  intro x y e
  ext i
  rw [Subsingleton.elim i 0]
  exact congrArg Subtype.val e

local instance : DiscreteTopology Ends := by
  have := ends_finite
  infer_instance

lemma slice {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [DiscreteTopology Z]
    (z : Z) : IsOpenEmbedding (Prod.mk z : X → Z × X) := by
  refine ⟨isEmbedding_prodMkRight z,?_⟩
  rw [show range (Prod.mk z : X → Z × X) = Prod.fst ⁻¹' {z} by
    ext p
    exact ⟨by rintro ⟨_,rfl⟩; rfl,fun h => ⟨p.2,Prod.ext (Eq.symm h) rfl⟩⟩]
  exact (isOpen_discrete _).preimage continuous_fst

lemma plane_handle (p : Handle 1 1) :
    PlaneAt p ↔ ‖p.1.val‖ < 1 ∧ ‖p.2.val‖ < 1 := by
  let D := {x : V 1 | ‖x‖ ≤ 1}
  have c : Convex ℝ D := by simpa [Metric.closedBall] using! convex_closedBall (0 : V 1) 1
  have hi : interior D = {x : V 1 | ‖x‖ < 1} := by
    simpa [Metric.closedBall,Metric.ball] using! interior_closedBall (0 : V 1) (by norm_num : (0:ℝ) ≠ 1).symm
  have n : (interior (D ×ˢ D)).Nonempty := by
    rw [interior_prod_eq,hi]
    exact ⟨(0,0),by simp⟩
  have h := plane_convex ((line.prodCongr line).trans complexPlane) (c.prod c) n
    ((Homeomorph.Set.prod D D).symm p)
  rw [interior_prod_eq,hi,plane_embedding (Homeomorph.Set.prod D D).symm.isOpenEmbedding] at h
  exact h

lemma plane_band {U : Set (Wall 1 1)} {r : ℝ} (o : IsOpen U)
    (sub : U ⊆ {p | ‖p.2.val‖ < 1}) (p : Band U r) : PlaneAt p := by
  let i : Band U r → Wall 1 1 × ℝ := Prod.map Subtype.val Subtype.val
  have hi : IsOpenEmbedding i := o.isOpenEmbedding_subtypeVal.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  let j : Disk 1 × ℝ → Wall 1 1 × ℝ := Prod.map (Prod.mk p.1.val.1) id
  have hj : IsOpenEmbedding j := (slice _).prodMap .id
  apply (plane_embedding hi p).mp
  apply (plane_embedding hj (p.1.val.2,p.2.val)).mpr
  let V := {x : Disk 1 | ‖x.val‖ < 1}
  have ov : IsOpen V := isOpen_lt continuous_subtype_val.norm continuous_const
  let q : V × ℝ := (⟨p.1.val.2,sub p.1.property⟩,p.2.val)
  apply (plane_embedding (ov.isOpenEmbedding_subtypeVal.prodMap .id) q).mpr
  let f : V → HandleData.V 1 := fun x => x.val.val
  have ef : IsOpenEmbedding f := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
    have e : range f = {x : HandleData.V 1 | ‖x‖ < 1} := by
      ext x
      exact ⟨by rintro ⟨z,rfl⟩; exact z.property,fun h => ⟨⟨⟨x,le_of_lt h⟩,h⟩,rfl⟩⟩
    rw [e]
    exact isOpen_lt continuous_norm continuous_const
  apply (plane_embedding (complexPlane.isOpenEmbedding.comp
    ((line.isOpenEmbedding.comp ef).prodMap .id)) q).mp
  exact ⟨OpenPartialHomeomorph.refl _,trivial⟩

variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X}

def corner (A : Attachment W Y a) (z : Rim 1 1) (p : angle A.rounding.radius) :=
  A.rounding.chart (z,A.rounding.change p)

lemma corner_open (A : Attachment W Y a) (z : Rim 1 1) :
    IsOpenEmbedding (corner A z) :=
  A.rounding.product.1.comp ((slice z).comp A.rounding.change.isOpenEmbedding)

lemma corner_boundary (A : Attachment W Y a) (z : Rim 1 1) (p : angle A.rounding.radius) :
    corner A z p ∈ boundary Y.smooth ↔ max p.val.1 p.val.2 ≤ 0 := by
  rw [← not_lt,← plane_angle,← plane_embedding (corner_open A z),plane_body,not_not]

lemma wall_iff (p : Handle 1 1) : p ∈ range wall ↔ ‖p.1.val‖ = 1 :=
  ⟨by rintro ⟨z,rfl⟩; exact z.1.property,fun h => ⟨(⟨p.1.val,h⟩,p.2),rfl⟩⟩

lemma block_old (A : Attachment W Y a) (p : Handle 1 1) :
    A.block p ∈ range A.old ↔ p ∈ range wall := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨z,_,hz⟩ := (A.meet _ _).mp hx
    exact ⟨z,hz⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(A.meet _ _).mpr ⟨z,rfl,rfl⟩⟩

lemma block_open (A : Attachment W Y a) (U : Set (Handle 1 1)) (o : IsOpen U)
    (h : Disjoint U (range wall)) : IsOpen (A.block '' U) := by
  apply A.quotientMap.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen (A.old ⁻¹' (A.block '' U))
    have e : A.old ⁻¹' (A.block '' U) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨p,hp,he⟩
      exact disjoint_left.mp h hp ((block_old A p).mp ⟨_,he.symm⟩)
    rw [e]
    exact isOpen_empty
  · change IsOpen (A.block ⁻¹' (A.block '' U))
    rwa [preimage_image_eq _ A.blockEmb.injective]

lemma block_free (A : Attachment W Y a) (p : Handle 1 1) (hp : p ∉ range wall) :
    A.block p ∈ boundary Y.smooth ↔ ‖p.2.val‖ = 1 := by
  let U := (range (@wall 1 1))ᶜ
  have o : IsOpen U := by
    rw [show U = {p : Handle 1 1 | ‖p.1.val‖ ≠ 1} by ext; exact not_congr (wall_iff _)]
    exact isOpen_ne_fun (continuous_subtype_val.comp continuous_fst).norm continuous_const
  have h : IsOpenEmbedding (A.block ∘ (Subtype.val : U → _)) :=
    ⟨A.blockEmb.comp IsEmbedding.subtypeVal,by
      rw [range_comp,Subtype.range_val]
      exact block_open A U o disjoint_compl_left⟩
  have e := (plane_embedding h ⟨p,hp⟩).trans (plane_embedding o.isOpenEmbedding_subtypeVal ⟨p,hp⟩).symm
  change PlaneAt (A.block p) ↔ PlaneAt p at e
  rw [plane_body,plane_handle,and_iff_right (lt_of_le_of_ne p.1.property (mt (wall_iff p).mpr hp))] at e
  exact not_iff_not.mp (e.trans (lt_iff_le_and_ne.trans (and_iff_right p.2.property)))

lemma wall_no_old_neighborhood (A : Attachment W Y a) (p : Handle 1 1)
    (U : Set Y.X) (o : IsOpen U) (m : A.block p ∈ U) (s : U ⊆ range A.old) : False := by
  let f : Disk 1 → Y.X := fun x => A.block (x,p.2)
  have cf : Continuous f := A.blockEmb.continuous.comp (continuous_id.prodMk continuous_const)
  let T := {x : Disk 1 | ‖x.val‖ < 1}
  have cl : p.1 ∈ closure T := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,mem_preimage]
    have e : Subtype.val '' T = ball (0 : V 1) 1 := by
      ext x
      rw [mem_ball,dist_zero_right]
      exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun h => ⟨⟨x,h.le⟩,h,rfl⟩⟩
    rw [e,closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right]
    exact p.1.property
  obtain ⟨x,hx,ht⟩ := mem_closure_iff.mp cl _ (o.preimage cf) m
  exact (show ‖x.val‖ < 1 from ht).ne ((wall_iff (x,p.2)).mp ((block_old A _).mp (s hx)))

lemma corner_block (A : Attachment W Y a) (z : Rim 1 1) (p : angle A.rounding.radius)
    (w : Handle 1 1) (e : corner A z p = A.block w) : 0 ≤ p.val.2 := by
  by_contra! hn
  let U := {q : angle A.rounding.radius | q.val.2 < 0}
  have o : IsOpen U := isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
  apply wall_no_old_neighborhood A w _ ((corner_open A z).isOpenMap U o) ⟨p,hn,e⟩
  rintro _ ⟨q,hq,rfl⟩
  have h := q.property.2.resolve_right (not_le.mpr hq)
  exact ⟨_,A.rounding.oldChart (z,⟨q.val,q.property.1,h⟩)⟩

lemma block_boundary (A : Attachment W Y a) (p : Handle 1 1) :
    A.block p ∈ boundary Y.smooth ↔ ‖p.2.val‖ = 1 := by
  by_cases hp : p ∈ range wall
  · obtain ⟨z,rfl⟩ := hp
    let R := A.rounding
    have eq := (A.meet _ _).mpr ⟨z,rfl,rfl⟩
    constructor
    · intro hb
      by_cases hz : A.old (a z) ∈ R.zone
      · obtain ⟨⟨i,d⟩,_,e⟩ := hz
        let q := R.change.symm d
        have ce : corner A i q = A.block (wall z) := by
          unfold corner q
          rw [R.change.apply_symm_apply]
          exact e.trans eq
        have le := le_max_right q.val.1 q.val.2
        have b := (corner_boundary A i q).mp (ce.symm ▸ hb)
        have h := corner_block A i q _ ce
        let t : quadrant R.radius := ⟨q.val,q.property.1,(le_max_left _ _).trans b,h⟩
        have w : R.right (i,t) = wall z := A.blockEmb.injective ((R.blockChart (i,t)).trans ce)
        rw [← w]
        exact (R.rightFree _).mpr (le_antisymm (le.trans b) h)
      · obtain ⟨U,r,o,m,hr,sub,j,l,g,oj,_,_,base,join⟩ := A.glue z hz
        let u : U := ⟨z,m⟩
        let t : Ioo (-r) r := ⟨0,neg_lt_zero.mpr hr,hr⟩
        let v : U × Ico (0:ℝ) r := (u,⟨0,le_rfl,hr⟩)
        have e : j (u,t) = A.block (wall z) :=
          (join v t rfl).1.trans ((congrArg A.old (base v rfl).1).trans eq)
        exact ((plane_body Y _).mp ((plane_embedding oj.1 _).mpr (plane_band o sub (u,t)))
          (e.symm ▸ hb)).elim
    · intro hz
      let i : Rim 1 1 := (z.1,⟨z.2.val,hz⟩)
      have hr := R.pos.trans R.small
      let t : quadrant R.radius := ⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩
      have w : R.right (i,t) = wall z := R.center (i,t) rfl
      rw [← w,R.blockChart]
      exact (corner_boundary A i ⟨t.val,t.property.1,Or.inr t.property.2.2⟩).mpr (max_le le_rfl le_rfl)
  · exact block_free A p hp
abbrev Ring2 := HandleData.Sphere 2
lemma norm_line (p : V 1) : ‖p‖ = |line p| := by
  have h : p = EuclideanSpace.single 0 (p 0) := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  change ‖p‖ = |p 0|
  conv => lhs; rw [h]
  simp [Real.norm_eq_abs]

lemma projection (x : Ring2) :
    ∃ e : OpenPartialHomeomorph Ring2 ℝ, e.source = {x}ᶜ ∧ e.target = univ := by
  let S := Metric.sphere (0 : V 2) 1
  let h : Ring2 ≃ₜ S := Homeomorph.setCongr (by ext z; change ‖z‖ = 1 ↔ dist z 0 = 1; rw [dist_zero_right])
  have : Fact (Module.finrank ℝ (V 2) = 1 + 1) := ⟨by simp [V]⟩
  let e := stereographic' 1 (h x)
  have he : e.source = {h x}ᶜ := stereographic'_source _
  have ht : e.target = univ := stereographic'_target _
  refine ⟨h.toOpenPartialHomeomorph.trans (e.trans line.toOpenPartialHomeomorph),?_,?_⟩
  · ext z
    simp [he]
  · simp [ht]

lemma outside_arc (f : Disk 1 → Ring2) (ef : IsEmbedding f) :
    ∃ x, x ∉ range f := by
  by_contra! h
  let m : Disk 1 := ⟨0,by simp⟩
  obtain ⟨e,he,ht⟩ := projection (f m)
  have c : IsPreconnected ({f m}ᶜ : Set Ring2) := by
    rw [← he,← e.symm_target,← e.symm.image_source_eq_target]
    exact (show IsPreconnected e.symm.source by rw [e.symm_source,ht]; exact isPreconnected_univ).image
      _ e.symm.continuousOn
  have k : IsPreconnected ({m}ᶜ : Set (Disk 1)) := by
    rw [← ef.isInducing.isPreconnected_image]
    convert c using 1
    ext y
    obtain ⟨z,rfl⟩ := h y
    simp [ef.injective.eq_iff]
  let a : Disk 1 := ⟨EuclideanSpace.single 0 (-1:ℝ),by simp⟩
  let b : Disk 1 := ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
  have ha : line a.val = -1 := by change a.val 0 = -1; simp [a]
  have hb : line b.val = 1 := by change b.val 0 = 1; simp [b]
  have hm : line m.val = 0 := by change m.val 0 = 0; simp [m]
  have ma : a ∈ ({m}ᶜ : Set (Disk 1)) := by
    intro e
    rw [show a = m from e,hm] at ha
    norm_num at ha
  have mb : b ∈ ({m}ᶜ : Set (Disk 1)) := by
    intro e
    rw [show b = m from e,hm] at hb
    norm_num at hb
  obtain ⟨z,hz,eq⟩ := k.intermediate_value ma mb
    (line.continuous.comp continuous_subtype_val).continuousOn
    (show (0:ℝ) ∈ Icc (line a.val) (line b.val) by rw [ha,hb]; norm_num)
  exact hz (Subtype.ext (line.injective (eq.trans hm.symm)))

lemma projection_tail (x : Ring2) (e : OpenPartialHomeomorph Ring2 ℝ)
    (he : e.source = {x}ᶜ) (ht : e.target = univ)
    (s : Set ℝ) (c : IsPreconnected s) (cl : IsClosed s) (nc : ¬ IsCompact s) :
    IsPreconnected (insert x (e.symm '' s)) := by
  have : CompactSpace Ring2 := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1
  have sub : s ⊆ e.target := by rw [ht]; exact subset_univ _
  apply (c.image e.symm (e.symm.continuousOn.mono sub)).subset_closure (subset_insert _ _)
  refine insert_subset ?_ subset_closure
  by_contra hn
  have k : closure (e.symm '' s) ⊆ e.source := by
    rw [he]
    rintro y hy (rfl : y = x)
    exact hn hy
  apply nc
  apply IsCompact.of_isClosed_subset (isClosed_closure.isCompact.image_of_continuousOn
    (e.continuousOn.mono k)) cl
  intro y hy
  exact ⟨_,subset_closure (mem_image_of_mem _ hy),e.right_inv (sub hy)⟩

def arcInterior (f : Disk 1 → Ring2) := f '' {p | ‖p.val‖ < 1}

lemma arc_interval (f : Disk 1 → Ring2) (ef : IsEmbedding f) (x : Ring2)
    (hx : x ∉ range f) (e : OpenPartialHomeomorph Ring2 ℝ) (he : e.source = {x}ᶜ) :
    ∃ a b : ℝ, e '' arcInterior f = Ioo a b := by
  let v : ℝ → Disk 1 := fun t => ⟨line.symm (max (-1) (min 1 t)),by
    rw [norm_line,line.apply_symm_apply,abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩
  have cv : Continuous v :=
    (line.symm.continuous.comp (continuous_const.max (continuous_const.min continuous_id))).subtype_mk _
  have hv (t : ℝ) (h : t ∈ Icc (-1:ℝ) 1) : line (v t).val = t := by
    simp [v,min_eq_right h.2,max_eq_right h.1]
  have es (p : Disk 1) : f p ∈ e.source := by
    rw [he]
    exact fun h => hx ⟨p,h⟩
  let g := e ∘ f ∘ v
  have cg : ContinuousOn g (Icc (-1:ℝ) 1) :=
    e.continuousOn.comp (ef.continuous.comp cv).continuousOn fun _ _ => es _
  have ig : InjOn g (Icc (-1:ℝ) 1) := by
    intro s hs t ht h
    have q : v s = v t := ef.injective (e.injOn (es _) (es _) h)
    rw [← hv _ hs,← hv _ ht,q]
  have im : e '' arcInterior f = g '' Ioo (-1:ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      have h := abs_lt.mp ((norm_line p.val) ▸ (show ‖p.val‖ < 1 from hp) : |line p.val| < 1)
      have eq : v (line p.val) = p := Subtype.ext (line.injective (hv _ ⟨h.1.le,h.2.le⟩))
      exact ⟨_,h,by simp [g,eq]⟩
    · rintro ⟨t,ht,rfl⟩
      refine ⟨_,⟨v t,?_,rfl⟩,rfl⟩
      change ‖(v t).val‖ < 1
      rw [norm_line,hv _ ⟨ht.1.le,ht.2.le⟩]
      exact abs_lt.mpr ht
  have h : (-1:ℝ) ≤ 1 := by norm_num
  rcases cg.strictMonoOn_of_injOn_Icc' h ig with m|m
  · exact ⟨_,_,im.trans (cg.image_Ioo_of_strictMonoOn h m)⟩
  · exact ⟨_,_,im.trans (cg.image_Ioo_of_strictAntiOn h m)⟩

lemma gap_connected (f : Disk 1 → Ring2) (ef : IsEmbedding f) :
    IsPreconnected (arcInterior f)ᶜ := by
  obtain ⟨x,hx⟩ := outside_arc f ef
  obtain ⟨e,he,ht⟩ := projection x
  obtain ⟨a,b,ab⟩ := arc_interval f ef x hx e he
  have l := projection_tail x e he ht (Iic a) isPreconnected_Iic isClosed_Iic
    (fun k => not_bddBelow_Iic a k.bddBelow)
  have r := projection_tail x e he ht (Ici b) isPreconnected_Ici isClosed_Ici
    (fun k => not_bddAbove_Ici b k.bddAbove)
  have eq : (arcInterior f)ᶜ = insert x (e.symm '' Iic a) ∪ insert x (e.symm '' Ici b) := by
    rw [insert_union,union_insert,insert_idem,← image_union, show Iic a ∪ Ici b = (Ioo a b)ᶜ by ext; simp; grind,← ab]
    have sub : arcInterior f ⊆ e.source := by
      rw [he]
      rintro _ ⟨p,_,rfl⟩ h
      exact hx ⟨p,h⟩
    ext y
    constructor
    · intro hy
      by_cases h : y = x
      · exact Or.inl h
      have m : y ∈ e.source := he.symm ▸ h
      refine Or.inr ⟨e y,?_,e.left_inv m⟩
      rintro ⟨z,hz,hzy⟩
      exact hy ((e.injOn (sub hz) m hzy) ▸ hz)
    · rintro (h|⟨z,hz,rfl⟩) hy
      · exact (he ▸ sub hy : y ∈ ({x}ᶜ : Set Ring2)) h
      · exact hz ⟨_,hy,e.right_inv (ht.symm ▸ mem_univ z)⟩
  rw [eq]
  exact l.union x (mem_insert _ _) (mem_insert _ _) r
end JointTopology.Bands.Pants

noncomputable section
namespace JointTopology.Bands.Pants
open HandleData GlueData Cap Set SmoothManifolds Topology
universe u
variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X}

structure Arcs (W : Body.{u} 2) (a : Wall 1 1 → W.X) where
  coords : Model ≃ₜ W.X
  level : Fin 2 → unitInterval
  extreme : ∀ i, level i = 0 ∨ level i = 1
  boundary_test : ∀ i p, coords (i,p) ∈ boundary W.smooth ↔ p.2 = 0 ∨ p.2 = 1
  foot : Fin 2 → Ends
  onto : Function.Surjective foot
  side : Fin 2 → Ring2 → W.X
  side_eq : ∀ i u, side i u = coords (i,u,level i)
  arc : Fin 2 → Disk 1 → Ring2
  cont : ∀ i, Continuous (side i)
  embed : ∀ i, IsEmbedding (arc i)
  distinct : ∀ i j x y, side i x = side j y → i = j ∧ x = y
  attaches : ∀ i t, side i (arc i t) = a (foot i,t)
  valid : ∀ i t, side i t ∈ boundary W.smooth \ incoming W a
  covers : ∀ x ∈ boundary W.smooth \ incoming W a, ∃ i t, side i t = x

lemma ends_cover (g : Fin 2 → Ends) (h : g 0 ≠ g 1) : Function.Surjective g := by
  have two (x : Ends) : line x.val = 1 ∨ line x.val = -1 :=
    (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ((norm_line x.val).symm.trans x.property)
  have inj (x y : Ends) (e : line x.val = line y.val) : x = y := Subtype.ext (line.injective e)
  intro x
  have hn := mt (inj _ _) h
  rcases two x with e|e <;> rcases two (g 0) with e0|e0 <;>
    rcases two (g 1) with e1|e1 <;> first
      | exact ⟨0,inj _ _ (e0.trans e.symm)⟩
      | exact ⟨1,inj _ _ (e1.trans e.symm)⟩
      | exact (hn (e0.trans e1.symm)).elim

lemma arcs_exist (A : Attachment W Y a) (hw : Annuli W 2)
    (sep : ¬ ∃ s, IsPreconnected s ∧ range a ⊆ s) : Nonempty (Arcs W a) := by
  obtain ⟨d,_,bd⟩ := hw
  obtain ⟨t,ht,ft⟩ := feet_labels A d bd sep
  choose z hz using both_hit (a := a) d sep
  let g := fun i => (z i).1
  have ca := A.foot.2.2.1.continuous
  have := disk_preconnected
  have label (i : Fin 2) (v : Disk 1) : (d.symm (a (g i,v))).1 = i := by
    let f := fun w : Disk 1 => (d.symm (a (g i,w))).1
    have cf : Continuous f := continuous_fst.comp (d.symm.continuous.comp
      (ca.comp (continuous_const.prodMk continuous_id)))
    exact (disk_preconnected.constant cf (x := v) (y := (z i).2)).trans (hz i)
  have onto : Function.Surjective g := by
    apply ends_cover
    intro e
    have h := label 0 (z 1).2
    rw [e,label] at h
    exact one_ne_zero h
  let b := fun (i : Fin 2) (u : Ring2) => d (i,u,t i)
  let f := fun i (v : Disk 1) => (d.symm (a (g i,v))).2.1
  have att (i v) : b i (f i v) = a (g i,v) := by
    have h := ft (g i,v)
    rw [label] at h
    apply d.symm.injective
    unfold b
    rw [d.symm_apply_apply]
    exact Prod.ext (label i v).symm (Prod.ext rfl h.symm)
  have cb (i) : Continuous (b i) := d.continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have bf (i) : IsEmbedding (f i) := by
    have cf : Continuous (f i) := continuous_fst.comp (continuous_snd.comp
      (d.symm.continuous.comp (ca.comp (continuous_const.prodMk continuous_id))))
    apply IsEmbedding.of_comp cf (cb i)
    rw [show b i ∘ f i = a ∘ Prod.mk (g i) from funext (att i)]
    exact A.foot.2.2.1.comp (isEmbedding_prodMkRight _)
  refine ⟨d,t,ht,bd,g,onto,b,fun _ _ => rfl,f,cb,bf,?_,att,?_,?_⟩
  · intro i j u v h
    have e := d.injective h
    exact ⟨congrArg Prod.fst e,congrArg (fun p : Model => p.2.1) e⟩
  · intro i u
    have mem (v) : b i v ∈ boundary W.smooth := (bd _ _).mpr (ht i)
    refine ⟨mem _,fun h => h.2 ⟨range (b i),?_,?_,mem_range_self _,?_⟩⟩
    · have := circle_preconnected
      exact isPreconnected_range (cb i)
    · rintro _ ⟨v,rfl⟩
      exact mem v
    · exact ⟨_,⟨_,att i (z i).2⟩,mem_range_self _⟩
  · rintro x ⟨hx,hn⟩
    obtain ⟨s,c,m,h,y,hy,w,rfl⟩ := by_contra fun h => hn ⟨hx,h⟩
    obtain ⟨e,r⟩ := label_constant d bd c m h hy
    refine ⟨(d.symm x).1,(d.symm x).2.1,?_⟩
    unfold b
    rw [← show (d.symm x).2.2 = t (d.symm x).1 from r.trans ((ft w).trans (congrArg t e.symm))]
    exact d.apply_symm_apply _

lemma old_boundary (A : Attachment W Y a) (x : W.X) (hx : x ∉ range a) :
    A.old x ∈ boundary Y.smooth ↔ x ∈ boundary W.smooth := by
  have := ends_finite
  have : CompactSpace (Disk 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 1) 1
  have := W.smooth.topologicalManifold.hausdorff
  let U := (range a)ᶜ
  have o : IsOpen U := (isCompact_range A.foot.2.2.1.continuous).isClosed.isOpen_compl
  have h : IsOpenEmbedding (A.old ∘ (Subtype.val : U → _)) :=
    ⟨A.oldEmb.comp IsEmbedding.subtypeVal,by
      rw [range_comp,Subtype.range_val]
      exact old_open A U o disjoint_compl_left⟩
  have e := (plane_embedding h ⟨x,hx⟩).trans (plane_embedding o.isOpenEmbedding_subtypeVal ⟨x,hx⟩).symm
  change PlaneAt (A.old x) ↔ PlaneAt x at e
  rw [plane_body,plane_body] at e
  exact not_iff_not.mp e

namespace Arcs
variable (A : Attachment W Y a) (B : Arcs W a)

def gap (i : Fin 2) : Set Y.X :=
  (A.old ∘ B.side i) '' (arcInterior (B.arc i))ᶜ

def edge (j : Fin 2) : Set Y.X :=
  range (fun x : Disk 1 => A.block (x,⟨(B.foot j).val,(B.foot j).property.le⟩))

lemma gap_conn (i) : IsPreconnected (gap A B i) :=
  (gap_connected _ (B.embed i)).image _ (A.oldEmb.continuous.comp (B.cont i)).continuousOn

lemma edge_conn (j) : IsPreconnected (edge A B j) := by
  have := disk_preconnected
  exact isPreconnected_range (A.blockEmb.continuous.comp (continuous_id.prodMk continuous_const))

lemma meets (i j) : (gap A B i ∩ edge A B j).Nonempty := by
  let t : Disk 1 := ⟨(B.foot j).val,(B.foot j).property.le⟩
  have h : B.arc i t ∉ arcInterior (B.arc i) := by
    rintro ⟨v,hv,e⟩
    have eq := (B.embed i).injective e
    subst v
    exact (show ‖t.val‖ < 1 from hv).ne (B.foot j).property
  refine ⟨A.old (a (B.foot i,t)),⟨_,h,congrArg A.old (B.attaches i t)⟩,?_⟩
  exact ⟨_,((A.meet _ (wall (B.foot i,t))).mpr ⟨_,rfl,rfl⟩).symm⟩

lemma gap_subset (i) : gap A B i ⊆ boundary Y.smooth \ A.old '' incoming W a := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨b,n⟩ := B.valid i v
  refine ⟨?_,fun ⟨x,hx,e⟩ => n (A.oldEmb.injective e ▸ hx)⟩
  change A.old (B.side i v) ∈ boundary Y.smooth
  by_cases h : B.side i v ∈ range a
  · obtain ⟨⟨w,t⟩,h⟩ := h
    obtain ⟨j,rfl⟩ := B.onto w
    obtain ⟨rfl,eq⟩ := B.distinct _ _ _ _ ((B.attaches j t).trans h)
    rw [← h,(A.meet _ (wall (B.foot j,t))).mpr ⟨_,rfl,rfl⟩,block_boundary]
    exact le_antisymm t.property (le_of_not_gt fun ht => hv ⟨t,ht,eq⟩)
  · exact (old_boundary A _ h).mpr b

lemma edge_subset (j) : edge A B j ⊆ boundary Y.smooth \ A.old '' incoming W a := by
  rintro _ ⟨p,rfl⟩
  refine ⟨(block_boundary A _).mpr (B.foot j).property,?_⟩
  rintro ⟨x,hx,e⟩
  obtain ⟨z,h,_⟩ := (A.meet _ _).mp e
  exact incoming_misses hx ⟨z,h⟩

lemma covers_outgoing : boundary Y.smooth \ A.old '' incoming W a =
    (gap A B 0 ∪ edge A B 0) ∪ (gap A B 1 ∪ edge A B 1) := by
  refine Subset.antisymm ?_ (union_subset (union_subset (gap_subset A B 0) (edge_subset A B 0))
    (union_subset (gap_subset A B 1) (edge_subset A B 1)))
  rintro y hy
  have inEdge (p : Handle 1 1) (hp : A.block p = y) : ∃ j, y ∈ edge A B j := by
    have h := (block_boundary A p).mp (hp.symm ▸ hy.1)
    obtain ⟨j,e⟩ := B.onto ⟨p.2.val,h⟩
    refine ⟨j,p.1,?_⟩
    exact (congrArg (fun z : Ends => A.block (p.1,⟨z.val,z.property.le⟩)) e).trans hp
  suffices ∃ i, y ∈ gap A B i ∪ edge A B i by
    obtain ⟨i,h⟩ := this
    fin_cases i
    · exact Or.inl h
    · exact Or.inr h
  by_cases h : y ∈ range A.block
  · obtain ⟨p,hp⟩ := h
    obtain ⟨j,hj⟩ := inEdge p hp
    exact ⟨j,Or.inr hj⟩
  obtain ⟨p,e⟩ := A.quotientMap.surjective y
  rcases p with x|q
  · change A.old x = y at e
    have ha : x ∉ range a := by
      rintro ⟨z,rfl⟩
      exact h ⟨_,((A.meet _ _).mpr ⟨z,rfl,rfl⟩).symm.trans e⟩
    have hx := (old_boundary A _ ha).mp (e.symm ▸ hy.1)
    obtain ⟨i,v,rfl⟩ := B.covers x ⟨hx,fun n => hy.2 ⟨x,n,e⟩⟩
    refine ⟨i,Or.inl ⟨v,?_,e⟩⟩
    rintro ⟨t,_,rfl⟩
    exact ha ⟨_,(B.attaches i t).symm⟩
  · exact (h ⟨q,e⟩).elim

end Arcs

theorem outgoing_connected (A : Attachment W Y a) (hw : Annuli W 2)
    (sep : ¬ ∃ s, IsPreconnected s ∧ range a ⊆ s) : IsConnected (outgoing A) := by
  obtain ⟨B⟩ := arcs_exist A hw sep
  have conn (i) := (Arcs.gap_conn A B i).union' (Arcs.meets A B i i) (Arcs.edge_conn A B i)
  obtain ⟨p,hp,kp⟩ := Arcs.meets A B 0 1
  have eq : Subtype.val '' outgoing A = boundary Y.smooth \ A.old '' incoming W a := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · exact fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩
  rw [Arcs.covers_outgoing A B] at eq
  constructor
  · apply (image_nonempty (f := (Subtype.val : boundary Y.smooth → Y.X))).mp
    rw [eq]
    exact ⟨p,Or.inl (Or.inl hp)⟩
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [eq]
    exact (conn 0).union p (Or.inl hp) (Or.inr kp) (conn 1)

theorem pants_gluing (A : Attachment W Y a) (hw : Annuli W 2)
    (sep : ¬ ∃ s, IsPreconnected s ∧ range a ⊆ s) :
    ∃ (D : Input.{u} 1) (e : Y.X ≃ₜ D.M.X),
      IsDiffeomorphism Y.smooth D.M.smooth e ∧
      range D.F.map = boundary D.M.smooth \ e '' (A.old '' incoming W a) ∧
      Disks D.N 1 ∧ range D.G.map = boundary D.N.smooth ∧
      ∃ (Z : Space D) (k : ModelKind) (S : Manifold 2 k Z.Y),
        IsSmoothEmbedding D.M.smooth S Z.i ∧ IsSmoothEmbedding D.N.smooth S Z.j ∧
        openProduct (pair (charts D.A.smooth) (ambient Subtype.val)) (charts S) Z.seam ∧
        boundary S = Z.i '' (boundary D.M.smooth \ range D.F.map) ∧
        boundary S = Z.i '' (e '' (A.old '' incoming W a)) :=
  fillOutgoing A hw (outgoing_connected A hw sep)

end JointTopology.Bands.Pants

noncomputable section
namespace JointTopology.Bands.Pants
open HandleData Set Topology Cap.Polar

lemma extend_increasing (h : ℝ → ℝ) (c : Continuous h)
    (m : StrictMonoOn h (Icc (-1:ℝ) 1)) :
    ∃ e : ℝ ≃ₜ ℝ, ∀ t ∈ Icc (-1:ℝ) 1, e t = h t := by
  let p (t : ℝ) := max (-1) (min 1 t)
  let f (t : ℝ) := h (p t) + (t - p t)
  have hp t : p t ∈ Icc (-1:ℝ) 1 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have cf : Continuous f := by unfold f p; fun_prop
  have sm : StrictMono f := by
    intro x y hxy
    have e : p x ≤ p y := max_le_max le_rfl (min_le_min le_rfl hxy.le)
    unfold f
    rcases e.eq_or_lt with he|he
    · rw [he]
      exact add_lt_add_right (sub_lt_sub_right hxy _) _
    apply add_lt_add_of_lt_of_le (m (hp x) (hp y) he)
    unfold p
    simp only [min_def,max_def]
    split_ifs <;> linarith
  have sur : Function.Surjective f := by
    intro y
    let a := min (-1) (y - h (-1) - 1)
    let b := max 1 (y - h 1 + 1)
    have la : a ≤ -1 := min_le_left _ _
    have lb : 1 ≤ b := le_max_left _ _
    have ha : p a = -1 := max_eq_left ((min_le_right _ _).trans la)
    have hb : p b = 1 := by unfold p; rw [min_eq_left lb,max_eq_right (by norm_num)]
    have low : f a ≤ y := by
      unfold f
      rw [ha]
      linarith [show a ≤ y - h (-1) - 1 from min_le_right _ _]
    have high : y ≤ f b := by
      unfold f
      rw [hb]
      linarith [show y - h 1 + 1 ≤ b from le_max_right _ _]
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc (show a ≤ b by linarith) cf.continuousOn ⟨low,high⟩
    exact ⟨_,hz⟩
  refine ⟨(sm.orderIsoOfSurjective _ sur).toHomeomorph,?_⟩
  intro t ht
  change f t = h t
  simp [f,p,min_eq_right ht.2,max_eq_right ht.1]

lemma extend_interval (h : ℝ → ℝ) (c : Continuous h) (i : InjOn h (Icc (-1:ℝ) 1)) :
    ∃ e : ℝ ≃ₜ ℝ, ∀ t ∈ Icc (-1:ℝ) 1, e t = h t := by
  rcases c.continuousOn.strictMonoOn_of_injOn_Icc' (by norm_num : (-1:ℝ) ≤ 1) i with m|m
  · exact extend_increasing h c m
  obtain ⟨e,he⟩ := extend_increasing (-h) c.neg (fun x hx y hy lt => neg_lt_neg (m hx hy lt))
  exact ⟨e.trans (Homeomorph.neg ℝ),fun t ht => by simp [he t ht]⟩

lemma extended_arc (f : Disk 1 → Ring2) (ef : IsEmbedding f) :
    ∃ e : OnePoint ℝ ≃ₜ Ring2, ∀ p : Disk 1, e (line p.val) = f p := by
  have : CompactSpace Ring2 := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1
  obtain ⟨x,hx⟩ := outside_arc f ef
  obtain ⟨e,he,ht⟩ := projection x
  let v : ℝ → Disk 1 := fun t => ⟨line.symm (max (-1) (min 1 t)),by
    rw [norm_line,line.apply_symm_apply,abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩
  have cv : Continuous v :=
    (line.symm.continuous.comp (continuous_const.max (continuous_const.min continuous_id))).subtype_mk _
  have hv (t : ℝ) (h : t ∈ Icc (-1:ℝ) 1) : line (v t).val = t := by
    simp [v,min_eq_right h.2,max_eq_right h.1]
  have es (p : Disk 1) : f p ∈ e.source := by
    rw [he]
    exact fun h => hx ⟨p,h⟩
  let g := e ∘ f ∘ v
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    ((e.continuousAt (es (v t))).comp ef.continuous.continuousAt).comp cv.continuousAt
  have ig : InjOn g (Icc (-1:ℝ) 1) := by
    intro s hs t ht h
    have q : v s = v t := ef.injective (e.injOn (es _) (es _) h)
    rw [← hv _ hs,← hv _ ht,q]
  obtain ⟨j,hj⟩ := extend_interval g cg ig
  let b := e.symm ∘ j
  have ib : IsEmbedding b := (e.symm.isOpenEmbedding ht).isEmbedding.comp j.isEmbedding
  have rb : range b = {x}ᶜ := by
    rw [show b = _ from rfl,range_comp,j.surjective.range_eq,← ht,← e.symm_source,
      e.symm.image_source_eq_target,e.symm_target,he]
  refine ⟨OnePoint.equivOfIsEmbeddingOfRangeEq x b ib rb,fun p => ?_⟩
  have h : line p.val ∈ Icc (-1:ℝ) 1 := abs_le.mp ((norm_line p.val) ▸ p.property)
  have eq : v (line p.val) = p := Subtype.ext (line.injective (hv _ h))
  change e.symm (j (line p.val)) = f p
  rw [hj _ h]
  unfold g
  simp [eq,e.left_inv (es p)]

lemma match_arcs {f g : Disk 1 → Ring2} (ef : IsEmbedding f) (eg : IsEmbedding g) :
    ∃ h : Ring2 ≃ₜ Ring2, ∀ p, h (f p) = g p := by
  obtain ⟨a,ha⟩ := extended_arc f ef
  obtain ⟨b,hb⟩ := extended_arc g eg
  exact ⟨a.symm.trans b,fun p => by rw [← ha,Homeomorph.trans_apply,a.symm_apply_apply,hb]⟩

def height (x : Disk 1) : ℝ := Real.sqrt (1 - line x.val ^ 2)

lemma height_sq (x : Disk 1) : (height x)^2 = 1 - line x.val ^ 2 := by
  apply Real.sq_sqrt
  have h := x.property
  rw [norm_line] at h
  nlinarith [sq_abs (line x.val),abs_nonneg (line x.val)]

lemma height_zero (x : Disk 1) : height x = 0 ↔ ‖x.val‖ = 1 := by
  rw [norm_line,← sq_eq_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1),sq_abs]
  constructor <;> intro h <;> nlinarith [height_sq x]

def semi (b : Bool) (x : Disk 1) : Ring2 :=
  ⟨WithLp.toLp 2 ![line x.val,if b then height x else -height x],by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    change line x.val ^ 2 + (if b then height x else -height x)^2 = 1^2
    split <;> nlinarith [height_sq x]⟩

lemma semi_emb (b : Bool) : IsEmbedding (semi b) := by
  have : CompactSpace (Disk 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 1) 1
  have c : Continuous (semi b) := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact line.continuous.comp continuous_subtype_val
    · change Continuous (fun x : Disk 1 => if b then height x else -height x)
      have h : Continuous height := by unfold height; fun_prop
      cases b
      · exact h.neg
      · exact h
  have i : Function.Injective (semi b) := by
    intro x y h
    exact Subtype.ext (line.injective (congrArg (fun p : Ring2 => p.val 0) h))
  exact (c.isClosedEmbedding i).isEmbedding

lemma semi_meet (x y : Disk 1) :
    semi true x = semi false y ↔ x = y ∧ ‖x.val‖ = 1 := by
  constructor
  · intro h
    have e : x = y := Subtype.ext (line.injective (congrArg (fun p : Ring2 => p.val 0) h))
    subst y
    have hh : height x = -height x := congrArg (fun p : Ring2 => p.val 1) h
    exact ⟨rfl,(height_zero _).mp (by linarith)⟩
  · rintro ⟨rfl,h⟩
    ext i
    fin_cases i
    · rfl
    · change height x = -height x
      rw [(height_zero _).mpr h,neg_zero]

lemma semi_cover (u : Ring2) : ∃ x, semi true x = u ∨ semi false x = u := by
  have h : (u.val 0)^2 + (u.val 1)^2 = 1 := by
    rw [← Fin.sum_univ_two (fun i => u.val i ^ 2),← EuclideanSpace.real_norm_sq_eq,u.property,one_pow]
  let x : Disk 1 := ⟨line.symm (u.val 0),by
    rw [norm_line,line.apply_symm_apply]
    nlinarith [sq_abs (u.val 0),sq_nonneg (u.val 1),abs_nonneg (u.val 0)]⟩
  have e : line x.val = u.val 0 := line.apply_symm_apply _
  have q := height_sq x
  rw [e] at q
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show height x ^ 2 = u.val 1 ^ 2 by linarith) with eq|eq
  · refine ⟨x,Or.inl ?_⟩
    ext i
    fin_cases i
    · exact e
    · exact eq
  · refine ⟨x,Or.inr ?_⟩
    ext i
    fin_cases i
    · exact e
    · exact neg_eq_iff_eq_neg.mpr eq

lemma semi_gap : (arcInterior (semi true))ᶜ = range (semi false) := by
  ext u
  constructor
  · intro hu
    obtain ⟨x,h|h⟩ := semi_cover u
    · subst u
      exact ⟨x,((semi_meet x x).mpr ⟨rfl,le_antisymm x.property
        (le_of_not_gt fun hx => hu ⟨_,hx,rfl⟩)⟩).symm⟩
    · exact ⟨x,h⟩
  · rintro ⟨y,rfl⟩ ⟨x,hx,h⟩
    exact (show ‖x.val‖ < 1 from hx).ne ((semi_meet x y).mp h).2
end JointTopology.Bands.Pants
noncomputable section
namespace JointTopology.Bands.Pants
open Set Topology HandleData Cap GlueData SmoothManifolds
universe u v w

lemma factor_embedding {P : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace P] [T2Space X] [T2Space Y] {q : P → X} {f : P → Y}
    (cq : Continuous q) (sq : Function.Surjective q) (cf : Continuous f)
    (fib : ∀ a b, q a = q b ↔ f a = f b) :
    ∃ j : X → Y, IsEmbedding j ∧ ∀ a, j (q a) = f a := by
  have surv := sq
  choose g hg using surv
  let j := f ∘ g
  have hj a : j (q a) = f a := (fib _ _).mp (hg _)
  have cj : Continuous j := by
    apply (IsQuotientMap.of_surjective_continuous sq cq).continuous_iff.mpr
    rwa [show j ∘ q = f from funext hj]
  have ij : Function.Injective j := by
    intro x y e
    exact (hg x).symm.trans (((fib _ _).mpr e).trans (hg y))
  have := sq.compactSpace cq
  exact ⟨j,(cj.isClosedEmbedding ij).isEmbedding,hj⟩

section Radial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Unit (E : Type) [NormedAddCommGroup E] := {x : E // ‖x‖ = 1}
abbrev Ball (E : Type) [NormedAddCommGroup E] := {x : E // ‖x‖ ≤ 1}

def polar (p : Unit E × unitInterval) : Ball E :=
  ⟨p.2.val • p.1.val,by rw [norm_smul,p.1.property,mul_one,Real.norm_eq_abs,abs_of_nonneg p.2.property.1]; exact p.2.property.2⟩

lemma polar_cont : Continuous (polar (E := E)) :=
  ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

lemma polar_surj [Nonempty (Unit E)] : Function.Surjective (polar (E := E)) := by
  intro x
  by_cases h : x.val = 0
  · obtain ⟨u⟩ := ‹Nonempty (Unit E)›
    exact ⟨(u,0),Subtype.ext (by change (0:ℝ) • u.val = x.val; rw [h,zero_smul])⟩
  · let z : Unit E := ⟨‖x.val‖⁻¹ • x.val,by
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    exact ⟨(z,⟨_,norm_nonneg x.val,x.property⟩),Subtype.ext
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x.val)⟩

lemma polar_norm (p : Unit E × unitInterval) : ‖(polar p).val‖ = p.2.val := by
  change ‖p.2.val • p.1.val‖ = _
  rw [norm_smul,p.1.property,mul_one,Real.norm_eq_abs,abs_of_nonneg p.2.property.1]

lemma polar_fib (p q : Unit E × unitInterval) : polar p = polar q ↔
    p.2 = q.2 ∧ (p.2.val = 0 ∨ p.1 = q.1) := by
  rcases p with ⟨u,t⟩
  rcases q with ⟨v,s⟩
  change _ ↔ t = s ∧ (t.val = 0 ∨ u = v)
  constructor
  · intro h
    have e : t = s := Subtype.ext ((polar_norm (u,t)).symm.trans
      ((congrArg (fun x : Ball E => ‖x.val‖) h).trans (polar_norm (v,s))))
    subst s
    refine ⟨rfl,or_iff_not_imp_left.mpr fun hn => ?_⟩
    exact Subtype.ext (smul_right_injective E hn (congrArg Subtype.val h))
  · rintro ⟨rfl,h|rfl⟩
    · exact Subtype.ext (by change t.val • u.val = t.val • v.val; rw [h,zero_smul,zero_smul])
    · rfl

lemma radial_extension {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace E] [Nonempty (Unit E)] (h : Unit E ≃ₜ Unit F) :
    ∃ e : Ball E ≃ₜ Ball F, ∀ x : Unit E, e ⟨x.val,x.property.le⟩ = ⟨(h x).val,(h x).property.le⟩ := by
  have : CompactSpace (Unit E) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0:E) 1
  let g := h.prodCongr (Homeomorph.refl unitInterval)
  obtain ⟨j,ej,hj⟩ := factor_embedding polar_cont polar_surj (polar_cont.comp g.continuous)
    (fun p q => by
      simp only [Function.comp_apply,polar_fib]
      exact and_congr Iff.rfl (or_congr Iff.rfl h.injective.eq_iff.symm))
  have : Nonempty (Unit F) := Nonempty.map h inferInstance
  have sj : Function.Surjective j := by
    intro y
    obtain ⟨q,rfl⟩ := polar_surj y
    obtain ⟨p,rfl⟩ := g.surjective q
    exact ⟨_,hj p⟩
  refine ⟨ej.toHomeomorphOfSurjective sj,fun x => ?_⟩
  change j _ = _
  have e : polar (x,1) = ⟨x.val,x.property.le⟩ := Subtype.ext (one_smul ℝ x.val)
  rw [← e,hj]
  exact Subtype.ext (one_smul ℝ (h x).val)
end Radial

abbrev Square := Handle 1 1
abbrev Perimeter := Unit (V 1 × V 1)

def boxMap : Ball (V 1 × V 1) ≃ₜ Square where
  toFun x := (⟨x.val.1,(le_max_left _ _).trans x.property⟩,⟨x.val.2,(le_max_right _ _).trans x.property⟩)
  invFun x := ⟨(x.1.val,x.2.val),max_le x.1.property x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def edgePoint (x : Perimeter) := boxMap ⟨x.val,x.property.le⟩

lemma edgePoint_iff (p : Square) : p ∈ range edgePoint ↔ ‖p.1.val‖ = 1 ∨ ‖p.2.val‖ = 1 := by
  have h : ‖(p.1.val,p.2.val)‖ = 1 ↔ ‖p.1.val‖ = 1 ∨ ‖p.2.val‖ = 1 := by
    rw [Prod.norm_def]
    have := p.1.property
    have := p.2.property
    grind
  rw [← h]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.property,fun m => ⟨⟨_,m⟩,rfl⟩⟩

lemma cap_extension {X : Type u} [TopologicalSpace X] {j : Disk 2 → X} (ej : IsEmbedding j)
    {f : Perimeter → X} (ef : IsEmbedding f) (eq : range f = j '' {p | ‖p.val‖ = 1}) :
    ∃ k : Square → X, IsEmbedding k ∧ range k = range j ∧ ∀ p, k (edgePoint p) = f p := by
  let i : Ring2 → Disk 2 := fun z => ⟨z.val,z.property.le⟩
  have ei : IsEmbedding i := IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
    continuous_subtype_val IsEmbedding.subtypeVal
  have er : range f = range (j ∘ i) := by
    rw [eq,range_comp]
    congr 1
    ext p
    exact ⟨fun h => ⟨⟨p.val,h⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.property⟩
  let h := (ef.toHomeomorph.trans (Homeomorph.setCongr er)).trans (ej.comp ei).toHomeomorph.symm
  have eh (p) : j (i (h p)) = f p :=
    congrArg Subtype.val ((ej.comp ei).toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr er) (ef.toHomeomorph p)))
  have : Nonempty Perimeter := ⟨⟨(EuclideanSpace.single 0 (1:ℝ),0),by simp [Prod.norm_def]⟩⟩
  obtain ⟨d,hd⟩ := radial_extension h
  let b := boxMap.symm.trans d
  refine ⟨j ∘ b,ej.comp b.isEmbedding,?_,?_⟩
  · rw [range_comp,b.surjective.range_eq,image_univ]
  · intro p
    change j (d (boxMap.symm (boxMap _))) = _
    rw [boxMap.symm_apply_apply,hd]
    exact eh p

lemma paste_pair {L : Type u} {R : Type v} {X : Type w} {Y : Type*}
    [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace L] [CompactSpace R] [T2Space X] [T2Space Y]
    {l : L → X} {r : R → X} {f : L → Y} {g : R → Y}
    (el : IsEmbedding l) (er : IsEmbedding r) (cov : ∀ x, x ∈ range l ∨ x ∈ range r)
    (ef : IsEmbedding f) (eg : IsEmbedding g) (meet : ∀ a b, l a = r b ↔ f a = g b) :
    ∃ j : X → Y, IsEmbedding j ∧ (∀ a, j (l a) = f a) ∧ (∀ b, j (r b) = g b) ∧
      range j = range f ∪ range g := by
  have sur : Function.Surjective (Sum.elim l r) := by
    intro x
    rcases cov x with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact ⟨Sum.inl a,rfl⟩
    · exact ⟨Sum.inr b,rfl⟩
  obtain ⟨j,ej,h⟩ := factor_embedding (q := Sum.elim l r) (continuous_sum_dom.mpr ⟨el.continuous,er.continuous⟩)
    sur (f := Sum.elim f g) (continuous_sum_dom.mpr ⟨ef.continuous,eg.continuous⟩)
    (by
      rintro (a|b) (c|d)
      · exact el.injective.eq_iff.trans ef.injective.eq_iff.symm
      · exact meet a d
      · exact eq_comm.trans ((meet c b).trans eq_comm)
      · exact er.injective.eq_iff.trans eg.injective.eq_iff.symm)
  refine ⟨j,ej,fun a => h (.inl a),fun b => h (.inr b),?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rcases cov x with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact Or.inl ⟨_,(h (.inl a)).symm⟩
    · exact Or.inr ⟨_,(h (.inr b)).symm⟩
  · rintro (⟨a,rfl⟩|⟨b,rfl⟩)
    · exact ⟨_,h (.inl a)⟩
    · exact ⟨_,h (.inr b)⟩

end JointTopology.Bands.Pants
noncomputable section
namespace JointTopology.Bands.Pants
open Set Topology HandleData Cap GlueData SmoothManifolds
universe u
variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X}
local instance : Finite Ends := ends_finite
local instance compactDisk (n : ℕ) : CompactSpace (Disk n) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.closedBall] using! isCompact_closedBall (0 : V n) 1
local instance compactRing : CompactSpace Ring2 := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1

abbrev Tubes := Ends × Ring2 × unitInterval

structure Layout (W : Body.{u} 2) (a : Wall 1 1 → W.X) where
  d : Tubes ≃ₜ W.X
  attach : ∀ i v, d (i,semi true v,1) = a (i,v)
  bd : ∀ i v t, d (i,v,t) ∈ boundary W.smooth ↔ t = 0 ∨ t = 1
  base : ∀ i v t, d (i,v,t) ∈ incoming W a ↔ t = 0

lemma layout (B : Arcs W a) : Nonempty (Layout W a) := by
  have inj : Function.Injective B.foot := by
    intro i j h
    let t : Disk 1 := ⟨0,by simp⟩
    exact (B.distinct i j (B.arc i t) (B.arc j t) (by rw [B.attaches,B.attaches,h])).1
  let g := Equiv.ofBijective B.foot ⟨inj,B.onto⟩
  choose h hh using fun i => match_arcs (semi_emb true) (B.embed i)
  let r : Fin 2 → unitInterval ≃ₜ unitInterval := fun i =>
    if B.level i = 0 then unitInterval.symmHomeomorph else Homeomorph.refl _
  have hr (i) : r i 1 = B.level i := by
    rcases B.extreme i with e|e
    · unfold r
      rw [ite_eq_left e,e]
      exact unitInterval.symm_one
    · unfold r
      rw [ite_eq_right (by rw [e]; exact one_ne_zero),e]
      rfl
  let j : Tubes ≃ Model := {
    toFun p := (g.symm p.1,h (g.symm p.1) p.2.1,r (g.symm p.1) p.2.2)
    invFun p := (g p.1,(h p.1).symm p.2.1,(r p.1).symm p.2.2)
    left_inv := by rintro ⟨i,x,y⟩; simp
    right_inv := by rintro ⟨i,x,y⟩; simp }
  have cj : Continuous j := continuous_prod_of_discrete_left.mpr fun i =>
    (continuous_const (y := g.symm i)).prodMk (((h (g.symm i)).continuous.comp continuous_fst).prodMk
      ((r (g.symm i)).continuous.comp continuous_snd))
  let d := (cj.homeoOfEquivCompactToT2 (f := j)).trans B.coords
  have side i v : d (i,v,1) = B.side (g.symm i) (h (g.symm i) v) := by
    change B.coords (g.symm i,h (g.symm i) v,r (g.symm i) 1) = _
    rw [hr,B.side_eq]
  have bd i v t : d (i,v,t) ∈ boundary W.smooth ↔ t = 0 ∨ t = 1 := by
    change B.coords (g.symm i,h (g.symm i) v,r (g.symm i) t) ∈ boundary W.smooth ↔ _
    rw [B.boundary_test]
    change r (g.symm i) t = 0 ∨ r (g.symm i) t = 1 ↔ _
    unfold r
    split
    · change unitInterval.symm t = 0 ∨ unitInterval.symm t = 1 ↔ _
      rw [unitInterval.symm_eq_zero,unitInterval.symm_eq_one]
      simp [or_comm]
    · rfl
  refine ⟨d,?_,bd,?_⟩
  · intro i v
    rw [side,hh,B.attaches]
    exact congrArg (fun z => a (z,v)) (g.apply_symm_apply i)
  · intro i v t
    constructor
    · intro m
      rcases (bd i v t).mp m.1 with h|h
      · exact h
      · rw [h,side] at m
        exact ((B.valid _ _).2 m).elim
    · rintro rfl
      have hb := (bd i v 0).mpr (Or.inl rfl)
      by_contra hn
      obtain ⟨k,w,e⟩ := B.covers _ ⟨hb,hn⟩
      have ew : d (g k,(h k).symm w,1) = B.side k w := by rw [side]; simp
      have eq := congrArg (fun p : Tubes => p.2.2) (d.injective (ew.trans e))
      exact one_ne_zero eq

def inc (z : Ends) : Disk 1 := ⟨z.val,z.property.le⟩
lemma inc_emb : IsEmbedding inc := IsEmbedding.of_comp
  (continuous_subtype_val.subtype_mk _) continuous_subtype_val IsEmbedding.subtypeVal

def vertical (p : Wall 1 1) : Perimeter :=
  ⟨(p.1.val,p.2.val),by rw [Prod.norm_def,p.1.property,max_eq_left p.2.property]⟩
def horizontal (p : Wall 1 1) : Perimeter :=
  ⟨(p.2.val,p.1.val),by rw [Prod.norm_def,p.1.property,max_eq_right p.2.property]⟩

lemma vertical_emb : IsEmbedding vertical := by
  have e := (IsEmbedding.subtypeVal (p := fun z : V 1 => ‖z‖ = 1)).prodMap
    (IsEmbedding.subtypeVal (p := fun z : V 1 => ‖z‖ ≤ 1))
  exact IsEmbedding.of_comp (e.continuous.subtype_mk _) continuous_subtype_val e

lemma horizontal_emb : IsEmbedding horizontal := by
  have e := (Homeomorph.prodComm (V 1) (V 1)).isEmbedding.comp
    (IsEmbedding.subtypeVal.comp vertical_emb)
  exact IsEmbedding.of_comp (e.continuous.subtype_mk _) continuous_subtype_val e

lemma perim_cover (p : Perimeter) : p ∈ range vertical ∨ p ∈ range horizontal := by
  rcases (edgePoint_iff _).mp (mem_range_self p) with h|h
  · exact Or.inl ⟨(⟨p.val.1,h⟩,(edgePoint p).2),rfl⟩
  · exact Or.inr ⟨(⟨p.val.2,h⟩,(edgePoint p).1),rfl⟩

namespace Layout
variable (A : Attachment W Y a) (L : Layout W a)
def tube (p : Tubes) := A.old (L.d p)
def gapSide (p : Wall 1 1) := tube A L (p.1,semi false p.2,1)
def freeSide (A : Attachment W Y a) (p : Wall 1 1) := A.block (p.2,inc p.1)

lemma tube_emb : IsEmbedding (tube A L) := A.oldEmb.comp L.d.isEmbedding
lemma gap_emb : IsEmbedding (gapSide A L) :=
  (tube_emb A L).comp (.prodMap .id ((isEmbedding_prodMkLeft _).comp (semi_emb false)))
lemma free_emb : IsEmbedding (freeSide A) :=
  A.blockEmb.comp ((Homeomorph.prodComm _ _).isEmbedding.comp (inc_emb.prodMap .id))

lemma tube_block (i u t) (p : Square) :
    tube A L (i,u,t) = A.block p ↔ t = 1 ∧ u = semi true p.2 ∧ p.1 = inc i := by
  unfold tube
  rw [A.meet]
  constructor
  · rintro ⟨⟨j,x⟩,h,rfl⟩
    have e := L.d.injective ((L.attach j x).trans h)
    cases e
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨(i,p.2),(L.attach i p.2).symm,Prod.ext h.symm rfl⟩

lemma outline_meet (p q : Wall 1 1) :
    vertical p = horizontal q ↔ gapSide A L p = freeSide A q := by
  unfold gapSide freeSide
  rw [tube_block]
  have h : ‖(inc q.1).val‖ = 1 := q.1.property
  constructor
  · intro e
    have h1 : inc p.1 = q.2 := Subtype.ext (congrArg (fun z : Perimeter => z.val.1) e)
    have h2 : p.2 = inc q.1 := Subtype.ext (congrArg (fun z : Perimeter => z.val.2) e)
    exact ⟨rfl,((semi_meet _ _).mpr ⟨h2.symm,h⟩).symm,h1.symm⟩
  · rintro ⟨_,he,hp⟩
    have hq := ((semi_meet _ _).mp he.symm).1
    exact Subtype.ext (Prod.ext (congrArg Subtype.val hp.symm) (congrArg Subtype.val hq.symm))

lemma outline_image :
    range (gapSide A L) ∪ range (freeSide A) =
      boundary Y.smooth \ A.old '' incoming W a := by
  have free (p : Square) (h : ‖p.2.val‖ = 1) :
      A.block p ∈ boundary Y.smooth \ A.old '' incoming W a := by
    refine ⟨(block_boundary A _).mpr h,?_⟩
    rintro ⟨x,hx,e⟩
    obtain ⟨z,hz,_⟩ := (A.meet _ _).mp e
    exact incoming_misses hx ⟨z,hz⟩
  ext y
  constructor
  · rintro (⟨⟨i,x⟩,rfl⟩|⟨p,rfl⟩)
    · change tube A L (i,semi false x,1) ∈ _
      by_cases m : tube A L (i,semi false x,1) ∈ range A.block
      · obtain ⟨p,hp⟩ := m
        rw [← hp]
        exact free p ((semi_meet _ _).mp ((tube_block A L _ _ _ _).mp hp.symm).2.1.symm).2
      have n : L.d (i,semi false x,1) ∉ range a := by
        rintro ⟨z,hz⟩
        exact m ⟨_,((A.meet _ _).mpr ⟨z,hz,rfl⟩).symm⟩
      refine ⟨(old_boundary A _ n).mpr ((L.bd _ _ _).mpr (Or.inr rfl)),?_⟩
      rintro ⟨w,hw,e⟩
      have eq : w = L.d (i,semi false x,1) := A.oldEmb.injective e
      exact one_ne_zero ((L.base _ _ _).mp (eq ▸ hw))
    · exact free _ p.1.property
  · rintro ⟨b,n⟩
    by_cases m : y ∈ range A.block
    · obtain ⟨p,rfl⟩ := m
      exact Or.inr ⟨(⟨p.2.val,(block_boundary A p).mp b⟩,p.1),rfl⟩
    obtain ⟨x,e⟩ := A.quotientMap.surjective y
    rcases x with x|p
    · obtain ⟨⟨i,u,t⟩,rfl⟩ := L.d.surjective x
      change A.old (L.d (i,u,t)) = y at e
      subst y
      have ha : L.d (i,u,t) ∉ range a := by
        rintro ⟨z,hz⟩
        exact m ⟨_,((A.meet _ _).mpr ⟨z,hz,rfl⟩).symm⟩
      rcases (L.bd _ _ _).mp ((old_boundary A _ ha).mp b) with h|rfl
      · exact (n ⟨_,(L.base _ _ _).mpr h,rfl⟩).elim
      obtain ⟨v,rfl|rfl⟩ := semi_cover u
      · exact (ha ⟨_,(L.attach i v).symm⟩).elim
      · exact Or.inl ⟨(i,v),rfl⟩
    · exact (m ⟨p,e⟩).elim

lemma outline :
    ∃ f : Perimeter → Y.X, IsEmbedding f ∧
      (∀ p, f (vertical p) = gapSide A L p) ∧ (∀ p, f (horizontal p) = freeSide A p) ∧
      range f = boundary Y.smooth \ A.old '' incoming W a := by
  have := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨f,ef,l,r,h⟩ := paste_pair vertical_emb horizontal_emb perim_cover
    (gap_emb A L) (free_emb A) (outline_meet A L)
  exact ⟨f,ef,l,r,h.trans (outline_image A L)⟩
end Layout
open ModelData
lemma squareCap {D : Input.{u} 1} (Z : Space D) (e : Y.X ≃ₜ D.M.X)
    (dn : Disks D.N 1) (gn : range D.G.map = boundary D.N.smooth)
    (f : Perimeter → Y.X) (ef : IsEmbedding f) (fe : range D.F.map = e '' range f) :
    ∃ k : Square → Z.Y, IsEmbedding k ∧ range k = range Z.j ∧
      (∀ p, k (edgePoint p) = Z.i (e (f p))) ∧
      ∀ p y, Z.i (e y) = k p → p ∈ range edgePoint := by
  obtain ⟨d,_,bd⟩ := dn
  let j : Disk 2 → Z.Y := fun p => Z.j (d (0,p))
  have ej : IsEmbedding j := Z.right.comp (d.isEmbedding.comp (isEmbedding_prodMkRight _))
  have rep (y : D.N.X) : ∃ p, d (0,p) = y := by
    obtain ⟨⟨i,p⟩,rfl⟩ := d.surjective y
    exact ⟨p,by rw [Subsingleton.elim i 0]⟩
  have rj : range j = range Z.j := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨p,rfl⟩ := rep y
      exact ⟨p,rfl⟩
  let g := Z.i ∘ e ∘ f
  have eg : IsEmbedding g := Z.left.comp (e.isEmbedding.comp ef)
  have rg : range g = j '' {p | ‖p.val‖ = 1} := by
    unfold g
    rw [range_comp,range_comp,← fe]
    ext z
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      obtain ⟨p,hp⟩ := rep (D.G.map (D.h x))
      refine ⟨p,(bd 0 p).mp ?_,((Z.meet _ _).mpr ⟨x,rfl,hp.symm⟩).symm⟩
      rw [hp,← gn]
      exact mem_range_self _
    · rintro ⟨p,hp,rfl⟩
      have b := (bd 0 p).mpr hp
      rw [← gn] at b
      obtain ⟨y,hy⟩ := b
      obtain ⟨x,rfl⟩ := D.diffeo.2.choose_spec.2.2.surjective y
      exact ⟨_,mem_range_self x,(Z.meet _ _).mpr ⟨x,rfl,hy⟩⟩
  obtain ⟨k,ek,rk,hk⟩ := cap_extension ej eg rg
  refine ⟨k,ek,rk.trans rj,hk,?_⟩
  intro p y h
  obtain ⟨v,hv⟩ : k p ∈ range Z.j := by rw [← rj,← rk]; exact mem_range_self _
  obtain ⟨x,hx,_⟩ := (Z.meet _ _).mp (h.trans hv.symm)
  have m : e y ∈ range D.F.map := ⟨x,hx⟩
  rw [fe] at m
  obtain ⟨_,⟨q,rfl⟩,hq⟩ := m
  exact ⟨q,ek.injective ((hk q).trans ((congrArg Z.i hq).trans h))⟩

abbrev Core := Disk 1 × Ring2
def halfMap (b : Bool) (p : Square) : Core := (p.1,semi b p.2)
lemma halfEmb (b) : IsEmbedding (halfMap b) := IsEmbedding.id.prodMap (semi_emb b)
lemma halfCover (x : Core) : x ∈ range (halfMap true) ∨ x ∈ range (halfMap false) := by
  obtain ⟨y,h|h⟩ := semi_cover x.2
  · exact Or.inl ⟨(x.1,y),Prod.ext rfl h⟩
  · exact Or.inr ⟨(x.1,y),Prod.ext rfl h⟩

namespace Layout
variable (A : Attachment W Y a) (L : Layout W a)
variable {X : Type u} [TopologicalSpace X] [T2Space X]

lemma central {I : Y.X → X} (ei : IsEmbedding I) {k : Square → X} (ek : IsEmbedding k)
    (v : ∀ p, k (edgePoint (vertical p)) = I (gapSide A L p))
    (h : ∀ p, k (edgePoint (horizontal p)) = I (freeSide A p))
    (rim : ∀ p y, I y = k p → p ∈ range edgePoint) :
    ∃ c : Core → X, IsEmbedding c ∧ range c = range (I ∘ A.block) ∪ range k ∧
      ∀ i u t x, I (tube A L (i,u,t)) = c x ↔ t = 1 ∧ x = (inc i,u) := by
  have hor (x : Disk 1) (i : Ends) : k (x,inc i) = I (A.block (x,inc i)) := h (i,x)
  have meet (p q : Square) : halfMap true p = halfMap false q ↔ (I ∘ A.block) p = k q := by
    constructor
    · obtain ⟨x,y⟩ := p
      obtain ⟨z,w⟩ := q
      intro e
      obtain ⟨rfl,hb⟩ := (semi_meet y w).mp (congrArg Prod.snd e)
      have ex : x = z := congrArg Prod.fst e
      subst z
      exact (hor x ⟨y.val,hb⟩).symm
    · intro e
      obtain ⟨r,rfl⟩ := rim q _ e
      have aux (s : Wall 1 1) (hs : r = horizontal s) : halfMap true p = halfMap false (edgePoint r) := by
        rw [hs,h s] at e
        have ep : p = (s.2,inc s.1) := A.blockEmb.injective (ei.injective e)
        rw [hs,ep]
        exact Prod.ext rfl ((semi_meet _ _).mpr ⟨rfl,s.1.property⟩)
      rcases perim_cover r with ⟨s,hs⟩|⟨s,hs⟩
      · rw [← hs,v] at e
        have eq : gapSide A L s = A.block p := ei.injective e.symm
        have m := (tube_block A L _ _ _ _).mp eq
        have b := ((semi_meet _ _).mp m.2.1.symm).2
        exact aux (⟨p.2.val,b⟩,p.1) (hs.symm.trans ((outline_meet A L _ _).mpr eq))
      · exact aux s hs.symm
  obtain ⟨c,ec,l,r,rc⟩ := paste_pair (halfEmb true) (halfEmb false) halfCover
    (ei.comp A.blockEmb) ek meet
  have top (i u) : I (tube A L (i,u,1)) = c (inc i,u) := by
    obtain ⟨y,rfl|rfl⟩ := semi_cover u
    · exact (congrArg I ((tube_block A L _ _ _ (inc i,y)).mpr ⟨rfl,rfl,rfl⟩)).trans (l _).symm
    · exact (v (i,y)).symm.trans (r (inc i,y)).symm
  refine ⟨c,ec,rc,?_⟩
  intro i u t x
  constructor
  · intro e
    have ht : t = 1 := by
      rcases halfCover x with ⟨p,rfl⟩|⟨p,rfl⟩
      · exact ((tube_block A L _ _ _ _).mp (ei.injective (e.trans (l p)))).1
      · obtain ⟨z,rfl⟩ := rim p _ (e.trans (r p))
        rcases perim_cover z with ⟨s,rfl⟩|⟨s,rfl⟩
        · have eq := (tube_emb A L).injective (ei.injective ((e.trans (r _)).trans (v s)))
          exact congrArg (fun p : Tubes => p.2.2) eq
        · exact ((tube_block A L _ _ _ _).mp (ei.injective ((e.trans (r _)).trans (h s)))).1
    subst t
    exact ⟨rfl,ec.injective (e.symm.trans (top i u))⟩
  · rintro ⟨rfl,rfl⟩
    exact top i u
end Layout

abbrev Long := Icc (-2:ℝ) 2
lemma end_abs (i : Ends) : |line i.val| = 1 := (norm_line _).symm.trans i.property

def mid (p : Core) : Long × Ring2 :=
  (⟨line p.1.val,abs_le.mp (le_trans (by rw [← norm_line]; exact p.1.property :
      |line p.1.val| ≤ 1) (by norm_num : (1:ℝ) ≤ 2))⟩,p.2)

lemma side_abs (i : Ends) (t : unitInterval) :
    |line i.val * (2-t.val)| = 2-t.val := by
  rw [abs_mul,end_abs,one_mul,abs_of_nonneg (by linarith [t.property.2] : 0 ≤ 2-t.val)]

def side (p : Tubes) : Long × Ring2 :=
  (⟨line p.1.val * (2-p.2.2.val),abs_le.mp (by rw [side_abs]; linarith [p.2.2.property.1])⟩,p.2.1)

lemma mid_emb : IsEmbedding mid := by
  have c : Continuous mid := by unfold mid; fun_prop
  refine (c.isClosedEmbedding ?_).isEmbedding
  intro x y h
  exact Prod.ext (Subtype.ext (line.injective (congrArg (fun z : Long × Ring2 => z.1.val) h)))
    (congrArg (fun z : Long × Ring2 => z.2) h)

lemma side_emb : IsEmbedding side := by
  have c : Continuous side := by unfold side; fun_prop
  refine (c.isClosedEmbedding ?_).isEmbedding
  rintro ⟨i,u,t⟩ ⟨j,v,s⟩ h
  have e : line i.val * (2-t.val) = line j.val * (2-s.val) :=
    congrArg (fun z : Long × Ring2 => z.1.val) h
  have m := congrArg abs e
  rw [side_abs,side_abs] at m
  have ht : t = s := Subtype.ext (by linarith)
  subst s
  have hi : i = j := Subtype.ext (line.injective
    (mul_right_cancel₀ (by linarith [t.property.2] : (2:ℝ)-t.val ≠ 0) e))
  exact Prod.ext hi (Prod.ext (congrArg (fun z : Long × Ring2 => z.2) h) rfl)

lemma long_cover (p : Long × Ring2) : p ∈ range side ∨ p ∈ range mid := by
  obtain ⟨⟨x,hx⟩,u⟩ := p
  by_cases b : |x| ≤ 1
  · refine Or.inr ⟨(⟨line.symm x,by rw [norm_line,line.apply_symm_apply]; exact b⟩,u),
      Prod.ext (Subtype.ext (line.apply_symm_apply x)) rfl⟩
  have pos : 0 < |x| := by linarith
  let i : Ends := ⟨line.symm (x / |x|),by
    rw [norm_line,line.apply_symm_apply,abs_div,abs_abs,div_self pos.ne']⟩
  have up : |x| ≤ 2 := abs_le.mpr hx
  let t : unitInterval := ⟨2-|x|,by constructor <;> linarith⟩
  refine Or.inl ⟨(i,u,t),Prod.ext (Subtype.ext ?_) rfl⟩
  change line (line.symm (x / |x|)) * (2-(2-|x|)) = x
  rw [line.apply_symm_apply,sub_sub_cancel,div_mul_cancel₀ _ pos.ne']

lemma side_mid (i u t) (x : Core) :
    side (i,u,t) = mid x ↔ t = 1 ∧ x = (inc i,u) := by
  constructor
  · intro e
    have h : line i.val * (2-t.val) = line x.1.val :=
      congrArg (fun z : Long × Ring2 => z.1.val) e
    have m := congrArg abs h
    rw [side_abs,← norm_line] at m
    have ht : t = 1 := Subtype.ext (show t.val = 1 by linarith [t.property.2,x.1.property])
    subst t
    change line i.val * (2-1) = line x.1.val at h
    norm_num at h
    exact ⟨rfl,Prod.ext (Subtype.ext h.symm) (congrArg (fun z : Long × Ring2 => z.2) e.symm)⟩
  · rintro ⟨rfl,rfl⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    change line i.val * (2-1) = line i.val
    ring

lemma cylinder (A : Attachment W Y a) (L : Layout W a)
    {D : Input.{u} 1} (Z : Space D) (e : Y.X ≃ₜ D.M.X)
    (de : IsDiffeomorphism Y.smooth D.M.smooth e)
    (fe : range D.F.map = boundary D.M.smooth \ e '' (A.old '' incoming W a))
    (dn : Disks D.N 1) (gn : range D.G.map = boundary D.N.smooth) :
    Nonempty ((Ring2 × unitInterval) ≃ₜ Z.Y) := by
  have := Z.hausdorff
  obtain ⟨f,ef,v,h,rf⟩ := Layout.outline A L
  obtain ⟨se,g,sg,lg,rg⟩ := de
  let d : Diffeomorph Y.smooth.smoothStructure.val D.M.smooth.smoothStructure.val :=
    ⟨⟨e,g,lg,rg⟩,se,sg⟩
  have be : e '' boundary Y.smooth = boundary D.M.smooth := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    change y ∈ e ⁻¹' (e '' boundary Y.smooth) ↔ _
    rw [preimage_image_eq _ e.injective]
    exact (diffeomorph_boundary_iff Y.smooth D.M.smooth d y).symm
  have face : range D.F.map = e '' range f := by rw [rf,image_sdiff e.injective,be,fe]
  obtain ⟨k,ek,rk,bk,rim⟩ := squareCap Z e dn gn f ef face
  let I := Z.i ∘ e
  have ei : IsEmbedding I := Z.left.comp e.isEmbedding
  obtain ⟨c,ec,rc,meet⟩ := Layout.central A L ei ek
    (fun p => (bk _).trans (congrArg I (v p))) (fun p => (bk _).trans (congrArg I (h p))) rim
  obtain ⟨j,ej,_,_,rj⟩ := paste_pair side_emb mid_emb long_cover
    (ei.comp (Layout.tube_emb A L)) ec (by
      rintro ⟨i,u,t⟩ x
      exact (side_mid i u t x).trans (meet i u t x).symm)
  have sur : Function.Surjective j := by
    intro z
    change z ∈ range j
    rw [rj,rc,rk]
    obtain ⟨m,rfl⟩ := Z.quotient.surjective z
    rcases m with m|n
    · change Z.i m ∈ _
      obtain ⟨y,rfl⟩ := e.surjective m
      obtain ⟨p,rfl⟩ := A.quotientMap.surjective y
      rcases p with x|p
      · obtain ⟨q,rfl⟩ := L.d.surjective x
        exact Or.inl ⟨q,rfl⟩
      · exact Or.inr (Or.inl ⟨p,rfl⟩)
    · exact Or.inr (Or.inr ⟨n,rfl⟩)
  let scale : unitInterval ≃ₜ Long := (iccHomeoI (-2:ℝ) 2 (by norm_num)).symm
  exact ⟨((Homeomorph.prodComm Ring2 unitInterval).trans
    (scale.prodCongr (Homeomorph.refl Ring2))).trans (ej.toHomeomorphOfSurjective sur)⟩

end JointTopology.Bands.Pants

namespace JointTopology.Bands
open Pants
universe u

theorem pantsTopology : pantsTopologyType.{u} := by
  intro W Y a A hw sep
  obtain ⟨B⟩ := arcs_exist A hw sep
  obtain ⟨L⟩ := layout B
  obtain ⟨D,e,de,fe,dn,gn,Z,k,S,l,r,seam,bd,_⟩ := pants_gluing A hw sep
  exact ⟨D,e,de,fe,dn,gn,Z,k,S,l,r,seam,bd,cylinder A L Z e de fe dn gn⟩

end JointTopology.Bands
