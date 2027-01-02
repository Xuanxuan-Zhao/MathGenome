import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMiddleBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleDualReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle
open JointTopology HandleData SurgeryData Topology Set Filter Quadratic
open scoped unitInterval ContDiff
open Classical

variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

abbrev Strip (k q : ℕ) (r : ℝ) := Rim q k × Ioo (-r) r

structure Seam (T : Trace A S k q m) (i : Fin m) (r : ℝ) where
  map : Strip k q r → T.N.X
  product : openProduct (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
    (charts T.N.smooth) map
  center : ∀ p, p.2.val = 0 → map p = T.foot i (rim p.1.swap)
  sides : ∀ p, (map p ∈ T.keptSet ↔ 0 ≤ p.2.val) ∧ (map p ∈ range (T.foot i) ↔ p.2.val ≤ 0)

def framing (C : AttachmentCharts T) (J : Widen.Extension T.N) (i : Fin m) :
    Framing J.L k q :=
  ⟨C.dim,J.j ∘ T.foot i,J.emb.comp (T.framed i).1,fun z n s g x hx =>
    ((T.framed i).2 z n s g x hx).trans (J.smooth _ n s (T.foot i ∘ g) x rfl)⟩

theorem seam_small (C : AttachmentCharts T) (hq : 0 < q) (i : Fin m) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (Seam T i r) := by
  obtain ⟨J⟩ := Widen.extension T.N T.compact
  let a := framing C J i
  obtain ⟨B⟩ := band_exists a (show (0:ℝ) < 1 from zero_lt_one) hq
  let t : Ioo (-B.width) B.width := ⟨0,neg_lt_zero.mpr B.hw,B.hw⟩
  have op := J.open_image _ (C.room i).1 ((C.inside i).mono_left subset_closure)
  obtain ⟨W,Z,_,oz,hw,hz,h⟩ := generalized_tube_lemma
    (isCompact_univ (X := Rim k q)) (isCompact_singleton (x := t))
    (op.preimage B.signed_open.continuous) (by
      rintro ⟨p,s⟩ ⟨_,hs⟩
      change s = t at hs
      subst s
      exact ⟨_,(C.room i).2 (mem_range_self _),(B.center (p,t) rfl).symm⟩)
  have ov := isOpen_Ioo.isOpenMap_subtype_val _ oz
  obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp ov 0 ⟨t,hz (mem_singleton _),rfl⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hε B.hw))] with r hr
  obtain ⟨he,hw'⟩ := lt_min_iff.mp (show r < min ε B.width from hr)
  let e : Ioo (-r) r → Ioo (-B.width) B.width :=
    Set.inclusion (Ioo_subset_Ioo (neg_le_neg hw'.le) hw'.le)
  let u : Strip k q r → B.Strip := Prod.map Prod.swap e
  have oe : IsOpenEmbedding e := .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  have ou : IsOpenEmbedding u := (Homeomorph.prodComm _ _).isOpenEmbedding.prodMap oe
  have small (p) : B.signed (u p) ∈ J.j '' C.tube i := by
    apply h
    refine ⟨hw (mem_univ _),?_⟩
    have hm : (u p).2.val ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact ⟨lt_trans (neg_lt_neg he) p.2.property.1,lt_trans p.2.property.2 he⟩
    obtain ⟨s,hs,eq⟩ := sub hm
    exact (Subtype.ext eq : s = (u p).2) ▸ hs
  choose f hf eq using small
  have ef : J.j ∘ f = B.signed ∘ u := funext eq
  have emb : IsOpenEmbedding f := by
    have ob := B.signed_open.comp ou
    rw [← ef] at ob
    refine ⟨J.emb.of_comp_iff.mp ob.isEmbedding,?_⟩
    have ho := ob.isOpen_range
    rw [range_comp] at ho
    exact J.emb.isInducing.isOpen_iff.mpr ⟨_,ho,J.emb.injective.preimage_image _⟩
  refine ⟨⟨f,⟨emb,?_⟩,?_,?_⟩⟩
  · intro z n s g x hx
    rw [J.smooth _ n s (f ∘ g) x rfl,← Function.comp_assoc,ef,Function.comp_assoc,
      ← B.signed_matches _ n s (u ∘ g) x rfl]
    let mul : V q × V k × ℝ → (V k × V q) × ℝ := fun p => ((p.2.1,p.1),p.2.2)
    let inv : (V k × V q) × ℝ → V q × V k × ℝ := fun p => (p.1.2,p.1.1,p.2)
    have cm : ContDiff ℝ ∞ mul := by unfold mul; fun_prop
    have ci : ContDiff ℝ ∞ inv := by unfold inv; fun_prop
    exact ⟨fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) cm.contDiffOn,
      fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) ci.contDiffOn⟩
  · intro p hp
    exact J.emb.injective ((eq p).trans (B.center _ hp))
  · intro p
    constructor
    · rw [← show (0:ℝ) ≤ (u p).2.val ↔ 0 ≤ p.2.val from Iff.rfl,← B.signed_side,← eq]
      constructor
      · rintro hp ⟨z,hz,ez⟩
        exact hp (mem_iUnion.mpr ⟨i,z,hz,J.emb.injective ez⟩)
      · intro hp bad
        obtain ⟨j,z,hz,ez⟩ := mem_iUnion.mp bad
        by_cases hij : i = j
        · subst j
          exact hp ⟨z,hz,congrArg J.j ez⟩
        exact disjoint_left.mp (C.apart hij) (subset_closure (hf p))
          (subset_closure ((C.room j).2 ⟨z,ez⟩))
    · change _ ↔ (u p).2.val ≤ 0
      rw [← Widen.Signed.side,← eq]
      change _ ↔ _ ∈ range (J.j ∘ T.foot i)
      rw [range_comp,J.emb.injective.mem_set_image]

theorem seams (C : AttachmentCharts T) (hq : 0 < q) :
    ∃ r : ℝ, 0 < r ∧ Nonempty (∀ i, Seam T i r) := by
  have h := eventually_all.mpr (seam_small C hq)
  obtain ⟨r,hr,hs⟩ := (eventually_mem_nhdsWithin.and h).exists
  exact ⟨r,hr,⟨fun i => (hs i).some⟩⟩

theorem kept_compact (C : AttachmentCharts T) : CompactSpace ↥T.keptSet := by
  let := T.compact
  obtain ⟨J⟩ := Widen.extension T.N T.compact
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  apply IsOpen.isClosed_compl
  apply isOpen_iUnion
  intro i
  have h := (openImage (framing C J i)).preimage J.emb.continuous
  change IsOpen (J.j ⁻¹' ((J.j ∘ T.foot i) '' _)) at h
  rwa [image_comp,J.emb.injective.preimage_image] at h

namespace Pieces
variable {H : T.Replacement} (P : Pieces H)

theorem low : P.reverse.low = T.high := by
  change range (fun x => P.cyl (x,0)) = _
  rw [funext P.zero,H.image]

def keepEquiv : ↥T.keptSet ≃ₜ ↥P.reverse.keptSet :=
  H.kept.toHomeomorph.trans (Homeomorph.setCongr H.reverse_kept)

theorem keep_val (y : ↥P.reverse.keptSet) :
    H.keep (P.keepEquiv.symm y) = y.val :=
  congrArg Subtype.val (P.keepEquiv.apply_symm_apply y)

def back (y : ↥P.reverse.keptSet) : T.N.X := (P.keepEquiv.symm y).val

theorem back_range : range P.back = T.keptSet := by
  refine Subset.antisymm (by rintro _ ⟨y,rfl⟩; exact (P.keepEquiv.symm y).property) ?_
  intro x hx
  exact ⟨P.keepEquiv ⟨x,hx⟩,congrArg Subtype.val (P.keepEquiv.symm_apply_apply _)⟩

theorem cover (x : T.N.X) : x ∈ range P.back ∨ ∃ i, x ∈ range (T.foot i) := by
  rw [P.back_range]
  by_cases hx : x ∈ ⋃ i, T.foot i '' {z | ‖z.2.val‖ < 1}
  · obtain ⟨i,z,_,rfl⟩ := mem_iUnion.mp hx
    exact Or.inr ⟨i,z,rfl⟩
  exact Or.inl hx

theorem one_back (y : ↥P.reverse.keptSet) : P.cyl (y.val,1) = T.cyl (P.back y,0) := by
  simpa only [back,P.keep_val] using P.one (P.keepEquiv.symm y)

theorem high : P.reverse.high = T.low := by
  ext x
  constructor
  · rintro (⟨⟨y,t⟩,⟨ht,hy⟩,rfl⟩|hd)
    · change t = 1 at ht
      subst t
      exact ⟨_,(P.one_back ⟨y,hy⟩).symm⟩
    obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hd
    exact ⟨_,(P.free i (⟨p.2.val,hp⟩,p.1)).symm⟩
  · rintro ⟨u,rfl⟩
    rcases P.cover u with ⟨y,rfl⟩|⟨i,w,rfl⟩
    · exact Or.inl ⟨(y.val,1),⟨rfl,y.property⟩,P.one_back y⟩
    exact Or.inr (mem_iUnion.mpr ⟨i,SurgeryData.free w,w.1.property,P.free i w⟩)

theorem back_meet (y : ↥P.reverse.keptSet) (i : Fin m) (w : Wall k q) :
    P.back y = T.foot i w ↔ ∃ z : Rim q k,
      y.val = P.reverse.foot i (rim z) ∧ w = rim z.swap := by
  constructor
  · intro eq
    have h : ‖w.2.val‖ = 1 := w.2.property.eq_or_lt.resolve_right fun lt =>
      (P.keepEquiv.symm y).property (mem_iUnion.mpr ⟨i,w,lt,eq.symm⟩)
    let z : Rim k q := (w.1,⟨w.2.val,h⟩)
    exact ⟨z.swap,(P.keep_val y).symm.trans
      ((H.meet _ i _).mpr ⟨z,eq,rfl⟩),rfl⟩
  · rintro ⟨z,eq,rfl⟩
    obtain ⟨u,hu,he⟩ := (H.meet _ i _).mp ((P.keep_val y).trans eq)
    have e : z.swap = u := Prod.ext (Subtype.ext (congrArg (fun w : Wall q k => w.2.val) he))
      (congrArg Prod.fst he)
    rw [e]
    exact hu

theorem back_quotient (C : AttachmentCharts T) :
    IsQuotientMap (Sum.elim P.back (Function.uncurry T.foot)) := by
  let := kept_compact C
  let := P.keepEquiv.compactSpace
  let : T2Space T.N.X := T.N.smooth.topologicalManifold.hausdorff
  have co : Continuous (Sum.elim P.back (Function.uncurry T.foot)) :=
    (continuous_subtype_val.comp P.keepEquiv.symm.continuous).sumElim
      (continuous_prod_of_discrete_left.mpr fun i => (T.framed i).1.continuous)
  apply co.isClosedMap.isQuotientMap co
  intro x
  rcases P.cover x with ⟨y,rfl⟩|⟨i,w,rfl⟩
  · exact ⟨.inl y,rfl⟩
  exact ⟨.inr (i,w),rfl⟩

def replacement (C : AttachmentCharts T) {r : ℝ} (hr : 0 < r) (B : ∀ i, Seam T i r) :
    P.reverse.Replacement where
  M := T.N
  compact := T.compact
  upper x := T.cyl (x,0)
  emb := T.cylinder.comp (isEmbedding_graph continuous_const)
  image := P.high.symm
  smooth := T.bottom
  side := Set.ext fun x => T.fixed (x,0)
  keep := P.back
  insert := T.foot
  kept := IsEmbedding.subtypeVal.comp P.keepEquiv.symm.isEmbedding
  inserted i := (T.framed i).1
  apart := T.apart
  keepSmooth y n s f x _ := by
    have e : H.keep ∘ (P.keepEquiv.symm ∘ f) = Subtype.val ∘ f :=
      funext fun z => P.keep_val (f z)
    have h := H.keepSmooth _ n s (P.keepEquiv.symm ∘ f) x rfl
    rw [e] at h
    exact h.symm
  insertSmooth i := (T.framed i).2
  meet := P.back_meet
  quotientMap := P.back_quotient C
  oldEnd y := (P.one_back y).symm
  newEnd i w := (P.free i w).symm
  width := r
  pos := hr
  seam i := (B i).map
  product i := (B i).product
  center i := (B i).center
  sides i p := by rw [P.back_range]; exact (B i).sides p

theorem faces [T2Space X] (reg : P.reverse.region = T.region)
    (core : ∀ i, range (fun x => P.disk i (LayerData.axis k q x).swap) = T.extendedCore i)
    (cocore : ∀ i, range (fun x => T.disk i (LayerData.axis q k x).swap) =
      P.reverse.extendedCore i) :
    FacesReversed T P.reverse := by
  refine faces_of_axes H _ reg P.low P.high
    (fun i w => (P.zero _).trans (H.newEnd i w))
    (fun i w => (P.free i w).symm) ?_ core cocore
  intro x y e
  have eq : H.keep x = y.val := H.emb.injective ((H.oldEnd x).trans (e.trans (P.zero _)))
  change P.cyl (y.val,1) = _
  rw [← eq,P.one]

theorem reversal_of_faces (E : T.Enlargement)
    (V : Set X) (dis : ∀ i, Disjoint V (E.block i))
    (exterior : ∀ x : ↥T.keptSet, x.val ∈ E.outside →
      ∀ t, P.cyl (H.keep x,t) = T.cyl (x.val,unitInterval.symm t))
    (inside : ∀ i, range (P.disk i) ⊆ E.block i)
    (reg : P.reverse.region = T.region)
    (marks : FacesReversed T P.reverse)
    (hr : Rounded P.reverse) : Reversal V T P.reverse := by
  refine ⟨P.low,P.high,reg,hr,⟨_,HEq.rfl,marks⟩,?_,
    fun i => (dis i).mono_right (inside i)⟩
  intro z hz
  have far (i) : z ∉ E.footprint i := fun h =>
    disjoint_left.mp (dis i) (hz 0) (Or.inl ⟨(z,0),h,rfl⟩)
  have keep : z ∈ T.keptSet := by
    intro bad
    obtain ⟨i,w,_,e⟩ := mem_iUnion.mp bad
    exact far i (Or.inl ⟨w,e⟩)
  have out : z ∈ E.outside := by
    intro bad
    obtain ⟨i,hi⟩ := mem_iUnion.mp bad
    exact far i (interior_subset hi)
  exact ⟨_,exterior ⟨z,keep⟩ out⟩

theorem reversal [T2Space X] (E : T.Enlargement)
    (V : Set X) (dis : ∀ i, Disjoint V (E.block i))
    (exterior : ∀ x : ↥T.keptSet, x.val ∈ E.outside →
      ∀ t, P.cyl (H.keep x,t) = T.cyl (x.val,unitInterval.symm t))
    (inside : ∀ i, range (P.disk i) ⊆ E.block i)
    (reg : P.reverse.region = T.region)
    (core : ∀ i, range (fun x => P.disk i (LayerData.axis k q x).swap) = T.extendedCore i)
    (cocore : ∀ i, range (fun x => T.disk i (LayerData.axis q k x).swap) =
      P.reverse.extendedCore i)
    (hr : Rounded P.reverse) : Reversal V T P.reverse :=
  P.reversal_of_faces E V dis exterior inside reg (P.faces reg core cocore) hr

end Pieces

namespace Tubes
variable (C : AttachmentCharts T)

theorem cover (y : C.H.M.X) :
    y ∈ range C.H.keep ∨ ∃ i, y ∈ range (C.H.insert i) := by
  obtain ⟨x,rfl⟩ := C.H.quotientMap.surjective y
  cases x with
  | inl x => exact Or.inl ⟨x,rfl⟩
  | inr z => exact Or.inr ⟨z.1,z.2,rfl⟩

theorem keep_mem (i : Fin m) {U : Set T.N.X} (hu : C.tube i ⊆ U) (x : ↥T.keptSet) :
    C.H.keep x ∈ transfer C i U ↔ x.val ∈ U := by
  refine ⟨?_,fun hx => Or.inr ⟨x,hx,rfl⟩⟩
  rintro (⟨w,e⟩|⟨z,hz,e⟩)
  · obtain ⟨p,hp,_⟩ := (C.H.meet _ _ _).mp e.symm
    exact hu ((C.room i).2 ⟨_,hp.symm⟩)
  · exact C.H.kept.injective e ▸ (show z.val ∈ U from hz)

theorem insert_mem (i j : Fin m) {U : Set T.N.X} (hu : U ⊆ closure (C.tube i))
    (w : Wall q k) : C.H.insert j w ∈ transfer C i U ↔ i = j := by
  refine ⟨?_,by rintro rfl; exact Or.inl (mem_range_self _)⟩
  intro h
  by_contra ne
  rcases h with h|⟨x,hx,e⟩
  · exact disjoint_left.mp (C.H.apart ne) h (mem_range_self _)
  obtain ⟨p,hp,_⟩ := (C.H.meet _ _ _).mp e
  exact disjoint_left.mp (C.apart ne) (hu hx) (subset_closure ((C.room j).2 ⟨_,hp.symm⟩))

theorem room (i : Fin m) : IsOpen (tube C i) ∧ range (C.H.insert i) ⊆ tube C i := by
  let := kept_compact C
  let : T2Space C.H.M.X := C.H.M.smooth.topologicalManifold.hausdorff
  refine ⟨?_,subset_union_left⟩
  have eq : (tube C i)ᶜ = C.H.keep '' (Subtype.val ⁻¹' (C.tube i)ᶜ) ∪
      ⋃ j : {j // i ≠ j}, range (C.H.insert j.val) := by
    ext y
    constructor
    · intro h
      rcases cover C y with ⟨x,rfl⟩|⟨j,w,rfl⟩
      · exact Or.inl ⟨x,fun hx => h (Or.inr ⟨x,hx,rfl⟩),rfl⟩
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,fun e => h ((insert_mem C i j subset_closure w).mpr e)⟩,w,rfl⟩)
    · rintro (⟨x,hx,rfl⟩|h)
      · exact fun he => hx ((keep_mem C i Subset.rfl x).mp he)
      obtain ⟨j,w,rfl⟩ := mem_iUnion.mp h
      exact fun he => j.property ((insert_mem C i _ subset_closure w).mp he)
  rw [← isClosed_compl_iff,eq]
  exact (C.H.kept.continuous.isClosedMap _ ((C.room i).1.isClosed_compl.preimage
    continuous_subtype_val)).union (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (C.H.inserted j.val).continuous).isClosed)

theorem closed_sub (i : Fin m) :
    closure (tube C i) ⊆ transfer C i (closure (C.tube i)) := by
  let := kept_compact C
  let : T2Space C.H.M.X := C.H.M.smooth.topologicalManifold.hausdorff
  exact closure_minimal (union_subset_union_right _ (image_mono
    (preimage_mono subset_closure))) ((isCompact_range (C.H.inserted i).continuous).isClosed.union
      (C.H.kept.continuous.isClosedMap _ (isClosed_closure.preimage continuous_subtype_val)))

theorem apart : Pairwise fun i j => Disjoint (closure (tube C i)) (closure (tube C j)) := by
  intro i j hij
  apply Disjoint.mono (closed_sub C i) (closed_sub C j)
  apply disjoint_left.mpr
  intro y
  rcases cover C y with ⟨x,rfl⟩|⟨l,w,rfl⟩
  · rw [keep_mem C i subset_closure,keep_mem C j subset_closure]
    exact fun hi hj => disjoint_left.mp (C.apart hij) hi hj
  rw [insert_mem C i l Subset.rfl,insert_mem C j l Subset.rfl]
  exact fun hi hj => hij (hi.trans hj.symm)

theorem inside (i) : Disjoint (closure (tube C i)) (boundary C.H.M.smooth) := by
  apply Disjoint.mono_left (closed_sub C i)
  apply disjoint_left.mpr
  rintro y (h|⟨x,hx,rfl⟩) hy
  · exact disjoint_left.mp (C.H.interior_insert i) h hy
  rw [← C.H.side,mem_preimage,C.H.oldEnd,T.fixed] at hy
  exact disjoint_left.mp (C.inside i) hx hy

theorem collared (i : Fin m) : ∃ f : Rim q k × Ico (0:ℝ) 1 → C.H.M.X,
    IsEmbedding f ∧
    (∀ z, matchesAt (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
      (charts C.H.M.smooth) f z) ∧
    (∀ z, z.2.val = 0 → f z = C.H.insert i (rim z.1)) ∧
    (∀ z, f z ∈ range (C.H.insert i) ↔ z.2.val = 0) ∧
    tube C i = range (C.H.insert i) ∪ range f := by
  obtain ⟨b,eb,sb,zb,mb,tb⟩ := C.collared i
  have kept (z) : b z ∈ T.keptSet := by
    intro h
    obtain ⟨j,w,hw,e⟩ := mem_iUnion.mp h
    by_cases ne : i = j
    · subst j
      have h0 := (mb z).mp ⟨w,e⟩
      have eq := (T.framed i).1.injective (e.trans (zb z h0))
      subst w
      exact (not_lt_of_ge z.1.2.property.ge) hw
    exact disjoint_left.mp (C.apart ne)
      (subset_closure (by rw [tb]; exact Or.inr (mem_range_self z)))
      (subset_closure ((C.room j).2 ⟨w,e⟩))
  let u : Rim q k × Ico (0:ℝ) 1 → Rim k q × Ico (0:ℝ) 1 := Prod.map Prod.swap id
  let g := fun z => (⟨b (u z),kept _⟩ : ↥T.keptSet)
  have eu : IsEmbedding u := (Homeomorph.prodComm _ _).isEmbedding.prodMap .id
  have eg : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp (eb.comp eu)
  refine ⟨C.H.keep ∘ g,C.H.kept.comp eg,?_,?_,?_,?_⟩
  · intro z n s f x hx
    rw [Function.comp_assoc,← C.H.keepSmooth _ n s (g ∘ f) x rfl]
    change _ ↔ charts T.N.smooth s (b ∘ (u ∘ f)) x
    refine Iff.trans ?_ (sb _ n s (u ∘ f) x rfl)
    let flip : V q × V k × ℝ → V k × V q × ℝ := fun p => (p.2.1,p.1,p.2.2)
    let inv : V k × V q × ℝ → V q × V k × ℝ := fun p => (p.2.1,p.1,p.2.2)
    have cm : ContDiff ℝ ∞ flip := by unfold flip; fun_prop
    have ci : ContDiff ℝ ∞ inv := by unfold inv; fun_prop
    exact ⟨fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) cm.contDiffOn,
      fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) ci.contDiffOn⟩
  · intro z hz
    exact (C.H.meet _ _ _).mpr ⟨z.1.swap,zb _ hz,rfl⟩
  · intro z
    constructor
    · rintro ⟨w,e⟩
      obtain ⟨p,hp,_⟩ := (C.H.meet _ _ _).mp e.symm
      exact (mb (u z)).mp ⟨_,hp.symm⟩
    · intro hz
      exact ⟨_,((C.H.meet _ _ _).mpr ⟨z.1.swap,zb _ hz,rfl⟩).symm⟩
  · apply Subset.antisymm
    · rintro y (h|⟨x,hx,rfl⟩)
      · exact Or.inl h
      change x.val ∈ C.tube i at hx
      rw [tb] at hx
      rcases hx with ⟨w,e⟩|⟨z,e⟩
      · have h : ‖w.2.val‖ = 1 := w.2.property.eq_or_lt.resolve_right fun lt =>
          x.property (mem_iUnion.mpr ⟨i,w,lt,e⟩)
        let p : Rim k q := (w.1,⟨w.2.val,h⟩)
        exact Or.inl ⟨rim p.swap,((C.H.meet _ _ _).mpr ⟨p,e.symm,rfl⟩).symm⟩
      exact Or.inr ⟨(z.1.swap,z.2),congrArg C.H.keep (Subtype.ext e)⟩
    · rintro y (h|⟨z,rfl⟩)
      · exact Or.inl h
      exact Or.inr ⟨g z,show b (u z) ∈ C.tube i by rw [tb]; exact Or.inr (mem_range_self _),rfl⟩

end Tubes

namespace Pieces
variable (C : AttachmentCharts T) (P : Pieces C.H)

theorem exterior_ends (E : T.Enlargement) (sub : ∀ i, E.footprint i ⊆ C.tube i)
    (ext : ∀ x : ↥T.keptSet, x.val ∈ E.outside →
      ∀ t, P.cyl (C.H.keep x,t) = T.cyl (x.val,unitInterval.symm t)) :
    ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧
    ∀ y ∉ ⋃ i, Tubes.tube C i, ∀ t : I,
      (∃ z : ↥C.finish.base, z.val = P.cyl (y,0) ∧
        ∀ u : I, u.val = a*t.val → C.finish.map (z,t) = P.cyl (y,u)) ∧
      (∃ z : ↥C.start.base, z.val = P.cyl (y,1) ∧
        ∀ u : I, u.val = 1-a*t.val → C.start.map (z,t) = P.cyl (y,u)) := by
  obtain ⟨a,ha,hs,h⟩ := C.exterior
  refine ⟨a,ha,hs,?_⟩
  intro y hy t
  rcases Tubes.cover C y with ⟨x,rfl⟩|⟨i,w,rfl⟩
  · have far : x.val ∉ ⋃ i, C.tube i := by
      intro bad
      obtain ⟨i,hi⟩ := mem_iUnion.mp bad
      exact hy (mem_iUnion.mpr ⟨i,Or.inr ⟨x,hi,rfl⟩⟩)
    have out : x.val ∈ E.outside := fun bad =>
      far (iUnion_mono (fun i => interior_subset.trans (sub i)) bad)
    obtain ⟨⟨z,hz,ez⟩,w,hw,ew⟩ := h _ far t
    refine ⟨⟨w,by rw [P.zero,C.H.oldEnd,hw],?_⟩,z,by rw [P.one,hz],?_⟩
    · intro u hu
      rw [ext x out]
      exact ew _ (by change 1-u.val = _; rw [hu])
    · intro u hu
      rw [ext x out]
      exact ez _ (by change 1-u.val = _; linarith)
  exact (hy (mem_iUnion.mpr ⟨i,Or.inl (mem_range_self _)⟩)).elim

theorem rounded (E : T.Enlargement) (sub : ∀ i, E.footprint i ⊆ C.tube i)
    (ext : ∀ x : ↥T.keptSet, x.val ∈ E.outside →
      ∀ t, P.cyl (C.H.keep x,t) = T.cyl (x.val,unitInterval.symm t))
    (reg : P.reverse.region = T.region)
    {r : ℝ} (hr : 0 < r) (B : ∀ i, Seam T i r)
    (D : ∀ i, P.reverse.RimChart (P.replacement C hr B) i)
    (orig : ∀ z, P.cyl z ∉ ⋃ i, (D i).zone →
      (∀ i w, z ≠ (C.H.insert i w,1)) →
      matchesAt P.reverse.cylPlots (tests A) P.cyl z)
    (added : ∀ i p, P.disk i p ∉ (D i).zone → p ∉ range wall →
      matchesAt (handlePlots q k) (tests A) (P.disk i) p)
    (glue : ∀ i z, P.cyl (C.H.insert i z,1) ∉ (D i).zone → P.reverse.signedWall i z)
    (loc : ∀ i z, P.cyl z ∈ closure (D i).zone → z.1 ∈ Tubes.tube C i)
    (sep : ∀ i j, i ≠ j → Disjoint (D i).zone (range (P.disk j))) :
    Rounded P.reverse := by
  refine ⟨⟨(Nat.add_comm q k).trans C.dim,_,D,orig,added,glue,Tubes.tube C,
    Tubes.room C,Tubes.collared C,Tubes.apart C,Tubes.inside C,loc,sep,C.finish,C.start,
    ?_,?_,exterior_ends C P E sub ext⟩⟩
  · rw [P.low,reg]; exact C.top
  · rw [P.high,reg]; exact C.bottom

end Pieces

namespace Pieces
variable (C : AttachmentCharts T) (P : Pieces C.H) (E : T.Enlargement)

theorem region_of_sweeps
    (ext : ∀ x : ↥T.keptSet, x.val ∈ E.outside →
      ∀ t, P.cyl (C.H.keep x,t) = T.cyl (x.val,unitInterval.symm t))
    (blocks : ∀ i, sweep C P E i = E.block i) : P.reverse.region = T.region := by
  have b (i) : sweep C P E i ⊆ T.region := by
    rw [blocks]
    rintro x (⟨z,_,rfl⟩|h)
    · exact Or.inl (mem_range_self _)
    exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)
  have a (i) : E.block i ⊆ P.reverse.region := by
    rw [← blocks]
    rintro x (⟨z,_,rfl⟩|h)
    · exact Or.inl (mem_range_self _)
    exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)
  apply Subset.antisymm
  · rintro x (⟨⟨y,t⟩,rfl⟩|h)
    · rcases Tubes.cover C y with ⟨z,rfl⟩|⟨i,w,rfl⟩
      · by_cases out : z.val ∈ E.outside
        · exact Or.inl ⟨_,(ext z out t).symm⟩
        obtain ⟨i,hi⟩ := mem_iUnion.mp (not_not.mp out)
        exact b i (Or.inl ⟨(C.H.keep z,t),Or.inr ⟨z,show z.val ∈ E.footprint i from interior_subset hi,rfl⟩,rfl⟩)
      exact b i (Or.inl ⟨(C.H.insert i w,t),Or.inl (mem_range_self _),rfl⟩)
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact b i (Or.inr hi)
  rintro x (⟨⟨z,t⟩,rfl⟩|h)
  · by_cases out : z ∈ E.outside
    · have hz : z ∈ T.keptSet := by
        intro bad
        obtain ⟨i,w,_,e⟩ := mem_iUnion.mp bad
        exact out (mem_iUnion.mpr ⟨i,Widen.foot_inside E i ⟨w,e⟩⟩)
      exact Or.inl ⟨(C.H.keep ⟨z,hz⟩,unitInterval.symm t),
        (ext ⟨z,hz⟩ out _).trans (by rw [unitInterval.symm_symm])⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (not_not.mp out)
    exact a i (Or.inl ⟨(z,t),show z ∈ E.footprint i from interior_subset hi,rfl⟩)
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact a i (Or.inr hi)

end Pieces

/-- Data still to construct in the enlarged blocks. The seam width may be
chosen after the enlarged blocks, and before the normal-plane charts. -/
structure Splitting (C : AttachmentCharts T) (E : T.Enlargement) where
  P : Pieces C.H
  exterior : ∀ x : ↥T.keptSet, x.val ∈ E.outside →
    ∀ t, P.cyl (C.H.keep x,t) = T.cyl (x.val,unitInterval.symm t)
  blocks : ∀ i, Pieces.sweep C P E i = E.block i
  r : ℝ
  hr : 0 < r
  B : ∀ i, Seam T i r
  D : ∀ i, P.reverse.RimChart (P.replacement C hr B) i
  orig : ∀ z, P.cyl z ∉ ⋃ i, (D i).zone →
      (∀ i w, z ≠ (C.H.insert i w,1)) →
      matchesAt P.reverse.cylPlots (tests A) P.cyl z
  added : ∀ i p, P.disk i p ∉ (D i).zone → p ∉ range wall →
      matchesAt (handlePlots q k) (tests A) (P.disk i) p
  glue : ∀ i z, P.cyl (C.H.insert i z,1) ∉ (D i).zone → P.reverse.signedWall i z
  loc : ∀ i z, P.cyl z ∈ closure (D i).zone → z.1 ∈ Tubes.tube C i
  sep : ∀ i j, i ≠ j → Disjoint (D i).zone (range (P.disk j))

namespace RadialTurn

open unitInterval
/-- Scaling the first direction of the output. -/
def factor (a b : ℝ) : ℝ :=
  if b ≤ a then 1/2 else if b ≤ 2*a then 3/2 - a/b else 1

def expand (a b : ℝ) : ℝ :=
  if b ≤ a then 1 else if b ≤ 2*a then b/a else 2

lemma factor_bounds {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    factor a b ∈ Icc (1/2 : ℝ) 1 := by
  unfold factor
  split
  · constructor <;> norm_num
  split
  · have pos : 0 < b := by linarith
    constructor
    · linarith [(div_le_iff₀ pos).mpr (show a ≤ 1*b by linarith)]
    · linarith [(le_div_iff₀ pos).mpr (show 1/2*b ≤ a by linarith)]
  constructor <;> norm_num

lemma expand_bounds {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    expand a b ∈ Icc (1:ℝ) 2 := by
  unfold expand
  split
  · constructor <;> norm_num
  split
  · have pos : 0 < a := by linarith
    exact ⟨(le_div_iff₀ pos).mpr (by linarith),(div_le_iff₀ pos).mpr (by linarith)⟩
  constructor <;> norm_num

lemma expand_mul {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    expand a b * a = max a (min b (2*a)) := by
  unfold expand
  split
  · rw [one_mul,max_eq_left ((min_le_left _ _).trans (by assumption))]
  split
  · rw [div_mul_cancel₀ _ (by linarith : a ≠ 0),min_eq_left (by assumption),max_eq_right (by linarith)]
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]

def turn (p : Handle q k) : Handle k q :=
  (⟨factor ‖p.1.val‖ ‖p.2.val‖ • p.2.val,by
    obtain ⟨lo,hi⟩ := factor_bounds (norm_nonneg p.1.val) (norm_nonneg p.2.val)
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ factor _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans p.2.property⟩,
   ⟨expand ‖p.1.val‖ ‖p.2.val‖ • p.1.val,by
    obtain ⟨lo,hi⟩ := expand_bounds (norm_nonneg p.1.val) (norm_nonneg p.2.val)
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ expand _ _),
      expand_mul (norm_nonneg _) (norm_nonneg _)]
    exact max_le p.1.property ((min_le_left _ _).trans p.2.property)⟩)

lemma reciprocals {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let x := factor a b * b
    let y := expand a b * a
    factor x y * expand a b = 1 ∧ expand x y * factor a b = 1 := by
  dsimp only
  by_cases h : b ≤ a
  · rw [show factor a b = 1/2 by simp [factor,h],show expand a b = 1 by simp [expand,h]]
    rcases h.eq_or_lt with rfl|lt
    · norm_num [factor,expand,ite_eq_right (show ¬ 1*b ≤ 1/2*b by linarith),
        show ¬ b ≤ 1/2*b by linarith]
      constructor <;> intro <;> field_simp; ring
    simp only [factor,expand,ite_eq_right (show ¬ 1*a ≤ 1/2*b by linarith),
      ite_eq_right (show ¬ 1*a ≤ 2*(1/2*b) by linarith)]
    norm_num
  by_cases g : b ≤ 2*a
  · rw [show factor a b = 3/2-a/b by simp [factor,h,g],
        show expand a b = b/a by simp [expand,h,g],div_mul_cancel₀ _ ha.ne',
        sub_mul,div_mul_cancel₀ _ hb.ne']
    rcases g.eq_or_lt with rfl|lt
    · simp only [factor,expand,ite_eq_left (show 2*a ≤ 3/2*(2*a)-a by linarith)]
      constructor <;> field_simp; ring
    simp only [factor,expand,ite_eq_right (show ¬ b ≤ 3/2*b-a by linarith),
      ite_eq_left (show b ≤ 2*(3/2*b-a) by linarith)]
    have pos : 0 < 3/2*b-a := by linarith
    constructor
    · field_simp; ring
    · rw [div_mul_eq_mul_div,div_eq_iff pos.ne']; field_simp
  rw [show factor a b = 1 by simp [factor,h,g],show expand a b = 2 by simp [expand,h,g]]
  simp [factor,expand,show 2*a ≤ b by linarith]

lemma turn_axis (x : Disk q) :
    turn (LayerData.axis q k x) = (LayerData.axis q k x).swap := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [turn,LayerData.axis,expand,norm_nonneg]

lemma turn_axis' (x : Disk k) :
    turn (LayerData.axis k q x).swap = LayerData.axis k q x := by
  by_cases h : x.val = 0
  · apply Prod.ext <;> apply Subtype.ext <;> simp [turn,LayerData.axis,h]
  have p := norm_pos_iff.mpr h
  apply Prod.ext <;> apply Subtype.ext <;> simp [turn,LayerData.axis,factor,p.not_ge]

lemma twice (p : Handle q k) : turn (turn p) = p := by
  by_cases h : p.1.val = 0
  · have e : p = (LayerData.axis k q p.2).swap := Prod.ext (Subtype.ext h) rfl
    exact (congrArg (fun z => turn (turn z)) e).trans (by rw [turn_axis',turn_axis]; exact e.symm)
  by_cases g : p.2.val = 0
  · have e : p = LayerData.axis q k p.1 := Prod.ext rfl (Subtype.ext g)
    exact (congrArg (fun z => turn (turn z)) e).trans (by rw [turn_axis,turn_axis']; exact e.symm)
  have ha := norm_pos_iff.mpr h
  have hb := norm_pos_iff.mpr g
  obtain ⟨f,e⟩ := reciprocals ha hb
  have hf := (factor_bounds ha.le hb.le).1
  have he := (expand_bounds ha.le hb.le).1
  apply Prod.ext <;> apply Subtype.ext <;> simp only [turn,norm_smul,
    Real.norm_of_nonneg (show 0 ≤ factor ‖p.1.val‖ ‖p.2.val‖ by linarith),
    Real.norm_of_nonneg (show 0 ≤ expand ‖p.1.val‖ ‖p.2.val‖ by linarith),
    smul_smul,f,e,one_smul]

lemma factor_clip {a b : ℝ} (h : 0 < b) :
    factor a b = max (1/2) (min (3/2-a/b) 1) := by
  unfold factor
  split
  · rw [max_eq_left]
    exact (min_le_left _ _).trans (by linarith [(le_div_iff₀ h).mpr (show 1*b ≤ a by linarith)])
  split
  · rw [min_eq_left (by linarith [(le_div_iff₀ h).mpr (show 1/2*b ≤ a by linarith)]),
      max_eq_right (by linarith [(div_le_iff₀ h).mpr (show a ≤ 1*b by linarith)])]
  rw [min_eq_right (by linarith [(div_le_iff₀ h).mpr (show a ≤ 1/2*b by linarith)]),
    max_eq_right (by norm_num)]

lemma expand_clip {a b : ℝ} (h : 0 < a) :
    expand a b = max 1 (min (b/a) 2) := by
  unfold expand
  split
  · rw [max_eq_left]
    exact (min_le_left _ _).trans ((div_le_iff₀ h).mpr (by linarith))
  split
  · rw [min_eq_left ((div_le_iff₀ h).mpr (by linarith)),max_eq_right ((le_div_iff₀ h).mpr (by linarith))]
  rw [min_eq_right ((le_div_iff₀ h).mpr (by linarith)),max_eq_right (by norm_num)]

lemma continuous_turn : Continuous (turn : Handle q k → Handle k q) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    have eq : (fun z : Handle q k => factor ‖z.1.val‖ ‖z.2.val‖ • z.2.val) =
        fun z => max (1/2:ℝ) (min (3/2-‖z.1.val‖/‖z.2.val‖) 1) • z.2.val := by
      funext z
      by_cases h : z.2.val = 0
      · simp [h]
      rw [factor_clip (norm_pos_iff.mpr h)]
    change Continuous (fun z : Handle q k => factor ‖z.1.val‖ ‖z.2.val‖ • z.2.val)
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases h : p.2.val = 0
    · unfold ContinuousAt
      simp only [h,smul_zero]
      apply squeeze_zero_norm (a := fun z : Handle q k => ‖z.2.val‖)
      · intro z
        obtain ⟨lo,hi⟩ := factor_bounds (norm_nonneg z.1.val) (norm_nonneg z.2.val)
        rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ factor _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) hi
      simpa [h] using (show Continuous fun z : Handle q k => ‖z.2.val‖ by fun_prop).tendsto p
    rw [eq]
    fun_prop (disch := exact norm_ne_zero_iff.mpr h)
  · apply Continuous.subtype_mk
    have eq : (fun z : Handle q k => expand ‖z.1.val‖ ‖z.2.val‖ • z.1.val) =
        fun z => max 1 (min (‖z.2.val‖/‖z.1.val‖) 2) • z.1.val := by
      funext z
      by_cases h : z.1.val = 0
      · simp [h]
      rw [expand_clip (norm_pos_iff.mpr h)]
    change Continuous (fun z : Handle q k => expand ‖z.1.val‖ ‖z.2.val‖ • z.1.val)
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases h : p.1.val = 0
    · unfold ContinuousAt
      simp only [h,smul_zero]
      apply squeeze_zero_norm (a := fun z : Handle q k => 2 * ‖z.1.val‖)
      · intro z
        obtain ⟨lo,hi⟩ := expand_bounds (norm_nonneg z.1.val) (norm_nonneg z.2.val)
        rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ expand _ _)]
        exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
      simpa [h] using (show Continuous fun z : Handle q k => 2 * ‖z.1.val‖ by fun_prop).tendsto p
    rw [eq]
    fun_prop (disch := exact norm_ne_zero_iff.mpr h)

def exchange : Handle q k ≃ₜ Handle k q :=
  ⟨⟨turn,turn,twice,twice⟩,continuous_turn,continuous_turn⟩

lemma at_wall (w : Wall q k) :
    turn (wall w) = innerDisk (SurgeryData.free w) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [turn,wall,factor,expand,w.1.property,w.2.property,innerDisk,SurgeryData.free]

lemma at_rim (z : Rim q k) (t : I) :
    turn (outerDisk (rim z,t)) = outerDisk (rim z.swap,σ t) := by
  let a := 1-t.val/2
  have ha : 0 < a := by unfold a; linarith [t.property.2]
  have bound : 1 ≤ 2*a := by unfold a; linarith [t.property.2]
  have lef : a ≤ 1 := by unfold a; linarith [t.property.1]
  have hf : factor a 1 = 1-(σ t).val/2 := by
    change _ = 1-(1-t.val)/2
    unfold factor
    split
    · unfold a at *; linarith
    rw [div_one]
    unfold a; ring
  have he : expand a 1 * a = 1 := by
    rw [expand_mul ha.le zero_le_one,min_eq_left bound,max_eq_right lef]
  apply Prod.ext <;> apply Subtype.ext
  · change factor ‖(outerDisk (rim z,t)).1.val‖ ‖z.2.val‖ • z.2.val = _
    rw [outer_norm,z.2.property,hf]; rfl
  change expand ‖(outerDisk (rim z,t)).1.val‖ ‖z.2.val‖ • a • z.1.val = _
  rw [outer_norm,z.2.property,smul_smul,he,one_smul]; rfl

variable (T) [T2Space X]

def b (i : Fin m) := (exists_stretched T i).choose
lemma stretched (i) : T.Stretched i (b T i) := (exists_stretched T i).choose_spec

def block (i : Fin m) : Handle q k → X := b T i ∘ turn

lemma block_emb (i) : IsEmbedding (block T i) :=
  (stretched T i).1.comp exchange.isEmbedding

lemma block_range (i) :
    range (block T i) = T.cyl '' {z | z.1 ∈ range (T.foot i)} ∪ range (T.disk i) := by
  rw [block,range_comp,show range (turn : Handle q k → Handle k q) = univ from
    range_eq_univ.mpr exchange.surjective,image_univ,(stretched T i).2.2.2]

lemma inner (i) (p : Handle k q) : b T i (innerDisk p) = T.disk i p := by
  apply (stretched T i).2.1
  change p.1.val = (2:ℝ) • (1/2:ℝ) • p.1.val
  rw [smul_smul]; norm_num

lemma outer (i) (w : Wall k q) (t : I) :
    b T i (outerDisk (w,t)) = T.cyl (T.foot i w,t) :=
  (stretched T i).2.2.1 _ w t rfl

lemma block_rim (i) (z : Rim q k) (t : I) :
    block T i (outerDisk (rim z,t)) = T.cyl (T.foot i (rim z.swap),σ t) := by
  rw [block,Function.comp_apply,at_rim,outer]

lemma block_free (i) (w : Wall k q) :
    block T i (innerDisk (SurgeryData.free w)) = T.cyl (T.foot i w,0) := by
  rw [block,Function.comp_apply,← at_wall,twice,← outer]
  have e : outerDisk (w,0) = wall w := Prod.ext (Subtype.ext (by simp [outerDisk,wall])) rfl
  rw [e]

lemma block_wall (i) (w : Wall q k) :
    block T i (outerDisk (w,0)) = T.disk i (SurgeryData.free w) := by
  have e : outerDisk (w,0) = wall w := Prod.ext (Subtype.ext (by simp [outerDisk,wall])) rfl
  rw [block,Function.comp_apply,e,at_wall,inner]

lemma cylinder_mem (i) (z : T.N.X × I) :
    T.cyl z ∈ range (block T i) ↔ z.1 ∈ range (T.foot i) := by
  rw [block_range]
  refine ⟨?_,fun h => Or.inl ⟨z,h,rfl⟩⟩
  rintro (⟨p,hp,e⟩|⟨p,e⟩)
  · exact T.cylinder.injective e ▸ (show p.1 ∈ range (T.foot i) from hp)
  obtain ⟨w,rfl,_⟩ := (T.glue i z p).mp e.symm
  exact mem_range_self _

lemma unique {i j : Fin m} {p z} (e : block T i p = block T j z) : i = j := by
  have same {x} (hi : x ∈ range (block T i)) (hj : x ∈ range (block T j)) : i = j := by
    by_contra ne
    have h : x ∈ range (block T i) := hi
    rw [block_range] at hi
    rcases hi with ⟨u,hu,rfl⟩|hi
    · exact disjoint_left.mp (T.apart ne) hu ((cylinder_mem T j u).mp hj)
    rw [block_range] at hj
    rcases hj with ⟨u,hu,rfl⟩|hj
    · exact disjoint_left.mp (T.apart ne) ((cylinder_mem T i u).mp h) hu
    exact disjoint_left.mp (T.separate ne) hi hj
  exact same (mem_range_self p) ⟨z,e.symm⟩

lemma off (i) : Disjoint (range (block T i)) S := by
  rw [block_range]
  refine disjoint_union_left.mpr ⟨disjoint_left.mpr ?_,T.away _⟩
  rintro _ ⟨p,hp,rfl⟩ hs
  exact disjoint_left.mp (T.interiorFeet i) hp ((T.fixed p).mp hs)

variable {T} (C : AttachmentCharts T)

omit [T2Space X] in
lemma index_eq {i j : Fin m} {u v} (e : C.H.insert i u = C.H.insert j v) :
    i = j := by
  by_contra ne
  exact disjoint_left.mp (C.H.apart ne) (mem_range_self u) ⟨v,e.symm⟩

lemma at_keep (x : ↥T.keptSet) (i) (t : I) (p : Handle q k)
    (he : T.cyl (x.val,σ t) = block T i p) :
    ∃ z : Rim q k, C.H.keep x = C.H.insert i (rim z) ∧ outerDisk (rim z,t) = p := by
  obtain ⟨w,hw⟩ := (cylinder_mem T i _).mp ⟨p,he.symm⟩
  have hn : ‖w.2.val‖ = 1 := w.2.property.eq_or_lt.resolve_right fun lt =>
    x.property (mem_iUnion.mpr ⟨i,w,lt,hw⟩)
  let z : Rim q k := (⟨w.2.val,hn⟩,w.1)
  refine ⟨z,(C.H.meet _ _ _).mpr ⟨z.swap,hw.symm,rfl⟩,(block_emb T i).injective ?_⟩
  rw [block_rim]
  exact (congrArg (fun y => T.cyl (y,σ t)) hw).trans he

lemma value (p : C.H.M.X × I) : ∃ x : X,
    (∀ y, p.1 = C.H.keep y → x = T.cyl (y.val,σ p.2)) ∧
    (∀ i w, p.1 = C.H.insert i w → x = block T i (outerDisk (w,p.2))) := by
  rcases p with ⟨y,t⟩
  rcases Tubes.cover C y with ⟨u,rfl⟩|⟨i,w,rfl⟩
  · refine ⟨T.cyl (u.val,σ t),fun v e => by rw [C.H.kept.injective e],?_⟩
    intro i w e
    obtain ⟨z,hz,rfl⟩ := (C.H.meet _ _ _).mp e
    rw [block_rim,hz]; rfl
  refine ⟨block T i (outerDisk (w,t)),?_,?_⟩
  · intro u e
    obtain ⟨z,hz,rfl⟩ := (C.H.meet _ _ _).mp e.symm
    rw [block_rim,hz]; rfl
  intro j v e
  obtain rfl := index_eq C e
  rw [(C.H.inserted i).injective e]

def cyl (p : C.H.M.X × I) := (value C p).choose

lemma keep (y : ↥T.keptSet) (t : I) : cyl C (C.H.keep y,t) = T.cyl (y.val,σ t) :=
  (value C _).choose_spec.1 y rfl

lemma insert (i) (w : Wall q k) (t : I) :
    cyl C (C.H.insert i w,t) = block T i (outerDisk (w,t)) :=
  (value C _).choose_spec.2 i w rfl

lemma cyl_cont : Continuous (cyl C) := by
  let := kept_compact C
  let : T2Space C.H.M.X := C.H.M.smooth.topologicalManifold.hausdorff
  let f := Sum.elim C.H.keep (Function.uncurry C.H.insert)
  let j := Prod.map f (id : I → I)
  have cj : Continuous j := C.H.quotientMap.continuous.prodMap continuous_id
  have sj : Function.Surjective j := C.H.quotientMap.surjective.prodMap Function.surjective_id
  apply (cj.isClosedMap.isQuotientMap cj sj).continuous_iff.mpr
  let l := fun p : ↥T.keptSet × I => T.cyl (p.1.val,σ p.2)
  let r := fun p : (Fin m × Wall q k) × I => block T p.1.1 (outerDisk (p.1.2,p.2))
  have cl : Continuous l := T.cylinder.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (symmHomeomorph.continuous.comp continuous_snd))
  have cr : Continuous r := by
    have c : Continuous (Function.uncurry (block T)) :=
      continuous_prod_of_discrete_left.mpr fun i => (block_emb T i).continuous
    exact c.comp (show Continuous (fun p : (Fin m × Wall q k) × I =>
      (p.1.1,outerDisk (p.1.2,p.2))) by unfold outerDisk; fun_prop)
  have e : cyl C ∘ j = Sum.elim l r ∘ Homeomorph.sumProdDistrib := by
    funext ⟨a,t⟩
    cases a with
    | inl x => exact keep C x t
    | inr w => exact insert C _ _ _
  rw [e]
  exact (cl.sumElim cr).comp (Homeomorph.continuous _)

lemma from_insert (y : C.H.M.X) (t : I) (i) (p : Handle q k)
    (e : cyl C (y,t) = block T i p) :
    ∃ w, y = C.H.insert i w ∧ outerDisk (w,t) = p := by
  rcases Tubes.cover C y with ⟨u,rfl⟩|⟨j,w,rfl⟩
  · rw [keep] at e
    obtain ⟨z,hz,h⟩ := at_keep C u i t p e
    exact ⟨_,hz,h⟩
  rw [insert] at e
  obtain rfl := unique T e
  exact ⟨w,rfl,(block_emb T _).injective e⟩

lemma cylinder : IsEmbedding (cyl C) := by
  let := C.H.compact
  refine ((cyl_cont C).isClosedEmbedding ?_).isEmbedding
  rintro ⟨x,s⟩ ⟨y,t⟩ he
  have aux {x y : C.H.M.X} {s t : I} (e : cyl C (x,s) = cyl C (y,t))
      (i) (w) (h : C.H.insert i w = y) : (x,s) = (y,t) := by
    subst y
    rw [insert] at e
    obtain ⟨v,rfl,ev⟩ := from_insert C x s _ _ e
    exact congrArg (Prod.map (C.H.insert i) id) (outer_inj ev)
  rcases Tubes.cover C y with ⟨u,rfl⟩|⟨i,w,h⟩
  · rcases Tubes.cover C x with ⟨v,rfl⟩|⟨i,w,h⟩
    · rw [keep,keep] at he
      have eq := T.cylinder.injective he
      exact Prod.ext (congrArg C.H.keep (Subtype.ext (congrArg Prod.fst eq)))
        (symmHomeomorph.injective (congrArg Prod.snd eq))
    exact (aux he.symm i w h).symm
  exact aux he i w h

lemma cyl_zero (y : C.H.M.X) : cyl C (y,0) = C.H.upper y := by
  rcases Tubes.cover C y with ⟨u,rfl⟩|⟨i,w,rfl⟩
  · rw [keep,symm_zero,C.H.oldEnd]
  rw [insert,block_wall,C.H.newEnd]

lemma side (p : C.H.M.X × I) : cyl C p ∈ S ↔ p.1 ∈ boundary C.H.M.smooth := by
  rcases p with ⟨y,t⟩
  rcases Tubes.cover C y with ⟨u,rfl⟩|⟨i,w,rfl⟩
  · rw [keep,← C.H.side,mem_preimage,C.H.oldEnd,T.fixed,T.fixed]
  rw [insert]
  exact iff_of_false (disjoint_left.mp (off T i) (mem_range_self _))
    (disjoint_left.mp (C.H.interior_insert i) (mem_range_self w))

lemma product (p : C.H.M.X × I) (h : p.1 ∉ ⋃ i, range (C.H.insert i)) :
    matchesAt (pair (charts C.H.M.smooth) (ambient Subtype.val)) (tests A) (cyl C) p := by
  rcases p with ⟨y,t⟩
  rcases Tubes.cover C y with ⟨x,rfl⟩|⟨i,w,rfl⟩
  case inr => exact (h (mem_iUnion.mpr ⟨i,w,rfl⟩)).elim
  have hx : x.val ∉ ⋃ i, range (T.foot i) := by
    intro bad
    obtain ⟨i,w,e⟩ := mem_iUnion.mp bad
    have hn := w.2.property.eq_or_lt.resolve_right fun lt =>
      x.property (mem_iUnion.mpr ⟨i,w,lt,e⟩)
    let z : Rim k q := (w.1,⟨w.2.val,hn⟩)
    exact h (mem_iUnion.mpr ⟨i,rim z.swap,((C.H.meet _ _ _).mpr ⟨z,e.symm,rfl⟩).symm⟩)
  let j := Prod.map C.H.keep (id : I → I)
  let P : Plots (↥T.keptSet × I) :=
    pair (fun s f a => charts T.N.smooth s (Subtype.val ∘ f) a) (ambient Subtype.val)
  have ej : IsEmbedding j := C.H.kept.prodMap .id
  have mj : ∀ z, matchesAt P (pair (charts C.H.M.smooth) (ambient Subtype.val)) j z := by
    intro z n s f a _
    exact and_congr (C.H.keepSmooth _ n s (Prod.fst ∘ f) a rfl) Iff.rfl
  have ho : range j ∈ 𝓝 (j (x,t)) := by
    let : T2Space C.H.M.X := C.H.M.smooth.topologicalManifold.hausdorff
    have o := (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (C.H.inserted i).continuous).isClosed).isOpen_compl
    apply mem_of_superset ((o.preimage (continuous_fst (Y := I))).mem_nhds
      (show j (x,t) ∈ _ from h))
    rintro ⟨v,u⟩ hv
    rcases Tubes.cover C v with ⟨z,rfl⟩|⟨i,w,rfl⟩
    · exact ⟨(z,u),rfl⟩
    exact (hv (mem_iUnion.mpr ⟨i,w,rfl⟩)).elim
  refine throughPatch ej mj (cylinder C) ?_ ?_ (x,t) ho ?_
  · intro n s f g a e
    have e₁ := e.fun_comp Prod.fst
    have e₂ := (e.fun_comp Prod.snd).fun_comp Subtype.val
    refine and_congr ⟨fun h => CollarComparison.charts_congr h e₁,
      fun h => CollarComparison.charts_congr h e₁.symm⟩ ?_
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => e₂.congr_right
  · intro n s f a hf
    exact hf.1.1.prodMk_nhds (IsEmbedding.subtypeVal.continuousAt_iff.mpr
      (CollarComparison.scalar_cont hf.2))
  · intro n s f a ha
    let v := Prod.snd ∘ f
    have time : ambient Subtype.val s v a ↔ ambient Subtype.val s (σ ∘ v) a :=
      ⟨ProductRegion.symm_plot,fun hv => by simpa [Function.comp_def] using ProductRegion.symm_plot hv⟩
    have e : (cyl C ∘ j) ∘ f = T.cyl ∘ (fun z => ((f z).1.val,σ (v z))) :=
      funext fun z => keep C _ _
    rw [e]
    exact (and_congr Iff.rfl time).trans (T.product (x.val,σ t) hx n s (fun z => ((f z).1.val,σ (v z))) a
      (by simp [v,ha]))

def disk (i : Fin m) : Handle q k → X := block T i ∘ innerDisk

lemma glue (i) (p : C.H.M.X × I) (z : Handle q k) :
    cyl C p = disk (T := T) i z ↔ ∃ w, p = (C.H.insert i w,1) ∧ wall w = z := by
  rcases p with ⟨y,t⟩
  constructor
  · intro e
    obtain ⟨w,rfl,hw⟩ := from_insert C y t i (innerDisk z) e
    obtain ⟨ht,hz⟩ := (halves_meet _ _).mp hw
    exact ⟨w,Prod.ext rfl ht,hz⟩
  rintro ⟨w,eq,rfl⟩
  rw [eq,insert,disk,Function.comp_apply,(halves_meet _ _).mpr ⟨rfl,rfl⟩]

def pieces : Pieces C.H where
  cyl := cyl C
  cylinder := cylinder C
  disk := disk (T := T)
  disks i := (block_emb T i).comp
    ((show Continuous (@innerDisk q k) by unfold innerDisk; fun_prop).isClosedEmbedding inner_inj).isEmbedding
  separate i j ne := disjoint_left.mpr (by
    rintro _ ⟨u,rfl⟩ ⟨v,e⟩; exact ne (unique T e.symm))
  glue := glue C
  fixed := side C
  away i := (off T i).mono_left (range_comp_subset_range _ _)
  product := product C
  zero := cyl_zero C
  one x := by rw [keep,symm_one]
  free := block_free T

lemma block_cover (i : Fin m) :
    range (block T i) =
      (pieces C).cyl '' {p | p.1 ∈ range (C.H.insert i)} ∪ range ((pieces C).disk i) := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨z,hz⟩ := halves_surjective p
    subst p
    cases z with
    | inl p => exact Or.inr ⟨p,rfl⟩
    | inr w => exact Or.inl ⟨(C.H.insert i w.1,w.2),mem_range_self _,insert C _ _ _⟩
  rintro (⟨⟨y,t⟩,⟨w,e⟩,rfl⟩|⟨z,rfl⟩)
  · change C.H.insert i w = y at e
    subst y
    exact ⟨_,(insert C i w t).symm⟩
  exact ⟨innerDisk z,rfl⟩

lemma dual_stretched (i) : (pieces C).reverse.Stretched i (block T i) := by
  refine ⟨block_emb T i,?_,?_,block_cover C i⟩
  · intro x y z e
    change block T i (x,z) = block T i (innerDisk (y,z))
    congr 1
    refine Prod.ext (Subtype.ext ?_) rfl
    change x.val = (1/2:ℝ) • y.val
    rw [e,smul_smul]; norm_num
  · intro x w t e
    change block T i (x,w.2) = cyl C (C.H.insert i w,t)
    rw [insert]
    exact congrArg _ (Prod.ext (Subtype.ext e) rfl)

lemma core (i) :
    range (fun x => (pieces C).disk i (LayerData.axis k q x).swap) = T.extendedCore i := by
  rw [← stretched_core (stretched T i)]
  congr 1
  funext x
  have e : innerDisk (LayerData.axis k q x).swap = (LayerData.axis k q x).swap := by
    exact Prod.ext (Subtype.ext (by simp [innerDisk,LayerData.axis])) rfl
  change b T i (turn (innerDisk (LayerData.axis k q x).swap)) = b T i _
  rw [e,turn_axis']

lemma cocore (i) :
    range (fun x => T.disk i (LayerData.axis q k x).swap) =
      (pieces C).reverse.extendedCore i := by
  rw [← stretched_core (dual_stretched C i)]
  congr 1
  funext x
  change _ = b T i (turn (LayerData.axis q k x))
  rw [turn_axis,← inner T]
  congr 1
  exact Prod.ext (Subtype.ext (by simp [innerDisk,LayerData.axis])) rfl

lemma sweep (E : T.Enlargement) (i) : Pieces.sweep C (pieces C) E i = E.block i := by
  have sub : range (block T i) ⊆ E.block i := by
    rw [block_range]
    exact union_subset_union_left _ (image_mono fun z h => Or.inl h)
  have rev : range (block T i) ⊆ Pieces.sweep C (pieces C) E i := by
    rw [block_cover C]
    exact union_subset_union_left _ (image_mono fun z h => Or.inl h)
  apply Subset.antisymm
  · rintro x (⟨⟨y,t⟩,hy,rfl⟩|h)
    · rcases hy with ⟨w,e⟩|⟨z,hz,e⟩
      · change C.H.insert i w = y at e
        subst y
        exact sub ⟨_,(insert C i w t).symm⟩
      change C.H.keep z = y at e
      subst y
      exact Or.inl ⟨(z.val,σ t),hz,(keep C z t).symm⟩
    apply sub
    rw [block_cover C]
    exact Or.inr h
  rintro x (⟨⟨z,t⟩,hz,rfl⟩|h)
  · by_cases h : z ∈ range (T.foot i)
    · exact rev ((cylinder_mem T i (z,t)).mpr h)
    have hz' : z ∈ T.keptSet := by
      intro bad
      obtain ⟨j,w,_,hw⟩ := mem_iUnion.mp bad
      by_cases he : i = j
      · subst j
        exact h ⟨w,hw⟩
      exact disjoint_left.mp (E.apart he) hz (Or.inl ⟨w,hw⟩)
    exact Or.inl ⟨(C.H.keep ⟨z,hz'⟩,σ t),Or.inr ⟨_,hz,rfl⟩,
      (keep C ⟨z,hz'⟩ _).trans (by rw [symm_symm])⟩
  apply rev
  rw [block_range]
  exact Or.inr h

lemma region (E : T.Enlargement) : (pieces C).reverse.region = T.region :=
  Pieces.region_of_sweeps C _ E (fun x _ t => keep C x t) (sweep C E)

theorem faces (E : T.Enlargement) : FacesReversed T (pieces C).reverse :=
  (pieces C).faces (region C E) (core C) (cocore C)

lemma protection (V : Set X) (hd : ∀ i, Disjoint V (range (T.disk i)))
    (sat : ∀ z : T.N.X × I, T.cyl z ∈ V → ∀ t, T.cyl (z.1,t) ∈ V) :
    (∀ z, (∀ t, T.cyl (z,t) ∈ V) → ∃ w, ∀ t, (pieces C).cyl (w,t) = T.cyl (z,σ t)) ∧
      ∀ i, Disjoint V (range ((pieces C).disk i)) := by
  have far (x : T.N.X) (hx : T.cyl (x,1) ∈ V) (i) : x ∉ range (T.foot i) := by
    rintro ⟨w,rfl⟩
    exact disjoint_left.mp (hd i) hx ⟨_,((T.glue i _ _).mpr ⟨w,rfl,rfl⟩).symm⟩
  constructor
  · intro z hz
    have hz' : z ∈ T.keptSet := by
      intro bad
      obtain ⟨i,w,_,e⟩ := mem_iUnion.mp bad
      exact far z (hz 1) i ⟨w,e⟩
    exact ⟨_,keep C ⟨z,hz'⟩⟩
  intro i
  have d : Disjoint V (range (block T i)) := by
    rw [block_range]
    refine disjoint_union_right.mpr ⟨disjoint_left.mpr ?_,hd i⟩
    rintro _ hv ⟨z,hz,rfl⟩
    exact far z.1 (sat z hv 1) i hz
  exact d.mono_right (range_comp_subset_range innerDisk (block T i))

/-- The marked trace reversal before correcting smooth structures at the walls. -/
theorem marked (C : AttachmentCharts T) (hq : 0 < q) (V : Set X) (hd : ∀ i, Disjoint V (range (T.disk i)))
    (sat : ∀ z : T.N.X × I, T.cyl z ∈ V → ∀ t, T.cyl (z.1,t) ∈ V) :
    ∃ R : Trace A S q k m, FacesReversed T R ∧ Nonempty R.Replacement ∧
      (∀ z, (∀ t, T.cyl (z,t) ∈ V) → ∃ w, ∀ t, R.cyl (w,t) = T.cyl (z,σ t)) ∧
      ∀ i, Disjoint V (range (R.disk i)) := by
  obtain ⟨E⟩ := Widen.enlarge T C.dim
  obtain ⟨r,hr,⟨B⟩⟩ := seams C hq
  exact ⟨_,faces C E,⟨(pieces C).replacement C hr B⟩,protection C V hd sat⟩

end RadialTurn

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle

namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology Set Topology SmoothManifolds.CornerData
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {d : ℕ} {L U S : Set X} {c : ℕ → ℕ}
    {W : CornerManifold (d+1) X}

/-- Reverse at the original cuts, retaining the parametrized smooth levels,
the marked side lines and the two relative disk classes. -/
theorem Sided.marked_middle (p : Sided W L U S c) (hp : SmoothSided p)
    (i : Fin (d+2)) (hq : 0 < d+1-i.val) :
    let T := p.trace i
    ∀ V : Set X, (∀ j, Disjoint V (range (T.disk j))) →
      (∀ z : T.N.X × I, T.cyl z ∈ V → ∀ t, T.cyl (z.1,t) ∈ V) →
      ∃ R : Trace (cornerAtlas W) S (d+1-i.val) i.val (c i.val),
        FacesReversed T R ∧ Nonempty R.Replacement ∧
        (∀ z, (∀ t, T.cyl (z,t) ∈ V) → ∃ w, ∀ t, R.cyl (w,t) = T.cyl (z,unitInterval.symm t)) ∧
        ∀ j, Disjoint V (range (R.disk j)) := by
  let := W.hausdorff
  obtain ⟨C⟩ := hp.1.2.1 i
  exact Trace.Middle.RadialTurn.marked C hq

end IndexGeometry.TOP08.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RadialTurn
open JointTopology HandleData Topology Set Filter Surgery.TraceCharts
open scoped unitInterval ContDiff
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {r : ℝ} {U : Set (Wall q k)}

lemma inner_turn (p : Handle q k) (h : ‖p.2.val‖ ≤ ‖p.1.val‖) :
    turn p = innerDisk p.swap := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [turn,factor,expand,h,innerDisk]

def depth (hr : r ≤ 1/2) (t : Both r) : Half (3/4) :=
  ⟨(1-t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

lemma depth_open (hr : r ≤ 1/2) : IsOpenEmbedding (depth hr) := by
  have c : Continuous (depth hr) := by unfold depth; fun_prop
  let g := fun z : Half (3/4) => 1-2*z.val
  have e : g ∘ depth hr = Subtype.val := by funext t; simp [depth,g]; ring
  have emb : IsEmbedding (depth hr) := IsEmbedding.of_comp (g := g) c
    (by unfold g; fun_prop) (by rw [e]; exact .subtypeVal)
  refine ⟨emb,?_⟩
  have im : range (depth hr) = g ⁻¹' Ioo (-r) r := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact (show (g ∘ depth hr) t ∈ Ioo (-r) r by rw [e]; exact t.property)
    · intro h
      exact ⟨⟨_,h⟩,Subtype.ext (by simp [depth,g])⟩
  rw [im]
  exact isOpen_Ioo.preimage (by unfold g; fun_prop)

def strip (U : Set (Wall q k)) (hr : r ≤ 1/2) : HandleData.Band U r → Handle k q :=
  Prod.swap ∘ diskBand (by norm_num : (3:ℝ)/4 < 1) ∘ Prod.map id (depth hr)

lemma strip_product (ho : IsOpen U) (hr : r ≤ 1/2) :
    openProduct (bandPlots U r) (handlePlots k q) (strip U hr) := by
  have hd := diskBandProduct (by norm_num : (3:ℝ)/4 < 1) ho
  refine ⟨(Homeomorph.prodComm _ _).isOpenEmbedding.comp
    (hd.1.comp (IsOpenEmbedding.id.prodMap (depth_open hr))),?_⟩
  intro z n s f x hx
  let g := Prod.map (id : U → U) (depth hr) ∘ f
  refine Iff.trans ?_ ((hd.2 _ n s g x rfl).trans ?_)
  · let a : V q × V k × ℝ → V q × V k × ℝ := fun p => (p.1,p.2.1,(1-p.2.2)/2)
    let b : V q × V k × ℝ → V q × V k × ℝ := fun p => (p.1,p.2.1,1-2*p.2.2)
    have ca : ContDiff ℝ ∞ a := by unfold a; fun_prop
    have cb : ContDiff ℝ ∞ b := by unfold b; fun_prop
    constructor
    · intro h
      exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) ca.contDiffOn
    · intro h
      obtain ⟨O,o,m,F,hF,e⟩ := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) cb.contDiffOn
      refine ⟨O,o,m,F,hF,e.trans (Eventually.of_forall fun y => ?_)⟩
      simp [Function.comp_def,g,b,depth]
      ring
  · rw [show strip U hr ∘ f = Prod.swap ∘
        (diskBand (by norm_num : (3:ℝ)/4 < 1) ∘ g) from rfl]
    change Good x (fun t => (_, _)) ↔ Good x (fun t => (_, _))
    rw [goodPair,goodPair]
    exact and_comm

variable (C : AttachmentCharts T)

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
lemma insert_open (i : Fin m) (ho : IsOpen U) (hu : U ⊆ {w | ‖w.2.val‖ < 1}) :
    IsOpenEmbedding (fun x : U => C.H.insert i x.val) := by
  let := kept_compact C
  let : T2Space C.H.M.X := C.H.M.smooth.topologicalManifold.hausdorff
  have cl : IsClosed (⋃ j : {j // i ≠ j}, range (C.H.insert j.val)) :=
      isClosed_iUnion_of_finite fun j => (isCompact_range (C.H.inserted j.val).continuous).isClosed
  refine ⟨(C.H.inserted i).comp IsEmbedding.subtypeVal,?_⟩
  have eq : (range (fun x : U => C.H.insert i x.val))ᶜ = range C.H.keep ∪
      (⋃ j : {j // i ≠ j}, range (C.H.insert j.val)) ∪ C.H.insert i '' Uᶜ := by
    ext y
    constructor
    · intro h
      rcases Tubes.cover C y with hy|⟨j,w,rfl⟩
      · exact Or.inl (Or.inl hy)
      by_cases e : i = j
      · subst j
        exact Or.inr ⟨w,fun hw => h ⟨⟨w,hw⟩,rfl⟩,rfl⟩
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,w,rfl⟩))
    · rintro ((hy|hy)|⟨w,hw,rfl⟩) ⟨z,e⟩
      · rw [C.H.reverse_kept] at hy
        exact hy (mem_iUnion.mpr ⟨i,z.val,hu z.property,e⟩)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hy
        exact disjoint_left.mp (C.H.apart j.property) ⟨z.val,e⟩ hj
      · exact hw ((C.H.inserted i).injective e ▸ z.property)
  rw [← isClosed_compl_iff,eq]
  exact ((isCompact_range C.H.kept.continuous).isClosed.union cl).union
    ((C.H.inserted i).continuous.isClosedMap _ ho.isClosed_compl)

lemma left_product (i : Fin m) (ho : IsOpen U) (hu : U ⊆ {w | ‖w.2.val‖ < 1})
    (hr : r < 1) :
    openProduct (halfPlots U r) (pair (charts C.H.M.smooth) (ambient Subtype.val))
      (Prod.map (fun x : U => C.H.insert i x.val) (height hr)) := by
  refine ⟨(insert_open C i ho hu).prodMap (heightOpen hr),?_⟩
  intro z n s f x _
  change Good x (fun t => ((f t).1.val.1.val,(f t).1.val.2.val,(f t).2.val)) ↔
    charts C.H.M.smooth s (C.H.insert i ∘ (fun t => (f t).1.val)) x ∧
    Good x (fun t => 1 - (f t).2.val)
  rw [goodPair,goodPair,goodOneSub]
  refine Iff.trans ?_ (and_congr (C.H.insertSmooth i _ n s (fun t => (f t).1.val) x rfl) Iff.rfl)
  change _ ↔ Good x (fun t => ((f t).1.val.1.val,(f t).1.val.2.val)) ∧ _
  rw [goodPair,and_assoc]

variable [T2Space X]

lemma cyl_formula (i) (w : Wall q k) (u : I) (hw : ‖w.2.val‖ ≤ 1-u.val/2) :
    cyl C (C.H.insert i w,u) = T.disk i (outerDisk (w,u)).swap := by
  have le : ‖(outerDisk (w,u)).2.val‖ ≤ ‖(outerDisk (w,u)).1.val‖ := by
    rw [outer_norm]; exact hw
  exact (insert C i w u).trans ((congrArg (b T i) (inner_turn (outerDisk (w,u)) le)).trans
    (inner T i (outerDisk (w,u)).swap))

lemma strip_eq (hr : r ≤ 1/2) (v : U) (t : Both r) (u : I)
    (h : u.val = 1-t.val) :
    strip U hr (v,t) = (outerDisk (v.val,u)).swap := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact congrArg (fun a : ℝ => (1-a/2) • v.val.1.val) h.symm

lemma strip_left (i : Fin m) (hr : r ≤ 1/2) (p : U × Half r) (t : Both r)
    (ht : p.2.val = t.val) (small : ‖p.1.val.2.val‖ < (1-r)/2) :
    T.disk i (strip U hr (p.1,t)) =
      cyl C (C.H.insert i p.1.val,height (by linarith : r < 1) p.2) := by
  let h := height (by linarith : r < 1) p.2
  have hn : ‖p.1.val.2.val‖ ≤ 1-h.val/2 := by
    change _ ≤ 1-(1-p.2.val)/2
    linarith [p.2.property.1,p.2.property.2]
  exact (congrArg (T.disk i) (strip_eq hr p.1 t h
    (congrArg (fun a : ℝ => 1-a) ht))).trans (cyl_formula C i _ _ hn).symm

lemma strip_right (i : Fin m) (hr : r ≤ 1/2) (p : U × Half r) (t : Both r)
    (ht : -p.2.val = t.val) (small : ‖p.1.val.2.val‖ < (1-r)/2) :
    T.disk i (strip U hr (p.1,t)) =
      disk (T := T) i (diskBand (by linarith : r < 1) p) := by
  let z := diskBand (by linarith : r < 1) p
  have hn : ‖z.2.val‖ ≤ ‖(innerDisk z).1.val‖ := by
    change ‖p.1.val.2.val‖ ≤ ‖(1/2:ℝ) • (1-p.2.val) • p.1.val.1.val‖
    rw [norm_smul,norm_smul,p.1.val.1.property,
      Real.norm_of_nonneg (show 0 ≤ 1-p.2.val by linarith [p.2.property.2]),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [p.2.property.2]
  rw [disk,Function.comp_apply,block,Function.comp_apply,inner_turn _ hn,inner]
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  change (1-(1-t.val)/2) • p.1.val.1.val =
    (1/2:ℝ) • (1-p.2.val) • p.1.val.1.val
  rw [smul_smul,← ht]
  congr 1
  ring

lemma signed_of_strip
    (hi : ∀ x ∈ T.region, x ∉ T.low → x ∉ T.high → x ∈ interior T.region)
    (i : Fin m) (w : Wall q k) (ho : IsOpen U) (hw : w ∈ U) (hr : 0 < r) (hs : r ≤ 1/2)
    (small : ∀ z ∈ U, ‖z.2.val‖ < (1-r)/2)
    (away : ∀ p, T.disk i (strip U hs p) ∉ (C.rimChart i).zone) :
    (pieces C).reverse.signedWall i w := by
  have hu : U ⊆ {z | ‖z.2.val‖ < 1} := fun z hz => show ‖z.2.val‖ < 1 by linarith [small z hz]
  have lt : r < 1 := by linarith
  have op := strip_product ho hs
  have em : IsOpenEmbedding (T.disk i ∘ strip U hs) := by
    refine ⟨(T.disks i).comp op.1.isEmbedding,?_⟩
    obtain ⟨O,o,e⟩ := (T.disks i).isInducing.isOpen_iff.mp op.1.isOpen_range
    rw [range_comp,← e,image_preimage_eq_range_inter]
    have eq : range (T.disk i) ∩ O = interior (range (T.disk i)) ∩ O := by
      refine Subset.antisymm ?_ (inter_subset_inter interior_subset Subset.rfl)
      rintro _ ⟨⟨z,rfl⟩,hz⟩
      have h : z ∈ T.disk i ⁻¹' O := hz
      rw [e] at h
      obtain ⟨p,rfl⟩ := h
      refine ⟨T.disk_interior hi i _ ?_ ?_,hz⟩
      · rintro ⟨u,he⟩
        have hn : ‖(strip U hs p).1.val‖ = 1 := by rw [← he]; exact u.1.property
        exact (show ‖p.1.val.2.val‖ < 1 from hu p.1.property).ne hn
      · change ‖(1-(1-p.2.val)/2) • p.1.val.1.val‖ < 1
        rw [norm_smul,p.1.val.1.property,Real.norm_of_nonneg
          (show 0 ≤ 1-(1-p.2.val)/2 by linarith [p.2.property.1])]
        linarith [p.2.property.2]
    rw [eq]
    exact isOpen_interior.inter o
  refine ⟨U,r,ho,hw,hr,hu,T.disk i ∘ strip U hs,
    Prod.map (fun x : U => C.H.insert i x.val) (height lt),diskBand lt,
    ⟨em,?_⟩,left_product C i ho hu lt,diskBandProduct lt ho,?_,?_⟩
  · intro p n s f x hx
    exact (op.2 p n s f x hx).trans
      ((smooth_off_rim C).2 i (strip U hs p) (away p) n s (strip U hs ∘ f) x
        (congrArg (strip U hs) hx))
  · intro p h
    constructor
    · refine Prod.ext rfl (Subtype.ext ?_)
      change 1-p.2.val = (1:ℝ)
      rw [h,sub_zero]
    exact Prod.ext (Subtype.ext (by simp [diskBand,polar,wall,h])) rfl
  intro p t ht
  refine ⟨strip_left C i hs p t ht (small _ p.1.property),?_⟩
  intro u hu'
  exact strip_right i hs p u (by rw [ht,hu']) (small _ p.1.property)

/-- Along the central part of the new wall the two formulas are the two
halves of a single polar chart wherever the old disk has its original plots. -/
lemma signed_central
    (hi : ∀ x ∈ T.region, x ∉ T.low → x ∉ T.high → x ∈ interior T.region)
    (i : Fin m) (w : Wall q k) (hw : ‖w.2.val‖ < 1/2)
    (good : cyl C (C.H.insert i w,1) ∉ closure (C.rimChart i).zone) :
    (pieces C).reverse.signedWall i w := by
  let z : Both (1/2) := ⟨0,by constructor <;> norm_num⟩
  let g := fun p : Wall q k × Both (1/2) =>
    T.disk i (strip univ (le_refl (1/2)) (⟨p.1,trivial⟩,p.2))
  have cg : Continuous g := (T.disks i).continuous.comp
    ((strip_product isOpen_univ (le_refl (1/2))).1.continuous.comp
      ((continuous_fst.subtype_mk _).prodMk continuous_snd))
  have center : g (w,z) = cyl C (C.H.insert i w,1) := by
    have hn : ‖w.2.val‖ ≤ 1-(1:I).val/2 := by simp; linarith
    exact (congrArg (T.disk i) (strip_eq (le_refl (1/2))
      (⟨w,trivial⟩ : ↥(univ : Set (Wall q k))) z 1 (by simp [z]))).trans
      (cyl_formula C i w 1 hn).symm
  have nb : g ⁻¹' (closure (C.rimChart i).zone)ᶜ ∈ 𝓝 (w,z) :=
    (isClosed_closure.isOpen_compl.preimage cg).mem_nhds (by rw [mem_preimage,center]; exact good)
  obtain ⟨B,D,oB,hB,oD,hD,sub⟩ := mem_nhds_prod_iff'.mp nb
  have op := isOpen_Ioo.isOpenMap_subtype_val _ oD
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp op 0 ⟨z,hD,rfl⟩
  obtain ⟨r,hr,u⟩ := exists_between
    (lt_min (lt_min hε (show (0:ℝ) < 1/2 by norm_num)) (show 0 < 1-2*‖w.2.val‖ by linarith))
  obtain ⟨a,rw'⟩ := lt_min_iff.mp u
  obtain ⟨re,rs⟩ := lt_min_iff.mp a
  let U := B ∩ {x : Wall q k | ‖x.2.val‖ < (1-r)/2}
  have ou : IsOpen U := oB.inter (isOpen_lt (by fun_prop) continuous_const)
  refine signed_of_strip C hi i w ou ⟨hB,show ‖w.2.val‖ < _ by linarith⟩ hr rs.le
    (fun _ h => h.2) ?_
  intro p
  have mem : p.2.val ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [p.2.property.1,p.2.property.2]
  obtain ⟨s,hs,e⟩ := hball mem
  have h := sub (show (p.1.val,s) ∈ B ×ˢ D from ⟨p.1.property.1,hs⟩)
  have eq : T.disk i (strip U rs.le p) = g (p.1.val,s) := by
    unfold g
    congr 1
    exact Prod.ext rfl (Subtype.ext (by simp [strip,diskBand,polar,depth,e]))
  rw [eq]
  exact fun hz => h (subset_closure hz)

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RadialTurn

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Block
open JointTopology HandleData Set Topology Filter
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

open private shrink shrink_norm shrink_rep from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleDualReduction

/-- Descend a map through a compact parametrization. -/
lemma descend {Y Z : Type} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [T2Space Z] {f : Y → Z} {g : Y → X}
    (cf : Continuous f) (cg : Continuous g) (hf : Function.Surjective f)
    (hk : ∀ p u, f p = f u → g p = g u) :
    ∃ h : Z → X, Continuous h ∧ ∀ p, h (f p) = g p := by
  have sur := hf
  choose s hs using sur
  have eq (p) : (g ∘ s) (f p) = g p := hk _ _ (hs _)
  exact ⟨_,(cf.isClosedMap.isQuotientMap cf hf).continuous_iff.mpr
    (cg.congr fun p => (eq p).symm),eq⟩

/-- Compress an embedded disk toward the origin, filling the remaining
annulus by the original axis. Only slice embeddings are needed. -/
theorem compare_axis [T2Space X] (a f : Disk k → X)
    (ha : IsEmbedding a) (hf : IsEmbedding f)
    (fixed : ∀ z, ‖z.val‖ = 1 → f z = a z)
    (s : I → I) (cs : Continuous s) (zero : s 0 = 0) (one : s 1 = 1)
    (pos : ∀ t : I, t.val ≠ 0 → (s t).val ≠ 0)
    (D : I → X → X) (cd : Continuous (Function.uncurry D))
    (inj : ∀ t : I, t.val ≠ 0 → Function.Injective (D t))
    (start : ∀ x y, D 0 x = D 0 y) (finish : ∀ x, D 1 x = x)
    (rescale : ∀ t z, D t (a z) = a (shrink (s t) z))
    (hit : ∀ t y z, D t y = a z → ‖z.val‖ ≤ (s t).val) :
    DiskComparison univ a f := by
  let B : Set (I × Disk k) := {p | (s p.1).val ≤ ‖p.2.val‖}
  have closed : IsClosed B := isClosed_le (by fun_prop) (by fun_prop)
  let : CompactSpace ↥B := isCompact_iff_compactSpace.mp closed.isCompact
  let u : I × Disk k → I × Disk k := fun p => (p.1,shrink (s p.1) p.2)
  let v : I × Disk k → X := fun p => D p.1 (f p.2)
  let j := Sum.elim u (Subtype.val : B → I × Disk k)
  let l := Sum.elim v (fun p : B => a p.val.2)
  have cj : Continuous j := by unfold j u shrink; fun_prop
  have cv : Continuous v := cd.comp (continuous_fst.prodMk (hf.continuous.comp continuous_snd))
  have cl : Continuous l := cv.sumElim (ha.continuous.comp (continuous_snd.comp continuous_subtype_val))
  have sur : Function.Surjective j := by
    rintro ⟨t,z⟩
    rcases le_or_gt (s t).val ‖z.val‖ with h|h
    · exact ⟨.inr ⟨(t,z),h⟩,rfl⟩
    obtain ⟨y,rfl⟩ := shrink_rep _ _ h
    exact ⟨.inl (t,y),rfl⟩
  have edge (t) (z : Disk k) (hz : (s t).val ≤ ‖(shrink (s t) z).val‖) :
      D t (f z) = a (shrink (s t) z) := by
    rw [← rescale]
    by_cases ht : t.val = 0
    · obtain rfl : t = 0 := Subtype.ext ht
      exact start _ _
    rw [shrink_norm] at hz
    have hp := lt_of_le_of_ne (s t).property.1 (Ne.symm (pos t ht))
    rw [fixed z (le_antisymm z.property (by nlinarith))]
  have cross (p : I × Disk k) (b : B) (e : u p = b.val) : v p = a b.val.2 := by
    have hb := b.property
    rw [← e] at hb ⊢
    exact edge _ _ hb
  have hk (x y) (e : j x = j y) : l x = l y := by
    rcases x with ⟨t,z⟩|b <;> rcases y with ⟨r,w⟩|c
    · change (t,shrink (s t) z) = (r,shrink (s r) w) at e
      obtain ⟨rfl,eq⟩ := Prod.mk.inj e
      by_cases ht : t.val = 0
      · obtain rfl : t = 0 := Subtype.ext ht
        exact start _ _
      have zw : z = w := Subtype.ext (smul_right_injective (V k) (pos t ht)
        (congrArg Subtype.val eq))
      rw [zw]
    · exact cross _ _ e
    · exact (cross _ _ e.symm).symm
    · exact congrArg (fun p : I × Disk k => a p.2) (show b.val = c.val from e)
  obtain ⟨H,ch,h⟩ := descend cj cl sur hk
  have inside (t z) : H (t,shrink (s t) z) = D t (f z) := h (.inl (t,z))
  have outside (t z) (hz : (s t).val ≤ ‖z.val‖) : H (t,z) = a z := h (.inr ⟨(t,z),hz⟩)
  refine ⟨H,ch,subset_univ _,?_,?_,fun t z hz => outside _ _ (hz.symm ▸ (s t).property.2)⟩
  · intro t
    refine ((ch.comp ((continuous_const (y := t)).prodMk continuous_id)).isClosedEmbedding ?_).isEmbedding
    intro x y hxy
    change H (t,x) = H (t,y) at hxy
    have bound (z : Disk k) (hz : ‖z.val‖ < (s t).val) {b : Disk k}
        (hb : (s t).val ≤ ‖b.val‖) (e : H (t,z) = H (t,b)) : z = b := by
      obtain ⟨w,rfl⟩ := shrink_rep _ _ hz
      rw [inside,outside _ _ hb] at e
      have eq := le_antisymm (hit _ _ _ e) hb
      have hp : t.val ≠ 0 := by
        intro ht
        obtain rfl : t = 0 := Subtype.ext ht
        rw [zero] at hz
        exact (norm_nonneg _).not_gt hz
      have pp := lt_of_le_of_ne (s t).property.1 (Ne.symm (pos t hp))
      let u : Disk k := ⟨(s t).val⁻¹ • b.val,by
        rw [norm_smul,eq,Real.norm_of_nonneg (inv_nonneg.mpr pp.le),inv_mul_cancel₀ pp.ne']⟩
      have hu : ‖u.val‖ = 1 := by
        change ‖(s t).val⁻¹ • b.val‖ = 1
        rw [norm_smul,eq,Real.norm_of_nonneg (inv_nonneg.mpr pp.le),inv_mul_cancel₀ pp.ne']
      have eu : shrink (s t) u = b := Subtype.ext (smul_inv_smul₀ pp.ne' b.val)
      have wu : w = u := hf.injective (inj t hp (e.trans (by rw [fixed u hu,rescale,eu])))
      rw [wu,eu]
    rcases le_or_gt (s t).val ‖x.val‖ with hx|hx <;>
      rcases le_or_gt (s t).val ‖y.val‖ with hy|hy
    · rw [outside _ _ hx,outside _ _ hy] at hxy
      exact ha.injective hxy
    · exact (bound y hy hx hxy.symm).symm
    · exact bound x hx hy hxy
    obtain ⟨u,rfl⟩ := shrink_rep _ _ hx
    obtain ⟨v,rfl⟩ := shrink_rep _ _ hy
    rw [inside,inside] at hxy
    have ht : t.val ≠ 0 := by
      intro ht
      obtain rfl : t = 0 := Subtype.ext ht
      rw [zero] at hx
      exact (norm_nonneg _).not_gt hx
    rw [hf.injective (inj _ ht hxy)]
  · intro z
    have e : shrink (s 1) z = z := by rw [one]; exact Subtype.ext (one_smul ℝ _)
    exact ⟨outside _ _ (by rw [zero]; exact norm_nonneg _),by simpa only [e] using (inside 1 z).trans (finish _)⟩

/-- The incoming cylinder extends the first radius to one, the exterior
band extends the second to two only in the outer half of the first disk. -/
def model (k q : ℕ) : Set (V k × V q) :=
  {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 2 ∧ (‖p.2‖ ≤ 1 ∨ 1/2 ≤ ‖p.1‖)}

abbrev Q (k q : ℕ) := ↥(model k q)

def speed (t : I) : I := ⟨min 1 (2*t.val),
  le_min zero_le_one (mul_nonneg zero_le_two t.property.1),min_le_left _ _⟩

lemma positive (t : I) (ht : t.val ≠ 0) : (speed t).val ≠ 0 :=
  (lt_min zero_lt_one (mul_pos zero_lt_two (lt_of_le_of_ne t.property.1 ht.symm))).ne'

def dilate (t : I) (p : Q k q) : Q k q :=
  ⟨((speed t).val • p.val.1,t.val • p.val.2),by
    change ‖(speed t).val • p.val.1‖ ≤ 1 ∧ ‖t.val • p.val.2‖ ≤ 2 ∧ _
    simp only [norm_smul,Real.norm_of_nonneg t.property.1,
      Real.norm_of_nonneg (speed t).property.1]
    obtain ⟨hx,hy,h⟩ := p.property
    have le := mul_le_of_le_one_left (norm_nonneg p.val.2) t.property.2
    refine ⟨(mul_le_of_le_one_left (norm_nonneg _) (speed t).property.2).trans hx,le.trans hy,?_⟩
    rcases le_total (2*t.val) 1 with ht|ht
    · exact Or.inl (by nlinarith [t.property.1])
    rcases h with h|h
    · exact Or.inl (le.trans h)
    right
    change 1/2 ≤ min 1 (2*t.val) * ‖p.val.1‖
    rw [min_eq_left ht,one_mul]
    exact h⟩

lemma dilate_cont : Continuous (Function.uncurry (dilate (k := k) (q := q))) := by
  unfold Function.uncurry dilate speed
  fun_prop

lemma dilate_inj (t : I) (ht : t.val ≠ 0) : Function.Injective (dilate (k := k) (q := q) t) := by
  intro p u e
  exact Subtype.ext (Prod.ext
    (smul_right_injective (V k) (positive t ht) (congrArg (fun z : Q k q => z.val.1) e))
    (smul_right_injective (V q) ht (congrArg (fun z : Q k q => z.val.2) e)))

lemma dilate_zero (p u : Q k q) : dilate 0 p = dilate 0 u := by
  apply Subtype.ext; simp [dilate,speed]

lemma dilate_one (p : Q k q) : dilate 1 p = p := by
  apply Subtype.ext; norm_num [dilate,speed]

def horizontal (x : Disk k) : Q k q := ⟨(x.val,0),x.property,by simp,Or.inl (by simp)⟩
def vertical (y : Disk q) : Q k q := ⟨(0,y.val),by simp,show ‖y.val‖ ≤ 2 by linarith [y.property],Or.inl y.property⟩

lemma horizontal_compare (f : Disk k → Q k q) (hf : IsEmbedding f)
    (h : ∀ z, ‖z.val‖ = 1 → f z = horizontal z) :
    DiskComparison univ horizontal f := by
  have emb : IsEmbedding (horizontal : Disk k → Q k q) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp ((isEmbedding_graph continuous_const).comp .subtypeVal)
  refine compare_axis _ _ emb hf h speed (by unfold speed; fun_prop)
    (by ext; simp [speed]) (by ext; norm_num [speed]) positive dilate dilate_cont
    dilate_inj dilate_zero dilate_one ?_ ?_
  · intro t z
    exact Subtype.ext (Prod.ext rfl (smul_zero _))
  intro t y z e
  have eq : (speed t).val • y.val.1 = z.val := congrArg (fun p : Q k q => p.val.1) e
  rw [← eq,norm_smul,Real.norm_of_nonneg (speed t).property.1]
  exact mul_le_of_le_one_right (speed t).property.1 y.property.1

lemma vertical_compare (f : Disk q → Q k q) (hf : IsEmbedding f)
    (h : ∀ z, ‖z.val‖ = 1 → f z = vertical z) :
    DiskComparison univ vertical f := by
  have emb : IsEmbedding (vertical : Disk q → Q k q) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp ((Homeomorph.prodComm _ _).isEmbedding.comp
      ((isEmbedding_graph continuous_const).comp .subtypeVal))
  refine compare_axis _ _ emb hf h id continuous_id rfl rfl (fun _ ht => ht)
    dilate dilate_cont dilate_inj dilate_zero dilate_one ?_ ?_
  · intro t z
    exact Subtype.ext (Prod.ext (smul_zero _) rfl)
  intro t y z e
  have eq : t.val • y.val.2 = z.val := congrArg (fun p : Q k q => p.val.2) e
  rw [← eq,norm_smul,Real.norm_of_nonneg t.property.1]
  by_cases ht : t.val = 0
  · change _ ≤ t.val
    rw [ht,zero_mul]
  have ex : (speed t).val • y.val.1 = 0 := congrArg (fun p : Q k q => p.val.1) e
  have hy := (smul_eq_zero.mp ex).resolve_left (positive t ht)
  exact mul_le_of_le_one_right t.property.1 (y.property.2.2.resolve_right
    (by rw [hy,norm_zero]; norm_num))

abbrev Ring (k q : ℕ) := (Rim k q × I) × I

def central (p : Handle k q) : Q k q :=
  ⟨(p.1.val,p.2.val),p.1.property,show ‖p.2.val‖ ≤ 2 by linarith [p.2.property],Or.inl p.2.property⟩

def ringPoint (p : Ring k q) : Q k q :=
  ⟨((1-p.2.val/2) • p.1.1.1.val,(1+p.1.2.val) • p.1.1.2.val),by
    simp only [model,mem_ofPred_eq,norm_smul,p.1.1.1.property,p.1.1.2.property,mul_one,
      Real.norm_of_nonneg (show 0 ≤ 1-p.2.val/2 by linarith [p.2.property.2]),
      Real.norm_of_nonneg (show 0 ≤ 1+p.1.2.val by linarith [p.1.2.property.1])]
    exact ⟨by linarith [p.2.property.1],by linarith [p.1.2.property.2],
      Or.inr (by linarith [p.2.property.2])⟩⟩

def coord := Sum.elim (central : Handle k q → Q k q) ringPoint

lemma coord_cont : Continuous (coord (k := k) (q := q)) := by
  unfold coord central ringPoint
  fun_prop

lemma coord_sur : Function.Surjective (coord (k := k) (q := q)) := by
  intro p
  obtain ⟨hx,hy,h⟩ := p.property
  rcases h with h|h
  · exact ⟨.inl (⟨p.val.1,hx⟩,⟨p.val.2,h⟩),Subtype.ext rfl⟩
  by_cases g : ‖p.val.2‖ ≤ 1
  · exact ⟨.inl (⟨p.val.1,hx⟩,⟨p.val.2,g⟩),Subtype.ext rfl⟩
  have a : 0 < ‖p.val.1‖ := by linarith
  have b : 0 < ‖p.val.2‖ := by linarith
  let x : Sphere k := ⟨‖p.val.1‖⁻¹ • p.val.1,by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr a.le),inv_mul_cancel₀ a.ne']⟩
  let y : Sphere q := ⟨‖p.val.2‖⁻¹ • p.val.2,by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr b.le),inv_mul_cancel₀ b.ne']⟩
  let s : I := ⟨‖p.val.2‖-1,by constructor <;> linarith⟩
  let t : I := ⟨2*(1-‖p.val.1‖),by constructor <;> linarith⟩
  refine ⟨.inr (((x,y),s),t),Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (1-t.val/2) • x.val = _
    rw [show 1-t.val/2 = ‖p.val.1‖ by dsimp [t]; ring]
    exact smul_inv_smul₀ a.ne' _
  change (1+s.val) • y.val = _
  rw [show 1+s.val = ‖p.val.2‖ by dsimp [s]; ring]
  exact smul_inv_smul₀ b.ne' _

lemma second_norm (p : Ring k q) : ‖(ringPoint p).val.2‖ = 1+p.1.2.val := by
  change ‖(1+p.1.2.val) • p.1.1.2.val‖ = _
  rw [norm_smul,p.1.1.2.property,mul_one,Real.norm_of_nonneg (by linarith [p.1.2.property.1])]

lemma first_norm (p : Ring k q) : ‖(ringPoint p).val.1‖ = 1-p.2.val/2 :=
  outer_norm (rim p.1.1,p.2)

lemma ring_injective : Function.Injective (ringPoint (k := k) (q := q)) := by
  rintro ⟨⟨z,s⟩,t⟩ ⟨⟨w,u⟩,v⟩ e
  have h := congrArg (fun p : Q k q => ‖p.val.1‖) e
  have g := congrArg (fun p : Q k q => ‖p.val.2‖) e
  rw [first_norm,first_norm] at h
  rw [second_norm,second_norm] at g
  have hv : t = v := Subtype.ext (by dsimp at h; linarith)
  have hu : s = u := Subtype.ext (by dsimp at g; linarith)
  subst v u
  refine Prod.ext (Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) rfl) rfl
  · exact smul_right_injective (V k) (show 1-t.val/2 ≠ 0 by linarith [t.property.2])
      (congrArg (fun p : Q k q => p.val.1) e)
  exact smul_right_injective (V q) (show 1+s.val ≠ 0 by linarith [s.property.1])
    (congrArg (fun p : Q k q => p.val.2) e)

lemma central_inj : Function.Injective (central (k := k) (q := q)) :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg (fun p : Q k q => p.val.1) e))
    (Subtype.ext (congrArg (fun p : Q k q => p.val.2) e))

lemma ring_base (z : Rim k q) (t : I) :
    ringPoint ((z,0),t) = central (outerDisk (rim z,t)) := by
  apply Subtype.ext
  exact Prod.ext rfl (by simp [ringPoint,central,outerDisk,rim])

variable [T2Space X] (E : T.Enlargement) (i : Fin m)

def collar (p : Ring k q) := T.cyl (E.band i p.1,p.2)

def parametrization : Handle k q ⊕ Ring k q → X :=
  Sum.elim (RadialTurn.b T i) (collar E i)

lemma kernel (x y : Handle k q ⊕ Ring k q) :
    coord x = coord y ↔ parametrization E i x = parametrization E i y := by
  have emb := (RadialTurn.stretched T i).1
  have inj : Function.Injective (collar E i) :=
    T.cylinder.injective.comp ((E.emb i).injective.prodMap Function.injective_id)
  have cross (p : Ring k q) (z : Handle k q) :
      ringPoint p = central z ↔ collar E i p = RadialTurn.b T i z := by
    rcases p with ⟨⟨u,s⟩,t⟩
    by_cases hs : s = 0
    · subst s
      rw [ring_base,central_inj.eq_iff]
      change _ ↔ T.cyl (E.band i (u,0),t) = _
      rw [E.start,← RadialTurn.outer,emb.injective.eq_iff]
    apply iff_of_false
    · intro h
      have eq := second_norm ((u,s),t)
      rw [h] at eq
      change ‖z.2.val‖ = 1+s.val at eq
      exact hs (Subtype.ext (show s.val = 0 by linarith [s.property.1,z.2.property]))
    intro h
    have mem : T.cyl (E.band i (u,s),t) ∈ range (RadialTurn.block T i) := by
      rw [RadialTurn.block,range_comp,
        show range (RadialTurn.turn : Handle q k → Handle k q) = univ from
          range_eq_univ.mpr RadialTurn.exchange.surjective,image_univ]
      exact ⟨z,h.symm⟩
    exact hs ((E.meet i (u,s)).mp ((RadialTurn.cylinder_mem T i _).mp mem))
  cases x <;> cases y
  · exact central_inj.eq_iff.trans emb.injective.eq_iff.symm
  · exact eq_comm.trans ((cross _ _).trans eq_comm)
  · exact cross _ _
  · exact ring_injective.eq_iff.trans inj.eq_iff.symm

lemma chart_exists :
    ∃ j : Q k q → X, Continuous j ∧ ∀ z, j (coord z) = parametrization E i z := by
  have cc : Continuous (collar E i) :=
    T.cylinder.continuous.comp (((E.emb i).continuous.comp continuous_fst).prodMk continuous_snd)
  exact descend coord_cont ((RadialTurn.stretched T i).1.continuous.sumElim cc)
    coord_sur fun x y => (kernel E i x y).mp

def chart := (chart_exists E i).choose

lemma chart_coord (z) : chart E i (coord z) = parametrization E i z :=
  (chart_exists E i).choose_spec.2 z

lemma chart_central (z) : chart E i (central z) = RadialTurn.b T i z :=
  chart_coord E i (.inl z)

lemma chart_emb : IsEmbedding (chart E i) := by
  let : CompactSpace (Q k q) := coord_sur.compactSpace coord_cont
  refine ((chart_exists E i).choose_spec.1.isClosedEmbedding ?_).isEmbedding
  intro x y h
  obtain ⟨p,rfl⟩ := coord_sur x
  obtain ⟨u,rfl⟩ := coord_sur y
  change chart E i (coord p) = chart E i (coord u) at h
  rw [chart_coord,chart_coord] at h
  exact (kernel E i p u).mpr h

lemma chart_range : range (chart E i) = E.block i := by
  have eq : range (chart E i) = range (RadialTurn.b T i) ∪ range (collar E i) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨p,rfl⟩ := coord_sur x
      rw [chart_coord]
      cases p with
      | inl z => exact Or.inl ⟨z,rfl⟩
      | inr z => exact Or.inr ⟨z,rfl⟩
    rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact ⟨_,chart_coord E i (.inl p)⟩
    exact ⟨_,chart_coord E i (.inr p)⟩
  rw [eq,(RadialTurn.stretched T i).2.2.2]
  ext y
  constructor
  · rintro ((⟨z,hz,rfl⟩|h)|⟨p,rfl⟩)
    · exact Or.inl ⟨z,Or.inl hz,rfl⟩
    · exact Or.inr h
    exact Or.inl ⟨(E.band i p.1,p.2),Or.inr (mem_range_self p.1),rfl⟩
  rintro (⟨⟨x,t⟩,hx,rfl⟩|h)
  · rcases hx with h|⟨p,e⟩
    · exact Or.inl (Or.inl ⟨(x,t),h,rfl⟩)
    change E.band i p = x at e
    subst x
    exact Or.inr ⟨(p,t),rfl⟩
  exact Or.inl (Or.inr h)

omit [T2Space X] in
lemma block_in : E.block i ⊆ T.region := by
  rintro x (⟨z,_,rfl⟩|h)
  · exact Or.inl (mem_range_self _)
  exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)

lemma lift_axis {l : ℕ} (a : Disk l → Q k q)
    (motion : ∀ f : Disk l → Q k q, IsEmbedding f →
      (∀ z, ‖z.val‖ = 1 → f z = a z) → DiskComparison univ a f)
    (g : Disk l → X) (hg : IsEmbedding g) (sub : range g ⊆ E.block i)
    (fixed : ∀ z, ‖z.val‖ = 1 → g z = chart E i (a z)) :
    DiskComparison T.region (chart E i ∘ a) g := by
  rw [← chart_range] at sub
  choose f eq using fun z => sub (mem_range_self z)
  have ef : chart E i ∘ f = g := funext eq
  have hf : IsEmbedding f := (chart_emb E i).of_comp_iff.mp (ef.symm ▸ hg)
  obtain ⟨h,ch,_,em,ends,bdy⟩ := motion f hf fun z hz =>
    (chart_emb E i).injective ((eq z).trans (fixed z hz))
  refine ⟨chart E i ∘ h,(chart_emb E i).continuous.comp ch,
    (range_comp_subset_range h _).trans ((chart_range E i).subset.trans (block_in E i)),
    fun t => (chart_emb E i).comp (em t),?_,?_⟩
  · intro z
    exact ⟨congrArg _ (ends z).1,(congrArg (chart E i) (ends z).2).trans (eq z)⟩
  exact fun t z hz => congrArg (chart E i) (bdy t z hz)

lemma vertical_eq (z : Disk q) :
    chart E i (vertical z) = T.disk i (LayerData.axis q k z).swap := by
  have e : vertical z = central (innerDisk (LayerData.axis q k z).swap) := by
    apply Subtype.ext
    exact Prod.ext (by simp [vertical,central,innerDisk,LayerData.axis]) rfl
  rw [e,chart_central,RadialTurn.inner]

lemma horizontal_eq (z : Disk k) :
    chart E i (horizontal z) = RadialTurn.b T i (LayerData.axis k q z) :=
  chart_central E i (LayerData.axis k q z)

variable (C : AttachmentCharts T) (P : Pieces C.H)

lemma first_axis (sub : range (P.disk i) ⊆ E.block i) :
    AxisMatch T P.reverse i i := by
  refine ⟨_,RadialTurn.stretched T i,?_⟩
  have eq : (fun x => RadialTurn.b T i (LayerData.axis k q x)) =
      chart E i ∘ horizontal := funext fun x => (horizontal_eq E i x).symm
  rw [eq]
  refine lift_axis E i _ horizontal_compare _
    ((P.disks i).comp ((Homeomorph.prodComm _ _).isEmbedding.comp
      (isEmbedding_graph continuous_const))) ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact sub ⟨_,rfl⟩
  intro z hz
  let w : Wall k q := (⟨z.val,hz⟩,⟨0,by simp⟩)
  rw [horizontal_eq]
  exact (P.free i w).trans ((RadialTurn.stretched T i).2.2.1 z w 0 (by simp [w])).symm

lemma second_axis (reg : P.reverse.region = T.region)
    (sw : Pieces.sweep C P E i = E.block i) : AxisMatch P.reverse T i i := by
  obtain ⟨b,hb⟩ := P.reverse.exists_stretched i
  have sub : range b ⊆ E.block i := by
    rw [hb.2.2.2,← sw]
    exact union_subset_union_left _ (image_mono fun _ h => Or.inl h)
  let g := b ∘ LayerData.axis q k
  have hg : IsEmbedding g := hb.1.comp (isEmbedding_graph continuous_const)
  have fixed (z : Disk q) (hz : ‖z.val‖ = 1) : g z = chart E i (vertical z) := by
    let w : Wall q k := (⟨z.val,hz⟩,⟨0,by simp⟩)
    rw [vertical_eq]
    exact (hb.2.2.1 z w 0 (by simp [w])).trans ((P.zero _).trans (C.H.newEnd i w))
  obtain ⟨h,ch,im,em,ends,edge⟩ := lift_axis E i _ vertical_compare g hg
    ((range_comp_subset_range _ _).trans sub) fixed
  let r := Prod.map unitInterval.symm (id : Disk q → Disk q)
  refine ⟨b,hb,h ∘ r,ch.comp (unitInterval.symmHomeomorph.continuous.prodMap continuous_id),
    (range_comp_subset_range r h).trans (im.trans reg.symm.subset),
    fun t => em (unitInterval.symm t),?_,?_⟩
  · intro z
    change h (unitInterval.symm 0,z) = g z ∧ h (unitInterval.symm 1,z) = _
    rw [unitInterval.symm_zero,unitInterval.symm_one]
    exact ⟨(ends z).2,(ends z).1.trans (vertical_eq E i z)⟩
  exact fun t z hz => (edge (unitInterval.symm t) z hz).trans (fixed z hz).symm

/-- No requirement that the images of the axes survive a smoothing.
Agreement at the two ends and coverage of each block suffice. -/
theorem faces_of_sweeps
    (reg : P.reverse.region = T.region)
    (sw : ∀ i, Pieces.sweep C P E i = E.block i) :
    FacesReversed T P.reverse := by
  obtain ⟨a,b⟩ := kept_relation C.H P.reverse P.low (fun i w => (P.zero _).trans (C.H.newEnd i w))
  have iff (x : ↥T.keptSet) (y : ↥P.reverse.keptSet) :
      T.cyl (x.val,1) = P.reverse.cyl (y.val,0) ↔ P.reverse.cyl (y.val,1) = T.cyl (x.val,0) := by
    constructor
    · intro e
      have eq : C.H.keep x = y.val :=
        C.H.emb.injective ((C.H.oldEnd x).trans (e.trans (P.zero _)))
      exact (congrArg (fun v => P.cyl (v,1)) eq.symm).trans (P.one x)
    intro e
    have eq : C.H.keep x = y.val := congrArg Prod.fst
      (P.cylinder.injective ((P.one x).trans e.symm))
    exact (C.H.oldEnd x).symm.trans ((congrArg C.H.upper eq).trans (P.zero _).symm)
  refine ⟨reg,P.low,P.high,iff,a,?_,Equiv.refl _,fun i =>
    ⟨fun w => (P.zero _).trans (C.H.newEnd i w),fun w => (P.free i w).symm,
      first_axis E i C P ?_,second_axis E i C P reg (sw i)⟩⟩
  · intro y
    obtain ⟨x,h⟩ := b y
    exact ⟨x,(iff x y).mp h⟩
  rw [← sw]
  exact subset_union_right

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Block

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle
open JointTopology HandleData Set Topology
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}

theorem reflected_of_splitting [T2Space X] (C : AttachmentCharts T)
    (build : ∀ E : T.Enlargement, (∀ i, E.footprint i ⊆ C.tube i) →
      Nonempty (Splitting C E)) : T.Reflected := by
  intro V hv hd sat
  obtain ⟨E,hE⟩ := protected_enlargement C V hv hd sat
  have sub := fun i => (hE i).1
  obtain ⟨F⟩ := build E sub
  have reg := Pieces.region_of_sweeps C F.P E F.exterior F.blocks
  refine ⟨_,F.P.reversal_of_faces E V (fun i => (hE i).2) F.exterior ?_ reg
    (Block.faces_of_sweeps E C F.P reg F.blocks)
    (Pieces.rounded C F.P E sub F.exterior reg F.hr F.B F.D F.orig F.added F.glue F.loc F.sep)⟩
  intro i
  rw [← F.blocks]
  exact subset_union_right

/-- Reversal with both disk markings, relative to every protected cylinder family. -/
theorem reflected_of_rounded_sweeps {X : Type} [TopologicalSpace X] [T2Space X]
    {d k q m : ℕ} {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
    (C : AttachmentCharts T)
    (build : ∀ E : T.Enlargement, (∀ i, E.footprint i ⊆ C.tube i) →
      RoundedSweeps C E) : T.Reflected := by
  intro V hv hd sat
  obtain ⟨E,hE⟩ := protected_enlargement C V hv hd sat
  obtain ⟨P,ext,blocks,rounded⟩ := build E (fun i => (hE i).1)
  have reg := Pieces.region_of_sweeps C P E ext blocks
  refine ⟨P.reverse,P.reversal_of_faces E V (fun i => (hE i).2) ext ?_ reg
    (Block.faces_of_sweeps E C P reg blocks) rounded⟩
  intro i
  rw [← blocks]
  exact subset_union_right

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane
open JointTopology HandleData Set Topology Filter
open scoped unitInterval ContDiff
open Classical

/-- In the old half-plane and the added quadrant, use the difference
of the two coordinates along the boundary and a positive depth inside. -/
def flatten (p : Plane) : Plane :=
  (p.1-p.2,p.1+p.2+Real.sqrt (p.1^2+p.2^2))

def restore (p : Plane) : Plane :=
  let s := 2*p.2-Real.sqrt (2*p.2^2+p.1^2)
  ((s+p.1)/2,(s-p.1)/2)

lemma flatten_cont : Continuous flatten := by unfold flatten; fun_prop
lemma restore_cont : Continuous restore := by unfold restore; fun_prop

lemma restore_flatten (p : Plane) : restore (flatten p) = p := by
  rcases p with ⟨a,b⟩
  let t := Real.sqrt (a^2+b^2)
  have ht : t^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have pos : 0 ≤ t := Real.sqrt_nonneg _
  have h : Real.sqrt (2*(a+b+t)^2+(a-b)^2) = a+b+2*t := by
    have ha : -a ≤ t := by nlinarith [sq_nonneg b]
    have hb : -b ≤ t := by nlinarith [sq_nonneg a]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith)).mpr
    nlinarith
  change ((2*(a+b+t)-Real.sqrt (2*(a+b+t)^2+(a-b)^2)+(a-b))/2,
    (2*(a+b+t)-Real.sqrt (2*(a+b+t)^2+(a-b)^2)-(a-b))/2) = (a,b)
  rw [h]; congr 1 <;> ring

lemma flatten_restore (p : Plane) (hp : 0 ≤ p.2) : flatten (restore p) = p := by
  rcases p with ⟨v,h⟩
  change 0 ≤ h at hp
  let t := Real.sqrt (2*h^2+v^2)
  have ht : t^2 = 2*h^2+v^2 := Real.sq_sqrt (by positivity)
  have pos : 0 ≤ t := Real.sqrt_nonneg _
  have e : Real.sqrt (((2*h-t+v)/2)^2+((2*h-t-v)/2)^2) = t-h := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by nlinarith [sq_nonneg v])).mpr
    nlinarith [sq_nonneg v]
  apply Prod.ext
  · change (2*h-t+v)/2-(2*h-t-v)/2 = v
    ring
  change (2*h-t+v)/2+(2*h-t-v)/2 + Real.sqrt (((2*h-t+v)/2)^2+((2*h-t-v)/2)^2) = h
  rw [e]; ring

lemma depth_iff (p : Plane) : 0 ≤ (flatten p).2 ↔ 0 ≤ p.1 ∨ 0 ≤ p.2 := by
  rcases p with ⟨a,b⟩
  let t := Real.sqrt (a^2+b^2)
  have ht : t^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have pos : 0 ≤ t := Real.sqrt_nonneg _
  change 0 ≤ a+b+t ↔ 0 ≤ a ∨ 0 ≤ b
  constructor
  · intro h
    by_contra! bad
    nlinarith [mul_pos_of_neg_of_neg bad.1 bad.2,
      mul_nonneg h (show 0 ≤ t-(a+b) by linarith [bad.1,bad.2])]
  rintro (ha|hb)
  · have le : -b ≤ t := by nlinarith [sq_nonneg a]
    linarith
  have le : -a ≤ t := by nlinarith [sq_nonneg b]
  linarith

lemma regular (p : Plane) (hp : p ≠ 0) : ContDiffAt ℝ ∞ flatten p := by
  have h : 0 < p.1^2+p.2^2 := by
    by_contra! h
    exact hp (Prod.ext (show p.1 = 0 by nlinarith [sq_nonneg p.2])
      (show p.2 = 0 by nlinarith [sq_nonneg p.1]))
  unfold flatten
  fun_prop (disch := exact h.ne')

lemma inverse_regular (p : Plane) (hp : p ≠ 0) : ContDiffAt ℝ ∞ restore p := by
  have h : 0 < 2*p.2^2+p.1^2 := by
    by_contra! h
    exact hp (Prod.ext (show p.1 = 0 by nlinarith [sq_nonneg p.2])
      (show p.2 = 0 by nlinarith [sq_nonneg p.1]))
  unfold restore
  fun_prop (disch := exact h.ne')

variable {r : ℝ}

def domain (r : ℝ) := (restore ⁻¹' square r) ∩ {p : Plane | 0 ≤ p.2}

lemma openHalf (r : ℝ) : ∃ O : Set Plane, IsOpen O ∧ domain r = O ∩ {p | 0 ≤ p.2} :=
  ⟨_,((isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)).preimage restore_cont,rfl⟩

def change (r : ℝ) : angle r ≃ₜ domain r where
  toFun p := ⟨flatten p.val,by
    exact ⟨show restore (flatten p.val) ∈ square r from
      (restore_flatten _).symm ▸ p.property.1,(depth_iff _).mpr p.property.2⟩⟩
  invFun p := ⟨restore p.val,p.property.1,(depth_iff _).mp (by
    rw [flatten_restore _ p.property.2]; exact p.property.2)⟩
  left_inv p := Subtype.ext (restore_flatten _)
  right_inv p := Subtype.ext (flatten_restore _ p.property.2)
  continuous_toFun := (flatten_cont.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (restore_cont.comp continuous_subtype_val).subtype_mk _

lemma bounds (p : domain r) : |p.val.1| < 2*r ∧ p.val.2 < 4*r := by
  obtain ⟨⟨⟨a,b⟩,hp⟩,rfl⟩ := (change r).surjective p
  have ha : |a| < r := hp.1.1
  have hb : |b| < r := hp.1.2
  have hs : Real.sqrt (a^2+b^2) < 2*r := by
    apply (Real.sqrt_lt (by positivity) (by linarith [abs_nonneg a] : 0 ≤ 2*r)).mpr
    nlinarith [sq_lt_sq.mpr (ha.trans_le (le_abs_self _)),
      sq_lt_sq.mpr (hb.trans_le (le_abs_self _))]
  change |a-b| < 2*r ∧ a+b+Real.sqrt (a^2+b^2) < 4*r
  rw [abs_lt] at ha hb
  rw [abs_lt]
  constructor
  · constructor <;> linarith
  linarith

lemma collar (hr : 0 < r) :
    Ioo (-(r/4)) (r/4) ×ˢ Ico 0 (r/4) ⊆ domain r := by
  rintro ⟨v,h⟩ ⟨⟨hl,hu⟩,⟨h0,hh⟩⟩
  change -(r/4) < v at hl
  change v < r/4 at hu
  change 0 ≤ h at h0
  change h < r/4 at hh
  have he : Real.sqrt (2*h^2+v^2) < r := by
    apply (Real.sqrt_lt (by positivity) hr.le).mpr
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < r/4+v by linarith),
      mul_pos (sub_pos.mpr hh) (show 0 < r/4+h by linarith)]
  have hn := Real.sqrt_nonneg (2*h^2+v^2)
  refine ⟨?_,h0⟩
  change |(2*h-Real.sqrt (2*h^2+v^2)+v)/2| < r ∧
    |(2*h-Real.sqrt (2*h^2+v^2)-v)/2| < r
  rw [abs_lt,abs_lt]
  constructor <;> constructor <;> linarith

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle
open JointTopology HandleData Set Topology Filter Surgery.TraceCharts
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {i : Fin m} {w r : ℝ}

def Seam.restrict (B : Seam T i w) (hr : r ≤ w) : Seam T i r := by
  let e : Both r → Both w := Set.inclusion (Ioo_subset_Ioo (neg_le_neg hr) hr)
  have oe : IsOpenEmbedding e := .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  refine ⟨B.map ∘ Prod.map id e,⟨B.product.1.comp (IsOpenEmbedding.id.prodMap oe),?_⟩,
    fun z hz => B.center _ hz,fun z => B.sides _⟩
  intro z n s f x _
  exact B.product.2 _ n s (Prod.map id e ∘ f) x rfl

namespace RimPlane
variable (C : AttachmentCharts T)

def bottomEquiv : T.N.X ≃ₜ ↥C.start.base :=
  (T.cylinder.comp (isEmbedding_graph (continuous_const (y := (0:I))))).toHomeomorph.trans
    (Homeomorph.setCongr C.bottom.1.symm)

lemma short_collar : ∃ a : ℝ, 0 < a ∧ ∀ p : ↥C.start.base × I, p.2.val < a →
    range C.start.map ∈ 𝓝[T.region] (C.start.map p) := by
  let O := interior (range C.start.map ∪ T.regionᶜ)
  have l : C.start.base ⊆ O := by
    rw [C.bottom.1]
    intro x hx
    obtain ⟨U,hU,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (C.bottom.2.2.2.1 x hx)
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset hU
    intro y hy
    exact or_iff_not_imp_right.mpr fun h => sub ⟨hy,not_not.mp h⟩
  let := T.compact
  let := (bottomEquiv C).compactSpace
  obtain ⟨U,V,_,o,hU,hV,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := ↥C.start.base)) (isCompact_singleton (x := (0:I)))
    ((show IsOpen O from isOpen_interior).preimage C.start.emb.continuous) (by
      rintro ⟨x,t⟩ ⟨_,ht⟩
      change t = 0 at ht
      subst t
      rw [mem_preimage,C.start.zero]
      exact l x.property)
  obtain ⟨a,ha,small⟩ := Metric.isOpen_iff.mp o 0 (hV (mem_singleton _))
  refine ⟨a,ha,fun p hp => ?_⟩
  have hv : p.2 ∈ V := small (by
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show ((0:I):ℝ) = 0 from rfl,
      sub_zero,abs_of_nonneg p.2.property.1]
    exact hp)
  have ho : C.start.map p ∈ O := sub ⟨hU (mem_univ _),hv⟩
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  exact ⟨_,isOpen_interior.mem_nhds ho,fun x hx =>
    (interior_subset hx.1).resolve_right (not_not.mpr hx.2)⟩

def split (h : 2*r ≤ w) (hr : 4*r ≤ 1) (p : domain r) : Both w × I :=
  (⟨p.val.1,abs_lt.mp ((bounds p).1.trans_le h)⟩,
    ⟨p.val.2,p.property.2,(bounds p).2.le.trans hr⟩)

lemma split_open (h : 2*r ≤ w) (hr : 4*r ≤ 1) : IsOpenEmbedding (split h hr) := by
  let u : Both w × I → Plane := fun p => (p.1.val,p.2.val)
  have cu : Continuous u := by unfold u; fun_prop
  have c : Continuous (split h hr) := by unfold split; fun_prop
  have e : IsEmbedding (split h hr) :=
    .of_comp (g := u) c cu IsEmbedding.subtypeVal
  obtain ⟨O,o,eq⟩ := openHalf r
  have ran : range (split h hr) = u ⁻¹' O := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩
      exact (show z.val ∈ O ∩ {p : Plane | 0 ≤ p.2} by rw [← eq]; exact z.property).1
    intro hp
    exact ⟨⟨u p,by rw [eq]; exact ⟨hp,p.2.property.1⟩⟩,rfl⟩
  exact ⟨e,ran.symm ▸ o.preimage cu⟩

variable (B : Seam T i w) (h : 2*r ≤ w) (hr : 4*r ≤ 1)

def patch (p : Rim q k × domain r) : ↥C.start.base × I :=
  (bottomEquiv C (B.map (p.1,(split h hr p.2).1)),(split h hr p.2).2)

lemma patch_open : IsOpenEmbedding (patch C B h hr) :=
  (((bottomEquiv C).isOpenEmbedding.comp B.product.1).prodMap IsOpenEmbedding.id).comp
    ((Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap (split_open h hr)))

def target : Rim q k × domain r → X := C.start.map ∘ patch C B h hr

lemma target_emb : IsEmbedding (target C B h hr) :=
  C.start.emb.comp (patch_open C B h hr).isEmbedding

lemma target_product (p) : matchesAt (seamPlots q k _) (tests A) (target C B h hr) p := by
  intro n s f x _
  let g := fun y => ((f y).1,(split h hr (f y).2).1)
  refine Iff.trans ?_ (C.bottom.2.1 _ n s (patch C B h hr ∘ f) x rfl)
  refine Iff.trans (goodSeam (x := x) f) ?_
  have e := (B.product.2 _ n s g x rfl).trans (T.bottom _ n s (B.map ∘ g) x rfl)
  refine Iff.trans ?_ (and_congr e Iff.rfl)
  change _ ↔ Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val.1)) ∧
    Good x (fun y => (f y).2.val.2)
  rw [goodPair,goodPair,and_assoc,and_assoc]

lemma target_edge (p) : target C B h hr p ∈ T.low ↔ p.2.val.2 = 0 := by
  rw [← C.bottom.1]
  constructor
  · intro hp
    let y : ↥C.start.base := ⟨_,hp⟩
    have e : patch C B h hr p = (y,0) := C.start.emb.injective (C.start.zero y).symm
    exact congrArg (fun z : ↥C.start.base × I => z.2.val) e
  · intro he
    have e : (patch C B h hr p).2 = 0 := Subtype.ext he
    change C.start.map (patch C B h hr p) ∈ _
    rw [show patch C B h hr p = ((patch C B h hr p).1,0) from Prod.ext rfl e,C.start.zero]
    exact Subtype.property _

lemma target_neighborhood {a : ℝ} (small : 4*r ≤ a)
    (nh : ∀ p : ↥C.start.base × I, p.2.val < a →
      range C.start.map ∈ 𝓝[T.region] (C.start.map p)) (p) :
    range (target C B h hr) ∈ 𝓝[T.region] (target C B h hr p) := by
  obtain ⟨O,o,e⟩ := C.start.emb.isInducing.isOpen_iff.mp (patch_open C B h hr).isOpen_range
  rw [target,range_comp,← e,image_preimage_eq_range_inter]
  refine inter_mem (nh _ ((bounds p.2).2.trans_le small)) ?_
  apply mem_nhdsWithin_of_mem_nhds
  apply o.mem_nhds
  change patch C B h hr p ∈ C.start.map ⁻¹' O
  rw [e]
  exact mem_range_self _

lemma target_signed (hw : r/4 ≤ w) (z : Rim q k) (t : Both (r/4))
    (hd : (t.val,(0:ℝ)) ∈ domain r) :
    target C B h hr (z,⟨(t.val,0),hd⟩) =
      T.cyl ((B.restrict hw).map (z,t),0) :=
  C.start.zero (bottomEquiv C ((B.restrict hw).map (z,t)))


structure Frame (C : AttachmentCharts T) where
  width : ℝ
  radius : ℝ
  pos : 0 < radius
  seams : ∀ i, Seam T i width
  side : 2*radius ≤ width
  depth : 4*radius ≤ 1
  near : ∀ p : ↥C.start.base × I, p.2.val < 4*radius →
    range C.start.map ∈ 𝓝[T.region] (C.start.map p)

theorem frames (hq : 0 < q) : Nonempty (Frame C) := by
  obtain ⟨b,hb,⟨J⟩⟩ := seams C hq
  obtain ⟨a,ha,n⟩ := short_collar C
  obtain ⟨s,hs,l⟩ := exists_between (show 0 < min (b/2) (min (1/4) (a/4)) by positivity)
  obtain ⟨l₁,l₂,l₃⟩ := (and_congr Iff.rfl lt_min_iff).mp (lt_min_iff.mp l)
  exact ⟨⟨b,s,hs,J,by linarith,by linarith,fun p hp => n p (by linarith)⟩⟩

namespace Frame
variable {C} (F : Frame C) (P : Pieces C.H)

def strip (i : Fin m) : Seam T i (F.radius/4) :=
  (F.seams i).restrict (by linarith [F.pos,F.side])

def patchMap (i : Fin m) := target C (F.seams i) F.side F.depth

structure Fit (i : Fin m) where
  left : Rim q k × leftHalf F.radius → C.H.M.X × I
  right : Rim q k × quadrant F.radius → Handle q k
  leftProduct : openProduct (seamPlots q k _) P.reverse.cylPlots left
  rightProduct : openProduct (seamPlots q k _) (handlePlots q k) right
  leftFace : ∀ p, (left p).2 = 1 ↔ p.2.val.1 = 0
  rightWall : ∀ p, right p ∈ range wall ↔ p.2.val.1 = 0
  rightFree : ∀ p, right p ∈ freeFace q k ↔ p.2.val.2 = 0
  center : ∀ p, p.2.val = (0,0) → right p = wall (rim p.1)
  oldChart : ∀ p, P.cyl (left p) =
    F.patchMap i (p.1, change _ ⟨p.2.val, p.2.property.1, Or.inl p.2.property.2⟩)
  blockChart : ∀ p, P.disk i (right p) =
    F.patchMap i (p.1, change _ ⟨p.2.val, p.2.property.1, Or.inr p.2.property.2.2⟩)

def chart (reg : P.reverse.region = T.region) (L : F.Fit P i)
    {s : ℝ} (hs : 0 < s) (lt : s < F.radius) :
    P.reverse.RimChart (P.replacement C (div_pos F.pos (by norm_num : (0:ℝ) < 4)) F.strip) i where
  radius := F.radius
  support := s
  pos := hs
  small := lt
  domain := domain F.radius
  half := fun _ hp => hp.2
  openHalf := openHalf _
  change := change _
  chart := F.patchMap i
  emb := target_emb _ _ _ _
  product := target_product _ _ _ _
  neighborhood := by
    rw [reg]
    exact target_neighborhood C (F.seams i) F.side F.depth le_rfl F.near
  edge := by
    rw [P.high]
    exact target_edge C (F.seams i) F.side F.depth
  collar := ⟨_,div_pos F.pos (by norm_num : (0:ℝ) < 4),collar F.pos⟩
  signed := target_signed C (F.seams i) F.side F.depth (by linarith [F.side,F.pos])
  left := L.left
  right := L.right
  leftProduct := L.leftProduct
  rightProduct := L.rightProduct
  leftFace := L.leftFace
  rightWall := L.rightWall
  rightFree := L.rightFree
  center := L.center
  oldChart := L.oldChart
  blockChart := L.blockChart

end Frame
end RimPlane
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle
open JointTopology HandleData Set Topology Filter
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {i : Fin m}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

namespace Pieces
variable {C : AttachmentCharts T} (P : Pieces C.H)

def clear (i : Fin m) : Set X :=
  (P.cyl '' (Prod.fst ⁻¹' (Tubes.tube C i)ᶜ) ∪
    ⋃ j : {j // i ≠ j}, range (P.disk j.val))ᶜ

lemma clear_open [T2Space X] (i : Fin m) : IsOpen (P.clear i) := by
  let := C.H.compact
  exact (IsClosed.union
    (P.cylinder.continuous.isClosedMap _ ((Tubes.room C i).1.isClosed_compl.preimage continuous_fst))
    (isClosed_iUnion_of_finite fun j : {j // i ≠ j} =>
      (isCompact_range (P.disks j.val).continuous).isClosed)).isOpen_compl

lemma disk_clear (i : Fin m) : range (P.disk i) ⊆ P.clear i := by
  rintro _ ⟨z,rfl⟩ (⟨p,hp,he⟩|h)
  · obtain ⟨w,rfl,_⟩ := (P.glue i p z).mp he
    exact hp ((Tubes.room C i).2 (mem_range_self _))
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact disjoint_left.mp (P.separate j.property) (mem_range_self _) hj

theorem shrink [T2Space X] [CompactSpace X] {H : P.reverse.Replacement}
    (D : P.reverse.RimChart H i) :
    ∃ s : ℝ, 0 < s ∧ s < D.radius ∧
      closure (D.chart '' {p | (D.change.symm p.2).val ∈ square s}) ⊆ P.clear i := by
  obtain ⟨U,o,l,u⟩ := (isCompact_range (P.disks i).continuous).exists_isOpen_closure_subset
    ((P.clear_open i).mem_nhdsSet.mpr (P.disk_clear i))
  have h := D.pos.trans D.small
  have zero : (0,0) ∈ square D.radius := by simp [square,h]
  let a : ↥(angle D.radius) := ⟨(0,0),zero,Or.inl le_rfl⟩
  let f : Rim q k × angle D.radius → X := D.chart ∘ Prod.map id D.change
  have cf : Continuous f :=
    D.emb.continuous.comp (continuous_id.prodMap D.change.continuous)
  obtain ⟨V,W,_,ow,hv,hw,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Rim q k)) (isCompact_singleton (x := a)) (o.preimage cf) (by
      rintro ⟨z,t⟩ ⟨_,ht⟩
      change t = a at ht
      subst t
      exact l ⟨_,D.blockChart (z,⟨(0,0),zero,le_rfl,le_rfl⟩)⟩)
  obtain ⟨b,hb,subW⟩ := Metric.isOpen_iff.mp ow a (hw (mem_singleton _))
  obtain ⟨s,hs,lt⟩ := exists_between (lt_min hb h)
  refine ⟨s,hs,lt.trans_le (min_le_right _ _),Subset.trans (closure_mono ?_) u⟩
  rintro _ ⟨⟨z,p⟩,hp,rfl⟩
  have mem : D.change.symm p ∈ W := by
    apply subW
    rw [Metric.mem_ball,Subtype.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    change max (|_ - (0:ℝ)|) (|_ - (0:ℝ)|) < b
    rw [sub_zero,sub_zero]
    exact (max_lt hp.1 hp.2).trans (lt.trans_le (min_le_left _ _))
  have v : f (z,D.change.symm p) ∈ U := sub ⟨hv (mem_univ _),mem⟩
  simpa [f] using v

end Pieces

lemma center_mem {H : T.Replacement} (D : T.RimChart H i) (z : Rim k q) :
    T.cyl (T.foot i (rim z),1) ∈ D.zone := by
  have zero : (0,0) ∈ square D.radius := by simp [square,D.pos.trans D.small]
  let a : ↥(angle D.radius) := ⟨(0,0),zero,Or.inl le_rfl⟩
  refine ⟨(z,D.change a),?_,?_⟩
  · change (D.change.symm (D.change a)).val ∈ square D.support
    rw [Homeomorph.symm_apply_apply]
    change (0,0) ∈ square D.support
    simp [square,D.pos]
  have e := D.blockChart (z,⟨(0,0),zero,le_rfl,le_rfl⟩)
  rw [D.center _ rfl] at e
  exact e.symm.trans ((T.glue i _ _).mpr ⟨rim z,rfl,rfl⟩).symm

theorem splitting_of_fit [T2Space X] [CompactSpace X] (C : AttachmentCharts T)
    (E : T.Enlargement) (P : Pieces C.H)
    (ext : ∀ x : ↥T.keptSet, x.val ∈ E.outside →
      ∀ t, P.cyl (C.H.keep x,t) = T.cyl (x.val,unitInterval.symm t))
    (blocks : ∀ i, Pieces.sweep C P E i = E.block i)
    (F : RimPlane.Frame C) (L : ∀ i, F.Fit P i)
    (orig : ∀ z, (∀ i w, z ≠ (C.H.insert i w,1)) →
      matchesAt P.reverse.cylPlots (tests A) P.cyl z)
    (added : ∀ i p, p ∉ range wall →
      matchesAt (handlePlots q k) (tests A) (P.disk i) p)
    (glue : ∀ i z, ‖z.2.val‖ < 1 → P.reverse.signedWall i z) :
    Nonempty (Splitting C E) := by
  have reg := Pieces.region_of_sweeps C P E ext blocks
  have hr : 0 < F.radius/4 := by linarith [F.pos]
  have ht : F.radius/4 < F.radius := by linarith [F.pos]
  choose s hs ls cs using fun i => P.shrink (F.chart P reg (L i) hr ht)
  let D := fun i => F.chart P reg (L i) (hs i) (ls i)
  have incl (i) : closure (D i).zone ⊆ P.clear i := cs i
  refine ⟨⟨P,ext,blocks,_,hr,F.strip,D,fun z _ => orig z,fun i p _ => added i p,
    ?_,?_,?_⟩⟩
  · intro i z hz
    apply glue
    apply lt_of_le_of_ne z.2.property
    intro e
    exact hz (center_mem (D i) (z.1,⟨z.2.val,e⟩))
  · intro i z hz
    by_contra h
    exact incl i hz (Or.inl ⟨z,h,rfl⟩)
  · intro i j ne
    exact disjoint_left.mpr fun x hx hy => incl i (subset_closure hx)
      (Or.inr (mem_iUnion.mpr ⟨⟨j,ne⟩,hy⟩))

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle
