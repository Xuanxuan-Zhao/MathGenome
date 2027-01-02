import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SlideLevelModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedUpperGlue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandRounding

noncomputable section
namespace IndexGeometry.TOP08.SlideLevelModel
open Geometry JointTopology HandleData SurgeryData Surgery Set Filter Topology
open SmoothManifolds.ModelData LevelCharts BandRounding BandRounding.Seam
open JointTopology.Surgery.TraceCharts (Good)
open JointTopology.Surgery.TraceCharts.Prepared
open PairedUpperGlue
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {M : Space} {k r n : ℕ} {R : Datum M k r} {G : Germs R}
  (C : BandArcSpec.Collar R) (P : Presentation R G)
  {s : Set (Euclidean n)} {x : s}

lemma packed : IsOpenEmbedding (pack C) := by
  let i : Domain C → S r × V (k+1) := fun z => (z.2,z.1.val)
  have hi : IsOpenEmbedding i := (IsOpenEmbedding.id.prodMap
    (isOpen_lt continuous_norm (continuous_const (y := 1+C.depth))).isOpenEmbedding_subtypeVal).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding
  apply IsOpenEmbedding.of_comp _ hi
  exact (Rounding.radial_open (p := r) (q := k) (C.small.trans C.germ.small.2)).comp
    ((Homeomorph.prodComm (S k) (S r)).isOpenEmbedding.prodMap IsOpenEmbedding.id)

lemma unpack (g : s → Band k r C.depth)
    (h : Good x (values C ∘ pack C ∘ g)) : Good x (coords ∘ g) := by
  let u := fun y => (⟨(g y).1.1.val,mem_sphere_zero_iff_norm.mp (g y).1.1.property⟩ :
    HandleData.Sphere (k+1))
  have pos (y) : 0 < 1 + (g y).2.val := by
    linarith [(g y).2.property.1,C.small,C.germ.small.2]
  obtain ⟨hu,hr⟩ := (germPolar u _ pos).mp (germFst h)
  have ht : Good x (fun y => (g y).2.val) := by
    simpa using germMap hr (fun t => t-1) (by fun_prop)
  exact germPair hu (germPair (germSnd h) ht)

lemma joinTest (cl : ClosedSpace M) (g : s → Band k r C.depth) :
    Good x (coords ∘ g) ↔ outgoingPlots R G s (Seam.join C ∘ g) x := by
  refine ⟨Seam.plot C G cl g,fun h => unpack C g (cap_inverse C G cl ?_)⟩
  exact LevelCharts.move (Eventually.of_forall fun y => (cap_pack C (g y)).symm) h

lemma keptEmb (R : Datum M k r) : IsEmbedding (keep R) := by
  apply (Rounding.outgoing_closed R).isEmbedding.of_comp_iff.mp
  exact (Rounding.trace_legs R).1.isEmbedding.comp
    ((isEmbedding_graph (continuous_const (y := (1 : unitInterval)))).comp IsEmbedding.subtypeVal)

include C P in
lemma keptTest (cl : ClosedSpace M) (f : s → exterior R) :
    charts M.presentation s (Subtype.val ∘ f) x ↔ outgoingPlots R G s (keep R ∘ f) x := by
  classical
  by_cases hx : (f x).val ∈ range R.a
  · obtain ⟨z,ez⟩ := hx
    have hz : ‖z.2.val‖ = 1 := z.2.property.antisymm
      (le_of_not_gt fun h => (f x).property ⟨z,h,ez⟩)
    let w : Band k r C.depth := ((z.1,⟨z.2.val,mem_sphere_zero_iff_norm.mpr hz⟩),
      ⟨0,neg_lt_zero.mpr C.pos,C.pos⟩)
    have hw : radialBand C w = (f x).val :=
      (C.germ.agrees (widenL C w) z.2 (by simp [w,widenL])).trans ez
    let : Nonempty (Band k r C.depth) := ⟨w⟩
    let g := Function.invFun (radialBand C) ∘ Subtype.val ∘ f
    have aux (hc : ContinuousAt (Subtype.val ∘ f) x) :
        charts M.presentation s (Subtype.val ∘ f) x ↔ outgoingPlots R G s (keep R ∘ f) x := by
      have e : radialBand C ∘ g =ᶠ[𝓝 x] Subtype.val ∘ f := by
        filter_upwards [hc.eventually ((Seam.radial_open C).isOpen_range.eventually_mem
          (show (Subtype.val ∘ f) x ∈ range (radialBand C) from ⟨w,hw⟩))] with y hy
        exact Function.invFun_eq hy
      have ej : Seam.join C ∘ g =ᶠ[𝓝 x] keep R ∘ f := by
        filter_upwards [e] with y hy
        exact (cap_pack C (g y)).symm.trans (cap_old C _ _ hy)
      have a := C.germ.patch.2 _ n s (widenL C ∘ g) x rfl
      exact (Iff.intro (fun h => CollarTransfer.chart_congr h e.symm)
        (fun h => CollarTransfer.chart_congr h e)).trans (a.symm.trans
          ((joinTest C cl g).trans ⟨LevelCharts.move ej,LevelCharts.move ej.symm⟩))
    constructor
    · exact fun h => (aux h.1).mp h
    intro h
    have hc := ((P.levelAtlas _ n s (keep R ∘ f) x rfl).mp h).1
    exact (aux (continuous_subtype_val.continuousAt.comp
      ((P.level.isEmbedding.comp (keptEmb R)).isInducing.continuousAt_iff.mpr hc))).mpr h
  exact CollarTransfer.topSlice G (Rounding.trace_legs R).1
    (by intro d u y a; exact Rounding.cylinder_cases G) s (Subtype.val ∘ f) x hx

def ringMap (k r : ℕ) : Rim (k+1) (r+1) ≃ₜ RingFace k r where
  toFun z := (⟨z.1.val,mem_sphere_zero_iff_norm.mpr z.1.property⟩,
    ⟨z.2.val,mem_sphere_zero_iff_norm.mpr z.2.property⟩)
  invFun z := (⟨z.1.val,mem_sphere_zero_iff_norm.mp z.1.property⟩,
    ⟨z.2.val,mem_sphere_zero_iff_norm.mp z.2.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def freeMap (k r : ℕ) : Wall (r+1) (k+1) ≃ₜ D k × S r :=
  (wallFoot r k).trans (Homeomorph.prodComm _ _)

def tube (k r : ℕ) (t : ℝ) :=
  (ringMap k r).prodCongr (Homeomorph.refl ↥(Ioo (-t) t))

lemma joinedOpen : IsOpenEmbedding (Seam.join C) := by
  rw [show Seam.join C = cap C ∘ pack C from funext fun z => (cap_pack C z).symm]
  exact (cap_open C).comp (packed C)

lemma face_eq (z : D k × S r) : cap C (fromFace C z) = insertFace R z :=
  inner_eq C (fromFace C z) z.1.property

include C in
lemma faceEmb : IsEmbedding (insertFace R) := by
  have hi : IsEmbedding (fromFace C) := by
    apply (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).of_comp_iff.mp
    exact IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  rw [show insertFace R = cap C ∘ fromFace C from funext fun z => (face_eq C z).symm]
  exact (cap_open C).isEmbedding.comp hi

include C in
include P in
lemma faceTest (cl : ClosedSpace M) (f : s → Wall (r+1) (k+1)) :
    wallPlots _ _ s f x ↔ outgoingPlots R G s (insertFace R ∘ freeMap k r ∘ f) x := by
  let g := fromFace C ∘ freeMap k r ∘ f
  have e : cap C ∘ g = insertFace R ∘ freeMap k r ∘ f := funext fun y => face_eq C _
  rw [← e]
  have swap : wallPlots _ _ s f x ↔ Good x (values C ∘ g) :=
    ⟨fun h => germPair (germSnd h) (germFst h),fun h => germPair (germSnd h) (germFst h)⟩
  exact swap.trans ⟨fun h => (P.levelAtlas _ n s _ x rfl).mpr (cap_plot C G cl P g h),
    cap_inverse C G cl⟩

lemma joinSides (z : Band k r C.depth) :
    (Seam.join C z ∈ range (keep R) ↔ 0 ≤ z.2.val) ∧
    (Seam.join C z ∈ range (insertFace R) ↔ z.2.val ≤ 0) := by
  constructor
  · constructor
    · rintro ⟨w,h⟩
      obtain ⟨v,hv,ev⟩ := old_coordinates C ((cap_pack C z).trans h.symm)
      have eq := (packed C).injective hv
      subst v
      exact sign_of_exterior C.germ (widenL C z)
        (show radialBand C z ∈ exterior R from ev.symm ▸ w.property)
    intro h
    rcases h.eq_or_lt with e|p
    · refine ⟨lip R z.1,((cap_pack C z).symm.trans (cap_old C z _ ?_)).symm⟩
      exact C.germ.agrees (widenL C z) (edge z.1.2) (by
        change z.1.2.val = (1+z.2.val) • z.1.2.val
        simp [← e])
    simp only [Seam.join,dite_eq_left p]
    exact mem_range_self _
  constructor
  · rintro ⟨v,h⟩
    have he := cap_injective C (((face_eq C v).trans h).trans (cap_pack C z).symm)
    have eq : v.1.val = scaled z := congrArg (fun p : Domain C => p.1.val) he
    have le := v.1.property
    rw [eq,scale_norm C] at le
    linarith
  intro h
  simp only [Seam.join,dite_eq_right (not_lt.mpr h)]
  exact mem_range_self _

lemma realize (N : Space) (cn : ClosedSpace N) (d : ℕ) (e : N.dim = d) :
    ∃ (B : HandleData.Closed.{0} d) (f : N ≃ₜ B.X),
      IsDiffeomorphism N.presentation B.smooth f ∧
      ∀ z, matchesAt (charts N.presentation) (charts B.smooth) f z := by
  subst d
  exact ⟨PairedLowerLinks.Foot.closedModel N cn,Homeomorph.refl _,
    ReorderData.Lower.identityDiffeo (PairedLowerLinks.Foot.closedModel N cn).toBody,
    fun _ _ _ _ _ _ => Iff.rfl⟩
lemma transported {X Y Z W : Type} (i : X → Y) (h : Function.Surjective i)
    (j : Y → Z) (f : Z → W) (hf : Function.Injective f) (z : Z) :
    f z ∈ range (f ∘ j ∘ i) ↔ z ∈ range j := by
  rw [← Function.comp_assoc,h.range_comp (f ∘ j)]
  exact ⟨fun ⟨y,e⟩ => ⟨y,hf e⟩,fun ⟨y,e⟩ => ⟨y,congrArg f e⟩⟩

open PairedLowerLinks.Foot (closedModel)
variable (cl : ClosedSpace M) (a : Framing (closedModel M cl) (k+1) (r+1))
  (ha : a.a = R.a ∘ wallFoot k r)

include ha in
lemma cutEq : SurgeryData.complement a = exterior R := by
  ext y
  apply not_congr
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨wallFoot k r z,h,(congrFun ha z).symm⟩
  rintro ⟨z,h,rfl⟩
  exact ⟨(wallFoot k r).symm z,h,congrFun ha _⟩

include ha in
lemma legs (x : exterior R) (y : Wall (r+1) (k+1)) :
    keep R x = insertFace R (freeMap k r y) ↔ ∃ z : Rim (k+1) (r+1),
      x.val = a.a (rim z) ∧ y = rim z.swap := by
  rw [ha]
  constructor
  · intro h
    let v := freeMap k r y
    obtain ⟨u,hu,hv⟩ := (Rounding.leg_intersection R (x.val,1)
      (v.1,edge v.2)).mp (congrArg (outgoingMap R) h)
    refine ⟨(ringMap k r).symm (u.1,v.2),?_,Prod.ext rfl (congrArg Prod.fst hv)⟩
    change x.val = R.a (u.1,edge v.2)
    rw [show edge v.2 = u.2 from congrArg Prod.snd hv]
    exact congrArg Prod.fst hu
  rintro ⟨z,h,rfl⟩
  exact Quot.sound ⟨ringMap k r z,congrArg Sum.inl (Subtype.ext h),rfl⟩

lemma tubePlot (t : ℝ) (g : s → Rim (k+1) (r+1) × Ioo (-t) t) :
    ambient (fun p : Rim (k+1) (r+1) × Ioo (-t) t => (p.1.1.val,p.1.2.val,p.2.val)) s g x ↔
    Good x (coords ∘ tube k r t ∘ g) := by
  have eq : coords ∘ tube k r t ∘ g =
      fun y => ((g y).1.1.val,(g y).1.2.val,(g y).2.val) := by
    funext y
    exact Prod.ext rfl (Prod.ext rfl rfl)
  rw [eq]
  rfl

include ha C in
theorem build {B : HandleData.Closed.{0} M.dim} (f : P.N ≃ₜ B.X)
    (hf : ∀ z, matchesAt (charts P.N.presentation) (charts B.smooth) f z) :
    ∀ (i : SurgeryData.complement a ≃ₜ exterior R), (∀ y, (i y).val = y.val) →
    ∃ T : Replacement a B, T.keep = (P.level.trans f) ∘ keep R ∘ i := by
  intro i hi
  let j := freeMap k r
  let e := P.level.trans f
  let t := tube k r C.depth
  have tests (z) : matchesAt (outgoingPlots R G) (charts B.smooth) e z := by
    intro m u g x _
    exact (P.levelAtlas _ m u g x rfl).trans (hf _ m u (P.level ∘ g) x rfl)
  refine ⟨{
    keep := e ∘ keep R ∘ i
    insert := e ∘ insertFace R ∘ j
    kept := e.isEmbedding.comp ((keptEmb R).comp i.isEmbedding)
    inserted := e.isEmbedding.comp ((faceEmb C).comp j.isEmbedding)
    keepSmooth := by
      intro z m u g x _
      have h := (keptTest C P cl (x := x) (i ∘ g)).trans
        (tests _ m u (keep R ∘ i ∘ g) x rfl)
      rw [show Subtype.val ∘ i ∘ g = Subtype.val ∘ g from funext fun y => hi (g y)] at h
      exact h
    insertSmooth := fun _ m u g x _ => (faceTest C P cl (x := x) g).trans
      (tests _ m u (insertFace R ∘ j ∘ g) x rfl)
    meet := by
      intro x y
      have h := legs cl a ha (i x) y
      rw [hi] at h
      exact e.injective.eq_iff.trans h
    quotientMap := ?_
    width := C.depth
    pos := C.pos
    seam := e ∘ Seam.join C ∘ t
    product := ⟨e.isOpenEmbedding.comp ((joinedOpen C).comp t.isOpenEmbedding),
      fun _ m u g x _ => (tubePlot C.depth (x := x) g).trans ((joinTest C cl (G := G) (x := x) (t ∘ g)).trans
        (tests _ m u (Seam.join C ∘ t ∘ g) x rfl))⟩
    center := ?_
    sides := fun p => ⟨(transported i i.surjective (keep R) e e.injective _).trans
      (joinSides C (t p)).1,(transported j j.surjective (insertFace R) e e.injective _).trans
      (joinSides C (t p)).2⟩
    },rfl⟩
  · have eq : Sum.elim (e ∘ keep R ∘ i) (e ∘ insertFace R ∘ j) =
        e ∘ Quot.mk (glue (lip R) (fun z => (edge z.1,z.2))) ∘ (i.sumCongr j) := by
      funext z
      cases z <;> rfl
    rw [eq]
    exact e.isQuotientMap.comp (isQuotientMap_quot_mk.comp (i.sumCongr j).isQuotientMap)
  · intro p hp
    change e (Seam.join C (t p)) = e (insertFace R (j (rim p.1.swap)))
    apply e.injective.eq_iff.mpr
    have h : (t p).2.val = 0 := hp
    rw [Seam.join,dite_eq_right (not_lt.mpr h.le)]
    apply congrArg (insertFace R)
    refine Prod.ext (Subtype.ext ?_) rfl
    change (1+(t p).2.val) • (t p).1.1.val = (t p).1.1.val
    simp [h]

lemma congrVal {X : Type} [TopologicalSpace X] {U V : Set X} (eq : U = V) (x : U) :
    (Homeomorph.setCongr eq x).val = x.val := rfl

theorem forClosed (M : Space) (cl : ClosedSpace M) (R : Datum M k r)
    (a : Framing (closedModel M cl) (k+1) (r+1)) (ha : a.a = R.a ∘ wallFoot k r) :
    ∃ (G : Germs R) (P : Presentation R G)
      (B : HandleData.Closed.{0} M.dim) (T : Replacement a B) (f : P.N ≃ₜ B.X),
      ClosedSpace P.N ∧ IsDiffeomorphism P.N.presentation B.smooth f ∧
      ∀ (x : exterior R) (y : SurgeryData.complement a),
        x.val = y.val → f (P.level (keep R x)) = T.keep y := by
  let : CompactSpace M := cl.1
  obtain ⟨D,_⟩ := BandArcs.collars (fun _ : Unit => R)
    (fun _ _ ne => False.elim (ne (Subsingleton.elim _ _)))
  obtain ⟨G,P,cn⟩ := Levels.exists_closed cl R
  obtain ⟨B,f,df,hf⟩ := realize P.N cn M.dim P.levelDim
  let i := Homeomorph.setCongr (cutEq cl a (R := R) ha)
  have hi (y) : (i y).val = y.val := congrVal (cutEq cl a ha) y
  obtain ⟨T,ht⟩ := build (D ()) P cl a ha f hf i hi
  refine ⟨G,P,B,T,f,cn,df,?_⟩
  intro x y h
  rw [ht,show x = i y from Subtype.ext (h.trans (hi y).symm)]
  rfl

theorem compatible : SlideLevelSpec.model := by
  intro d k r L hd hk hr dim I inc C sub reg M R a ha
  have cl : ClosedSpace M := ⟨L.closed.1,(Atlas.boundary M).trans L.closed.2⟩
  exact forClosed M cl R a ha

theorem model {d k r : ℕ} {L : HandleData.Closed.{0} d} (hd : 5 ≤ d)
    (hk : 2 ≤ k) (hr : 1 ≤ r) (dim : k+1+(r+1) = d+1)
    (R : Datum (PairedLowerLinks.Models.space L.toBody (by omega)) k r)
    (a : Framing L (k+1) (r+1)) (ha : a.a = R.a ∘ wallFoot k r) :
    ∃ (G : Germs R) (P : Presentation R G)
      (B : HandleData.Closed.{0} d) (T : Replacement a B) (f : P.N ≃ₜ B.X),
      ClosedSpace P.N ∧ IsDiffeomorphism P.N.presentation B.smooth f ∧
      ∀ (x : exterior R) (y : SurgeryData.complement a),
        x.val = y.val → f (P.level (keep R x)) = T.keep y := by
  let M := PairedLowerLinks.Models.space L.toBody (by omega)
  exact @compatible d k r L hd hk hr dim M.model M.inclusion M.charts M.compatible
    M.regular R a ha

end IndexGeometry.TOP08.SlideLevelModel
