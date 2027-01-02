import Mathlib.Geometry.Manifold.Instances.Sphere
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleTraceAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleTraceBases

/-!
# Compatible triangulations of the two ends of a handle trace

The rimless cases use a clopen subcomplex. Otherwise, choose a third cut just
inside the first footprint. Triangulate the lower level with all three cuts
and the boundary marked. The third cut gives a compact neighborhood on which
to transfer that mesh to the replacement level. Complete the upper mesh while
protecting the first exterior, then read back the upper subdivision there.
The restriction maps give the two affine comparisons.

The two applications of relative chart assembly use short paths in the
initial image. At a radial cut, smoothness in both directions identifies a
local defining function whose derivative has a right inverse along the
time line. This gives the inward direction used for the path estimate.
-/

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Filter Structures Classical JointTopology HandleData
open SmoothManifolds.CornerData SmoothManifolds.ModelData
open scoped unitInterval
open Panels
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {d k q m : ℕ} {B : Atlas X (d+1)} {S : Set X} {T : Trace B S k q m}
  {C : AttachmentCharts T}

omit [CompactSpace X] in
theorem rimlessBases (da : Describes (tests B) B) (J : TraceCollars C)
    (dim : k = 0 ∨ q = 0) : Nonempty (TraceBases J) := by
  have wall (ext : MarkedBase B S (exteriorProduct J.F)) :
      ext.mesh.carries {x | x.val ∈ (exteriorProduct J.E).base} := by
    have eq : {x : ↥(exteriorProduct J.F).base | x.val ∈ (exteriorProduct J.E).base} = univ := by
      apply eq_univ_of_forall
      rintro ⟨_,x,rfl⟩
      exact ⟨⟨x.val,(rimlessOutside J.E dim _).mpr ((rimlessOutside J.F dim _).mp x.property)⟩,rfl⟩
    rw [eq]
    exact ⟨isClosed_univ,ext.mesh.K,Subset.rfl,fun x => iff_of_true x.property (mem_univ _)⟩
  rcases dim with hk|hq
  · have hi : HasPanel B S J.U := by
      apply panel da J.hi.2.1
      rw [J.hi.1]
      exact ⟨C.H.M,C.H.upper,C.H.compact,C.H.emb,C.H.image,C.H.smooth,C.H.side⟩
    have cl := J.h.clopen (Or.inl hk) J.hi.2.2.1 (t := 1)
      (fun _ hz => highTime (J.hi.1.subset hz))
    obtain ⟨ext,b,a,⟨r,er⟩,l,el⟩ := J.h.pairBases J.p da cl (J.p.fullLow J.lo.1 hk) hi
    exact ⟨ext,a,b,wall ext,(fun _ _ => ⟨l.toAffineMap,fun x _ => el x⟩),
      fun _ _ => ⟨r.toAffineMap,fun x _ => er x⟩⟩
  have lo : HasPanel B S J.L := by
    apply panel da J.lo.2.1
    rw [J.lo.1]
    exact ⟨T.N,fun y => T.cyl (y,0),T.compact,T.cylinder.comp
      (isEmbedding_graph continuous_const),rfl,T.bottom,Set.ext fun y => T.fixed (y,0)⟩
  have cl := J.p.clopen (Or.inr hq) J.lo.2.2.1 (t := 0) (by
    intro z hz
    obtain ⟨x,e⟩ := J.lo.1.subset hz
    exact congrArg Prod.snd (T.cylinder.injective e.symm))
  obtain ⟨ext,a,b,⟨l,el⟩,r,er⟩ := J.p.pairBases J.h da cl (J.h.fullHigh J.hi.1 hq) lo
  exact ⟨ext,a,b,wall ext,(fun _ _ => ⟨l.toAffineMap,fun x _ => el x⟩),
    fun _ _ => ⟨r.toAffineMap,fun x _ => er x⟩⟩

open Admissibility Subdivision
open private support_inside carries_of_dense from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMeshGluing

/- A marked image admits coordinates in the original vertex space. -/
omit [T2Space X] [CompactSpace X] in
theorem markedCoordinates {Y : Type} [TopologicalSpace Y] (P : Simplices X)
    {u : Y → X} (emb : IsEmbedding u) (car : P.carries (range u)) :
    ∃ Q : Simplices Y, P.Fits Q u ∧
      (∀ D, P.carries (u '' D) → Q.carries D) ∧
      (∀ {n} (A : Atlas X n), SmoothTriangulation A P.K P.h → RegularFaces A Q.K (u ∘ Q.h)) ∧
      ∃ l : (Q.V → ℝ) →ᵃ[ℝ] (P.V → ℝ),
      ∀ y, l (Q.h.symm y).val = (P.h.symm (u y)).val := by
  obtain ⟨cl,K,sub,mem⟩ := car
  have inc : realization K ⊆ realization P.K :=
    iUnion₂_subset fun s hs => subset_iUnion₂ (s := fun s _ => faceSet s) s (sub hs)
  let i := Set.inclusion inc
  let e := P.h.isEmbedding.comp (IsEmbedding.inclusion inc)
  have im : range (P.h ∘ i) = range u := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (mem (i z)).mp z.property
    intro hx
    exact ⟨⟨_,(mem (P.h.symm x)).mpr (by rwa [P.h.apply_symm_apply])⟩,P.h.apply_symm_apply _⟩
  let f : Triangulation K Y :=
    e.toHomeomorph.trans ((Homeomorph.setCongr im).trans emb.toHomeomorph.symm)
  have back (y) : P.h.symm (u y) = i (f.symm y) := by
    apply P.h.injective
    rw [P.h.apply_symm_apply]
    have eq (z) : u (f z) = P.h (i z) :=
      congrArg Subtype.val (emb.toHomeomorph.apply_symm_apply
        (Homeomorph.setCongr im (e.toHomeomorph z)))
    rw [← eq,f.apply_symm_apply]
  let Q : Simplices Y := ⟨_,K,P.finite.subset sub,f⟩
  have eq (z) : u (f z) = P.h (i z) := by
    apply P.h.symm.injective
    rw [back,f.symm_apply_apply,P.h.symm_apply_apply]
  have mark (D : Set Y) (h : P.carries (u '' D)) : Q.carries D := by
    have clD : IsClosed D := emb.injective.preimage_image D ▸ h.1.preimage emb.continuous
    apply carries_of_dense clD subset_closure
    intro x hx s hs _ pos y hy
    apply emb.injective.mem_set_image.mp
    change u (f y) ∈ _
    rw [eq]
    exact support_inside h (show P.h (i x) ∈ u '' D by rw [← eq]; exact mem_image_of_mem _ hx)
      (s := s) pos (i y) hy
  have reg {n} (A : Atlas X n) (sm : SmoothTriangulation A P.K P.h) :
      RegularFaces A Q.K (u ∘ Q.h) := by
    rw [show u ∘ Q.h = P.h ∘ i from funext eq]
    exact fun s hs a ha x hx h => by
      obtain ⟨V,o,m,g,d,r,e⟩ := sm s (sub hs) a ha (i x) hx h
      exact ⟨V,o,m,g,d,r,fun y hy => e (i y) hy⟩
  refine ⟨Q,⟨emb,⟨cl,K,sub,mem⟩,?_⟩,mark,reg,AffineMap.id ℝ _,fun y =>
    congrArg Subtype.val (back y).symm⟩
  intro s hs inside
  have sk : s ∈ K.faces := by
    by_cases ne : s.Nonempty
    · obtain ⟨v,hv,pv⟩ := bary ne
      let x : ↥(realization P.K) := ⟨v,mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩
      obtain ⟨t,ht,vt⟩ := mem_iUnion₂.mp ((mem x).mpr (inside x hv))
      exact K.down ht fun j hj => by
        by_contra hn
        exact (pv j hj).ne' (vt.2.1 j hn)
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    exact K.empty
  refine ⟨s,sk,AffineMap.id ℝ _,fun y hy => ?_⟩
  rw [back] at hy ⊢
  exact ⟨hy,rfl⟩

omit [CompactSpace X] [T2Space X] in
theorem EndAgreement.refineBase {V : ProductRegion X} {F : T.Enlargement}
    (p : EndAgreement (exteriorProduct F) V) (da : Describes (tests B) B)
    (a : MarkedBase B S V) (car : a.mesh.carries (range p.u)) :
    ∃ Q : MarkedBase B S (exteriorProduct F),
      (∀ D, a.mesh.carries (p.u '' D) → Q.mesh.carries D) ∧
      a.mesh.Fits Q.mesh p.u ∧
      ∀ s ∈ Q.mesh.K.faces, ∃ l : (Q.mesh.V → ℝ) →ᵃ[ℝ] (a.mesh.V → ℝ),
        ∀ z, (Q.mesh.h.symm z).val ∈ faceSet s →
          l (Q.mesh.h.symm z).val = (a.mesh.h.symm (p.u z)).val := by
  obtain ⟨H,fit,marks,reg,l,hl⟩ := markedCoordinates a.mesh p.emb car
  have side : H.carries {x | x.val ∈ S} := by
    apply marks
    rw [← show p.u ⁻¹' {x | x.val ∈ S} = {x | x.val ∈ S} from Set.ext p.side,
      image_preimage_eq_inter_range]
    exact carries_inter a.side car
  have sm : RegularFaces (pullPatch p.u '' onSet B V.base) H.K H.h := by
    rintro s hs _ ⟨b,hb,rfl⟩
    exact reg _ a.regular s hs b hb
  have r := RegularFaces.map ((describes_set da _).pull p.emb (p.plots (exterior_regular F)))
    (describes_set da _) IsEmbedding.id (fun _ _ _ _ _ _ => Iff.rfl) H.finite H.h.continuous sm
  exact ⟨⟨H,r,side⟩,marks,fit,fun _ _ => ⟨l,fun z _ => hl z⟩⟩

omit [CompactSpace X] [T2Space X] in
theorem basesOfRefinement (da : Describes (tests B) B) (J : TraceCollars C)
    (a : MarkedBase B S J.L) (ext : MarkedBase B S (exteriorProduct J.F))
    (b : MarkedBase B S J.U)
    (wall : ext.mesh.carries {x | x.val ∈ (exteriorProduct J.E).base})
    (left : ∀ s ∈ ext.mesh.K.faces, ∃ l : (ext.mesh.V → ℝ) →ᵃ[ℝ] (a.mesh.V → ℝ),
      ∀ z, (ext.mesh.h.symm z).val ∈ faceSet s →
        l (ext.mesh.h.symm z).val = (a.mesh.h.symm (J.p.u z)).val)
    (right : b.mesh.Fits ext.mesh J.h.u) : Nonempty (TraceBases J) := by
  obtain ⟨Q,reg,marks,fit⟩ := restrict_smooth (describes_set da _) (describes_set da _)
    J.h.emb (J.h.plots (exterior_regular J.F)) right.2.1 b.regular
  obtain ⟨G,h,_,_,l,hl⟩ := markedCoordinates b.mesh J.h.emb right.2.1
  have side : Q.carries {x | x.val ∈ S} := marks _ (right.carries ext.side)
  refine ⟨⟨Q,reg,side⟩,a,b,marks _ (right.carries wall),?_,?_⟩
  swap
  · intro s hs
    obtain ⟨_,_,r,hr⟩ := (fit G id h).2.2 s hs (fun x _ => ⟨_,rfl⟩)
    exact ⟨l.comp r,fun z hz => (congrArg l (hr z hz).2).trans (hl z)⟩
  intro s hs
  obtain ⟨t,ht,f,hf⟩ := (fit _ id right).2.2 s hs (fun x _ => ⟨_,rfl⟩)
  obtain ⟨l,hl⟩ := left t ht
  exact ⟨l.comp f,fun z hz => (congrArg l (hf z hz).2).trans (hl z (hf z hz).1)⟩

namespace TraceCollars
variable (J : TraceCollars C)
omit [CompactSpace X] [T2Space X]

def lower : T.N.X ≃ₜ ↥J.L.base :=
  (T.cylinder.comp (isEmbedding_graph (continuous_const (y := (0 : I))))).toHomeomorph.trans
    (Homeomorph.setCongr J.lo.1.symm)

theorem lower_eq (x : ↥J.F.outside) : J.p.u (floorCoord J.F x) = J.lower x.val := by
  apply Subtype.ext
  apply J.p.atBase (t := 0) _ x
  intro z hz
  obtain ⟨y,e⟩ := J.lo.1.subset hz
  exact congrArg Prod.snd (T.cylinder.injective e.symm)

theorem lower_range : J.lower ⁻¹' range J.p.u = J.F.outside := by
  ext x
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := (floorCoord J.F).surjective z
    rw [J.lower_eq] at hz
    exact J.lower.injective hz ▸ y.property
  exact fun h => ⟨_,J.lower_eq ⟨x,h⟩⟩

theorem lower_wall :
    J.lower ⁻¹' (J.p.u '' {x | x.val ∈ (exteriorProduct J.E).base}) = J.E.outside := by
  ext x
  constructor
  · rintro ⟨z,⟨w,hw⟩,hz⟩
    obtain ⟨y,rfl⟩ := (floorCoord J.F).surjective z
    rw [J.lower_eq] at hz
    have e : w.val = y.val := congrArg Prod.fst (T.cylinder.injective hw)
    exact (e.trans (J.lower.injective hz)) ▸ w.property
  exact fun h => ⟨_,⟨⟨x,h⟩,rfl⟩,J.lower_eq ⟨x,interior_subset (J.sub h)⟩⟩

theorem lowerMeshes (da : Describes (tests B) B) (P : Simplices T.N.X)
    (reg : SmoothTriangulation (patches T.N.smooth.smoothStructure.val) P.K P.h)
    (bd : P.carries (boundary T.N.smooth)) (f : P.carries J.F.outside)
    (e : P.carries J.E.outside) :
    ∃ (a : MarkedBase B S J.L) (ext : MarkedBase B S (exteriorProduct J.F)),
      ext.mesh.carries {x | x.val ∈ (exteriorProduct J.E).base} ∧
      (∀ D, P.carries D → a.mesh.carries (J.lower '' D)) ∧
      a.mesh.Fits ext.mesh J.p.u ∧
      ∀ s ∈ ext.mesh.K.faces, ∃ l : (ext.mesh.V → ℝ) →ᵃ[ℝ] (a.mesh.V → ℝ),
        ∀ z, (ext.mesh.h.symm z).val ∈ faceSet s →
          l (ext.mesh.h.symm z).val = (a.mesh.h.symm (J.p.u z)).val := by
  have sm := RegularFaces.map (describes_body T.N) (describes_set da _) J.lower.isEmbedding
    (show ∀ x, matchesAt (charts T.N.smooth) (restricted B J.L.base) J.lower x from T.bottom)
    P.finite P.h.continuous reg
  have mark : P.carries (J.lower ⁻¹' {x | x.val ∈ S}) := by
    rwa [show J.lower ⁻¹' {x | x.val ∈ S} = boundary T.N.smooth from Set.ext fun y => T.fixed (y,0)]
  let a : MarkedBase B S J.L := ⟨moveBase P J.lower,sm,move_mark mark⟩
  have car : a.mesh.carries (range J.p.u) := by
    apply move_mark
    rw [J.lower_range]
    exact f
  obtain ⟨Q,marks,fit,l⟩ := J.p.refineBase da a car
  refine ⟨a,Q,marks _ ?_,fun D h => move_mark (by rw [J.lower.injective.preimage_image]; exact h),fit,l⟩
  apply move_mark
  rw [J.lower_wall]
  exact e

def upper : C.H.M.X ≃ₜ ↥J.U.base :=
  C.H.emb.toHomeomorph.trans (Homeomorph.setCongr (C.H.image.trans J.hi.1.symm))

theorem kept : J.O ⊆ T.keptSet := by
  intro x hx h
  obtain ⟨i,w,_,e⟩ := mem_iUnion.mp h
  exact Set.disjoint_left.mp (J.off i) hx ⟨w,e⟩

def transfer : ↥J.O → C.H.M.X := C.H.keep ∘ Set.inclusion J.kept

theorem transfer_open : IsOpenEmbedding J.transfer := by
  refine ⟨C.H.kept.comp (IsEmbedding.inclusion J.kept),?_⟩
  apply C.H.quotientMap.isCoinducing.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  change IsOpen (C.H.keep ⁻¹' range J.transfer) ∧
    IsOpen (Function.uncurry C.H.insert ⁻¹' range J.transfer)
  constructor
  · have eq : C.H.keep ⁻¹' range J.transfer = Subtype.val ⁻¹' J.O := by
      ext x
      constructor
      · rintro ⟨y,h⟩
        have e : Set.inclusion J.kept y = x := C.H.kept.injective h
        rw [← e]
        exact y.property
      exact fun hx => ⟨⟨x.val,hx⟩,rfl⟩
    rw [eq]
    exact J.op.preimage continuous_subtype_val
  have eq : Function.uncurry C.H.insert ⁻¹' range J.transfer = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨i,y⟩ ⟨x,h⟩
    obtain ⟨z,e,_⟩ := (C.H.meet (Set.inclusion J.kept x) i y).mp h
    exact Set.disjoint_left.mp (J.off i) x.property ⟨_,e.symm⟩
  rw [eq]
  exact isOpen_empty

theorem transfer_plots (x : ↥J.O) :
    matchesAt (fun s f t => charts T.N.smooth s (Subtype.val ∘ f) t)
      (charts C.H.M.smooth) J.transfer x := by
  intro n s f t e
  exact C.H.keepSmooth _ n s (Set.inclusion J.kept ∘ f) t rfl

def upperExterior : ↥(exteriorProduct J.F).base → C.H.M.X :=
  J.transfer ∘ Set.inclusion J.buffer ∘ (floorCoord J.F).symm

theorem upperExterior_eq : J.upper ∘ J.upperExterior = J.h.u := by
  funext x
  obtain ⟨y,rfl⟩ := (floorCoord J.F).surjective x
  apply Subtype.ext
  rw [J.h.atBase (t := 1) (fun _ h => highTime (J.hi.1.subset h))]
  change (J.upper (J.transfer (Set.inclusion J.buffer ((floorCoord J.F).symm (floorCoord J.F y))))).val = _
  rw [Homeomorph.symm_apply_apply]
  exact C.H.oldEnd (Set.inclusion J.kept (Set.inclusion J.buffer y))

theorem upperExterior_regular (da : Describes (tests B) B)
    (ext : MarkedBase B S (exteriorProduct J.F)) :
    RegularFaces (patches C.H.M.smooth.smoothStructure.val) ext.mesh.K
      (J.upperExterior ∘ ext.mesh.h) := by
  have em := J.transfer_open.isEmbedding.comp
    ((IsEmbedding.inclusion J.buffer).comp (floorCoord J.F).symm.isEmbedding)
  have pl : ∀ x, matchesAt (restricted B (exteriorProduct J.F).base)
      (charts C.H.M.smooth) J.upperExterior x := by
    intro x n s f t e
    have h := J.h.plots (exterior_regular J.F) x n s f t e
    rw [← J.upperExterior_eq] at h
    exact h.trans (C.H.smooth _ n s (J.upperExterior ∘ f) t rfl).symm
  exact RegularFaces.map (describes_set da _) (describes_body C.H.M)
    em pl ext.mesh.finite ext.mesh.h.continuous ext.regular

theorem upperMeshes (da : Describes (tests B) B)
    (ext : MarkedBase B S (exteriorProduct J.F)) (P : Simplices C.H.M.X)
    (reg : SmoothTriangulation (patches C.H.M.smooth.smoothStructure.val) P.K P.h)
    (bd : P.carries (boundary C.H.M.smooth)) (fit : P.Fits ext.mesh J.upperExterior) :
    ∃ b : MarkedBase B S J.U, b.mesh.Fits ext.mesh J.h.u := by
  have sm := RegularFaces.map (describes_body C.H.M) (describes_set da _) J.upper.isEmbedding
    (show ∀ x, matchesAt (charts C.H.M.smooth) (restricted B J.U.base) J.upper x from C.H.smooth)
    P.finite P.h.continuous reg
  have side : P.carries (J.upper ⁻¹' {x | x.val ∈ S}) := C.H.side.symm ▸ bd
  refine ⟨⟨moveBase P J.upper,sm,move_mark side⟩,J.h.emb,?_,?_⟩
  · apply move_mark
    rw [← J.upperExterior_eq,range_comp,J.upper.injective.preimage_image]
    exact fit.2.1
  intro s hs inside
  obtain ⟨t,ht,l,hl⟩ := fit.2.2 s hs (by
    intro x hx
    obtain ⟨z,hz⟩ := inside x hx
    rw [← J.upperExterior_eq] at hz
    exact ⟨z,J.upper.injective hz⟩)
  refine ⟨t,ht,l,?_⟩
  intro y
  change (P.h.symm (J.upper.symm (J.h.u y))).val ∈ faceSet s → _ ∧
    l (P.h.symm (J.upper.symm (J.h.u y))).val = _
  rw [← J.upperExterior_eq,Function.comp_apply,J.upper.symm_apply_apply]
  exact hl y

end TraceCollars

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

omit [CompactSpace X] [T2Space X] in
theorem outsideOfSlices (P : Simplices T.N.X) (E : T.Enlargement)
    (slice : ∀ i, P.carries (range fun x => E.band i (x,1))) : P.carries E.outside := by
  let := T.N.smooth.topologicalManifold.hausdorff
  have all : P.carries univ :=
    ⟨isClosed_univ,P.K,Subset.rfl,fun x => iff_of_true x.property (mem_univ _)⟩
  have one (i) : P.carries (interior (E.footprint i))ᶜ := by
    have cl : IsClosed (E.footprint i) :=
      (isCompact_range (T.framed i).1.continuous).isClosed.union
        (isCompact_range (E.emb i).continuous).isClosed
    refine (carries_split all (slice i) isOpen_interior.isClosed_compl cl ?_ ?_).1
    · ext x
      exact iff_of_true (mem_univ _) (or_iff_not_imp_left.mpr fun h => interior_subset (not_not.mp h))
    rw [← E.frontier_eq]
    change _ = frontier (E.footprint i)
    rw [frontier,cl.closure_eq,sdiff_eq,inter_comm]
  have many (s : Finset (Fin m)) : P.carries (⋂ i ∈ s, (interior (E.footprint i))ᶜ) := by
    induction s using Finset.induction_on with
    | empty => simpa using all
    | @insert i s _ ih =>
      rw [Finset.set_biInter_insert]
      exact carries_inter (one i) ih
  simpa [Trace.Enlargement.outside,compl_iUnion] using many Finset.univ


namespace TraceCollars
variable (J : TraceCollars C)
omit [CompactSpace X] [T2Space X]

theorem upperSide :
    J.upperExterior '' {x | x.val ∈ S} = boundary C.H.M.smooth := by
  rw [← C.H.side]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have e := congrArg Subtype.val (congrFun J.upperExterior_eq x)
    change C.H.upper (J.upperExterior x) ∈ S
    exact (show C.H.upper (J.upperExterior x) = (J.h.u x).val from e).symm ▸
      (J.h.side x).mpr hx
  intro hy
  have h : C.H.upper y ∈ T.high := C.H.image.subset (mem_range_self y)
  rcases h with ⟨⟨x,t⟩,⟨ht,_⟩,e⟩|h
  · change t = 1 at ht
    subst t
    have bd := (T.fixed (x,1)).mp (e.symm ▸ (show C.H.upper y ∈ S from hy))
    have out : x ∈ J.F.outside := by
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rcases interior_subset hi with f|f
      · exact Set.disjoint_left.mp (T.interiorFeet i) f bd
      exact Set.disjoint_left.mp (J.F.inside i) f bd
    refine ⟨floorCoord J.F ⟨x,out⟩,(T.fixed (x,0)).mpr bd,C.H.emb.injective ?_⟩
    change ((J.upper ∘ J.upperExterior) (floorCoord J.F ⟨x,out⟩)).val = _
    rw [congrFun J.upperExterior_eq (floorCoord J.F ⟨x,out⟩),
      J.h.atBase (t := 1) (fun _ h => highTime (J.hi.1.subset h))]
    exact e
  obtain ⟨i,z,_,ez⟩ := mem_iUnion.mp h
  exact (Set.disjoint_left.mp (T.away i) ⟨z,ez⟩ hy).elim

/-- Transfer the initial mesh across a buffer. The upper completion only has
to fit the exterior, and its boundary mark follows from that fit. -/
theorem bufferedBases (da : Describes (tests B) B) (P : Simplices T.N.X)
    (reg : SmoothTriangulation (patches T.N.smooth.smoothStructure.val) P.K P.h)
    (bd : P.carries (boundary T.N.smooth))
    (f : ∀ i, P.carries (range fun x => J.F.band i (x,1)))
    (e : ∀ i, P.carries (range fun x => J.E.band i (x,1)))
    {Y : Set T.N.X} (car : P.carries Y) (sub : J.F.outside ⊆ Y) (small : Y ⊆ J.O)
    (fill : ∀ (H : Simplices ↥Y) (G : Simplices ↥(exteriorProduct J.F).base),
      RegularFaces (patches C.H.M.smooth.smoothStructure.val)
        H.K ((J.transfer ∘ Set.inclusion small) ∘ H.h) →
      H.Fits G (Set.inclusion sub ∘ (floorCoord J.F).symm) →
      ∃ R : Simplices C.H.M.X,
        SmoothTriangulation (patches C.H.M.smooth.smoothStructure.val) R.K R.h ∧
        R.Fits G J.upperExterior) : Nonempty (TraceBases J) := by
  obtain ⟨a,ext,wall,move,fit,left⟩ := J.lowerMeshes da P reg bd
    (outsideOfSlices P J.F f) (outsideOfSlices P J.E e)
  let u : ↥Y → ↥J.L.base := J.lower ∘ Subtype.val
  let v := J.transfer ∘ Set.inclusion small
  let w := Set.inclusion sub ∘ (floorCoord J.F).symm
  have eq : u ∘ w = J.p.u := by
    funext z
    obtain ⟨x,rfl⟩ := (floorCoord J.F).surjective z
    change J.lower (((floorCoord J.F).symm (floorCoord J.F x)).val) = _
    rw [Homeomorph.symm_apply_apply,J.lower_eq]
  have eu : IsEmbedding u := J.lower.isEmbedding.comp IsEmbedding.subtypeVal
  have ev : IsEmbedding v := J.transfer_open.isEmbedding.comp (IsEmbedding.inclusion small)
  have pl : ∀ y, matchesAt (fun s g t => charts C.H.M.smooth s (v ∘ g) t)
      (restricted B J.L.base) u y := by
    intro y n s g t _
    exact (J.transfer_plots _ n s (Set.inclusion small ∘ g) t rfl).symm.trans
      (T.bottom _ n s (Subtype.val ∘ g) t rfl)
  have marked : a.mesh.carries (range u) := by
    unfold u
    rw [range_comp,Subtype.range_val]
    exact move Y car
  obtain ⟨H,sm,_,fits⟩ := restrict_smooth
    ((describes_body C.H.M).pull (P := fun s g t => charts C.H.M.smooth s (v ∘ g) t)
      ev (fun _ _ _ _ _ _ => Iff.rfl)) (describes_set da _) eu pl marked a.regular
  have init : RegularFaces (patches C.H.M.smooth.smoothStructure.val) H.K (v ∘ H.h) :=
    fun s hs b hb => sm s hs _ ⟨b,hb,rfl⟩
  obtain ⟨R,r,h⟩ := fill H ext.mesh init (fits _ w (by rwa [eq]))
  have side := h.carries ext.side
  rw [J.upperSide] at side
  obtain ⟨b,fitb⟩ := J.upperMeshes da ext R r side h
  exact basesOfRefinement da J a ext b wall left fitb

end TraceCollars

open Assembly Refinement PolyMetric
section Completion
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Set (Patch X E)}

theorem completePanels [Nonempty X] (fam : ChartFamily A)
    (D G : Set (Piece X)) (fd : D.Finite) (fg : G.Finite)
    (joint : ∀ P ∈ D, ∀ Q ∈ D, P.frame.Matches Q.frame)
    (inc : ∀ P ∈ G, ∃ Q ∈ D, range P.j ⊆ range Q.j ∧ P.frame.MatchOn Q.frame (range P.j))
    (reg : ∀ P ∈ D, RegularFaces A P.H.K (P.j ∘ P.H.h))
    (paths : LocalPaths A (panelUnion D))
    (inner : panelUnion G ⊆ interior (panelUnion D))
    (cover : ∀ x ∉ panelUnion G, ∃ U, Box A (panelUnion G) U ∧ x ∈ interior U) :
    ∃ Q : Simplices X, SmoothTriangulation A Q.K Q.h ∧ ∀ P ∈ G, Q.Fits P.H P.j := by
  obtain ⟨R,ed,large,small⟩ := joinSubpanels D G fd fg joint inc
  let p := Function.invFunOn R.code R.D
  have inv : ∀ x ∈ R.D, p (R.code x) = x := fun _ h => R.inj.leftInvOn_invFunOn h
  obtain ⟨K,eq,adm⟩ := panelAdmissible R p inv D fd
    (by rw [ed]; intro x h; obtain ⟨P,hp,hx⟩ := mem_iUnion₂.mp h; exact ⟨P,hp,hx⟩)
    large reg fam (ed.symm ▸ paths)
  have cl : IsClosed (panelUnion G) := fg.isClosed_biUnion fun P _ => P.closed_range
  rw [← ed] at inner
  obtain ⟨V,ov,cv,sv⟩ := cl.isCompact.exists_isOpen_closure_subset
    (isOpen_interior.mem_nhdsSet.mpr inner)
  exact fillPanels fam R p inv G fg small (inner.trans interior_subset)
    (fun P hp => subset_iUnion₂ (s := fun P _ => range P.j) P hp)
    isClosed_closure.isCompact sv
    (fun x hx => cover x fun h => hx (interior_maximal subset_closure ov (cv h))) K adm eq

end Completion


abbrev bodyAtlas (N : Body.{0} d) := patches N.smooth.smoothStructure.val

theorem bodyWindows (N : Body.{0} d) : ChartFamily (windows (bodyAtlas N)) := by
  have fam := describes_body N
  constructor
  · intro x
    obtain ⟨a,ha,hx⟩ := fam.cover x
    exact ⟨a,⟨(fam.chart a ha).1,a,ha,Subset.rfl,rfl⟩,hx⟩
  constructor
  · rintro a ⟨o,b,hb,s,e⟩
    refine ⟨o,?_⟩
    rw [e]
    exact (fam.chart b hb).2.comp (IsEmbedding.inclusion s)
  rintro a ⟨_,_,⟨c,hc,rfl⟩,sc,ec⟩ b ⟨_,_,⟨q,hq,rfl⟩,sq,eq⟩ x ⟨hx,hy⟩
  obtain ⟨U,ou,xu,g,dg,eg⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (N.smooth.smoothStructure.property.1.2 c hc q hq) (sc hx) (sq hy)
  obtain ⟨V,ov,xv,k,dk,ek⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (N.smooth.smoothStructure.property.1.2 q hq c hc) (sq hy) (sc hx)
  rw [ec,eq]
  refine ⟨g,?_,?_,eg.symm⟩
  · filter_upwards [ou.mem_nhds xu] with y h using dg.contDiffAt (ou.mem_nhds h)
  have he : k ∘ g =ᶠ[𝓝[modelSet d N.kind] (c x).val] id := by
    rw [← map_nhds_subtype_val (c x)]
    have co := c.symm.continuousAt (c.map_source (sc hx))
    change Tendsto c.symm (𝓝 (c x)) (𝓝 (c.symm (c x))) at co
    rw [c.left_inv (sc hx)] at co
    apply eventually_map.mpr
    filter_upwards [co.eventually (eg.and ek),c.open_target.mem_nhds (c.map_source (sc hx))]
      with y h m
    exact ((congrArg (k ∘ g) (congrArg Subtype.val (c.right_inv m)).symm).trans
      ((congrArg k h.1).trans h.2)).trans (congrArg Subtype.val (c.right_inv m))
  have g' := (dg.contDiffAt (ou.mem_nhds xu)).differentiableAt (by simp)
  have k' : DifferentiableAt ℝ k (g (c x).val) := by
    rw [eg.eq_of_nhds]
    exact (dk.contDiffAt (ov.mem_nhds xv)).differentiableAt (by simp)
  have h := (k'.hasFDerivAt.comp (c x).val g'.hasFDerivAt).hasFDerivWithinAt
    (s := modelSet d N.kind)
  have der := (SmoothManifolds.uniqueDiffOn_modelSet d N.kind).eq (c x).property
    (h.congr_of_eventuallyEq he.symm (he.eq_of_nhdsWithin (c x).property).symm)
    (hasFDerivWithinAt_id _ _)
  have inj : Function.Injective (fderiv ℝ g (c x).val) := by
    intro v w e
    have a := congrArg (fderiv ℝ k (g (c x).val)) e
    change ((fderiv ℝ k (g (c x).val)).comp (fderiv ℝ g (c x).val)) v =
      ((fderiv ℝ k (g (c x).val)).comp (fderiv ℝ g (c x).val)) w at a
    rwa [der] at a
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩


theorem bodyBox (N : Body.{0} d) [CompactSpace N.X] {Z : Set N.X} (cl : IsClosed Z)
    (bd : boundary N.smooth ⊆ Z) (x : N.X) (h : x ∉ Z) :
    ∃ U, Box (windows (bodyAtlas N)) Z U ∧ x ∈ interior U := by
  let := N.smooth.topologicalManifold.hausdorff
  obtain ⟨c,hc,hx⟩ := N.smooth.smoothStructure.property.1.1 x
  apply windowBox (bodyWindows N) cl h (show _ ∈ bodyAtlas N from ⟨c,hc,rfl⟩) c.open_source hx
  have hi : (c x).val ∈ interior (modelSet d N.kind) := by
    by_contra hn
    exact h (bd ((SmoothManifolds.intrinsicBoundary_iff_chart N.smooth c hc x hx).mpr
      ((SmoothManifolds.mem_modelFace_iff_not_mem_interior _).mpr hn)))
  have m := IsEmbedding.subtypeVal.isInducing.image_mem_nhdsWithin
    ((c.isOpen_image_of_subset_source c.open_source Subset.rfl).mem_nhds
      (mem_image_of_mem c hx))
  rw [Subtype.range_val,nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at m
  rw [← image_comp] at m
  exact m

theorem completeBody (N : Body.{0} d) [T2Space N.X] [CompactSpace N.X] [Nonempty N.X]
    (D G : Set (Piece N.X)) (fd : D.Finite) (fg : G.Finite)
    (joint : ∀ P ∈ D, ∀ Q ∈ D, P.frame.Matches Q.frame)
    (inc : ∀ P ∈ G, ∃ Q ∈ D, range P.j ⊆ range Q.j ∧ P.frame.MatchOn Q.frame (range P.j))
    (reg : ∀ P ∈ D, RegularFaces (bodyAtlas N) P.H.K (P.j ∘ P.H.h))
    (paths : LocalPaths (windows (bodyAtlas N)) (panelUnion D))
    (inner : panelUnion G ⊆ interior (panelUnion D))
    (bd : boundary N.smooth ⊆ panelUnion G) :
    ∃ Q : Simplices N.X, SmoothTriangulation (bodyAtlas N) Q.K Q.h ∧
      ∀ P ∈ G, Q.Fits P.H P.j := by
  have cl : IsClosed (panelUnion G) := fg.isClosed_biUnion fun P _ => P.closed_range
  have reg' (P) (hp : P ∈ D) :
      RegularFaces (windows (bodyAtlas N)) P.H.K (P.j ∘ P.H.h) := by
    rintro s hs a ⟨o,b,hb,sub,eq⟩ x hx ax
    obtain ⟨V,ov,mv,g,dg,ig,ag⟩ := reg P hp s hs b hb x hx (sub ax)
    have cn := (P.emb.continuous.comp P.H.h.continuous).continuousAt.preimage_mem_nhds
      (o.mem_nhds ax)
    obtain ⟨U,ou,mu,u⟩ := face_near P.H.finite hx cn
    refine ⟨V ∩ U,ov.inter ou,⟨mv,mu⟩,g,dg.mono inter_subset_left,ig,?_⟩
    intro y hy h
    rw [eq]
    exact ⟨u y hy h.2,(ag y hy h.1).2⟩
  obtain ⟨Q,r,h⟩ := completePanels (bodyWindows N) D G fd fg joint inc reg' paths inner
    (bodyBox N cl bd)
  exact ⟨Q,fun s hs a ha => r s hs a ⟨((describes_body N).chart a ha).1,a,ha,Subset.rfl,rfl⟩,h⟩


def unitPoint {n : ℕ} (h : 0 < n) : HandleData.Sphere n :=
  ⟨EuclideanSpace.single (⟨0,h⟩ : Fin n) (1 : ℝ),by simp⟩

omit [T2Space X] [CompactSpace X] in
theorem TraceCollars.basesFromCuts (J : TraceCollars C) (da : Describes (tests B) B)
    (hq : 0 < q) (hm : 0 < m)
    (P : Simplices T.N.X)
    (reg : SmoothTriangulation (bodyAtlas T.N) P.K P.h)
    (bd : P.carries (boundary T.N.smooth))
    (f : ∀ i, P.carries (range fun x => J.F.band i (x,1)))
    (e : ∀ i, P.carries (range fun x => J.E.band i (x,1)))
    {Y : Set T.N.X} (car : P.carries Y) (sub : J.F.outside ⊆ interior Y) (small : Y ⊆ J.O)
    (paths : LocalPaths (windows (bodyAtlas C.H.M)) (range (J.transfer ∘ Set.inclusion small))) :
    Nonempty (TraceBases J) := by
  let := C.H.M.smooth.topologicalManifold.hausdorff
  let := C.H.compact
  let : Nonempty C.H.M.X := ⟨C.H.insert ⟨0,hm⟩ (unitPoint hq,⟨0,by simp⟩)⟩
  let s := sub.trans interior_subset
  apply J.bufferedBases da P reg bd f e car s small
  intro H G regular fit
  let u := J.transfer ∘ Set.inclusion small
  let w := Set.inclusion s ∘ (floorCoord J.F).symm
  let A : Piece C.H.M.X :=
    ⟨_,H,u,J.transfer_open.isEmbedding.comp (IsEmbedding.inclusion small)⟩
  let D : Piece C.H.M.X := ⟨_,G,J.upperExterior,A.emb.comp fit.1⟩
  have inner : range D.j ⊆ interior (range A.j) := by
    let Z := (Subtype.val : ↥J.O → T.N.X) ⁻¹' interior Y
    have op := J.transfer_open.isOpenMap Z (isOpen_interior.preimage continuous_subtype_val)
    refine Subset.trans ?_ (interior_maximal ?_ op)
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,sub ((floorCoord J.F).symm x).property,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x.val,interior_subset hx⟩,rfl⟩
  have map := (match_of_fit A D (f := w) rfl fit).symm (inner.trans interior_subset) Subset.rfl
  have side : boundary C.H.M.smooth ⊆ range D.j := by
    rw [← J.upperSide]
    exact image_subset_range _ _
  obtain ⟨R,r,h⟩ := completeBody C.H.M {A} {D} (finite_singleton _) (finite_singleton _)
    (by rintro _ rfl _ rfl; exact Frame.refl _)
    (by rintro _ rfl; exact ⟨A,rfl,inner.trans interior_subset,map⟩)
    (by rintro _ rfl; exact regular)
    (by simpa [panelUnion] using paths)
    (by simpa [panelUnion] using inner)
    (by simpa [panelUnion] using side)
  exact ⟨R,r,h D rfl⟩


section Slices

omit [T2Space X] [CompactSpace X] in
theorem productSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (Patch X E)} (P : Simplices X)
    (reg : SmoothTriangulation A P.K P.h) (t : I) :
    ∃ Q : Simplices (X × I), SmoothTriangulation (productPatch '' A) Q.K Q.h ∧
      Q.carries (range (fun x => (x,t))) := by
  let : CompactSpace ↥(realization P.K) := isCompact_iff_compactSpace.mp (compact_real P.finite)
  obtain ⟨S,sub,emb⟩ := finite_coordinates P.finite
  have inc (u : I) : slice P.K S u ⊆ tube P.K S 1 :=
    prod_mono Subset.rfl (singleton_subset_iff.mpr (height_mem u))
  have fam := (((panels_family P.finite S (by norm_num : (0:ℝ) ≤ 1)).insert
    (slice_poly P.finite S 0) (inc 0)).insert (slice_poly P.finite S 1) (inc 1)).insert
    (slice_poly P.finite S t) (inc t)
  obtain ⟨K,e,h⟩ := common _ _ _ fam
  let G : Grid P.K S := ⟨K,e,fun _ hu => (h _ (Or.inr (Or.inr (Or.inr hu)))).1,
    (h _ (Or.inr (Or.inr (Or.inl rfl)))).1,(h _ (Or.inr (Or.inl rfl))).1⟩
  obtain ⟨b,hb⟩ := G.homeo P.h emb
  refine ⟨⟨_,G.toComplex,G.fin,b⟩,G.regular P.h b hb reg P.finite sub emb,?_⟩
  have eq : range (fun x : X => (x,t)) = {z : X × I | z.2 = t} := by
    ext ⟨y,u⟩
    exact ⟨by rintro ⟨z,m⟩; exact (congrArg Prod.snd m).symm,
      fun m => ⟨y,Prod.ext rfl (Eq.symm m)⟩⟩
  rw [eq]
  refine ⟨isClosed_eq continuous_snd continuous_const,Assembly.subcomplex K (slice P.K S t),
    fun _ hs => hs.1,fun x => ?_⟩
  apply (mem_subcomplex (h _ (Or.inl rfl)).1 x).trans
  change G.locate x ∈ slice P.K S t ↔ (b x).2 = t
  rw [← hb]
  exact ⟨fun m => height_inj m.2,fun m => ⟨mem_range_self _,congrArg height m⟩⟩

structure SlicePanel (N : Body.{0} d) [T2Space N.X] (Z : Set N.X) where
  band : Piece N.X
  slice : Piece N.X
  image : range slice.j = Z
  inner : Z ⊆ interior (range band.j)
  matchOn : slice.frame.MatchOn band.frame Z
  regular : RegularFaces (bodyAtlas N) band.H.K (band.j ∘ band.H.h)
  paths : LocalPaths (windows (bodyAtlas N)) (range band.j)

omit [T2Space X] [CompactSpace X] in
theorem slicePanelOfProduct (N : Body.{0} d) [T2Space N.X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set (Patch X E)} {R : Plots X} (desc : Describes R A)
    (P : Simplices X) (reg : SmoothTriangulation A P.K P.h)
    (j : X × I → N.X) (emb : IsEmbedding j)
    (plots : ∀ z, matchesAt (pair R (ambient Subtype.val)) (HandleData.charts N.smooth) j z)
    (t : I) (inner : range (fun x => j (x,t)) ⊆ interior (range j))
    (paths : LocalPaths (windows (bodyAtlas N)) (range j)) :
    ∃ H : SlicePanel N (range (fun x => j (x,t))), range H.band.j = range j := by
  obtain ⟨Q,sm,car⟩ := productSlice P reg t
  have e : IsEmbedding (fun x : X => (x,t)) := isEmbedding_graph continuous_const
  obtain ⟨G,fit,_⟩ := markedCoordinates Q e car
  let L : Piece N.X := ⟨_,Q,j,emb⟩
  let H : Piece N.X := ⟨_,G,fun x => j (x,t),emb.comp e⟩
  have m := (match_of_fit L H (f := fun x => (x,t)) rfl fit).symm
    (inner.trans interior_subset) Subset.rfl
  exact ⟨⟨L,H,rfl,inner,m,RegularFaces.map desc.product (describes_body N) emb plots
    Q.finite Q.h.continuous sm,paths⟩,rfl⟩

end Slices

omit [T2Space X] [CompactSpace X] in
theorem localPathsOfPieces {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (Patch X E)} (fam : ChartFamily A) {D : Set X}
    (h : ∀ x ∈ D, ∃ Y ⊆ D, ∃ U ∈ 𝓝 x, U ∩ D ⊆ Y ∧ LocalPaths A Y) :
    LocalPaths A D := by
  intro x hx
  obtain ⟨Y,sub,U,hu,m,p⟩ := h x hx
  obtain ⟨a,ha,ax,path⟩ := p x (m ⟨mem_of_mem_nhds hu,hx⟩)
  let y : ↥a.dom := ⟨x,ax⟩
  have n : Subtype.val ⁻¹' U ∈ 𝓝 y := continuous_subtype_val.continuousAt.preimage_mem_nhds hu
  obtain ⟨W,hw,w⟩ := ((fam.2.1 a ha).2.isInducing.nhds_eq_comap y ▸ n :
    Subtype.val ⁻¹' U ∈ comap (a.dom.domRestrict a.coord) (𝓝 (a.coord x)))
  refine ⟨a,ha,ax,?_⟩
  intro V hv
  obtain ⟨Z,hz,c,hc,b⟩ := path V hv
  have incl : a.coord '' (D ∩ a.dom) ∩ (Z ∩ W) ⊆ a.coord '' (Y ∩ a.dom) ∩ Z := by
    rintro _ ⟨⟨u,⟨du,au⟩,rfl⟩,zu,wu⟩
    exact ⟨⟨u,⟨m ⟨w (a := ⟨u,au⟩) wu,du⟩,au⟩,rfl⟩,zu⟩
  refine ⟨Z ∩ W,inter_mem hz hw,c,hc,fun u hu v hv => ?_⟩
  obtain ⟨z,r,s,d⟩ := b _ (incl hu) _ (incl hv)
  have i : a.coord '' (Y ∩ a.dom) ∩ V ⊆ a.coord '' (D ∩ a.dom) ∩ V := inter_subset_inter (image_mono (inter_subset_inter sub Subset.rfl))
      Subset.rfl
  exact ⟨z,r.trans i,s.trans i,d⟩

theorem completeSlices (N : Body.{0} d) [T2Space N.X] [CompactSpace N.X] [Nonempty N.X]
    {ι : Type} [Finite ι] {Z : ι → Set N.X} (H : ∀ i, SlicePanel N (Z i))
    (dis : Pairwise fun i j => Disjoint (range (H i).band.j) (range (H j).band.j))
    (bd : ∃ i, Z i = boundary N.smooth) :
    ∃ P : Simplices N.X, SmoothTriangulation (bodyAtlas N) P.K P.h ∧ ∀ i, P.carries (Z i) := by
  let D := range fun i => (H i).band
  let G := range fun i => (H i).slice
  have large : panelUnion D = ⋃ i, range (H i).band.j := by simp [D,panelUnion]
  have small : panelUnion G = ⋃ i, Z i := by simp [G,panelUnion,SlicePanel.image]
  have paths : LocalPaths (windows (bodyAtlas N)) (panelUnion D) := by
    rw [large]
    apply localPathsOfPieces (bodyWindows N)
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    let L := ⋃ j ∈ ({i}ᶜ : Set ι), range (H j).band.j
    have cl : IsClosed L := (Set.toFinite _).isClosed_biUnion fun j _ => (H j).band.closed_range
    have out : x ∉ L := by
      intro h
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (dis (show j ≠ i from hj)) hx hi
    refine ⟨_,subset_iUnion _ i,Lᶜ,cl.isOpen_compl.mem_nhds out,?_,(H i).paths⟩
    rintro y ⟨hy,h⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases eq : j = i
    · exact eq ▸ hj
    exact (hy (mem_iUnion₂.mpr ⟨j,eq,hj⟩)).elim
  have joint : ∀ P ∈ D, ∀ Q ∈ D, P.frame.Matches Q.frame := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    by_cases h : i = j
    · subst j; exact Frame.refl _
    exact Frame.disjoint (dis h)
  obtain ⟨P,r,fit⟩ := completeBody N D G (finite_range _) (finite_range _) joint
    (by
      rintro _ ⟨i,rfl⟩
      refine ⟨_,mem_range_self i,?_,?_⟩
      · rw [(H i).image]; exact (H i).inner.trans interior_subset
      rw [(H i).image]; exact (H i).matchOn)
    (by rintro _ ⟨i,rfl⟩; exact (H i).regular) paths
    (by rw [small,large]; exact iUnion_subset fun i =>
      (H i).inner.trans (interior_mono (subset_iUnion (fun j => range (H j).band.j) i)))
    (by obtain ⟨i,h⟩ := bd; rw [small,← h]; exact subset_iUnion _ i)
  refine ⟨P,r,fun i => ?_⟩
  rw [← (H i).image]
  exact (fit _ (mem_range_self i)).2.1


namespace TraceCollars
variable (J : TraceCollars C)
omit [T2Space X] [CompactSpace X]

structure RadialData (i : Fin m) where
  f : Rim k q × Time → T.N.X
  emb : IsEmbedding f
  sm : ∀ z, matchesAt (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
    (HandleData.charts T.N.smooth) f z
  meet : ∀ z, f z ∈ range (T.foot i) ↔ z.2.val = 0
  tube : C.tube i = range (T.foot i) ∪ range f
  r : ℝ
  s : ℝ
  hr : 0 < r
  hrs : r < s
  hs : s < 1
  first : ∀ z, J.F.band i z = f (shorten ⟨hr,hrs.trans hs⟩ z)
  second : ∀ z, J.E.band i z = f (shorten ⟨hr.trans hrs,hs⟩ z)
  c : ℝ
  pos : 0 < c
  lt : c < r
  near : ∀ z, c ≤ z.2.val → z.2.val ≤ r → f z ∈ J.O

theorem radialData (i : Fin m) : Nonempty (RadialData J i) := by
  obtain ⟨f,emb,sm,_,meet,tube,r,s,hr,hrs,hs,first,second⟩ := J.bands i
  let Z := {p : Rim k q × I | J.F.band i p ∉ J.O}
  have cl : IsClosed Z := J.op.isClosed_compl.preimage (J.F.emb i).continuous
  have endpt (z : Rim k q) : J.F.band i (z,1) ∈ J.O := by
    apply J.buffer
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases e : i = j
    · subst j
      have h : J.F.band i (z,1) ∈ frontier (J.F.footprint i) := by
        rw [Trace.Enlargement.footprint,J.F.frontier_eq]
        exact mem_range_self z
      exact h.2 hj
    exact disjoint_left.mp (J.F.apart e) (Or.inr (mem_range_self _)) (interior_subset hj)
  have small : ∃ a ∈ Ioo (0:ℝ) 1, ∀ p ∈ Z, p.2.val < a := by
    by_cases ne : Z.Nonempty
    · obtain ⟨p,hp,h⟩ := cl.isCompact.exists_isMaxOn ne
        (show Continuous (fun p : Rim k q × I => p.2.val) by fun_prop).continuousOn
      have u : p.2.val < 1 := lt_of_le_of_ne p.2.property.2 (by
        intro e
        exact hp ((congrArg (J.F.band i) (show (p.1,(1:I)) = p from
          Prod.ext rfl (Subtype.ext e.symm))) ▸ endpt p.1))
      obtain ⟨a,l,v⟩ := exists_between u
      exact ⟨a,⟨p.2.property.1.trans_lt l,v⟩,fun z hz => (h hz).trans_lt l⟩
    exact ⟨1/2,by constructor <;> norm_num,fun z hz => (ne ⟨z,hz⟩).elim⟩
  obtain ⟨a,ha,h⟩ := small
  refine ⟨⟨f,emb,sm,meet,tube,r,s,hr,hrs,hs,first,second,r*a,mul_pos hr ha.1,
    mul_lt_of_lt_one_right hr ha.2,?_⟩⟩
  intro z lo hi
  let p : Rim k q × I := (z.1,⟨z.2.val/r,div_nonneg z.2.property.1 hr.le,(div_le_one hr).mpr hi⟩)
  have eq : J.F.band i p = f z :=
    (first p).trans (congrArg f (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hr.ne'))))
  rw [← eq]
  by_contra bad
  exact (not_lt.mpr ((le_div_iff₀ hr).mpr ((mul_comm a r).le.trans lo))) (h p bad)

namespace RadialData
variable {J} {i : Fin m} (R : RadialData J i)

def core := range (T.foot i) ∪ R.f '' {z | z.2.val ≤ R.c}

theorem closed : IsClosed R.core := by
  let := T.N.smooth.topologicalManifold.hausdorff
  have eq : R.f '' {z | z.2.val ≤ R.c} =
      range (R.f ∘ shorten (k := k) (q := q) ⟨R.pos,R.lt.trans (R.hrs.trans R.hs)⟩) := by
    rw [range_comp]
    congr 1
    ext z
    constructor
    · exact fun h => ⟨(z.1,⟨z.2.val/R.c,div_nonneg z.2.property.1 R.pos.le,
        (div_le_one R.pos).mpr h⟩),Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ R.pos.ne'))⟩
    rintro ⟨w,rfl⟩
    exact mul_le_of_le_one_right R.pos.le w.2.property.2
  rw [core,eq]
  exact (isCompact_range (T.framed i).1.continuous).isClosed.union
    (isCompact_range (R.emb.comp (shorten_emb _)).continuous).isClosed

theorem mem_core (z) : R.f z ∈ R.core ↔ z.2.val ≤ R.c := by
  rw [core,mem_union,R.meet,R.emb.injective.mem_set_image]
  exact or_iff_right_of_imp fun h => h.le.trans R.pos.le

theorem within : R.core ⊆ interior (J.F.footprint i) := by
  rintro x (hx|⟨z,hz,rfl⟩)
  · exact Widen.foot_inside J.F i hx
  have lt : z.2.val < R.r := (show z.2.val ≤ R.c from hz).trans_lt R.lt
  let p : Rim k q × I := (z.1,⟨z.2.val/R.r,div_nonneg z.2.property.1 R.hr.le,
    (div_le_one R.hr).mpr lt.le⟩)
  have eq : J.F.band i p = R.f z :=
    (R.first p).trans (congrArg R.f (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ R.hr.ne'))))
  by_contra bad
  have fr : R.f z ∈ frontier (J.F.footprint i) := ⟨subset_closure (Or.inr ⟨p,eq⟩),bad⟩
  rw [Trace.Enlargement.footprint,J.F.frontier_eq] at fr
  obtain ⟨w,ew⟩ := fr
  have e := R.emb.injective ((R.first (w,1)).symm.trans ew)
  have t : R.r * 1 = z.2.val := congrArg (fun a : Rim k q × Time => a.2.val) e
  exact lt.ne (by simpa using t.symm)

theorem inside (z) (h : z.2.val < R.c) : R.f z ∈ interior R.core := by
  have op : IsOpen {p : Rim k q × Time | p.2.val < R.c} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨U,ou,e⟩ := R.emb.isInducing.isOpen_iff.mp op
  refine interior_maximal (show C.tube i ∩ U ⊆ R.core from ?_) ((C.room i).1.inter ou) ?_
  swap
  · exact ⟨by rw [R.tube]; exact Or.inr (mem_range_self _),show z ∈ R.f ⁻¹' U by rw [e]; exact h⟩
  rintro x ⟨hx,u⟩
  rw [R.tube] at hx
  rcases hx with a|⟨p,rfl⟩
  · exact Or.inl a
  exact (R.mem_core p).mpr (le_of_lt (show p ∈ {p : Rim k q × Time | p.2.val < R.c}
    by rwa [← e]))

theorem foot : range (T.foot i) ⊆ interior R.core := by
  let := T.N.smooth.topologicalManifold.hausdorff
  intro x hx
  by_cases h : x ∈ range (J.F.band i)
  · obtain ⟨p,rfl⟩ := h
    rw [R.first] at hx ⊢
    exact R.inside _ (((R.meet _).mp hx).trans_lt R.pos)
  have op := (isCompact_range (J.F.emb i).continuous).isClosed.isOpen_compl
  exact interior_maximal (show interior (J.F.footprint i) ∩ (range (J.F.band i))ᶜ ⊆
    R.core from fun _ p => Or.inl ((interior_subset p.1).resolve_right p.2))
    (isOpen_interior.inter op) ⟨Widen.foot_inside J.F i hx,h⟩

def cut (a : ℝ) (ha : a ∈ Ioo 0 1) : Set T.N.X :=
  range fun x => R.f (x,⟨a,ha.1.le,ha.2⟩)

theorem frontier_core : frontier R.core = R.cut R.c ⟨R.pos,R.lt.trans (R.hrs.trans R.hs)⟩ := by
  rw [frontier,R.closed.closure_eq]
  ext x
  constructor
  · rintro ⟨h,n⟩
    rcases h with f|⟨z,hz,rfl⟩
    · exact (n (R.foot f)).elim
    have e := le_antisymm (show z.2.val ≤ R.c from hz) (not_lt.mp (mt (R.inside z) n))
    exact ⟨z.1,congrArg R.f (Prod.ext rfl (Subtype.ext e.symm))⟩
  rintro ⟨z,rfl⟩
  let t : Time := ⟨R.c,R.pos.le,R.lt.trans (R.hrs.trans R.hs)⟩
  refine ⟨(R.mem_core _).mpr le_rfl,?_⟩
  intro h
  have ht : t ∈ closure (Ioi t) := by
    rw [closure_Ioi' (show (Ioi t).Nonempty from
      ⟨⟨R.r,R.hr.le,R.hrs.trans R.hs⟩,R.lt⟩)]
    exact self_mem_Ici
  have co : Continuous (fun s : Time => R.f (z,s)) := R.emb.continuous.comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨u,hu,lt⟩ := mem_closure_iff.mp ht _ (isOpen_interior.preimage co) h
  exact (not_lt_of_ge ((R.mem_core (z,u)).mp (interior_subset hu))) lt

theorem covered : J.F.footprint i ⊆ interior R.core ∪ J.O := by
  rintro x (hx|⟨p,rfl⟩)
  · exact Or.inl (R.foot hx)
  rw [R.first]
  rcases lt_or_ge (R.r * p.2.val) R.c with h|h
  · exact Or.inl (R.inside _ h)
  exact Or.inr (R.near _ h (mul_le_of_le_one_right R.hr.le p.2.property.2))

end RadialData

variable {J} (R : ∀ i, RadialData J i)
def bufferedSet := (⋃ i, interior (R i).core)ᶜ

theorem bufferedSet_inner : J.F.outside ⊆ interior (bufferedSet R) := by
  have op := (isClosed_iUnion_of_finite fun i => (R i).closed).isOpen_compl
  exact (compl_subset_compl.mpr (iUnion_mono fun i => (R i).within)).trans
    (interior_maximal (compl_subset_compl.mpr (iUnion_mono fun _ => interior_subset)) op)

theorem bufferedSet_small : bufferedSet R ⊆ J.O := by
  intro x hx
  by_cases out : x ∈ J.F.outside
  · exact J.buffer out
  obtain ⟨i,h⟩ := mem_iUnion.mp (not_not.mp out)
  exact ((R i).covered (interior_subset h)).resolve_left (fun a => hx (mem_iUnion.mpr ⟨i,a⟩))

theorem bufferedSet_marked (P : Simplices T.N.X)
    (mark : ∀ i, P.carries (frontier (R i).core)) : P.carries (bufferedSet R) := by
  have all : P.carries univ :=
    ⟨isClosed_univ,P.K,Subset.rfl,fun x => iff_of_true x.property (mem_univ _)⟩
  have one (i) : P.carries (interior (R i).core)ᶜ := by
    refine (carries_split all (mark i) isOpen_interior.isClosed_compl (R i).closed ?_ ?_).1
    · ext x
      exact iff_of_true (mem_univ _) (or_iff_not_imp_left.mpr fun h => interior_subset (not_not.mp h))
    rw [frontier,(R i).closed.closure_eq,sdiff_eq,inter_comm]
  have many (s : Finset (Fin m)) : P.carries (⋂ i ∈ s, (interior (R i).core)ᶜ) := by
    induction s using Finset.induction_on with
    | empty => simpa using all
    | @insert i s _ ih =>
      rw [Finset.set_biInter_insert]
      exact carries_inter (one i) ih
  simpa [bufferedSet,compl_iUnion] using many Finset.univ

end TraceCollars

def CanMark (N : Body.{0} d) [T2Space N.X] (Z : Set N.X) :=
  ∀ U, IsOpen U → Z ⊆ U → ∃ H : SlicePanel N Z, range H.band.j ⊆ U

theorem markFamily (N : Body.{0} d) [T2Space N.X] [CompactSpace N.X] [Nonempty N.X]
    {ι : Type} [Finite ι] (Z : ι → Set N.X)
    (can : ∀ i, CanMark N (Z i))
    (apart : Pairwise fun i j => Disjoint (Z i) (Z j))
    (side : ∃ i, Z i = boundary N.smooth) :
    ∃ P : Simplices N.X, SmoothTriangulation (bodyAtlas N) P.K P.h ∧ ∀ i, P.carries (Z i) := by
  have cl (i) : IsClosed (Z i) := by
    obtain ⟨H,_⟩ := can i univ isOpen_univ (subset_univ _)
    rw [← H.image]
    exact H.slice.closed_range
  let e := (Finite.equivFin ι).symm
  obtain ⟨U,op,dis⟩ := Widen.neighborhoods (Z ∘ e) (fun i => cl (e i))
    (fun _ _ h => apart (e.injective.ne h))
  choose H h using fun i => can (e i) (U i) (op i).1 (op i).2
  obtain ⟨P,r,m⟩ := completeSlices N (Z := Z ∘ e) H
    (fun i j a => (dis a).mono (h i) (h j))
    (by obtain ⟨i,b⟩ := side; exact ⟨e.symm i,by simpa using b⟩)
  exact ⟨P,r,fun i => by simpa using m (e.symm i)⟩

namespace TraceCollars
namespace RadialData
variable {J : TraceCollars C} {i : Fin m} (R : RadialData J i)
omit [T2Space X] [CompactSpace X]

def heights : Fin 3 → Ioo (0:ℝ) 1 :=
  ![⟨R.c,R.pos,R.lt.trans (R.hrs.trans R.hs)⟩,⟨R.r,R.hr,R.hrs.trans R.hs⟩,
    ⟨R.s,R.hr.trans R.hrs,R.hs⟩]

theorem heights_inj : Function.Injective R.heights := by
  have h : StrictMono R.heights := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j
    · exact R.lt
    · exact R.hrs
  exact h.injective

def level (j : Fin 3) := R.cut (R.heights j).val (R.heights j).property

theorem level_tube (j) : R.level j ⊆ C.tube i := by
  rw [R.tube]
  rintro _ ⟨z,rfl⟩
  exact Or.inr (mem_range_self _)

theorem distinct : Pairwise fun j l => Disjoint (R.level j) (R.level l) := by
  intro j l ne
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,ey⟩
  exact ne (R.heights_inj (Subtype.ext (congrArg (fun z : Rim k q × Time => z.2.val)
    (R.emb.injective ey.symm))))

theorem first_level : R.level 1 = range (fun x => J.F.band i (x,1)) := by
  unfold level cut
  apply congrArg range
  funext x
  rw [R.first]
  exact congrArg R.f (Prod.ext rfl (Subtype.ext (mul_one R.r).symm))

theorem second_level : R.level 2 = range (fun x => J.E.band i (x,1)) := by
  unfold level cut
  apply congrArg range
  funext x
  rw [R.second]
  exact congrArg R.f (Prod.ext rfl (Subtype.ext (mul_one R.s).symm))

end RadialData

omit [T2Space X] [CompactSpace X] in
theorem basesFromBands (J : TraceCollars C) (da : Describes (tests B) B)
    (hk : 0 < k) (hq : 0 < q) (hm : 0 < m) (R : ∀ i, RadialData J i)
    (side : letI := T.N.smooth.topologicalManifold.hausdorff
            CanMark T.N (boundary T.N.smooth))
    (levels : letI := T.N.smooth.topologicalManifold.hausdorff
              ∀ i j, CanMark T.N ((R i).level j))
    (paths : LocalPaths (windows (bodyAtlas C.H.M))
      (range (J.transfer ∘ Set.inclusion (bufferedSet_small R)))) :
    Nonempty (TraceBases J) := by
  let := T.N.smooth.topologicalManifold.hausdorff
  let := T.compact
  let : Nonempty T.N.X := ⟨T.foot ⟨0,hm⟩ (unitPoint hk,⟨0,by simp⟩)⟩
  let Z : Option (Fin m × Fin 3) → Set T.N.X
    | none => boundary T.N.smooth
    | some (i,j) => (R i).level j
  have off (i j) : Disjoint ((R i).level j) (boundary T.N.smooth) :=
    (C.inside i).mono_left (((R i).level_tube j).trans subset_closure)
  have apart : Pairwise fun i j => Disjoint (Z i) (Z j) := by
    rintro (_|⟨i,j⟩) (_|⟨l,t⟩) h
    · exact (h rfl).elim
    · exact (off l t).symm
    · exact off i j
    by_cases e : i = l
    · subst l; exact (R i).distinct (show j ≠ t from fun eq => h (by rw [eq]))
    exact (C.apart e).mono (((R i).level_tube j).trans subset_closure)
      (((R l).level_tube t).trans subset_closure)
  obtain ⟨P,r,mark⟩ := markFamily T.N Z (by rintro (_|⟨i,j⟩); exact side; exact levels i j)
    apart ⟨none,rfl⟩
  refine J.basesFromCuts da hq hm P r (mark none) ?_ ?_ (bufferedSet_marked R P ?_)
    (bufferedSet_inner R) (bufferedSet_small R) paths
  · intro i; rw [← (R i).first_level]; exact mark (some (i,1))
  · intro i; rw [← (R i).second_level]; exact mark (some (i,2))
  · intro i; rw [(R i).frontier_core]; exact mark (some (i,0))

end TraceCollars

open scoped ContDiff
def BodyPaths (N : Body.{0} d) (Z : Set N.X) (x : N.X) :=
  ∃ a ∈ windows (bodyAtlas N), x ∈ a.dom ∧
    PathsNear (a.coord '' (Z ∩ a.dom)) (a.coord x)

theorem pathsAtInterior {N : Body.{0} d} {Z : Set N.X} {x : N.X}
    (h : Z ∈ 𝓝 x) : BodyPaths N Z x := by
  obtain ⟨c,hc,hx⟩ := N.smooth.smoothStructure.property.1.1 x
  let a : Patch N.X (Euclidean d) := ⟨c.source,fun y => (c y).val⟩
  refine ⟨a,⟨c.open_source,a,⟨c,hc,rfl⟩,Subset.rfl,rfl⟩,hx,?_⟩
  have eq : a.coord '' (Z ∩ a.dom) =ᶠ[𝓝 (a.coord x)] modelSet d N.kind := by
    have m : ∀ᶠ y in 𝓝 (c x), y ∈ c.target ∧ c.symm y ∈ Z ∩ c.source := by
      have co := c.symm.continuousAt (c.map_source hx)
      refine Eventually.and (c.open_target.mem_nhds (c.map_source hx)) ?_
      exact co.preimage_mem_nhds (by rw [c.left_inv hx]; exact inter_mem h (c.open_source.mem_nhds hx))
    have m' : ∀ᶠ v in 𝓝[modelSet d N.kind] (c x).val,
        v ∈ a.coord '' (Z ∩ a.dom) := by
      rw [← map_nhds_subtype_val (c x)]
      exact eventually_map.mpr (m.mono fun y hy => ⟨_,hy.2,congrArg Subtype.val (c.right_inv hy.1)⟩)
    filter_upwards [eventually_nhdsWithin_iff.mp m'] with v hv
    exact propext ⟨by rintro ⟨y,_,rfl⟩; exact (c y).property,hv⟩
  apply pathsOfGerm eq zero_lt_one zero_lt_one
  intro y hy z hz _
  have cv := SmoothManifolds.convex_modelSet d N.kind
  exact ⟨z,cv.segment_subset hy hz,cv.segment_subset hz hz,by simp⟩

section Germ
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pathsAtTime {Y : Type} [TopologicalSpace Y] {D : Set ℝ}
    (z : Y × ↥D) (ht : D ∈ 𝓝 z.2.val) (a : Y → E) (b : Y × ↥D → F)
    (fw : Extends (fun y => (a y.1,y.2.val)) b z)
    (bw : Extends b (fun y => (a y.1,y.2.val)) z)
    (openAt : ∀ U ∈ 𝓝 z, b '' U ∈ 𝓝 (b z))
    {S : Set F} {l r : ℝ} (lt : l < r)
    (cut : ∀ᶠ y in 𝓝 z, b y ∈ S ↔ y.2.val ∈ Icc l r) :
    PathsNear S (b z) := by
  obtain ⟨U,oU,u,f,df,ef⟩ := fw
  obtain ⟨V,oV,v,g,dg,eg⟩ := bw
  let h : F → ℝ := Prod.snd ∘ g
  let w : ℝ → F := fun t => f (a z.1,t)
  have dw : DifferentiableAt ℝ w z.2.val :=
    ((df.contDiffAt (oU.mem_nhds u)).differentiableAt (by simp)).comp _
      (show DifferentiableAt ℝ (fun t : ℝ => (a z.1,t)) z.2.val by fun_prop)
  have dh : ContDiffAt ℝ ∞ h (b z) :=
    contDiffAt_snd.comp _ (dg.contDiffAt (oV.mem_nhds v))
  have eq : h ∘ w =ᶠ[𝓝 z.2.val] id := by
    rw [← nhdsWithin_eq_nhds.mpr ht,← map_nhds_subtype_val z.2]
    apply eventually_map.mpr
    have co : Tendsto (fun t : ↥D => (z.1,t)) (𝓝 z.2) (𝓝 z) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [co.eventually (ef.and eg)] with t he
    exact congrArg Prod.snd ((congrArg g he.1).trans he.2)
  have base : w z.2.val = b z := ef.self_of_nhds
  have dh' : DifferentiableAt ℝ h (w z.2.val) := base.symm ▸ dh.differentiableAt (by simp)
  have deriv := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ dh' dw,base,fderiv_id] at deriv
  obtain ⟨p,hp⟩ := inwardInterval lt (h (b z))
  have inv : fderiv ℝ h (b z) (fderiv ℝ w z.2.val p) = p :=
    DFunLike.congr_fun deriv p
  have test : h ⁻¹' Icc l r =ᶠ[𝓝 (b z)] S := by
    filter_upwards [openAt _ (cut.and eg)] with x hx
    obtain ⟨y,⟨c,e⟩,rfl⟩ := hx
    exact propext (by change (g (b y)).2 ∈ Icc l r ↔ _; rw [e]; exact c.symm)
  rw [← inv] at hp
  exact ((hp.preimage (dh.hasStrictFDerivAt (by simp))).congr test).paths

end Germ


theorem imageNear {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {j : Y → Z}
    (emb : IsEmbedding j) {y : Y} (h : range j ∈ 𝓝 (j y)) {V : Set Y} (v : V ∈ 𝓝 y) :
    j '' V ∈ 𝓝 (j y) := by
  have a := emb.isInducing.image_mem_nhdsWithin v
  rwa [nhdsWithin_eq_nhds.mpr h] at a

theorem coordInterior (N : Body.{0} d) {x : N.X} (h : x ∉ boundary N.smooth) :
    ∃ a ∈ bodyAtlas N, x ∈ a.dom ∧ a.coord '' a.dom ∈ 𝓝 (a.coord x) := by
  obtain ⟨c,hc,hx⟩ := N.smooth.smoothStructure.property.1.1 x
  refine ⟨_,⟨c,hc,rfl⟩,hx,?_⟩
  have hi : (c x).val ∈ interior (modelSet d N.kind) := by
    by_contra hn
    exact h ((SmoothManifolds.intrinsicBoundary_iff_chart N.smooth c hc x hx).mpr
      ((SmoothManifolds.mem_modelFace_iff_not_mem_interior _).mpr hn))
  have m := IsEmbedding.subtypeVal.isInducing.image_mem_nhdsWithin
    ((c.isOpen_image_of_subset_source c.open_source Subset.rfl).mem_nhds (mem_image_of_mem c hx))
  rw [Subtype.range_val,nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi),← image_comp] at m
  exact m

omit [T2Space X] [CompactSpace X] in
theorem pathsCylinder {N : Body.{0} d}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set (Patch X E)} {R : Plots X} (desc : Describes R A)
    {j : X × I → N.X} (emb : IsEmbedding j) (z : X × I)
    (pl : matchesAt (pair R (ambient Subtype.val)) (HandleData.charts N.smooth) j z)
    (inside : z.2.val ∈ Ioo 0 1) (nh : range j ∈ 𝓝 (j z)) (off : j z ∉ boundary N.smooth)
    {Z : Set N.X} {l r : ℝ} (lt : l < r)
    (test : ∀ᶠ y in 𝓝 z, j y ∈ Z ↔ y.2.val ∈ Icc l r) :
    BodyPaths N Z (j z) := by
  obtain ⟨a,ha,xa⟩ := desc.cover z.1
  obtain ⟨b,hb,xb,m⟩ := coordInterior N off
  have o := ((describes_body N).chart b hb).1
  have e := ((describes_body N).chart b hb).2
  obtain ⟨fw,bw⟩ := desc.product.changes (describes_body N) emb pl
    (show productPatch a ∈ productPatch '' A from ⟨a,ha,rfl⟩) xa hb xb
  refine ⟨b,⟨o,b,hb,Subset.rfl,rfl⟩,xb,pathsAtTime z (Icc_mem_nhds inside.1 inside.2)
    a.coord (b.coord ∘ j) fw bw ?_ lt ?_⟩
  · intro U hu
    let y : ↥b.dom := ⟨j z,xb⟩
    have mr : range (b.dom.domRestrict b.coord) ∈ 𝓝 (b.dom.domRestrict b.coord y) := by
      rw [range_domRestrict]; exact m
    rw [image_comp]
    exact mem_of_superset (imageNear e (y := y) mr
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (imageNear emb nh hu)))
      (by rintro _ ⟨t,ht,rfl⟩; exact ⟨t.val,ht,rfl⟩)
  filter_upwards [test,emb.continuous.continuousAt.preimage_mem_nhds (o.mem_nhds xb)] with y h hy
  rw [← h]
  constructor
  · rintro ⟨v,⟨hv,vb⟩,eq⟩
    have id : (⟨v,vb⟩ : ↥b.dom) = ⟨j y,hy⟩ := e.injective eq
    exact (show v = j y from congrArg Subtype.val id) ▸ hv
  exact fun h => ⟨_,⟨h,hy⟩,rfl⟩


namespace Cuts
variable {a b : I}

def spanTime (h : a < b) (t : I) : I :=
  ⟨a.val + (b.val-a.val)*t.val,
    add_nonneg a.property.1 (mul_nonneg (sub_nonneg.mpr h.le) t.property.1),
    by linarith [b.property.2,mul_le_of_le_one_right (sub_nonneg.mpr (show a.val ≤ b.val from h.le)) t.property.2]⟩

theorem span_range (h : a < b) : range (spanTime h) = Icc a b := by
  have p : 0 < b.val-a.val := sub_pos.mpr h
  ext t
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨le_add_of_nonneg_right (mul_nonneg p.le s.property.1),
      show a.val + (b.val-a.val)*s.val ≤ b.val by
        linarith [mul_le_of_le_one_right p.le s.property.2]⟩
  rintro ⟨l,r⟩
  refine ⟨⟨(t.val-a.val)/(b.val-a.val),div_nonneg (sub_nonneg.mpr l) p.le,
    (div_le_one p).mpr (sub_le_sub (show t.val ≤ b.val from r) le_rfl)⟩,Subtype.ext ?_⟩
  change a.val + (b.val-a.val)*((t.val-a.val)/(b.val-a.val)) = t.val
  rw [mul_div_cancel₀ _ p.ne']; ring

theorem span_emb (h : a < b) : IsEmbedding (spanTime h) := by
  have co : Continuous (spanTime h) := by unfold spanTime; fun_prop
  exact (co.isClosedEmbedding fun s t e => Subtype.ext (mul_left_cancel₀
    (sub_pos.mpr (show a.val < b.val from h)).ne' (add_left_cancel
    (show a.val + (b.val-a.val)*s.val = a.val + (b.val-a.val)*t.val from
      congrArg Subtype.val e)))).isEmbedding

theorem span_plots (h : a < b) (t) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (spanTime h) t := by
  intro n s f x _
  constructor
  · rintro ⟨U,o,m,g,d,e⟩
    exact ⟨U,o,m,fun z => a.val + (b.val-a.val)*g z,
      contDiffOn_const.add (contDiffOn_const.mul d),
      e.mono fun _ k => congrArg (fun v => a.val + (b.val-a.val)*v) k⟩
  rintro ⟨U,o,m,g,d,e⟩
  refine ⟨U,o,m,fun z => (g z-a.val)/(b.val-a.val),
    (d.sub contDiffOn_const).div_const _,e.mono fun y k => ?_⟩
  change g y.val = a.val + (b.val-a.val)*(f y).val at k
  change (g y.val-a.val)/(b.val-a.val) = (f y).val
  rw [k,add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_pos.mpr
    (show a.val < b.val from h)).ne']

theorem interval_near {t : I} (ht : t < 1) {U : Set I} (hu : U ∈ 𝓝 t) :
    ∃ a b : I, a < b ∧ Icc a b ⊆ U ∧ Icc a b ∈ 𝓝 t ∧ b < 1 ∧
      (a = 0 → t = 0) := by
  obtain ⟨w,tw,sw⟩ := exists_Ico_subset_of_mem_nhds
    (inter_mem hu (gt_mem_nhds ht)) (show (Ioi t).Nonempty from ⟨1,ht⟩)
  obtain ⟨b,tb,bw⟩ := exists_between tw
  have sub : Icc t b ⊆ U ∩ Iio 1 := fun y hy => sw ⟨hy.1,hy.2.trans_lt bw⟩
  have b1 : b < 1 := (sub (right_mem_Icc.mpr tb.le)).2
  by_cases e : t = 0
  · subst t
    refine ⟨0,b,tb,sub.trans inter_subset_left,?_,b1,fun _ => rfl⟩
    exact mem_of_superset (gt_mem_nhds tb) fun y hy => ⟨y.property.1,le_of_lt hy⟩
  have l : (0:I) < t := lt_of_le_of_ne t.property.1 (Ne.symm e)
  obtain ⟨v,vt,sv⟩ := exists_Ioc_subset_of_mem_nhds
    (inter_mem hu (lt_mem_nhds l)) (show (Iio t).Nonempty from ⟨0,l⟩)
  obtain ⟨a,va,at'⟩ := exists_between vt
  have left : Icc a t ⊆ U ∩ Ioi 0 := fun y hy => sv ⟨va.trans_le hy.1,hy.2⟩
  refine ⟨a,b,at'.trans tb,?_,Icc_mem_nhds at' tb,b1,fun h => ?_⟩
  · intro y hy
    rcases le_total y t with r|r
    · exact (left ⟨hy.1,r⟩).1
    exact (sub ⟨r,hy.2⟩).1
  exact ((left (left_mem_Icc.mpr at'.le)).2.ne h.symm).elim

omit [T2Space X] in
theorem markCylinder (N : Body.{0} d) [T2Space N.X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set (Patch X E)} {R : Plots X} (desc : Describes R A)
    (P : Simplices X) (reg : SmoothTriangulation A P.K P.h)
    {j : X × I → N.X} (emb : IsEmbedding j)
    (pl : ∀ z, matchesAt (pair R (ambient Subtype.val)) (HandleData.charts N.smooth) j z)
    (t : I) (ht : t < 1)
    (op : ∀ z, z.2 < 1 → (z.2 = 0 → t = 0) → range j ∈ 𝓝 (j z))
    (off : ∀ z, 0 < z.2 → j z ∉ boundary N.smooth)
    : CanMark N (range fun x => j (x,t)) := by
  intro U ou sub
  obtain ⟨W,V,_,ov,sw,sv,inc⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := t)) (ou.preimage emb.continuous)
    (show (univ : Set X) ×ˢ {t} ⊆ j ⁻¹' U by
      rintro ⟨x,u⟩ ⟨_,hu⟩
      change u = t at hu
      subst u
      exact sub (mem_range_self x))
  obtain ⟨a,b,h,s,n,b1,a0⟩ := interval_near ht (ov.mem_nhds (sv (mem_singleton t)))
  have mt := mem_of_mem_nhds n
  obtain ⟨t',et⟩ := (span_range h).symm.subset mt
  let u := Prod.map (id : X → X) (spanTime h)
  have em : IsEmbedding u := IsEmbedding.id.prodMap (span_emb h)
  have eq : range (fun x => (j ∘ u) (x,t')) = range fun x => j (x,t) := by
    simp [u,et]
  have im (z) : j z ∈ range (j ∘ u) ↔ z.2 ∈ Icc a b := by
    rw [range_comp,emb.injective.mem_set_image,← span_range h]
    constructor
    · rintro ⟨w,rfl⟩; exact ⟨w.2,rfl⟩
    rintro ⟨v,hv⟩; exact ⟨(z.1,v),Prod.ext rfl hv⟩
  have near (z : X × I) (m : Icc a b ∈ 𝓝 z.2) :
      range (j ∘ u) ∈ 𝓝 (j z) := by
    apply mem_of_superset (imageNear emb (op z ((mem_of_mem_nhds m).2.trans_lt b1)
      (fun e => a0 (le_antisymm ((mem_of_mem_nhds m).1.trans e.le) a.property.1)))
      (continuous_snd.continuousAt.preimage_mem_nhds m))
    rintro _ ⟨w,hw,rfl⟩
    exact (im w).mpr hw
  have paths : LocalPaths (windows (bodyAtlas N)) (range (j ∘ u)) := by
    rintro _ ⟨w,rfl⟩
    let z := u w
    have m := (im z).mp (mem_range_self w)
    by_cases hz : 0 < z.2
    · exact pathsCylinder desc emb z (pl z) ⟨hz,m.2.trans_lt b1⟩
        (op z (m.2.trans_lt b1) (fun e => (hz.ne' e).elim)) (off z hz) (show a.val < b.val from h)
        (Eventually.of_forall im)
    apply pathsAtInterior (N := N) (near z _)
    refine mem_of_superset (gt_mem_nhds (show z.2 < b from (not_lt.mp hz).trans_lt
      (lt_of_le_of_lt a.property.1 h))) ?_
    exact fun y hy => ⟨m.1.trans ((not_lt.mp hz).trans y.property.1),le_of_lt hy⟩
  have inner : range (fun x => (j ∘ u) (x,t')) ⊆ interior (range (j ∘ u)) := by
    rw [eq]
    rintro _ ⟨x,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (near (x,t) n)
  have plots (z) : matchesAt (pair R (ambient Subtype.val)) (HandleData.charts N.smooth)
      (j ∘ u) z := by
    intro n s f x _
    exact (and_congr Iff.rfl (span_plots h _ n s (Prod.snd ∘ f) x rfl)).trans
      (pl _ n s (u ∘ f) x rfl)
  rw [← eq]
  obtain ⟨H,e⟩ := slicePanelOfProduct N desc P reg _ (emb.comp em) plots t' inner paths
  refine ⟨H,?_⟩
  rw [e]
  rintro _ ⟨w,rfl⟩
  exact inc (a := u w) ⟨sw (mem_univ _),s ((im (u w)).mp (mem_range_self w))⟩
end Cuts


theorem markBoundary (N : Body.{0} (d+1)) [T2Space N.X] [CompactSpace N.X] :
    CanMark N (boundary N.smooth) := by
  obtain ⟨B,_,J,_⟩ := DCollar.full N
  let M : Closed.{0} d := ⟨⟨_,.euclidean,B⟩,
    isCompact_iff_compactSpace.mp (SmoothManifolds.isClosed_intrinsicBoundary N.smooth).isCompact,
    SmoothManifolds.intrinsicBoundary_euclidean B⟩
  let : CompactSpace M.X := M.closed.1
  let L : HandleData.Collar M.smooth N Subtype.val := J
  obtain ⟨r,hr,hr'⟩ := exists_between L.pos
  have p : r ∈ Ioo 0 L.width := ⟨hr,hr'⟩
  let u := Prod.map (id : M.X → M.X) (Ends.time L p)
  let j := L.j ∘ u
  have emb : IsEmbedding j := L.product.1.isEmbedding.comp
    (IsEmbedding.id.prodMap (Ends.time_emb L p))
  have plots (z) : matchesAt (pair (HandleData.charts M.smooth) (ambient Subtype.val))
      (HandleData.charts N.smooth) j z := by
    intro n s f x _
    exact (and_congr Iff.rfl (Ends.time_smooth L p _ n s (Prod.snd ∘ f) x rfl)).trans
      (L.product.2 _ n s (u ∘ f) x rfl)
  have op (z : M.X × I) (h : z.2 < 1) : range j ∈ 𝓝 (j z) := by
    have lt : (u z).2.val < r := mul_lt_of_lt_one_right p.1 h
    have near : {y : M.X × Ico (0:ℝ) L.width | y.2.val < r} ∈ 𝓝 (u z) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds lt
    apply mem_of_superset (imageNear L.product.1.isEmbedding
      (L.product.1.isOpen_range.mem_nhds (mem_range_self _)) near)
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨(y.1,⟨y.2.val/r,div_nonneg y.2.property.1 p.1.le,
      (div_le_one p.1).mpr (le_of_lt hy)⟩),
      congrArg L.j (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ p.1.ne')))⟩
  have off (z : M.X × I) (h : 0 < z.2) : j z ∉ boundary N.smooth :=
    fun m => (mul_pos p.1 (show 0 < z.2.val from h)).ne' ((L.inward (u z)).mp m)
  obtain ⟨P,reg⟩ := Models.triangulate M
  have can := Cuts.markCylinder N (describes_body M.toBody) P reg emb plots 0
    (show (0:I) < 1 from Real.zero_lt_one) (fun z h _ => op z h) off
  have eq : (fun x => j (x,0)) = (Subtype.val : ↥(boundary N.smooth) → N.X) := by
    funext x
    exact (congrArg L.j (show u (x,0) = (x,⟨0,le_rfl,L.pos⟩) from
      Prod.ext rfl (Subtype.ext (mul_zero r)))).trans (L.base x)
  rwa [eq,Subtype.range_val] at can


abbrev rimCoord (x : Rim k q) : V k × V q := (x.1.val,x.2.val)
def rimAtlas (k q : ℕ) : Set (Patch (Rim k q) (V k × V q)) := {⟨univ,rimCoord⟩}

theorem describesRim : Describes (ambient (rimCoord (k := k) (q := q))) (rimAtlas k q) := by
  have emb : IsEmbedding (rimCoord (k := k) (q := q)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  exact ⟨fun x => ⟨_,rfl,mem_univ _⟩,by
    rintro _ rfl
    exact ⟨isOpen_univ,emb.comp IsEmbedding.subtypeVal⟩,by rintro _ rfl; exact fun _ _ _ _ _ _ => Iff.rfl⟩

namespace TraceCollars.RadialData
open Cuts
variable {J : TraceCollars C} {i : Fin m} (R : RadialData J i)
omit [T2Space X] [CompactSpace X]

theorem openPositive (p : Rim k q × Time) (h : 0 < p.2.val) :
    range R.f ∈ 𝓝 (R.f p) := by
  let := T.N.smooth.topologicalManifold.hausdorff
  have off : R.f p ∉ range (T.foot i) := fun e => h.ne' ((R.meet p).mp e)
  have m := (C.room i).1.mem_nhds (show R.f p ∈ C.tube i by
    rw [R.tube]; exact Or.inr (mem_range_self _))
  filter_upwards [m,(isCompact_range (T.framed i).1.continuous).isClosed.isOpen_compl.mem_nhds off]
    with y hy ny
  rw [R.tube] at hy
  exact hy.resolve_left ny

variable {a b : I} (ab : a < b) (b1 : b < 1)

def time (ab : a < b) (b1 : b < 1) (t : I) : Time :=
  ⟨(spanTime ab t).val,(spanTime ab t).property.1,
    ((show spanTime ab t ∈ Icc a b by rw [← span_range ab]; exact mem_range_self _).2.trans_lt b1)⟩

def strip (ab : a < b) (b1 : b < 1) := R.f ∘ Prod.map id (time ab b1)

theorem strip_emb : IsEmbedding (R.strip ab b1) := by
  have em : IsEmbedding (time ab b1) :=
    (IsEmbedding.subtypeVal (p := fun x : ℝ => x ∈ Ico 0 1)).of_comp_iff.mp
      ((IsEmbedding.subtypeVal (p := fun x : ℝ => x ∈ Icc 0 1)).comp (span_emb ab))
  exact R.emb.comp (IsEmbedding.id.prodMap em)

theorem strip_plots (z) : matchesAt (pair (ambient rimCoord) (ambient Subtype.val))
    (HandleData.charts T.N.smooth) (R.strip ab b1) z := by
  intro n s g x _
  let u := Prod.map (id : Rim k q → Rim k q) (time ab b1)
  apply Iff.trans _ (R.sm _ n s (u ∘ g) x rfl)
  refine Iff.trans ?_ (Quadratic.ambientPair
    (i := fun p : Rim k q × Time => p.1.1.val)
    (j := fun p => (p.1.2.val,p.2.val)) (u ∘ g)).symm
  refine Iff.trans ?_ (and_congr Iff.rfl (Quadratic.ambientPair
    (i := fun p : Rim k q × Time => p.1.2.val)
    (j := fun p => p.2.val) (u ∘ g)).symm)
  have e := span_plots ab _ n s (Prod.snd ∘ g) x rfl
  have e' := Quadratic.ambientPair (i := fun p : Rim k q => p.1.val)
    (j := fun p => p.2.val) (Prod.fst ∘ g) (x := x)
  exact (and_congr e' e).trans and_assoc

theorem time_eq (p : Rim k q × Time) :
    R.f p ∈ range (R.strip ab b1) ↔ p.2.val ∈ Icc a.val b.val := by
  rw [strip,range_comp,R.emb.injective.mem_set_image]
  constructor
  · rintro ⟨w,rfl⟩
    exact (span_range ab).subset (mem_range_self w.2)
  intro h
  let t : I := ⟨p.2.val,p.2.property.1,p.2.property.2.le⟩
  obtain ⟨s,hs⟩ := (span_range ab).symm.subset (show t ∈ Icc a b from h)
  exact ⟨(p.1,s),Prod.ext rfl (Subtype.ext (congrArg (fun x : I => x.val) hs))⟩

theorem strip_near (z : Rim k q × I) (l : 0 < z.2) (u : z.2 < 1) :
    range (R.strip ab b1) ∈ 𝓝 (R.strip ab b1 z) := by
  let p := (z.1,time ab b1 z.2)
  have d := sub_pos.mpr (show a.val < b.val from ab)
  have lt : a.val < p.2.val := lt_add_of_pos_right _ (mul_pos d l)
  have gt : p.2.val < b.val := by
    change a.val + (b.val-a.val)*z.2.val < b.val
    linarith [mul_lt_of_lt_one_right d (show z.2.val < 1 from u)]
  have near := (continuous_subtype_val.comp continuous_snd).continuousAt
    (x := p) |>.preimage_mem_nhds (Icc_mem_nhds lt gt)
  refine mem_of_superset (imageNear R.emb (R.openPositive p (a.property.1.trans_lt lt)) near) ?_
  rintro _ ⟨w,hw,rfl⟩
  exact (R.time_eq ab b1 w).mpr hw

theorem strip_off (z) : R.strip ab b1 z ∉ boundary T.N.smooth := by
  apply disjoint_left.mp (C.inside i)
  apply subset_closure
  rw [R.tube]
  exact Or.inr (mem_range_self _)

theorem level_mark [T2Space T.N.X] (P : Simplices (Rim k q))
    (reg : SmoothTriangulation (rimAtlas k q) P.K P.h) (l : Fin 3) :
    CanMark T.N (R.level l) := by
  let v := R.heights l
  obtain ⟨b,hb,b1⟩ := exists_between v.property.2
  let B : I := ⟨b,(v.property.1.trans hb).le,b1.le⟩
  have pos : (0:I) < B := v.property.1.trans hb
  have small : B < 1 := b1
  let t : I := ⟨v.val/b,div_nonneg v.property.1.le (v.property.1.trans hb).le,
    (div_le_one (v.property.1.trans hb)).mpr hb.le⟩
  have lt : t < 1 := (div_lt_one (v.property.1.trans hb)).mpr hb
  have tp : 0 < t := div_pos v.property.1 (v.property.1.trans hb)
  have eq : R.level l = range fun x => R.strip pos small (x,t) := by
    apply congrArg range
    funext x
    apply congrArg R.f
    refine Prod.ext rfl (Subtype.ext ?_)
    change v.val = 0+(b-0)*(v.val/b)
    rw [zero_add,sub_zero,mul_div_cancel₀ _ (v.property.1.trans hb).ne']
  rw [eq]
  exact markCylinder T.N describesRim P reg (R.strip_emb pos small) (R.strip_plots pos small)
    t lt (fun z h e => R.strip_near pos small z
      (lt_of_le_of_ne z.2.property.1 (fun k => tp.ne' (e k.symm))) h)
    (fun z _ => R.strip_off pos small z)

end TraceCollars.RadialData

namespace TraceCollars
open Cuts
variable {J : TraceCollars C}
omit [T2Space X] [CompactSpace X]

theorem RadialData.stripAround {i : Fin m} (D : RadialData J i) :
    ∃ a b : I, ∃ ab : a < b, ∃ b1 : b < 1,
      a.val < D.c ∧ D.c < b.val ∧ range (D.strip ab b1) ⊆ J.O := by
  let t : Time := ⟨D.c,D.pos.le,D.lt.trans (D.hrs.trans D.hs)⟩
  obtain ⟨U,V,_,o,su,sv,m⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := t)) (J.op.preimage D.emb.continuous)
    (show (univ : Set (Rim k q)) ×ˢ {t} ⊆ D.f ⁻¹' J.O by
      rintro ⟨x,y⟩ ⟨_,hy⟩
      change y = t at hy
      subst y
      exact D.near _ le_rfl D.lt.le)
  obtain ⟨l,r,⟨hl,hr⟩,inc⟩ := (mem_nhds_iff_exists_Ioo_subset'
    (show ∃ l : Time, l < t from ⟨⟨0,le_rfl,zero_lt_one⟩,D.pos⟩)
    (show ∃ r : Time, t < r from ⟨⟨D.r,D.hr.le,D.hrs.trans D.hs⟩,D.lt⟩)).mp
      (o.mem_nhds (sv (mem_singleton t)))
  obtain ⟨a,la,at'⟩ := exists_between hl
  obtain ⟨b,tb,br⟩ := exists_between hr
  let u : Time → I := fun p => ⟨p.val,p.property.1,p.property.2.le⟩
  refine ⟨u a,u b,at'.trans tb,b.property.2,at',tb,?_⟩
  rintro _ ⟨z,rfl⟩
  have h := (span_range (show u a < u b from at'.trans tb)).subset (mem_range_self z.2)
  exact m (a := (z.1,RadialData.time (show u a < u b from at'.trans tb) b.property.2 z.2))
    ⟨su (mem_univ _),inc ⟨la.trans_le h.1,lt_of_le_of_lt h.2 br⟩⟩

variable (R : ∀ i, RadialData J i)

theorem buffer_iff (i) (p) : (R i).f p ∈ bufferedSet R ↔ (R i).c ≤ p.2.val := by
  constructor
  · exact fun hy => not_lt.mp fun h => hy (mem_iUnion.mpr ⟨i,(R i).inside p h⟩)
  intro h bad
  obtain ⟨j,hj⟩ := mem_iUnion.mp bad
  by_cases eq : i = j
  · subst j
    have e := le_antisymm h (((R i).mem_core p).mp (interior_subset hj))
    have fr : (R i).f p ∈ frontier (R i).core := by
      rw [(R i).frontier_core]
      exact ⟨p.1,congrArg (R i).f (Prod.ext rfl (Subtype.ext e))⟩
    exact fr.2 hj
  have v := interior_subset ((R j).within (interior_subset hj))
  exact disjoint_left.mp (C.apart eq)
    (subset_closure (show (R i).f p ∈ C.tube i by
      rw [(R i).tube]; exact Or.inr (mem_range_self _)))
    (subset_closure (J.tube j (interior_subset (J.nested j v))))

def moved := J.transfer ∘ Set.inclusion (bufferedSet_small R)

theorem moved_test (x : ↥J.O) : J.transfer x ∈ range (moved R) ↔ x.val ∈ bufferedSet R := by
  constructor
  · rintro ⟨z,hz⟩
    have e : Set.inclusion (bufferedSet_small R) z = x := J.transfer_open.injective hz
    rw [← e]
    exact z.property
  exact fun h => ⟨⟨x.val,h⟩,rfl⟩

theorem pathsOnCut (i) (x : ↥J.O) (hx : x.val ∈ frontier (R i).core) :
    BodyPaths C.H.M (range (moved R)) (J.transfer x) := by
  let D := R i
  obtain ⟨a,b,ab,b1,l,r,sub⟩ := D.stripAround
  let g : Rim k q × I → ↥J.O := fun z => ⟨D.strip ab b1 z,sub (mem_range_self z)⟩
  let j := J.transfer ∘ g
  have eg : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp (D.strip_emb ab b1)
  have emb : IsEmbedding j := J.transfer_open.isEmbedding.comp eg
  have plots (z) : matchesAt (pair (ambient rimCoord) (ambient Subtype.val))
      (HandleData.charts C.H.M.smooth) j z := by
    intro n s f y e
    exact (D.strip_plots ab b1 z n s f y e).trans (J.transfer_plots _ n s (g ∘ f) y rfl)
  let t : I := ⟨(D.c-a.val)/(b.val-a.val),div_nonneg (sub_nonneg.mpr l.le)
    (sub_nonneg.mpr ab.le),(div_le_one (sub_pos.mpr (l.trans r))).mpr
      (sub_le_sub r.le le_rfl)⟩
  have tp : 0 < t.val := div_pos (sub_pos.mpr l) (sub_pos.mpr (l.trans r))
  have tu : t.val < 1 := (div_lt_one (sub_pos.mpr (l.trans r))).mpr (by linarith)
  have eq : a.val + (b.val-a.val)*t.val = D.c := by
    unfold t
    simp only [mul_div_cancel₀ _ (sub_pos.mpr (l.trans r)).ne']
    ring
  rw [(R i).frontier_core] at hx
  obtain ⟨w,ew⟩ := hx
  let z := (w,t)
  have xz : J.transfer x = j z := by
    apply congrArg J.transfer
    exact Subtype.ext (ew.symm.trans (congrArg D.f (Prod.ext rfl (Subtype.ext eq.symm))))
  have ng : range g ∈ 𝓝 (g z) := by
    have e : range g = Subtype.val ⁻¹' range (D.strip ab b1) := by
      ext y
      exact ⟨by rintro ⟨p,rfl⟩; exact ⟨p,rfl⟩,by rintro ⟨p,h⟩; exact ⟨p,Subtype.ext h⟩⟩
    rw [e]
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds (D.strip_near ab b1 z tp tu)
  have nj : range j ∈ 𝓝 (j z) := by
    rw [show range j = J.transfer '' range g from range_comp _ _]
    exact imageNear J.transfer_open.isEmbedding
      (J.transfer_open.isOpen_range.mem_nhds (mem_range_self _)) ng
  have off : j z ∉ boundary C.H.M.smooth := by
    rw [← C.H.side]
    change C.H.upper (C.H.keep (Set.inclusion J.kept (g z))) ∉ S
    rw [C.H.oldEnd,T.fixed]
    exact D.strip_off ab b1 z
  rw [xz]
  refine pathsCylinder describesRim emb z (plots z) ⟨tp,tu⟩ nj off tu (Eventually.of_forall ?_)
  intro y
  rw [show j y = J.transfer (g y) from rfl,moved_test]
  change (R i).f (y.1,RadialData.time ab b1 y.2) ∈ bufferedSet R ↔ _
  rw [buffer_iff,mem_Icc,and_iff_left y.2.property.2]
  change D.c ≤ a.val + (b.val-a.val)*y.2.val ↔ t.val ≤ y.2.val
  rw [← eq,add_le_add_iff_left,mul_le_mul_iff_right₀ (sub_pos.mpr (l.trans r))]

theorem moved_paths : LocalPaths (windows (bodyAtlas C.H.M)) (range (moved R)) := by
  rintro _ ⟨y,rfl⟩
  let x := Set.inclusion (bufferedSet_small R) y
  by_cases h : y.val ∈ ⋃ i, (R i).core
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact pathsOnCut R i x ⟨subset_closure hi,fun hn => y.property (mem_iUnion.mpr ⟨i,hn⟩)⟩
  let V := (Subtype.val : ↥J.O → T.N.X) ⁻¹' (⋃ i, (R i).core)ᶜ
  have op := J.transfer_open.isOpenMap V
    ((isClosed_iUnion_of_finite fun i => (R i).closed).isOpen_compl.preimage continuous_subtype_val)
  apply pathsAtInterior (N := C.H.M)
  apply mem_of_superset (op.mem_nhds (mem_image_of_mem J.transfer (show x ∈ V from h)))
  rintro _ ⟨v,hv,rfl⟩
  exact (moved_test R v).mpr (fun hh => hv (iUnion_mono (fun _ => interior_subset) hh))

end TraceCollars

section OpenAtlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Set (Patch X E)} {R : Plots X}

omit [T2Space X] [CompactSpace X] [FiniteDimensional ℝ E] in
theorem descWindows (desc : Describes R A) : Describes R (windows A) := by
  constructor
  · intro x
    obtain ⟨a,ha,hx⟩ := desc.cover x
    exact ⟨a,⟨(desc.chart a ha).1,a,ha,Subset.rfl,rfl⟩,hx⟩
  · rintro a ⟨o,b,hb,s,e⟩
    refine ⟨o,?_⟩
    rw [e]
    exact (desc.chart b hb).2.comp (IsEmbedding.inclusion s)
  rintro a ⟨_,b,hb,s,e⟩ n D f x h c
  rw [e]
  exact desc.test b hb n D f x (s h) c

open private image_nhds from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Coverage
omit [T2Space X] [CompactSpace X] in
theorem familyOpen (desc : Describes R A)
    (op : ∀ a ∈ A, IsOpen (a.coord '' a.dom)) : ChartFamily (windows A) := by
  have W := descWindows desc
  refine ⟨W.cover,W.chart,?_⟩
  intro a ha b hb x h
  obtain ⟨⟨U,ou,xu,g,dg,eg⟩,⟨V,ov,xv,k,dk,ek⟩⟩ :=
    W.changes W IsEmbedding.id (fun _ _ _ _ _ => Iff.rfl) ha h.1 hb h.2
  refine ⟨g,?_,?_,eg.mono fun y hy => hy.symm⟩
  · filter_upwards [ou.mem_nhds xu] with y hy using dg.contDiffAt (ou.mem_nhds hy)
  have eq : k ∘ g =ᶠ[𝓝 (a.coord x)] id := by
    obtain ⟨_,c,hc,s,e⟩ := ha
    have near := image_nhds (desc.chart c hc).2 (s h.1)
      ((op c hc).mem_nhds (mem_image_of_mem _ (s h.1)))
      (mem_nhdsWithin_of_mem_nhds (eg.and ek))
    rw [← e] at near
    filter_upwards [near] with z hz
    obtain ⟨y,⟨u,v⟩,rfl⟩ := hz
    exact (congrArg k u).trans v
  have gd := (dg.contDiffAt (ou.mem_nhds xu)).differentiableAt (by simp)
  have kd : DifferentiableAt ℝ k (g (a.coord x)) := by
    rw [eg.self_of_nhds]
    exact (dk.contDiffAt (ov.mem_nhds xv)).differentiableAt (by simp)
  have der := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ kd gd,fderiv_id] at der
  have inj : Function.Injective (fderiv ℝ g (a.coord x)) := by
    intro v w e
    have m := congrArg (fderiv ℝ k (g (a.coord x))) e
    change ((fderiv ℝ k (g (a.coord x))).comp (fderiv ℝ g (a.coord x))) v =
      ((fderiv ℝ k (g (a.coord x))).comp (fderiv ℝ g (a.coord x))) w at m
    rwa [der] at m
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

theorem triangulateOpen [Nonempty X] (desc : Describes R A)
    (op : ∀ a ∈ A, IsOpen (a.coord '' a.dom))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {B : Set (Patch X F)} (dest : Describes R B) :
    ∃ P : Simplices X, SmoothTriangulation B P.K P.h := by
  have fam := familyOpen desc op
  have empty : panelUnion (∅ : Set (Piece X)) = ∅ := by simp [panelUnion]
  obtain ⟨P,r,_⟩ := completePanels fam ∅ ∅ finite_empty finite_empty (by simp) (by simp)
    (by simp) (by simp [LocalPaths,empty]) (by simp [empty]) (by
      rw [empty]
      intro x hx
      obtain ⟨a,ha,m⟩ := desc.cover x
      exact windowBox fam isClosed_empty hx ha (desc.chart a ha).1 m
        ((op a ha).mem_nhds (mem_image_of_mem _ m)))
  exact ⟨P,RegularFaces.map (descWindows desc) dest IsEmbedding.id
    (fun _ _ _ _ _ _ => Iff.rfl) P.finite P.h.continuous r⟩

end OpenAtlas

namespace RimMesh
open scoped InnerProductSpace
open Module

def asMetric (n : ℕ) : HandleData.Sphere n ≃ₜ Metric.sphere (0 : V n) 1 :=
  Homeomorph.setCongr (by ext x; change ‖x‖ = 1 ↔ x ∈ Metric.sphere (0 : V n) 1; simp)

def chart {n : ℕ} (v : Metric.sphere (0 : V (n+1)) 1) :
    OpenPartialHomeomorph (HandleData.Sphere (n+1)) (V n) := by
  let : Fact (Module.finrank ℝ (V (n+1)) = n+1) := ⟨by simp [HandleData.V]⟩
  exact (asMetric _).toOpenPartialHomeomorph.trans (stereographic' n v)

theorem chart_source {n : ℕ} (x : HandleData.Sphere (n+1)) :
    x ∈ (chart (-(asMetric _ x))).source := by
  let : Fact (Module.finrank ℝ (V (n+1)) = n+1) := ⟨by simp [HandleData.V]⟩
  refine ⟨trivial,?_⟩
  change asMetric _ x ∈ (stereographic' n (-(asMetric _ x))).source
  rw [stereographic'_source]
  exact ne_neg_of_mem_unit_sphere ℝ _

theorem chart_test {n : ℕ} (v : Metric.sphere (0 : V (n+1)) 1)
    {d} {s : Set (Euclidean d)} (g : s → HandleData.Sphere (n+1)) (x : s)
    (hx : g x ∈ (chart v).source) (co : ContinuousAt g x) :
    ambient Subtype.val s g x ↔ ambient (chart v) s g x := by
  let : Fact (Module.finrank ℝ (V (n+1)) = n+1) := ⟨by simp [HandleData.V]⟩
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  constructor
  · intro h
    have ne : innerSL ℝ v.val (g x).val ≠ 1 := by
      intro e
      have src : asMetric _ (g x) ∈ (stereographic' n v).source := hx.2
      rw [stereographic'_source] at src
      exact src ((sphere_ext_iff v (asMetric _ (g x))).mpr e).symm
    have dd := U.contDiff.comp_contDiffOn (contDiffOn_stereoToFun (v := v.val) (n := ∞))
    exact Surgery.Radial.ambient_comp h
      (isOpen_ne_fun (innerSL ℝ v.val).continuous continuous_const) ne dd
  intro h
  have dd := ((contDiff_stereoInvFunAux (m := ∞) (v := v.val)).comp
    (ℝ ∙ v.val)ᗮ.subtypeL.contDiff).comp U.symm.contDiff
  obtain ⟨W,o,m,f,df,e⟩ := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) dd.contDiffOn
  refine ⟨W,o,m,f,df,?_⟩
  filter_upwards [e,co.eventually ((chart v).open_source.eventually_mem hx)] with y hy sy
  exact hy.trans (congrArg (fun z : HandleData.Sphere (n+1) => z.val) ((chart v).left_inv sy))

def atlas (k q : ℕ) : Set (Patch (Rim (k+1) (q+1)) (V k × V q)) :=
  range fun x : Rim (k+1) (q+1) =>
    let a := (chart (-(asMetric _ x.1))).prod (chart (-(asMetric _ x.2)))
    ⟨a.source,a⟩

theorem desc (k q : ℕ) : Describes (ambient rimCoord) (atlas k q) := by
  constructor
  · exact fun x => ⟨_,mem_range_self x,chart_source x.1,chart_source x.2⟩
  · rintro _ ⟨x,rfl⟩
    let a := (chart (-(asMetric _ x.1))).prod (chart (-(asMetric _ x.2)))
    exact ⟨a.open_source,a.isEmbedding_restrict⟩
  rintro _ ⟨x,rfl⟩ d s f z h co
  let a := chart (-(asMetric _ x.1))
  let b := chart (-(asMetric _ x.2))
  exact (Quadratic.ambientPair (i := fun p : Rim (k+1) (q+1) => p.1.val)
    (j := fun p => p.2.val) f).trans
    ((and_congr (chart_test _ (Prod.fst ∘ f) z h.1 co.fst)
      (chart_test _ (Prod.snd ∘ f) z h.2 co.snd)).trans
        (Quadratic.ambientPair (i := fun p : Rim (k+1) (q+1) => a p.1)
          (j := fun p => b p.2) f).symm)

theorem triangulate (hk : 0 < k) (hq : 0 < q) :
    ∃ P : Simplices (Rim k q), SmoothTriangulation (rimAtlas k q) P.K P.h := by
  cases k with
  | zero => omega
  | succ k =>
    cases q with
    | zero => omega
    | succ q =>
      let : Nonempty (Rim (k+1) (q+1)) := ⟨unitPoint hk,unitPoint hq⟩
      apply triangulateOpen (desc k q) _ describesRim
      rintro _ ⟨x,rfl⟩
      let a := (chart (-(asMetric _ x.1))).prod (chart (-(asMetric _ x.2)))
      change IsOpen (a '' a.source)
      rw [a.image_source_eq_target]
      exact a.open_target

end RimMesh

omit [T2Space X] [CompactSpace X] in
theorem positiveBases (da : Describes (tests B) B) (J : TraceCollars C)
    (hk : 0 < k) (hq : 0 < q) (hm : 0 < m) : Nonempty (TraceBases J) := by
  let := T.N.smooth.topologicalManifold.hausdorff
  let := T.compact
  have side : CanMark T.N (boundary T.N.smooth) := by
    have hd : 0 < d := by have := C.dim; omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact markBoundary T.N
  obtain ⟨P,reg⟩ := RimMesh.triangulate hk hq
  let R := fun i => (J.radialData i).some
  exact J.basesFromBands da hk hq hm R side (fun i => (R i).level_mark P reg)
    (TraceCollars.moved_paths R)

/-- Mark the two levels and both nested exteriors for the supplied collar system. -/
theorem markedTraceBases :
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {d : ℕ} {B : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ},
    Describes (tests B) B → ∀ D : Schedule B L U S c, SmoothSchedule D →
    ∀ (W : CornerManifold (d+1) X),
      (∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x) →
      (∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
        modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0)) →
      ∀ i : Fin (d+2), c i.val ≠ 0 → ∀ C : AttachmentCharts (D.trace i),
        JointCut B S (D.trace i).low (range (Before D.initial D.after i).map) (D.trace i).region →
        JointCut B S (D.trace i).high (D.trace i).region (range (D.after i).map) →
        ∀ J : TraceCollars C, Nonempty (TraceBases J) := by
  intro X _ _ _ d B L U S c da D _ W _ _ i hm C _ _ J
  by_cases h : i.val = 0 ∨ d+1-i.val = 0
  · exact rimlessBases da J h
  exact positiveBases da J (by omega) (by omega) (Nat.pos_of_ne_zero hm)

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
