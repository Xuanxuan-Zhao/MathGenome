import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandlePrismMesh
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_A4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTools
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionCones
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open Set P202.Cellular Subdivision Structures
variable {X : Type} [TopologicalSpace X]

namespace Simplices
variable (P : Simplices X)

variable [T2Space X]

def cw : CWStructure X := (realizeTri P.K P.finite P.h).choose

def tri : @Tri X _ P.cw :=
  letI := P.cw
  let e := (realizeTri P.K P.finite P.h).choose_spec
  ⟨P.V,P.K,P.finite,P.h,e.choose,e.choose_spec⟩

theorem cellular {D : Set X} (h : P.carries D) : @CellularSet X _ P.cw D := by
  letI := P.cw
  obtain ⟨hd,L,_,hl⟩ := h
  apply P.tri.subcomplex D hd L hl D Subset.rfl
  rw [show (Subtype.val ⁻¹' D : Set ↥D) = univ from eq_univ_of_forall fun x => x.property]
  exact isClopen_univ

theorem prism {S : Set X} {R : ProductRegion X} (B : Simplices ↥R.base)
    (mark : B.carries {x | x.val ∈ S})
    (base : P.carries R.base) (top : P.carries R.top)
    (cells : P.carries (range R.map)) (side : P.carries (R.vertical S))
    (affine : ∀ s ∈ P.K.faces,
      (∀ x : ↥(realization P.K), x.val ∈ faceSet s → P.h x ∈ range R.map) →
      ∃ t ∈ B.K.faces, ∃ a : (P.V → ℝ) →ᵃ[ℝ] ((B.V → ℝ) × ℝ),
        ∀ z, (P.h.symm (R.map z)).val ∈ faceSet s →
          (B.h.symm z.1).val ∈ faceSet t ∧
          a (P.h.symm (R.map z)).val = ((B.h.symm z.1).val,z.2.val)) :
    letI := P.cw
    Nonempty (Prism P.tri S R) := by
  letI := P.cw
  letI := B.cw
  obtain ⟨V,hV⟩ := B.cellular mark
  exact ⟨⟨B.cw,B.tri,V,hV,P.cellular base,P.cellular top,P.cellular cells,P.cellular side,affine⟩⟩

end Simplices
end IndexGeometry.TOP08.HandleBlockGeometry

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Panels
open Set Topology Classical Structures Assembly Refinement Admissibility
open scoped unitInterval
variable {X V : Type} [TopologicalSpace X] {L : Structures.Complex V}
    {S : Finset V}

def height (t : I) : ℝ := 2*t.val - 1

theorem height_mem (t) : height t ∈ Icc (-1 : ℝ) 1 := by
  unfold height
  constructor <;> linarith [t.property.1,t.property.2]

theorem height_inj : Function.Injective height := by
  intro t u h
  apply Subtype.ext
  unfold height at h
  linarith

theorem height_range : range height = Icc (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩; exact height_mem _
  · rintro ⟨lo,hi⟩
    exact ⟨⟨(x+1)/2,by constructor <;> linarith⟩,by dsimp [height]; ring⟩

def pack (b : Triangulation L X) (S : Finset V) (z : X × I) : Plane S :=
  (R S (b.symm z.1),height z.2)

theorem pack_emb (b : Triangulation L X) (emb : IsEmbedding (R (K := L) S)) :
    IsEmbedding (pack b S) :=
  (emb.comp b.symm.isEmbedding).prodMap
    ((show Continuous height by unfold height; fun_prop).isClosedEmbedding height_inj).isEmbedding

theorem pack_range (b : Triangulation L X) (S : Finset V) :
    range (pack b S) = tube L S 1 := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩; exact ⟨mem_range_self _,height_mem _⟩
  · rintro ⟨⟨x,ex⟩,ht⟩
    obtain ⟨t,et⟩ := height_range.symm.subset ht
    exact ⟨(b x,t),Prod.ext (by simp [pack,ex]) et⟩

def slice (L : Structures.Complex V) (S : Finset V) (t : I) :=
  range (R (K := L) S) ×ˢ ({height t} : Set ℝ)

theorem slice_poly (fin : L.faces.Finite) (S : Finset V) (t : I) : Refinement.Poly (slice L S t) := by
  let f := (LinearMap.fst ℝ (↥S → ℝ) ℝ).toAffineMap.prod (AffineMap.const ℝ (Plane S) (height t))
  have e : slice L S t = f '' tube L S 1 := by
    ext z
    constructor
    · rintro ⟨u,v⟩
      exact ⟨(z.1,0),⟨u,by norm_num⟩,Prod.ext rfl (show z.2 = height t from v).symm⟩
    · rintro ⟨p,hp,rfl⟩; exact ⟨hp.1,rfl⟩
  rw [e]
  apply Refinement.Poly.image
  obtain ⟨T,ht,h⟩ := tube_poly fin S (by norm_num : (0:ℝ) ≤ 1)
  exact ⟨T,ht,h,fun _ _ => ⟨f,fun _ _ => rfl⟩⟩

structure Grid (L : Structures.Complex V) (S : Finset V) extends Mesh (Plane S) where
  region : space toMesh = tube L S 1
  panels_ok : ∀ A ∈ panels L S 1, Respects toMesh A
  lower : Respects toMesh (slice L S 0)
  upper : Respects toMesh (slice L S 1)

theorem grid_exists (fin : L.faces.Finite) (S : Finset V) : Nonempty (Grid L S) := by
  have sub (t : I) : slice L S t ⊆ tube L S 1 :=
    prod_mono Subset.rfl (singleton_subset_iff.mpr (height_mem t))
  have fam := ((panels_family fin S (by norm_num : (0:ℝ) ≤ 1)).insert
    (slice_poly fin S 0) (sub 0)).insert (slice_poly fin S 1) (sub 1)
  obtain ⟨K,e,h⟩ := common _ _ _ fam
  exact ⟨⟨K,e,fun _ hu => (h _ (Or.inr (Or.inr hu))).1,
    (h _ (Or.inr (Or.inl rfl))).1,(h _ (Or.inl rfl)).1⟩⟩

namespace Grid
variable (G : Grid L S)

def locate (x : ↥(realization G.toComplex)) : Plane S := eval G.toMesh x.val

theorem locate_emb : IsEmbedding G.locate := by
  letI : CompactSpace ↥(realization G.toComplex) :=
    isCompact_iff_compactSpace.mp (compact_real G.fin)
  have ce : Continuous (eval G.toMesh) := by
    change Continuous (fun x => eval G.toMesh x)
    simp only [eval,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    fun_prop
  exact ((ce.comp continuous_subtype_val).isClosedEmbedding fun x y h =>
    Subtype.ext (eval_inj G.toMesh x.property y.property h)).isEmbedding

theorem locate_range : range G.locate = tube L S 1 := by
  rw [← G.region,← eval_space]
  exact (image_eq_range _ _).symm

theorem homeo (b : Triangulation L X) (emb : IsEmbedding (R (K := L) S)) :
    ∃ h : Triangulation G.toComplex (X × I), ∀ x, pack b S (h x) = G.locate x := by
  let e := (pack_emb b emb).toHomeomorph
  let q := G.locate_emb.toHomeomorph.trans (Homeomorph.setCongr (G.locate_range.trans (pack_range b S).symm))
  exact ⟨q.trans e.symm,fun x => congrArg Subtype.val (e.apply_symm_apply (q x))⟩

theorem containing_prism (fin : L.faces.Finite) {s : Finset (Plane S)} (hs : s ∈ G.faces) :
    ∃ t ∈ L.faces, hull s ⊆ prism S t 1 := by
  by_cases ne : s.Nonempty
  · have res : ∀ U ∈ panels L S 1, Respects G.toMesh (id '' U) := by
      simpa using G.panels_ok
    have sub : hull s ⊆ id '' tube L S 1 := by
      rw [image_id,← G.region]
      exact fun z hz => mem_iUnion₂.mpr ⟨s,hs,hz⟩
    simpa using carrier (K := G.toMesh) hs ne fin res sub
  · exact ⟨∅,L.empty,by simp [hull,Finset.not_nonempty_iff_eq_empty.mp ne]⟩

def decode (S : Finset V) : Plane S →ᵃ[ℝ] ((V → ℝ) × ℝ) :=
  let f := (LinearMap.fst ℝ (V → ℝ) ℝ).comp (unpack S)
  let g := (LinearMap.snd ℝ (↥S → ℝ) ℝ)
  f.toAffineMap.prod (((2:ℝ)⁻¹ • g.toAffineMap) + AffineMap.const ℝ _ (2:ℝ)⁻¹)

theorem decode_pack (b : Triangulation L X) (sub : ∀ t ∈ L.faces, t ⊆ S) (z : X × I) :
    decode S (pack b S z) = ((b.symm z.1).val,z.2.val) := by
  obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp (b.symm z.1).property
  apply Prod.ext
  · have e := congrArg Prod.fst (unpack_eq hx (sub t ht) (height z.2))
    exact e
  · change (2:ℝ)⁻¹ * height z.2 + 2⁻¹ = _
    unfold height
    ring

theorem affine (fin : L.faces.Finite) (sub : ∀ t ∈ L.faces, t ⊆ S)
    (b : Triangulation L X) (h : Triangulation G.toComplex (X × I))
    (eq : ∀ x, pack b S (h x) = G.locate x) :
    ∀ s ∈ G.faces, ∃ t ∈ L.faces,
      ∃ a : (Plane S → ℝ) →ᵃ[ℝ] ((V → ℝ) × ℝ),
        ∀ x : ↥(realization G.toComplex), x.val ∈ faceSet s →
          (b.symm (h x).1).val ∈ faceSet t ∧ a x.val = ((b.symm (h x).1).val,(h x).2.val) := by
  intro s hs
  obtain ⟨t,ht,st⟩ := G.containing_prism fin hs
  refine ⟨t,ht,(decode S).comp (eval G.toMesh).toAffineMap,?_⟩
  intro x hx
  have p : pack b S (h x) ∈ prism S t 1 :=
    (eq x).symm ▸ st ((eval_hull (K := G.toMesh) hs).subset ⟨_,hx,rfl⟩)
  obtain ⟨v,hv,ev⟩ := p.1
  have u := decode_pack b sub (h x)
  constructor
  · have e := congrArg Prod.fst u
    change (unpack S ((pack b S (h x)).1,(pack b S (h x)).2)).1 = _ at e
    rw [← ev,unpack_eq hv (sub t ht)] at e
    change v = (b.symm (h x).1).val at e
    exact e ▸ hv
  · change decode S (G.locate x) = _
    rwa [← eq]

theorem respects_wall (J : Structures.Complex V) (incl : J.faces ⊆ L.faces) :
    Respects G.toMesh (tube J S 1) := by
  apply Subset.antisymm
  · exact iUnion₂_subset fun _ hs => hs.2
  · intro x hx
    obtain ⟨t,ht,hx⟩ := tube_iff.mp hx
    have r := G.panels_ok _ (Or.inr (Or.inr ⟨t,incl ht,rfl⟩))
    obtain ⟨s,hs,hz⟩ := mem_iUnion₂.mp (r.symm.subset hx)
    exact mem_iUnion₂.mpr ⟨s,⟨hs.1,fun _ hu => tube_iff.mpr ⟨t,ht,hs.2 hu⟩⟩,hz⟩
end Grid

open PolyMetric
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Grid
variable (G : Grid L S) (b : Triangulation L X) (h : Triangulation G.toComplex (X × I))
    (eq : ∀ x, pack b S (h x) = G.locate x)

include eq in
theorem face_coords {s : Finset (Plane S)} (hs : s ∈ G.faces) {t : Finset V}
    (ht : t ∈ L.faces) (sub : t ⊆ S) (emb : IsEmbedding (R (K := L) S))
    (inc : hull s ⊆ prism S t 1)
    {x : ↥(realization G.toComplex)} (hx : x.val ∈ faceSet s) :
    (b.symm (h x).1).val ∈ faceSet t ∧
      coords t (b.symm (h x).1).val = cut sub (baryMap s (coords s x.val)) ∧
      (h x).2.val = (2:ℝ)⁻¹ * (baryMap s (coords s x.val)).2 + 2⁻¹ := by
  have e : baryMap s (coords s x.val) = pack b S (h x) :=
    (bary_face (K := G.toMesh) hs hx).trans (eq x).symm
  have p : pack b S (h x) ∈ prism S t 1 :=
    (eq x).symm ▸ inc ((eval_hull (K := G.toMesh) hs).subset ⟨_,hx,rfl⟩)
  obtain ⟨v,hv,ev⟩ := p.1
  let y : ↥(realization L) := ⟨v,mem_iUnion₂.mpr ⟨t,ht,hv⟩⟩
  have ey : y = b.symm (h x).1 := emb.injective ev
  rw [e]
  refine ⟨ey ▸ (show y.val ∈ faceSet t from hv),rfl,?_⟩
  simp only [pack,height]
  ring

set_option maxHeartbeats 800000 in
include eq in
theorem regular {A : Set (Patch X E)} (reg : SmoothTriangulation A L b)
    (fin : L.faces.Finite) (sub : ∀ t ∈ L.faces, t ⊆ S)
    (emb : IsEmbedding (R (K := L) S)) :
    SmoothTriangulation (productPatch '' A) G.toComplex h := by
  rintro s hs _ ⟨a,ha,rfl⟩ x hx ax
  obtain ⟨t,ht,inc⟩ := G.containing_prism fin hs
  have c := fun {y : ↥(realization G.toComplex)} (hy : y.val ∈ faceSet s) =>
    G.face_coords b h eq hs ht (sub t ht) emb inc hy
  let u := (cut (sub t ht)).comp (baryMap s)
  let l := ((2:ℝ)⁻¹ • ContinuousLinearMap.snd ℝ (↥S → ℝ) ℝ).comp (baryMap s)
  obtain ⟨U,ho,hu,f,df,inj,ef⟩ := reg t ht a ha _ (c hx).1 (by rw [b.apply_symm_apply]; exact ax)
  change coords t (b.symm (h x).1).val ∈ U at hu
  change InjOn (fderiv ℝ f (coords t (b.symm (h x).1).val)) _ at inj
  rw [(c hx).2.1] at hu inj
  let g := fun z => (f (u z),l z + (2:ℝ)⁻¹)
  refine ⟨u ⁻¹' U,ho.preimage u.continuous,hu,g,?_,?_,?_⟩
  · exact (df.comp u.contDiff.contDiffOn (fun _ h => h)).prodMk
      (l.contDiff.contDiffOn.add contDiffOn_const)
  · let z := coords s x.val
    have fd := (df.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
    have der : HasFDerivAt g (((fderiv ℝ f (u z)).comp u).prod l) z :=
      (fd.hasFDerivAt.comp z u.hasFDerivAt).prodMk (l.hasFDerivAt.add_const _)
    change InjOn (fderiv ℝ g z) _
    rw [der.fderiv]
    intro v hv w hw e
    obtain ⟨sv,v0⟩ := cut_dir (sub t ht) (directions_mono inc (bary_dir s hv))
    obtain ⟨sw,w0⟩ := cut_dir (sub t ht) (directions_mono inc (bary_dir s hw))
    have eq1 := inj sv sw (congrArg Prod.fst e)
    have eq2 : (2:ℝ)⁻¹ * (baryMap s v).2 = (2:ℝ)⁻¹ * (baryMap s w).2 := congrArg Prod.snd e
    have be : baryMap s v = baryMap s w := by
      refine Prod.ext (funext fun i => ?_) (mul_left_cancel₀ (by norm_num) eq2)
      by_cases m : i.val ∈ t
      · exact congrFun eq1 ⟨i.val,m⟩
      exact (v0 i m).trans (w0 i m).symm
    rw [bary_apply,bary_apply] at be
    exact funext fun i => (G.indep s hs).eq_of_sum_eq_sum
      (show ∑ j, v j = ∑ j, w j from Eq.trans hv (Eq.symm hw)) be i (Finset.mem_univ _)
  · intro y hy uy
    have mem : coords t (b.symm (h y).1).val ∈ U := by rw [(c hy).2.1]; exact uy
    obtain ⟨m,e⟩ := ef _ (c hy).1 mem
    change f (coords t (b.symm (h y).1).val) = _ at e
    rw [(c hy).2.1] at e
    rw [b.apply_symm_apply] at m e
    exact ⟨m,Prod.ext e (c hy).2.2.symm⟩
end Grid
end IndexGeometry.TOP08.HandleBlockGeometry.Panels

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open Set Topology Classical Structures Assembly Refinement Admissibility
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Panels

theorem cylinderMesh_exists (B : Simplices X) : Nonempty (CylinderMesh B) := by
  letI : CompactSpace ↥(realization B.K) := isCompact_iff_compactSpace.mp (compact_real B.finite)
  obtain ⟨S,sub,emb⟩ := finite_coordinates B.finite
  obtain ⟨G⟩ := grid_exists B.finite S
  obtain ⟨h,eq⟩ := G.homeo B.h emb
  let P : Simplices (X × I) := ⟨_,G.toComplex,G.fin,h⟩
  have marked (D : Set (X × I)) (cl : IsClosed D) (U : Set (Plane S))
      (r : Respects G.toMesh U) (e : ∀ z, pack B.h S z ∈ U ↔ z ∈ D) : P.carries D := by
    refine ⟨cl,Assembly.subcomplex G.toMesh U,fun _ h => h.1,fun x => ?_⟩
    exact (mem_subcomplex r x).trans (by
      change G.locate x ∈ U ↔ h x ∈ D
      rw [← eq,e])
  refine ⟨⟨P,?_,?_,G.affine B.finite sub B.h h eq,?_⟩⟩
  · intro t ht
    have r : Respects G.toMesh (slice B.K S t) := by
      rcases ht with rfl|rfl
      · exact G.lower
      · exact G.upper
    apply marked _ (isClosed_eq continuous_snd continuous_const) _ r
    exact fun z => ⟨fun m => height_inj m.2,fun m => ⟨mem_range_self _,congrArg height m⟩⟩
  · rintro D ⟨cl,J,incl,mem⟩
    apply marked _ (cl.preimage continuous_fst) _ (G.respects_wall J incl)
    intro z
    have test := mem (B.h.symm z.1)
    rw [B.h.apply_symm_apply] at test
    constructor
    · rintro ⟨⟨w,e⟩,_⟩
      have j : w.val ∈ realization B.K := by
        obtain ⟨s,hs,m⟩ := mem_iUnion₂.mp w.property
        exact mem_iUnion₂.mpr ⟨s,incl hs,m⟩
      have he : (⟨w.val,j⟩ : ↥(realization B.K)) = B.h.symm z.1 := emb.injective e
      exact test.mp (he ▸ (show (⟨w.val,j⟩ : ↥(realization B.K)).val ∈ realization J from w.property))
    · intro m
      exact ⟨⟨⟨_,test.mpr m⟩,rfl⟩,height_mem _⟩
  · intro F _ _ A reg
    exact G.regular B.h h eq reg B.finite sub emb
end IndexGeometry.TOP08.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry.Simplices
open Set Topology Structures Admissibility Subdivision
open scoped unitInterval
open private zeroAcross from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionCones

/-- Take the positive support in the range subcomplex. On this face each
coarse coordinate is nonnegative and affine, so a zero at the chosen point
persists on the entire face. -/
theorem Fits.carries {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Simplices X} {H : Simplices Y} {f : Y → X} {D : Set Y}
    (fit : P.Fits H f) (mark : H.carries D) : P.carries (f '' D) := by
  classical
  obtain ⟨emb,⟨cr,J,subJ,memJ⟩,aff⟩ := fit
  obtain ⟨cd,L,_,memL⟩ := mark
  have closed : IsClosedEmbedding f := ⟨emb,cr⟩
  let M : Structures.Complex P.V := {
    faces := {s ∈ P.K.faces | ∀ x : ↥(realization P.K), x.val ∈ faceSet s → P.h x ∈ f '' D}
    empty := ⟨P.K.empty,fun _ hx => by simpa using hx.2.2⟩
    down := fun ht st => ⟨P.K.down ht.1 st,fun x hx => ht.2 x (face_mono st hx)⟩
    finiteStar := fun v => (P.K.finiteStar v).subset fun _ h => ⟨h.1.1,h.2⟩ }
  refine ⟨closed.isClosedMap D cd,M,fun _ h => h.1,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
    exact hs.2 x hx
  rintro ⟨y,hy,ey⟩
  have j := (memJ x).mpr ⟨y,ey⟩
  obtain ⟨s,hs,hx,px⟩ := support_face (⟨x.val,j⟩ : ↥(realization J))
  have inside (w : ↥(realization P.K)) (hw : w.val ∈ faceSet s) : P.h w ∈ range f :=
    (memJ w).mp (mem_iUnion₂.mpr ⟨s,hs,hw⟩)
  obtain ⟨t,_,a,ha⟩ := aff s (subJ hs) inside
  have coord (w : ↥(realization P.K)) (hw : w.val ∈ faceSet s) (z : Y) (ez : f z = P.h w) :
      (H.h.symm z).val ∈ faceSet t ∧ a w.val = (H.h.symm z).val := by
    have e := ha z (by rw [ez,P.h.symm_apply_apply]; exact hw)
    rwa [ez,P.h.symm_apply_apply] at e
  have hn (v) (hv : v ∈ faceSet s) : ∀ i, 0 ≤ a v i := by
    let w : ↥(realization P.K) := ⟨v,mem_iUnion₂.mpr ⟨s,subJ hs,hv⟩⟩
    obtain ⟨z,ez⟩ := inside w hv
    have e := coord w hv z ez
    change ∀ i, 0 ≤ a w.val i
    rw [e.2]
    exact e.1.1
  have yl := (memL (H.h.symm y)).mpr (by rwa [H.h.apply_symm_apply])
  obtain ⟨u,hu,yu⟩ := mem_iUnion₂.mp yl
  refine mem_iUnion₂.mpr ⟨s,⟨subJ hs,?_⟩,hx⟩
  intro w hw
  obtain ⟨z,ez⟩ := inside w hw
  obtain ⟨hz,az⟩ := coord w hw z ez
  have vanish (i) (hi : i ∉ u) : (H.h.symm z).val i = 0 := by
    rw [← az]
    apply zeroAcross a hn hx px hw i
    rw [(coord x hx y ey).2]
    exact yu.2.1 i hi
  refine ⟨z,?_,ez⟩
  rw [← H.h.apply_symm_apply z,← memL]
  refine mem_iUnion₂.mpr ⟨u,hu,hz.1,vanish,?_⟩
  exact (Finset.sum_subset (Finset.subset_union_left : u ⊆ u ∪ t)
    (fun i _ hi => vanish i hi)).trans ((Finset.sum_subset Finset.subset_union_right
      (fun i _ hi => hz.2.1 i hi)).symm.trans hz.2.2)

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- Transfer the two slices and the marked wall to the common mesh.
The two affine coordinate changes compose on each fine face. -/
theorem Fits.prism {P : Simplices X} {S : Set X} {R : ProductRegion X}
    {B : Simplices ↥R.base} {H : CylinderMesh B}
    (fit : P.Fits H.toSimplices R.map) (mark : B.carries {x | x.val ∈ S}) :
    letI := P.cw
    Nonempty (Prism P.tri S R) := by
  have bottom : R.map '' {z | z.2 = 0} = R.base := by
    ext x
    constructor
    · rintro ⟨⟨y,t⟩,ht,rfl⟩
      change t = 0 at ht
      rw [ht,R.zero]
      exact y.property
    · intro hx
      exact ⟨(⟨x,hx⟩,0),rfl,R.zero _⟩
  have top : R.map '' {z | z.2 = 1} = R.top := by
    ext x
    constructor
    · rintro ⟨⟨y,t⟩,ht,rfl⟩
      change t = 1 at ht
      exact ⟨y,by rw [ht]⟩
    · rintro ⟨y,rfl⟩
      exact ⟨(y,1),rfl,rfl⟩
  have h₀ := fit.carries (H.ends 0 (Or.inl rfl))
  have h₁ := fit.carries (H.ends 1 (Or.inr rfl))
  rw [bottom] at h₀
  rw [top] at h₁
  apply P.prism B mark h₀ h₁ fit.2.1 (fit.carries (H.vertical _ mark))
  intro s hs sub
  obtain ⟨t,ht,a,ha⟩ := fit.2.2 s hs sub
  obtain ⟨u,hu,b,hb⟩ := H.affine t ht
  refine ⟨u,hu,b.comp a,?_⟩
  intro z hz
  obtain ⟨m,e⟩ := ha z hz
  have h := hb (H.h.symm z) m
  rw [H.h.apply_symm_apply] at h
  rw [AffineMap.comp_apply,e]
  exact h

theorem realize : realizationSpec := by
  intro X _ _ P
  letI := P.cw
  refine ⟨P.cw,P.tri,rfl,fun D => P.cellular,?_⟩
  intro S R B H mark fit
  exact Fits.prism (H := H) fit mark

end IndexGeometry.TOP08.HandleBlockGeometry.Simplices
