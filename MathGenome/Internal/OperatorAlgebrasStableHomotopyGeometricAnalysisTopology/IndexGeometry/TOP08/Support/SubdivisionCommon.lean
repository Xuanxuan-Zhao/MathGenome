import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SubdivisionCommon
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTools
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_4
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.Subdivision
open Set Structures P202.Cellular P202Specs.Topology Classical Admissibility
open KTheoryFoundations.RelativeObstructionStages
open private perturb from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTools
open private cell_selected from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
open private subcomplexOpenCell from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages

namespace Common
variable {V W X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y] [CWStructure Z]

/-- Nonnegativity on a simplex forces a coordinate vanishing at an interior
point to vanish on the entire simplex. -/
lemma carried {s : Finset V} {t : Finset W} {x : V → ℝ}
    (hx : x ∈ faceSet s) (pos : ∀ i ∈ s, 0 < x i)
    (a : (V → ℝ) →ᵃ[ℝ] (W → ℝ)) (ht : a x ∈ faceSet t)
    {K : Structures.Complex W} (h : MapsTo a (faceSet s) (realization K)) :
    MapsTo a (faceSet s) (faceSet t) := by
  intro y hy
  obtain ⟨u,_,hu⟩ := mem_iUnion₂.mp (h hy)
  obtain ⟨r,hr,_,hm⟩ := perturb hx pos (y-x)
    (fun i hi => by simp [hy.2.1 i hi,hx.2.1 i hi])
    (by simp [Finset.sum_sub_distrib,hy.2.2,hx.2.2])
  obtain ⟨_,_,hn⟩ := mem_iUnion₂.mp (h hm)
  have eq : a ((-r) • (y-x) + x) = (-r) • (a y - a x) + a x := by
    change a ((-r) • (y -ᵥ x) +ᵥ x) = (-r) • (a y -ᵥ a x) +ᵥ a x
    rw [a.map_vadd,map_smul,a.linear_apply_vsub]
  have zero (i) (hi : i ∉ t) : a y i = 0 := by
    have b := hn.1 i
    rw [eq,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,ht.2.1 i hi,smul_eq_mul] at b
    nlinarith [hu.1 i]
  refine ⟨hu.1,zero,?_⟩
  rw [Finset.sum_subset (show t ⊆ t ∪ u from Finset.subset_union_left) (fun i _ hi => zero i hi),
    ← hu.2.2]
  exact (Finset.sum_subset Finset.subset_union_right (fun i _ hi => hu.2.1 i hi)).symm

def coord (P : Tri X) (x : X) := (P.h.symm x).val

lemma coord_inj (P : Tri X) : Function.Injective (coord P) :=
  Subtype.val_injective.comp P.h.symm.injective

lemma hit (P : Tri X) {s} (hs : s ∈ P.K.faces) {x} (hx : x ∈ faceSet s) :
    ∃ u, coord P u = x :=
  ⟨P.h ⟨x,mem_iUnion₂.mpr ⟨s,hs,hx⟩⟩,by simp [coord]⟩

def linearOn (P : Tri X) (Q : Tri Y) (f : X ≃ₜ Y) : Prop :=
  ∀ s ∈ Q.K.faces, ∃ a : (Q.V → ℝ) →ᵃ[ℝ] (P.V → ℝ),
    ∀ y, coord Q y ∈ faceSet s → a (coord Q y) = coord P (f.symm y)

lemma refines {P : Tri X} {Q : Tri Y} {f : X ≃ₜ Y} (h : linearOn P Q f) :
    Refines P Q f := by
  intro s hs
  obtain ⟨a,ha⟩ := h s hs
  rcases s.eq_empty_or_nonempty with rfl|hn
  · exact ⟨_,P.K.empty,a,fun y hy => by simpa using hy.2.2⟩
  obtain ⟨x,hx,hp⟩ := bary hn
  obtain ⟨u,rfl⟩ := hit Q hs hx
  obtain ⟨t,ht,hu⟩ := mem_iUnion₂.mp (P.h.symm (f.symm u)).property
  have m : MapsTo a (faceSet s) (realization P.K) := by
    intro z hz
    obtain ⟨y,rfl⟩ := hit Q hs hz
    rw [ha y hz]
    exact (P.h.symm _).property
  have b : a (coord Q u) ∈ faceSet t := (ha u hx).symm ▸ (show coord P (f.symm u) ∈ faceSet t from hu)
  refine ⟨t,ht,a,fun y hy => ⟨?_,ha y hy⟩⟩
  change coord P (f.symm y) ∈ faceSet t
  exact (ha y hy) ▸ (carried hx hp a b m hy)

/-- A selected cell carries its whole closed coordinate simplex. -/
def region (P : Tri X) (B : Subcomplex X) := coord P '' B.carrier

lemma selected (P : Tri X) (B : Subcomplex X) (n) (j : Cell X n) :
    j ∈ B.cells n ↔ faceSet (P.cells n j).val ⊆ region P B := by
  let s := (P.cells n j).val
  obtain ⟨x,hx,hp⟩ := bary (s := s) (Finset.card_pos.mp
    (by rw [show s.card = n+1 from (P.cells n j).property.2]; omega))
  constructor
  · intro hj y hy
    have : CompactSpace X := by
      have := Links.compactRealization P.finite
      exact P.h.compactSpace
    have cl : IsClosed (region P B) :=
      ((P202.Topology.subcomplexClosed B).isCompact.image
        (continuous_subtype_val.comp P.h.symm.continuous)).isClosed
    apply closure_minimal (s := openSegment ℝ x y) _ cl
      (segment_subset_closure_openSegment (right_mem_segment ..))
    rintro _ ⟨a,b,ha,hb,e,rfl⟩
    have hz := convex_face s hx hy ha.le hb.le e
    obtain ⟨u,hu⟩ := hit P (P.cells n j).property.1 hz
    refine ⟨u,mem_iUnion₂.mpr ⟨n,⟨j,hj⟩,?_⟩,hu⟩
    rw [P.interiors]
    change coord P u ∈ faceSet s ∧ ∀ i ∈ s, 0 < coord P u i
    rw [hu]
    exact ⟨hz,fun i hi => add_pos_of_pos_of_nonneg (mul_pos ha (hp i hi)) (mul_nonneg hb.le (hy.1 i))⟩
  · intro h
    obtain ⟨u,hu,rfl⟩ := h hx
    apply cell_selected hu
    rw [P.interiors]
    exact ⟨hx,hp⟩

lemma in_region (P : Tri X) (B : Subcomplex X) (x : X) :
    coord P x ∈ region P B ↔ x ∈ B.carrier :=
  (coord_inj P).mem_set_image

abbrev part (P : Tri X) (B : Subcomplex X) := Triangulations.side P.K (region P B)

lemma in_part (P : Tri X) (B : Subcomplex X) (x : B) :
    coord P x.val ∈ realization (part P B) := by
  obtain ⟨n,j,hj⟩ := mem_iUnion₂.mp x.property
  rw [P.interiors] at hj
  exact mem_iUnion₂.mpr ⟨_,⟨(P.cells n j.val).property.1,(selected P B n j.val).mp j.property⟩,hj.1⟩

lemma part_homeo (P : Tri X) (B : Subcomplex X) :
    ∃ e : Triangulation (part P B) B, ∀ x : B, (e.symm x).val = coord P x.val := by
  have : CompactSpace X := by
    have := Links.compactRealization P.finite
    exact P.h.compactSpace
  have : CompactSpace B := isCompact_iff_compactSpace.mp (P202.Topology.subcomplexClosed B).isCompact
  let k : B → ↥(realization (part P B)) := fun x => ⟨_,in_part P B x⟩
  have bij : Function.Bijective k := by
    constructor
    · exact fun _ _ e => Subtype.ext (coord_inj P (congrArg (fun z : ↥(realization (part P B)) => z.val) e))
    · rintro ⟨z,hz⟩
      obtain ⟨s,hs,hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨u,hu,e⟩ := hs.2 hz
      exact ⟨⟨u,hu⟩,Subtype.ext e⟩
  have c : Continuous (Equiv.ofBijective k bij) :=
    ((continuous_subtype_val.comp P.h.symm.continuous).comp continuous_subtype_val).subtype_mk _
  exact ⟨c.homeoOfEquivCompactToT2.symm,fun _ => rfl⟩

def labels (P : Tri X) (B : Subcomplex X) (n : ℕ) :
    ↥(B.cells n) ≃ {s : Finset P.V // s ∈ (part P B).faces ∧ s.card = n+1} where
  toFun j := ⟨_,⟨(P.cells n j.val).property.1,(selected P B n _).mp j.property⟩,
    (P.cells n j.val).property.2⟩
  invFun s := ⟨(P.cells n).symm ⟨s.val,s.property.1.1,s.property.2⟩,
    (selected P B n _).mpr (by rw [Equiv.apply_symm_apply]; exact s.property.1.2)⟩
  left_inv j := Subtype.ext ((P.cells n).symm_apply_apply _)
  right_inv s := by
    apply Subtype.ext
    exact congrArg (fun z : {s : Finset P.V // s ∈ P.K.faces ∧ s.card = n+1} => z.val) ((P.cells n).apply_symm_apply ⟨s.val,s.property.1.1,s.property.2⟩)

def restrictTri (P : Tri X) (B : Subcomplex X) :
    let := subcomplexCWStructure B
    Tri B :=
  let := subcomplexCWStructure B
  { V := P.V
    K := part P B
    finite := P.finite.subset fun _ h => h.1
    h := (part_homeo P B).choose
    cells := labels P B
    interiors := by
      intro n j
      rw [subcomplexOpenCell,P.interiors]
      ext x
      simp only [mem_preimage,mem_ofPred_eq,(part_homeo P B).choose_spec]
      exact Iff.rfl }

lemma restrict_refines {P : Tri X} {Q : Tri Y} {f : X ≃ₜ Y} (h : linearOn P Q f)
    (A : Subcomplex X) (B : Subcomplex Y) (e : A ≃ₜ B)
    (he : ∀ x, (e x).val = f x.val) :
    let := subcomplexCWStructure A
    let := subcomplexCWStructure B
    Refines (restrictTri P A) (restrictTri Q B) e := by
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  apply refines
  intro s hs
  obtain ⟨a,ha⟩ := h s (show s ∈ (part Q B).faces from hs).1
  refine ⟨a,?_⟩
  intro y
  change ((part_homeo Q B).choose.symm y).val ∈ faceSet s →
    a ((part_homeo Q B).choose.symm y).val = ((part_homeo P A).choose.symm (e.symm y)).val
  rw [(part_homeo Q B).choose_spec,(part_homeo P A).choose_spec]
  have eq := he (e.symm y)
  rw [e.apply_symm_apply] at eq
  intro hy
  rw [ha y.val hy,eq,f.symm_apply_apply]

lemma component (f : X → Y) (hf : Continuous f) (y : Y) :
    ∃ A : Subcomplex X, A.carrier = f ⁻¹' connectedComponent y := by
  apply carrierOfCells _ (isClosed_connectedComponent.preimage hf)
  rintro n j ⟨x,hx,h⟩
  have hc := isPreconnected_iff_preconnectedSpace.mpr (openCellConnected (X := X) n j)
  change f x ∈ connectedComponent y at h
  rw [connectedComponent_eq h]
  exact fun z hz => (hc.image f hf.continuousOn).subset_connectedComponent
    (mem_image_of_mem f hx) (mem_image_of_mem f hz)

lemma refine_pair {P : Tri X} {Q : Tri Y} {f : X ≃ₜ Y} (h : linearOn P Q f)
    (A : Subcomplex X) : ∃ B : Subcomplex Y, A.carrier = f ⁻¹' B.carrier := by
  suffices ∃ B : Subcomplex Y, B.carrier = f.symm ⁻¹' A.carrier by
    obtain ⟨B,hB⟩ := this
    exact ⟨B,by rw [hB]; ext; simp⟩
  apply carrierOfCells _ ((P202.Topology.subcomplexClosed A).preimage f.symm.continuous)
  intro n j
  rw [Q.interiors]
  rintro ⟨x,⟨hx,pos⟩,hA⟩ y ⟨hy,_⟩
  obtain ⟨m,k,hk⟩ := mem_iUnion₂.mp (show f.symm x ∈ A.carrier from hA)
  rw [P.interiors] at hk
  obtain ⟨a,ha⟩ := h _ (Q.cells n j).property.1
  have map : MapsTo a (faceSet (Q.cells n j).val) (realization P.K) := by
    intro z hz
    obtain ⟨u,rfl⟩ := hit Q (Q.cells n j).property.1 hz
    rw [ha u hz]
    exact (P.h.symm _).property
  have b : a (coord Q x) ∈ faceSet (P.cells m k.val).val := by rw [ha x hx]; exact hk.1
  apply (in_region P A (f.symm y)).mp
  apply (selected P A m k.val).mp k.property
  rw [← ha y hy]
  exact carried (x := coord Q x) hx pos a b map hy

section Pieces
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  {T : Set (Finset E)}

def pieces (T : Set (Finset E)) : Set (Finset E) :=
  insert ∅ (⋃ s ∈ T, (s.powerset : Set (Finset E)))

lemma pieces_fin (hT : T.Finite) : (pieces T).Finite :=
  (hT.biUnion fun s _ => s.powerset.finite_toSet).insert _

def complexOf (hT : T.Finite) : Structures.Complex E where
  faces := pieces T
  empty := Or.inl rfl
  down := by
    rintro s t (rfl|h) hs
    · exact Or.inl (Finset.subset_empty.mp hs)
    obtain ⟨u,hu,ht⟩ := mem_iUnion₂.mp h
    exact Or.inr (mem_iUnion₂.mpr ⟨u,hu,Finset.mem_powerset.mpr
      (hs.trans (Finset.mem_powerset.mp ht))⟩)
  finiteStar _ := (pieces_fin hT).subset (fun _ h => h.1)

lemma containing {s} (hs : s ∈ pieces T) :
    s = ∅ ∨ ∃ t ∈ T, s ⊆ t := by
  rcases hs with h|h
  · exact Or.inl h
  obtain ⟨t,ht,hs⟩ := mem_iUnion₂.mp h
  exact Or.inr ⟨t,ht,Finset.mem_powerset.mp hs⟩

def weights (S : Finset E) : (E → ℝ) →ₗ[ℝ] E :=
  ∑ i ∈ S, (LinearMap.proj i).smulRight i

lemma weights_eq {S s : Finset E} (hs : s ⊆ S) {x} (hx : x ∈ faceSet s) :
    weights S x = ∑ i ∈ s, x i • i := by
  simp only [weights,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  exact (Finset.sum_subset hs (fun i _ hi => by rw [hx.2.1 i hi,zero_smul])).symm

lemma weights_image {S s : Finset E} (hs : s ⊆ S) :
    weights S '' faceSet s = convexHull ℝ (s : Set E) := by
  ext y
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,fun i _ => hx.1 i,hx.2.2,(weights_eq hs hx).symm⟩
  rintro ⟨w,hw,he,hv⟩
  let x := (s : Set E).indicator w
  have eq (i) (hi : i ∈ s) : x i = w i := indicator_of_mem hi _
  have hx : x ∈ faceSet s := by
    refine ⟨fun i => ?_,fun i hi => indicator_of_notMem hi _,(Finset.sum_congr rfl eq).trans he⟩
    by_cases hi : i ∈ s
    · rw [eq _ hi]; exact hw i hi
    · exact le_of_eq (indicator_of_notMem hi w).symm
  exact ⟨x,hx,(weights_eq hs hx).trans ((Finset.sum_congr rfl
    (fun i hi => by rw [eq i hi])).trans hv)⟩

lemma weights_inj {S s : Finset E} (hs : s ⊆ S)
    (ind : AffineIndependent ℝ (fun x : ↥s => x.val)) :
    InjOn (weights S) (faceSet s) := by
  intro x hx y hy e
  rw [weights_eq hs hx,weights_eq hs hy] at e
  ext i
  by_cases hi : i ∈ s
  · exact ind.eq_of_sum_eq_sum_subtype (hx.2.2.trans hy.2.2.symm) e i hi
  rw [hx.2.1 i hi,hy.2.1 i hi]

lemma parametrize (hT : T.Finite) (D : Set E)
    (ind : ∀ s ∈ T, AffineIndependent ℝ (fun x : ↥s => x.val))
    (cover : (⋃ s ∈ T, convexHull ℝ (s : Set E)) = D)
    (meet : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((s : Set E) ∩ (t : Set E))) :
    ∃ (S : Finset E) (e : Triangulation (complexOf hT) ↥D),
      (∀ s ∈ T, s ⊆ S) ∧ ∀ x, (e x).val = weights S x.val := by
  let S := (hT.biUnion fun t _ => t.finite_toSet).toFinset
  have sub (s) (hs : s ∈ T) : s ⊆ S :=
    fun i hi => (hT.biUnion fun t _ => t.finite_toSet).mem_toFinset.mpr (mem_iUnion₂.mpr ⟨s,hs,hi⟩)
  let K := complexOf hT
  have face (x : ↥(realization K)) : ∃ s ∈ T, x.val ∈ faceSet s := by
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp x.property
    rcases containing (T := T) hs with rfl|⟨t,ht,hst⟩
    · simpa using hx.2.2
    exact ⟨t,ht,face_mono hst hx⟩
  have mem (x : ↥(realization K)) : weights S x.val ∈ D := by
    obtain ⟨s,hs,hx⟩ := face x
    rw [← cover]
    exact mem_iUnion₂.mpr ⟨s,hs,weights_image (sub _ hs) ▸ mem_image_of_mem _ hx⟩
  let k : ↥(realization K) → ↥D := fun x => ⟨_,mem x⟩
  have bij : Function.Bijective k := by
    constructor
    · intro x y h
      have e : weights S x.val = weights S y.val := congrArg (fun z : ↥D => z.val) h
      obtain ⟨s,hs,hx⟩ := face x
      obtain ⟨t,ht,hy⟩ := face y
      have m : weights S x.val ∈ convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) := by
        rw [← weights_image (sub _ hs),← weights_image (sub _ ht)]
        exact ⟨⟨_,hx,rfl⟩,⟨_,hy,e.symm⟩⟩
      rw [meet _ hs _ ht,← Finset.coe_inter,← weights_image
        (Finset.inter_subset_left.trans (sub _ hs))] at m
      obtain ⟨z,hz,ez⟩ := m
      apply Subtype.ext
      exact (weights_inj (sub _ hs) (ind _ hs) hx (face_mono Finset.inter_subset_left hz)
        ez.symm).trans (weights_inj (sub _ ht) (ind _ ht)
          (face_mono Finset.inter_subset_right hz) hy (ez.trans e))
    · rintro ⟨z,hz⟩
      rw [← cover] at hz
      obtain ⟨s,hs,hz⟩ := mem_iUnion₂.mp hz
      rw [← weights_image (sub _ hs)] at hz
      obtain ⟨x,hx,rfl⟩ := hz
      have hh : s ∈ K.faces := Or.inr (mem_iUnion₂.mpr ⟨s,hs,Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩)
      exact ⟨⟨x,mem_iUnion₂.mpr ⟨s,hh,hx⟩⟩,rfl⟩
  have cw : Continuous (weights S) := by
    change Continuous (fun x => weights S x)
    simp only [weights,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    fun_prop
  have c : Continuous (Equiv.ofBijective k bij) :=
    (cw.comp continuous_subtype_val).subtype_mk _
  have := Links.compactRealization (K := K) (pieces_fin hT)
  exact ⟨S,c.homeoOfEquivCompactToT2,sub,fun _ => rfl⟩

end Pieces

/-- The affine pieces in the inverse PL chart give a single finite subdivision.
The forward chart is unnecessary for this construction. -/
lemma build (P : Tri X) (Q : Tri Y) (f : X ≃ₜ Y)
    (e : PLHomeomorphism P.K Q.K) (he : ∀ x : X, Q.h (e.val (P.h.symm x)) = f x) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CWStructure Z) (R : Tri Z) (g : Y ≃ₜ Z),
      linearOn P R (f.trans g) ∧ linearOn Q R g := by
  obtain ⟨T,ind,cover,loc,meet,aff⟩ := e.property.2
  have im : Subtype.val '' (univ : Set ↥(realization Q.K)) = realization Q.K := by simp
  rw [im] at cover loc
  have := Links.compactRealization Q.finite
  have fin : T.Finite := by
    let U := {s : ↥T | {x : ↥(realization Q.K) |
      x.val ∈ convexHull ℝ (s.val : Set (Q.V → ℝ))}.Nonempty}
    have hu : U.Finite := loc.finite_nonempty_of_compact
    apply ((hu.image Subtype.val).insert ∅).subset
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl|⟨z,hz⟩
    · exact Or.inl rfl
    have h : z ∈ convexHull ℝ (s : Set (Q.V → ℝ)) := subset_convexHull ℝ _ hz
    have hz' : z ∈ realization Q.K := by rw [← cover]; exact mem_iUnion₂.mpr ⟨s,hs,h⟩
    exact Or.inr ⟨⟨s,hs⟩,⟨⟨z,hz'⟩,h⟩,rfl⟩
  obtain ⟨S,b,sub,hb⟩ := parametrize fin _ ind cover meet
  let K := complexOf fin
  let Z := ↥(realization Q.K)
  obtain ⟨c,i,hi⟩ := realizeTri K (pieces_fin fin) b
  letI : CWStructure Z := c
  let R : Tri Z := ⟨_,K,pieces_fin fin,b,i,hi⟩
  have w (y : Z) : weights S (coord R y) = y.val := by
    change weights S (b.symm y).val = _
    rw [← hb,b.apply_symm_apply]
  refine ⟨Z,inferInstance,c,R,Q.h.symm,?_,?_⟩
  · intro s hs
    rcases containing (T := T) hs with rfl|⟨t,ht,hst⟩
    · exact ⟨(0 : (R.V → ℝ) →ₗ[ℝ] (P.V → ℝ)).toAffineMap,fun y hy => by simpa using hy.2.2⟩
    obtain ⟨a,ha⟩ := aff t ht
    refine ⟨a.comp (weights S).toAffineMap,?_⟩
    intro y hy
    change a (weights S (coord R y)) = coord P (f.symm (Q.h y))
    rw [w]
    have hy' : y.val ∈ convexHull ℝ (t : Set (Q.V → ℝ)) := by
      rw [← weights_image (sub _ ht)]
      exact ⟨_,face_mono hst hy,w y⟩
    have h := he (f.symm (Q.h y))
    rw [f.apply_symm_apply] at h
    have eq := Q.h.injective h
    exact (ha y trivial hy').trans (congrArg Subtype.val
      (e.val.symm_apply_eq.mpr eq.symm))
  · intro s _
    refine ⟨(weights S).toAffineMap,?_⟩
    intro y _
    change weights S (coord R y) = (Q.h.symm (Q.h y)).val
    rw [w,Q.h.symm_apply_apply]

end Common
open Common

theorem commonRefinement_exists : commonRefinement := by
  intro X Y _ _ _ _ P Q f hp A B _
  obtain ⟨e,he⟩ := hp
  obtain ⟨Z,_,_,R,g,hp,hq⟩ := build P Q f e he
  obtain ⟨D,hD⟩ := refine_pair hq B
  refine ⟨⟨Z,inferInstance,inferInstance,R,g,D,refines hp,refines hq,hD⟩,?_⟩
  intro y
  obtain ⟨C,hC⟩ := component f f.continuous y
  obtain ⟨F,hF⟩ := component (id : Y → Y) continuous_id y
  obtain ⟨H,hH⟩ := component g.symm g.symm.continuous y
  change F.carrier = connectedComponent y at hF
  let u : C ≃ₜ F := f.subtype (by intro x; change x ∈ C.carrier ↔ f x ∈ F.carrier; rw [hC,hF]; rfl)
  let v : F ≃ₜ H := g.subtype (by
    intro x
    change x ∈ F.carrier ↔ g x ∈ H.carrier
    rw [hF,hH,mem_preimage,g.symm_apply_apply])
  refine ⟨C,F,hF,by rw [hF,hC],?_⟩
  let := subcomplexCWStructure C
  let := subcomplexCWStructure F
  exact ⟨restrictTri P C,restrictTri Q F,u,fun _ => rfl,
    H,inferInstance,subcomplexCWStructure H,restrictTri R H,v,
    restrict_refines hp C H (u.trans v) (fun _ => rfl),
    restrict_refines hq F H v (fun _ => rfl)⟩

end IndexGeometry.TOP08.Subdivision
