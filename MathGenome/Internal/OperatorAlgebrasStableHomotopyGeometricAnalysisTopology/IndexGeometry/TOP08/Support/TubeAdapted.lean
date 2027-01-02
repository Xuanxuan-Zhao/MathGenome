import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeAdapted
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Subdivision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativeCore
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace IndexGeometry.TOP08.TubeAdapted
open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeSpec P202.Cellular
open Set Structures SimpleSpec Subdivision TubeAdaptedSpec
open scoped ContDiff

section Cut
variable {X : Type} [TopologicalSpace X] [CWStructure X]

/-- An open cell meeting both closed pieces meets the seam, hence
lies entirely in the seam. -/
theorem sideOfCut {U V : Set X} (hu : IsClosed U) (hv : IsClosed V)
    (cov : U ∪ V = univ) (A : Subcomplex X) (ha : A.carrier = U ∩ V) :
    ∃ B : Subcomplex X, B.carrier = U := by
  apply carrierOfCells U hu
  intro n j hj y hy
  by_contra h
  have yv : y ∈ V := (show y ∈ U ∪ V by rw [cov]; trivial).resolve_left h
  have pc := isPreconnected_iff_preconnectedSpace.mpr (openCellConnected (X := X) n j)
  obtain ⟨x,hx,hb⟩ := isPreconnected_closed_iff.mp pc U V hu hv
    (by rw [cov]; exact subset_univ _) hj ⟨y,hy,yv⟩
  rw [← ha] at hb
  obtain ⟨z,rfl⟩ := hx
  have hm := (DeckChains.cell_mem A j z).mpr hb
  have yin : y ∈ A.carrier := mem_iUnion₂.mpr ⟨n,⟨j,hm⟩,hy⟩
  rw [ha] at yin
  exact h yin.1

theorem wholeSubcomplex (P : Tri X) (D : Set X) (hd : IsClosed D)
    (L : Structures.Complex P.V)
    (hl : ∀ x : ↥(realization P.K), x.val ∈ realization L ↔ P.h x ∈ D) :
    ∃ A : Subcomplex X, A.carrier = D := by
  apply P.subcomplex D hd L hl D (Subset.refl D)
  have h : (Subtype.val ⁻¹' D : Set ↥D) = univ := eq_univ_of_forall fun x => x.property
  rw [h]
  exact isClopen_univ
end Cut

variable {M : Manifold} {m k : ℕ} {a : Fin m → Tube M (k+1) (k+1)}

lemma productSmooth_mono {V : Type} {K : Structures.Complex V} {h : Triangulation K M}
    {D D' : Set M} (p : ProductSmooth a h D) (sub : D' ⊆ D) :
    ProductSmooth a h D' :=
  fun s hs incl => p s hs fun y hy => sub (incl y hy)

set_option maxHeartbeats 1500000 in
theorem ofSeam [cm : CompactSpace M] (pieces : TubeSpec.pieces)
    (hk : 2 ≤ k) (dim : M.dim = 2*k+1)
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2))
    {W : Type} {K : Structures.Complex W} (h : Triangulation K M)
    (reg : Assembly.RegularTri M K h)
    (T : Structures.Complex W)
    (s : ∀ x : ↥(realization K), x.val ∈ realization T ↔ h x ∈ seam a)
    (prod : ProductSmooth a h (unionTubes a)) :
    Nonempty (Adapted a) := by
  obtain ⟨hu,hv,cov,cut,_,old,dis,_⟩ := pieces a (by omega) (by omega) inj
  obtain ⟨cw,idx,hi⟩ := realizeTri K reg.1 h
  letI := cw
  let R : Tri M := ⟨W,K,reg.1,h,idx,hi⟩
  obtain ⟨L,_,b⟩ := Admissibility.boundary_complex h
  obtain ⟨B,hB⟩ := wholeSubcomplex R (bd M)
    (M.model.isClosed_boundary (n := ∞) (by simp)) L b
  obtain ⟨S,hS⟩ := wholeSubcomplex R (seam a) (cut ▸ hu.inter hv) T s
  obtain ⟨U,hU⟩ := sideOfCut hu hv cov S (hS.trans cut.symm)
  obtain ⟨V,hV⟩ := sideOfCut hv hu ((union_comm _ _).trans cov) S
    (hS.trans (cut.symm.trans (inter_comm _ _)))
  let P : SmoothPair M (bd M) := ⟨cm,W,K,reg.1,h,reg.2,cw,idx,hi,B,hB⟩
  have ends : Ends M (bd M) := by
    refine ⟨Subset.rfl,?_⟩
    have e : (Subtype.val ⁻¹' bd M : Set ↥(bd M)) = univ :=
      eq_univ_of_forall fun x => x.property
    rw [e]
    exact isClopen_univ
  refine ⟨⟨P,R.finiteCells,U,S,V,hU,hS,hV,?_,?_,?_,?_,
    fun Q => independence ends Q P,prod,productSmooth_mono prod ?_⟩⟩
  · rw [hU,hV,cov]
  · rw [hU,hV,hS,cut]
  · change B.carrier ⊆ V.carrier
    rwa [hB,hV]
  · change Disjoint B.carrier U.carrier
    rwa [hB,hU]
  · rw [← cut]
    exact inter_subset_left

open SmoothManifolds.ModelData

/-- Local ambient extensions of the inverse attaching coordinates.
The index is locally fixed because the finite family is disjoint. -/
def InverseCoordinates (a : Fin m → Tube M (k+1) (k+1)) : Prop :=
  ∀ x ∈ unionTubes a, ∃ i : Fin m, ∃ d ∈ patches M.presentation.smoothStructure.val,
    x ∈ d.dom ∧ ∃ U : Set (Euclidean M.dim), IsOpen U ∧ d.coord x ∈ U ∧
    ∃ f : Euclidean M.dim → E (k+1) × E (k+1), ContDiffOn ℝ ∞ f U ∧
    Function.Injective (fderiv ℝ f (d.coord x)) ∧
    ∀ y ∈ unionTubes a, y ∈ d.dom → d.coord y ∈ U →
      ∃ p : Face (k+1) (k+1), attach (a i) p = y ∧ f (d.coord y) = (p.1.val,p.2.val)

theorem smoothInProduct {W : Type} {K : Structures.Complex W} {h : Triangulation K M}
    (reg : Assembly.RegularTri M K h) (inv : InverseCoordinates a) :
    ProductSmooth a h (unionTubes a) := by
  intro s hs incl x hx r
  obtain ⟨i,d,hd,xd,U,ou,xu,f,cf,inj,agree⟩ := inv _ (incl x hx)
  obtain ⟨T,ot,xt,g,cg,ig,eq⟩ := reg.2 s hs d hd x hx xd
  have ex : g (r x) = d.coord (h x) := (eq x hx xt).2
  have gx : g (r x) ∈ U := ex.symm ▸ xu
  refine ⟨i,T ∩ g ⁻¹' U,cg.continuousOn.isOpen_inter_preimage ot ou,⟨xt,gx⟩,f ∘ g,
    cf.comp (cg.mono inter_subset_left) (fun _ hy => hy.2),?_,?_⟩
  · rw [fderiv_comp _ ((cf.contDiffAt (ou.mem_nhds gx)).differentiableAt (by simp))
      ((cg.contDiffAt (ot.mem_nhds xt)).differentiableAt (by simp)),ex]
    exact fun _ hu _ hv e => ig hu hv (inj e)
  · intro y hy my
    obtain ⟨yd,ey⟩ := eq y hy my.1
    have gy : g (r y) ∈ U := my.2
    change g (r y) = _ at ey
    rw [Function.comp_apply,ey]
    exact agree _ (incl y hy) yd (ey ▸ gy)

theorem emptyFamily [cm : CompactSpace M] (pieces : TubeSpec.pieces)
    (hk : 2 ≤ k) (dim : M.dim = 2*k+1)
    (a : Fin 0 → Tube M (k+1) (k+1)) : Nonempty (Adapted a) := by
  obtain ⟨W,K,h,reg,_⟩ := Triangulations.compact M cm
  refine ofSeam pieces hk dim (fun z => Fin.elim0 z.1) h reg
    (Triangulations.side K ∅) ?_ (smoothInProduct reg ?_)
  · intro x
    constructor
    · intro hx
      obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
      exact False.elim (hs.2 hx)
    · rintro ⟨z,_⟩
      exact Fin.elim0 z.1
  · rintro _ ⟨z,_⟩
    exact Fin.elim0 z.1

open Triangulations Refinement PolyMetric Coverage
open scoped Topology
set_option maxHeartbeats 1400000

/-- Finish a partially parametrized double, retaining two prescribed
subpolyhedra simultaneously. Only a neighborhood of them is needed. -/
theorem twoMarks {D : Manifold} (hd : Closed D)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {N : Mesh G} {p : G → D} (adm : Admissible (Assembly.charts D) N p)
    {A B : Set G} (ra : Respects N A) (rb : Respects N B)
    (sub : A ∪ B ⊆ space N) (cp : IsCompact (A ∪ B))
    (near : p '' (A ∪ B) ⊆ interior (p '' space N)) :
    ∃ (W : Type) (K : Structures.Complex W) (h : Triangulation K D),
      Assembly.RegularTri D K h ∧
      ∀ C ∈ ({A,B} : Set (Set G)), ∃ L : Structures.Complex W, L.faces ⊆ K.faces ∧
        ∀ x : ↥(realization K), x.val ∈ realization L ↔ h x ∈ p '' C := by
  letI : CompactSpace D := hd.1
  have hc := cp.image_of_continuousOn
    ((continuousOn_iff_continuous_domRestrict.mpr adm.1.continuous).mono sub)
  obtain ⟨T,ct,pt,ti⟩ := exists_compact_between hc isOpen_interior near
  have st : Assembly.Stage (Assembly.charts D) (A ∪ B) p {A,B} T := by
    refine ⟨G,inferInstance,inferInstance,inferInstance,N,p,id,LinearMap.id,adm,ti,
      sub,fun _ _ => ⟨rfl,rfl⟩,?_⟩
    intro C hC
    rw [image_id]
    rcases hC with rfl | h
    · exact ra
    · rwa [show C = B from h]
  obtain ⟨E,ng,ns,fd,K,f,j,π,hf,sur,mj,ej,res⟩ :=
    Assembly.finish hd (finite_singleton B |>.insert A) ct st hc.isClosed pt
  obtain ⟨h,reg,eh⟩ := Assembly.triangulate hd hf sur
  refine ⟨E,K.toComplex,h,reg,fun C hC => ⟨Assembly.subcomplex K (j '' C),
    fun _ hs => hs.1,?_⟩⟩
  have sc : C ⊆ A ∪ B := by
    rcases hC with rfl | h'
    · exact subset_union_left
    · rw [show C = B from h']
      exact subset_union_right
  intro x
  rw [Assembly.mem_subcomplex (res C hC),eh]
  constructor
  · rintro ⟨z,hz,ez⟩
    exact ⟨z,hz,((ej z (sc hz)).2).symm.trans (congrArg f ez)⟩
  · rintro ⟨z,hz,ez⟩
    exact ⟨z,hz,injOn_iff_injective.mpr hf.1.injective (mj (sc hz))
      ((Assembly.eval_space K).subset ⟨_,x.property,rfl⟩) ((ej z (sc hz)).2.trans ez)⟩

/-- Restriction to a half of the double retains the second mark. -/
theorem fromDouble [CompactSpace M] (pieces : TubeSpec.pieces)
    (hk : 2 ≤ k) (dim : M.dim = 2*k+1)
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2))
    (inv : InverseCoordinates a)
    {D : Manifold} {j : M → D} (emb : Topology.IsEmbedding j)
    (charts : Triangulations.InverseCharts M D j)
    {Z : Set D} (cl : IsClosed Z) (cov : range j ∪ Z = univ)
    {W : Type} {K : Structures.Complex W} (h : Triangulation K D)
    (reg : Assembly.RegularTri D K h)
    (L T : Structures.Complex W) (sl : L.faces ⊆ K.faces)
    (first : ∀ x : ↥(realization K), x.val ∈ realization L ↔ h x ∈ range j ∩ Z)
    (second : ∀ x : ↥(realization K), x.val ∈ realization T ↔ h x ∈ j '' seam a) :
    Nonempty (Adapted a) := by
  let A := traceSide h j
  let B := Subtype.val '' (h ⁻¹' Z)
  have ca : IsClosed A := (isCompact_range
    (continuous_subtype_val.comp (h.symm.continuous.comp emb.continuous))).isClosed
  have cb : IsClosed B := by
    letI : CompactSpace ↥(realization K) := isCompact_iff_compactSpace.mp (Assembly.compact_real reg.1)
    exact ((cl.preimage h.continuous).isCompact.image
      continuous_subtype_val).isClosed
  have cover : realization K = A ∪ B := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset
      (range_subset_iff.mpr fun y => (h.symm (j y)).property)
      (image_subset_iff.mpr fun y _ => y.property))
    let y : ↥(realization K) := ⟨x,hx⟩
    exact (cov.symm.subset (mem_univ (h y))).elim
      (fun e => Or.inl ((trace_iff h j y).mpr e)) (fun e => Or.inr ⟨y,e,rfl⟩)
  have meet : A ∩ B = realization L := by
    apply Subset.antisymm
    · rintro _ ⟨ha,x,hx,rfl⟩
      exact (first x).mpr ⟨(trace_iff h j x).mp ha,hx⟩
    intro x hx
    let y : ↥(realization K) := ⟨x,real_mono sl hx⟩
    have e := (first y).mp hx
    exact ⟨(trace_iff h j y).mpr e.1,y,e.2,rfl⟩
  obtain ⟨g,eg⟩ := restrict_side h emb (side_real ca cb cover meet)
  have rg := regular_restriction g j h reg (fun _ hs => hs.1) eg charts
  refine ofSeam pieces hk dim inj g rg T ?_ (smoothInProduct rg inv)
  intro x
  have e := second (h.symm (j (g x)))
  rw [eg,h.apply_symm_apply,emb.injective.mem_set_image] at e
  exact e

/-- A disjoint closed partition of a triangulated subspace is simplicial
in the same coordinates, even if no component labels were specified. -/
lemma separatedPart {D : Manifold} {W : Type} {K : Structures.Complex W}
    (h : Triangulation K D) {S : Structures.Complex W} (hs : S.faces ⊆ K.faces)
    {A B : Set D} (ca : IsCompact A) (cb : IsCompact B) (dis : Disjoint A B)
    (mark : ∀ x : ↥(realization K), x.val ∈ realization S ↔ h x ∈ A ∪ B) :
    ∃ L : Structures.Complex W, L.faces ⊆ K.faces ∧
      ∀ x : ↥(realization K), x.val ∈ realization L ↔ h x ∈ A := by
  let c := fun y : D => (h.symm y).val
  have cc : Continuous c := continuous_subtype_val.comp h.symm.continuous
  have ci : Function.Injective c := Subtype.val_injective.comp h.symm.injective
  have cover : realization S = c '' A ∪ c '' B := by
    rw [← image_union]
    apply Subset.antisymm
    · intro z hz
      let x : ↥(realization K) := ⟨z,real_mono hs hz⟩
      exact ⟨h x,(mark x).mp hz,congrArg Subtype.val (h.symm_apply_apply x)⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact (mark (h.symm y)).mpr (by rwa [h.apply_symm_apply])
  have both : c '' A ∩ c '' B = realization (side S ∅) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x,hx,rfl⟩,y,hy,he⟩
      exact False.elim (disjoint_left.mp dis hx (ci he ▸ hy))
    · intro z hz
      obtain ⟨s,hs',hz⟩ := mem_iUnion₂.mp hz
      exact False.elim (hs'.2 hz)
  refine ⟨side S (c '' A),fun _ hq => hs hq.1,fun x => ?_⟩
  rw [side_real (ca.image cc).isClosed (cb.image cc).isClosed cover both]
  have e : c (h x) = x.val := congrArg Subtype.val (h.symm_apply_apply x)
  exact e ▸ (ci.mem_set_image (s := A) (a := h x))

/-- Apply the relative chart assembly to a single collar with possibly
disconnected base, parametrizing both the doubling locus and the tube seam. -/
theorem fromCollar [CompactSpace M] (pieces : TubeSpec.pieces)
    (hk : 2 ≤ k) (dim : M.dim = 2*k+1)
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2))
    (inv : InverseCoordinates a)
    {D : Manifold} (hd : Closed D) {j : M → D} (emb : Topology.IsEmbedding j)
    (charts : Triangulations.InverseCharts M D j)
    {Z : Set D} (cl : IsClosed Z) (cov : range j ∪ Z = univ)
    (meet : range j ∩ Z = j '' bd M)
    {B : Manifold} (hb : Closed B) (f : B × ℝ → D) (sg : Assembly.Signed B D f)
    (mark : range (fun y => f (y,0)) = (range j ∩ Z) ∪ j '' seam a) :
    Nonempty (Adapted a) := by
  obtain ⟨hu,hv,_,cut,_,_,dis,_⟩ := pieces a (by omega) (by omega) inj
  have ca := (isCompact_range emb.continuous).inter_right cl
  have cb : IsCompact (j '' seam a) := by
    rw [← cut]
    exact (hu.inter hv).isCompact.image emb.continuous
  have sep : Disjoint (range j ∩ Z) (j '' seam a) := by
    rw [meet,← cut]
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp dis hx (emb.injective he ▸ hy.1)
  obtain ⟨_,_,b,rb⟩ := Assembly.closed B hb
  obtain ⟨W,K,h,reg,_,_,C,S,sc,ck,e,_⟩ :=
    Restriction.triangulate_strip hb hd b rb f sg
  simp only [mark] at e
  obtain ⟨L,sl,first⟩ := separatedPart h (sc.trans ck) ca cb sep e
  obtain ⟨T,_,second⟩ := separatedPart h (sc.trans ck) cb ca sep.symm
    (fun x => (e x).trans (by rw [union_comm]))
  exact fromDouble pieces hk dim inj inv emb charts cl cov h reg L T sl first second


/-- Alternative to a global signed product chart. The local mesh can
use different parametrizations near the two disjoint compact sets. -/
theorem fromLocalMesh [CompactSpace M] (pieces : TubeSpec.pieces)
    (hk : 2 ≤ k) (dim : M.dim = 2*k+1)
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2))
    (inv : InverseCoordinates a)
    {D : Manifold} (hd : Closed D) {j : M → D} (emb : Topology.IsEmbedding j)
    (charts : Triangulations.InverseCharts M D j)
    {Z : Set D} (cl : IsClosed Z) (cov : range j ∪ Z = univ)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {N : Mesh G} {p : G → D} (adm : Admissible (Assembly.charts D) N p)
    {A B : Set G} (ra : Respects N A) (rb : Respects N B)
    (sub : A ∪ B ⊆ Refinement.space N) (cp : IsCompact (A ∪ B))
    (near : p '' (A ∪ B) ⊆ interior (p '' Refinement.space N))
    (first : p '' A = range j ∩ Z) (second : p '' B = j '' seam a) :
    Nonempty (Adapted a) := by
  obtain ⟨W,K,h,reg,marks⟩ := twoMarks hd adm ra rb sub cp near
  obtain ⟨L,sl,e⟩ := marks A (by simp)
  obtain ⟨T,_,q⟩ := marks B (by simp)
  rw [first] at e
  rw [second] at q
  exact fromDouble pieces hk dim inj inv emb charts cl cov h reg L T sl e q

end IndexGeometry.TOP08.TubeAdapted

namespace IndexGeometry.TOP08.TubeAdapted
open Set Filter Topology Subdivision CoreSpec IndexGeometry.GEO12
open scoped ContDiff Manifold InnerProductSpace
set_option maxHeartbeats 1600000
section Extension
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def timeSplit (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Reflection.Split (X × ℝ) := by
  let l := ContinuousLinearMap.snd ℝ X ℝ
  let B := l.smulRight ((0,1) : X × ℝ)
  let A := ContinuousLinearMap.id ℝ (X × ℝ) - B
  refine ⟨{x | 0 ≤ l x},{x | l x ≤ 0},isClosed_le continuous_const l.continuous,
    isClosed_le l.continuous continuous_const,uniqueDiffOn_convex
      (convex_halfSpace_ge l.isLinear 0) ?_,convex_halfSpace_le l.isLinear 0,?_,?_,A,B,
    sub_add_cancel _ _,?_,?_⟩
  · exact ⟨(0,1),mem_interior_iff_mem_nhds.mpr
      (l.continuous.continuousAt.preimage_mem_nhds (Ici_mem_nhds (by exact zero_lt_one)))⟩
  · exact ⟨(0,-1),mem_interior_iff_mem_nhds.mpr
      (l.continuous.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by exact neg_one_lt_zero)))⟩
  · exact eq_univ_of_forall fun x => le_total 0 (l x)
  · intro n x hx
    change x.2 ≤ 0 at hx
    change 0 ≤ x.2 - x.2 * 1 + Reflection.b n * (x.2 * 1)
    simpa using mul_nonneg_of_nonpos_of_nonpos
      (show Reflection.b n ≤ 0 by unfold Reflection.b; simp) hx
  · intro n x hx hy
    have z : l x = 0 := le_antisymm hy hx
    simp [A,B,z]

variable [FiniteDimensional ℝ X] [CompleteSpace Y] {k : ℕ}
abbrev cylinder (X : Type) (k : ℕ) : Set (X × E (k+1)) := {z | ‖z.2‖ ≤ 1}

lemma extendDisk {p : X × E (k+1)} (hp : p ∈ cylinder X k)
    {f : X × E (k+1) → Y}
    (hf : ∀ᶠ z in 𝓝 p, z ∈ cylinder X k → ContDiffAt ℝ ∞ f z) :
    ∃ g : X × E (k+1) → Y, (∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ g z) ∧
      g =ᶠ[𝓝[cylinder X k] p] f := by
  rcases (show ‖p.2‖ ≤ 1 from hp).lt_or_eq with h|h
  · refine ⟨f,?_,EventuallyEq.rfl⟩
    filter_upwards [hf, (continuous_snd.norm.continuousAt (x := p)).eventually
      (gt_mem_nhds h)] with y hy ey
    exact hy (le_of_lt ey)
  have nz : p.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  let D := timeSplit (X × E (k+1))
  let F := fun z : (X × E (k+1)) × ℝ => (z.1.1,(1-z.2) • RelativeCore.unitVec z.1.2)
  have cf (z : (X × E (k+1)) × ℝ) (hn : z.1.2 ≠ 0) : ContDiffAt ℝ ∞ F z :=
    (contDiffAt_fst.comp z contDiffAt_fst).prodMk
      ((contDiffAt_const.sub contDiffAt_snd).smul
        ((RelativeCore.unitVec_smooth hn).comp (f := Prod.snd ∘ Prod.fst) z (contDiffAt_snd.comp z contDiffAt_fst)))
  have ep : F (p,0) = p := by simp [F,RelativeCore.unitVec,h]
  have tend : Tendsto F (𝓝 (p,0)) (𝓝 p) := by
    have t : Tendsto F (𝓝 (p,0)) (𝓝 (F (p,0))) := (cf (p,0) nz).continuousAt
    rwa [ep] at t
  have good : ∀ᶠ z in 𝓝[D.U] (p,0), ContDiffWithinAt ℝ ∞ (f ∘ F) D.U z := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [tend.eventually hf, (continuous_snd.comp continuous_fst).continuousAt.eventually
      (eventually_ne_nhds nz), continuous_snd.continuousAt.eventually (gt_mem_nhds zero_lt_one)]
      with z hz hn ht
    intro hz'
    change 0 ≤ z.2 at hz'
    change z.2 < 1 at ht
    change z.1.2 ≠ 0 at hn
    have m : F z ∈ cylinder X k := by
      change ‖(1-z.2) • RelativeCore.unitVec z.1.2‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht)]
      simp [RelativeCore.unitVec,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn),hz']
    exact ((hz m).comp z (cf z hn)).contDiffWithinAt
  obtain ⟨q,cq,sq,eq⟩ := Reflection.localize good
  have gq : Reflection.Good D q := ⟨cq,sq⟩
  let L := fun z : X × E (k+1) => (z,1 - ‖z.2‖)
  have cl (z : X × E (k+1)) (hn : z.2 ≠ 0) : ContDiffAt ℝ ∞ L z :=
    contDiffAt_id.prodMk (contDiffAt_const.sub (contDiffAt_snd.norm ℝ hn))
  have el : L p = (p,0) := by simp [L,h]
  have tl : Tendsto L (𝓝 p) (𝓝 (p,0)) := el ▸ (cl p nz).continuousAt
  have sm : ContDiff ℝ ∞ (Reflection.extend D 0 q) :=
    contDiff_infty.mpr fun n => Reflection.smooth n gq 0
  refine ⟨Reflection.extend D 0 q ∘ L,?_,?_⟩
  · filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds nz)] with z hz
    exact sm.contDiffAt.comp z (cl z hz)
  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [tl.eventually eq,continuous_snd.continuousAt.eventually (eventually_ne_nhds nz)]
      with z he hn
    intro hz
    have mu : L z ∈ D.U := sub_nonneg.mpr hz
    have e : F (L z) = z := by
      simp [L,F,RelativeCore.unitVec,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
    exact (Reflection.upper D 0 q mu).trans (he.trans (congrArg f e))
end Extension
section Inverse
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

lemma smoothInverse {f : X → Y} {x : X} {y : Y}
    (sm : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z)
    (val : f x = y) (bij : Function.Bijective (fderiv ℝ f x)) :
    ∃ g : Y → X, (∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ g z) ∧
      Function.Injective (fderiv ℝ g y) ∧
      (∀ᶠ z in 𝓝 x, g (f z) = z) ∧ ∀ᶠ z in 𝓝 y, f (g z) = z := by
  let e := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap bij).toContinuousLinearEquiv
  have cf := sm.self_of_nhds
  have df : HasFDerivAt f (e : X →L[ℝ] Y) x :=
    (cf.differentiableAt (by simp)).hasFDerivAt
  let h := cf.toOpenPartialHomeomorph f df (by simp)
  have sx : x ∈ h.source := cf.mem_toOpenPartialHomeomorph_source df (by simp)
  have ty : y ∈ h.target := val ▸ h.map_source sx
  have ey : h.symm y = x := by rw [← val]; exact h.left_inv sx
  have inv : (fderiv ℝ f x).IsInvertible := ⟨e,rfl⟩
  have near := (cf.continuousAt_fderiv (by simp)).eventually inv.eventually_nhds
  have t : Tendsto h.symm (𝓝 y) (𝓝 x) := by rw [← ey]; exact h.symm.continuousAt ty
  have suc : ∀ᶠ w in 𝓝 y, ContDiffAt ℝ ∞ h.symm w := by
    filter_upwards [h.open_target.mem_nhds ty,t.eventually sm,t.eventually near] with w hw cw iw
    obtain ⟨l,hl⟩ := iw
    apply h.contDiffAt_symm (f₀' := l) hw _ cw
    rw [hl]
    exact (cw.differentiableAt (by simp)).hasFDerivAt
  refine ⟨h.symm,suc,?_,h.eventually_left_inverse sx,h.eventually_right_inverse ty⟩
  rw [(h.hasFDerivAt_symm (f' := e) ty (by rw [ey]; exact df)).fderiv]
  exact e.symm.injective

lemma sliceInverse {f : X → ℝ × Y} {x : X} {y : Y}
    (sm : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z)
    (val : f x = (1,y)) (bij : Function.Bijective (fderiv ℝ f x)) :
    ∃ g : Y → X, (∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ g z) ∧
      Function.Injective (fderiv ℝ g y) ∧
      ∀ᶠ z in 𝓝 x, ∀ w, f z = (1,w) → g w = z := by
  obtain ⟨q,suc,iq,left,_⟩ := smoothInverse sm val bij
  let i := fun w : Y => ((1:ℝ),w)
  have ci : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  refine ⟨q ∘ i,?_,?_,?_⟩
  · filter_upwards [(ci.continuous.continuousAt (x := y)).eventually suc] with z hz
    exact hz.comp z ci.contDiffAt
  · have di := (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
    have dh := (suc.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [show fderiv ℝ (q ∘ i) y = _ from (dh.comp y di).fderiv]
    intro a b he
    exact congrArg Prod.snd (iq he)
  · filter_upwards [left] with z hz w hw
    exact (congrArg q hw.symm).trans hz
end Inverse
open RelativeCore (unitVec unitVec_smooth unitVec_deriv)
open Metric
variable {k m : ℕ}
abbrev PairSpace (k : ℕ) := E (k+1) × E (k+1)
def normFirst (z : PairSpace k) : PairSpace k := (unitVec z.1,z.2)
def includeFace (p : Face (k+1) (k+1)) : PairSpace k := (p.1.val,p.2.val)

lemma face_ne (p : Face (k+1) (k+1)) : (includeFace p).1 ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp p.1.property).trans_ne one_ne_zero)

lemma normFirst_eq (p : Face (k+1) (k+1)) : normFirst (includeFace p) = includeFace p := by
  simp [normFirst,includeFace,unitVec,mem_sphere_zero_iff_norm.mp p.1.property]

lemma normFirst_smooth {z : PairSpace k} (hn : z.1 ≠ 0) :
    ContDiffAt ℝ ∞ normFirst z :=
  ((unitVec_smooth hn).comp (f := Prod.fst) z contDiffAt_fst).prodMk contDiffAt_snd

lemma normFirst_tangent (p : Face (k+1) (k+1)) (u v : E (k+1))
    (hu : inner ℝ p.1.val u = 0) :
    fderiv ℝ normFirst (includeFace p) (u,v) = (u,v) := by
  have d := (unitVec_smooth (face_ne p)).differentiableAt (by simp)
  change fderiv ℝ (fun z : PairSpace k => ((unitVec ∘ Prod.fst) z,Prod.snd z)) _ _ = _
  rw [(d.comp (includeFace p) differentiableAt_fst).fderiv_prodMk differentiableAt_snd,
    fderiv_comp _ d differentiableAt_fst,fderiv_fst,fderiv_snd]
  exact Prod.ext (unitVec_deriv p.1 u hu) rfl

lemma cylinder_unique : UniqueDiffOn ℝ (cylinder (E (k+1)) k) := by
  have eq : cylinder (E (k+1)) k = univ ×ˢ closedBall (0 : E (k+1)) 1 := by
    ext z; simp [cylinder,mem_closedBall]
  rw [eq]
  apply uniqueDiffOn_convex (convex_univ.prod (convex_closedBall _ _))
  rw [interior_prod_eq,interior_univ,interior_closedBall _ one_ne_zero]
  exact ⟨(0,0),trivial,mem_ball_self zero_lt_one⟩

lemma augmentBijective {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (dim : Module.finrank ℝ Y = 2*k+1)
    {p : Face (k+1) (k+1)} {g : PairSpace k → Y}
    (dg : DifferentiableAt ℝ g (includeFace p))
    (ker : ∀ u v, inner ℝ p.1.val u = 0 → fderiv ℝ g (includeFace p) (u,v) = 0 →
      u = 0 ∧ v = 0) :
    Function.Bijective (fderiv ℝ (fun z : PairSpace k => (‖z.1‖^2,g z)) (includeFace p)) := by
  have dims : Module.finrank ℝ (PairSpace k) = Module.finrank ℝ (ℝ × Y) := by
    simp [PairSpace,E,Module.finrank_prod,dim]; omega
  refine (show ∀ f : PairSpace k →L[ℝ] ℝ × Y, Function.Injective f → Function.Bijective f
    from fun f hi => ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp hi⟩) _ ?_
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ he
  have dh := (hasStrictFDerivAt_norm_sq (includeFace p).1).hasFDerivAt.comp
    (includeFace p) (hasFDerivAt_fst (𝕜 := ℝ) (p := includeFace p))
  simp only [Function.comp_def] at dh
  rw [(dh.prodMk dg.hasFDerivAt).fderiv] at he
  have e : (2:ℕ) • inner ℝ p.1.val u = 0 := congrArg Prod.fst he
  rw [two_smul] at e
  have eq := ker u v (by linarith) (congrArg Prod.snd he)
  exact Prod.ext eq.1 eq.2

lemma include_mem (p : Face (k+1) (k+1)) : includeFace p ∈ cylinder (E (k+1)) k := by
  change ‖p.2.val‖ ≤ 1
  simpa only [mem_closedBall,dist_zero_right] using p.2.property

lemma faceInverse {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (dim : Module.finrank ℝ Y = 2*k+1)
    (p : Face (k+1) (k+1)) (f : PairSpace k → Y)
    (cf : ∀ᶠ z in 𝓝 (includeFace p), ∀ q, z = includeFace q → ContDiffAt ℝ ∞ f z)
    (ker : ∀ u v, inner ℝ p.1.val u = 0 → fderiv ℝ f (includeFace p) (u,v) = 0 →
      u = 0 ∧ v = 0) :
    ∃ g : Y → PairSpace k, (∀ᶠ z in 𝓝 (f (includeFace p)), ContDiffAt ℝ ∞ g z) ∧
      Function.Injective (fderiv ℝ g (f (includeFace p))) ∧
      ∀ᶠ q in 𝓝 p, g (f (includeFace q)) = includeFace q := by
  have nt := normFirst_smooth (face_ne p)
  have t : Tendsto normFirst (𝓝 (includeFace p)) (𝓝 (includeFace p)) := by
    have h := nt.continuousAt.tendsto
    rwa [normFirst_eq] at h
  have sm : ∀ᶠ z in 𝓝 (includeFace p), z ∈ cylinder (E (k+1)) k →
      ContDiffAt ℝ ∞ (f ∘ normFirst) z := by
    filter_upwards [t.eventually cf,continuous_fst.continuousAt.eventually
      (eventually_ne_nhds (face_ne p))] with z hz hn
    intro h
    change z.1 ≠ 0 at hn
    have u : unitVec z.1 ∈ sphere (0 : E (k+1)) 1 := mem_sphere_zero_iff_norm.mpr
      (by simp [unitVec,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)])
    have v : z.2 ∈ closedBall (0 : E (k+1)) 1 := by
      simpa using (show ‖z.2‖ ≤ 1 from h)
    exact (hz (⟨_,u⟩,⟨_,v⟩) rfl).comp z (normFirst_smooth hn)
  obtain ⟨q,cq,eq⟩ := extendDisk (include_mem p) sm
  have dq := cq.self_of_nhds.differentiableAt (by simp)
  have df := (cf.self_of_nhds p rfl).differentiableAt (by simp)
  have dn := nt.differentiableAt (by simp)
  have dfn : DifferentiableAt ℝ f (normFirst (includeFace p)) := by rwa [normFirst_eq]
  have du := cylinder_unique (includeFace p) (include_mem p)
  have de := eq.fderivWithin_eq_of_mem (𝕜 := ℝ) (include_mem p)
  rw [dq.fderivWithin du,(dfn.comp _ dn).fderivWithin du,
    fderiv_comp _ dfn dn,normFirst_eq] at de
  have bij := augmentBijective dim dq (fun u v hu hv =>
    ker u v hu (by rwa [de,ContinuousLinearMap.comp_apply,normFirst_tangent p u v hu] at hv))
  have val : (‖(includeFace p).1‖ ^ 2,q (includeFace p)) = ((1:ℝ),f (includeFace p)) := by
    rw [eq.self_of_nhdsWithin (include_mem p),Function.comp_apply,normFirst_eq]
    simp [includeFace,mem_sphere_zero_iff_norm.mp p.1.property]
  obtain ⟨g,cg,ig,eg⟩ := sliceInverse (f := fun z : PairSpace k => (‖z.1‖^2,q z))
    (by filter_upwards [cq] with z hz; exact (contDiffAt_fst.norm_sq ℝ).prodMk hz) val bij
  refine ⟨g,cg,ig,?_⟩
  have ci : Continuous (includeFace (k := k)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  filter_upwards [ci.continuousAt.eventually eg,
    ci.continuousAt.eventually (eventually_nhdsWithin_iff.mp eq)] with w hw ew
  apply hw
  rw [ew (include_mem w),Function.comp_apply,normFirst_eq]
  simp [includeFace,mem_sphere_zero_iff_norm.mp w.1.property]

open SmoothManifolds.ModelData Structures TubeSpec TOP05.Collars
variable {M : Manifold}

lemma chartInverse (a : Tube M (k+1) (k+1)) (dim : M.dim = 2*k+1)
    (p : Face (k+1) (k+1)) :
    let e := extChartAt M.model (attach a p)
    ∃ g : Euclidean M.dim → PairSpace k,
      (∀ᶠ z in 𝓝 (e (attach a p)), ContDiffAt ℝ ∞ g z) ∧
      Function.Injective (fderiv ℝ g (e (attach a p))) ∧
      ∀ᶠ q in 𝓝 p, g (e (attach a q)) = includeFace q := by
  intro e
  have d : Module.finrank ℝ (Euclidean M.dim) = 2*k+1 := by simpa [Euclidean] using dim
  apply faceInverse d p (e ∘ a.ext)
  · have c : ContinuousAt a.ext (includeFace p) := (a.regular p).continuousAt
    filter_upwards [c.preimage_mem_nhds (extChartAt_source_mem_nhds
      (I := M.model) (attach a p))] with z hz
    intro q he
    subst z
    exact ((contMDiffAt_extChartAt' (I := M.model) (x := attach a p)
      (by simpa only [mem_preimage,extChartAt_source] using hz : a.ext (includeFace q) ∈ (chartAt (CSpace M)
        (attach a p)).source)).comp _ (a.regular q)).contDiffAt
  · intro u v hu h
    have df := (a.regular p).mdifferentiableAt (by simp)
    have de : MDifferentiableAt M.model 𝓘(ℝ,Euclidean M.dim) e (a.ext (includeFace p)) :=
      mdifferentiableAt_extChartAt (mem_chart_source (CSpace M) (attach a p))
    have eq := mfderiv_comp (includeFace p) de df
    rw [mfderiv_eq_fderiv] at eq
    have ee : mfderiv M.model 𝓘(ℝ,Euclidean M.dim) e (a.ext (includeFace p)) =
        ContinuousLinearMap.id ℝ (Euclidean M.dim) := mfderiv_extChartAt_self
    rw [ee] at eq
    exact a.immersion p u v hu ((DFunLike.congr_fun eq.symm (u,v)).trans h)

theorem inverseCoordinates (a : Fin m → Tube M (k+1) (k+1)) (dim : M.dim = 2*k+1)
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2)) :
    InverseCoordinates a := by
  let j := fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2
  have cj : Continuous j :=
    continuous_prod_of_discrete_left.mpr fun i => (a i).embedded.continuous
  have emb := (cj.isClosedEmbedding inj).isEmbedding
  rintro _ ⟨⟨i,p⟩,rfl⟩
  let x := attach (a i) p
  let e := extChartAt M.model x
  have hx : x ∈ e.source := mem_extChartAt_source x
  obtain ⟨g,cg,ig,hg⟩ := chartInverse (a i) dim p
  have ne : ∀ᶠ z in 𝓝 (i,p), ∃ q, attach (a i) q = j z ∧
      g (e (j z)) = includeFace q := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({i} : Set (Fin m))).mem_nhds (mem_singleton i)),
      continuous_snd.continuousAt.eventually hg] with z hzi hz
    have eq : j z = attach (a i) z.2 := by
      change attach (a z.1) z.2 = _
      rw [show z.1 = i from hzi]
    exact ⟨z.2,eq.symm,by rw [eq]; exact hz⟩
  rw [emb.isInducing.nhds_eq_comap] at ne
  obtain ⟨V,hv,sv⟩ := mem_comap.mp ne
  have tv : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have h := (continuousAt_extChartAt_symm (I := M.model) x).tendsto
    rwa [show (extChartAt M.model x).symm (extChartAt M.model x x) = x from e.left_inv hx] at h
  obtain ⟨U,su,ou,xu⟩ := _root_.mem_nhds_iff.mp (inter_mem cg (tv hv))
  have patch : Patch.mk e.source (⇑e) ∈ patches M.presentation.smoothStructure.val := by
    refine ⟨chartAt (CSpace M) x,M.compatible (chart_mem_atlas _ _),?_⟩
    dsimp only [e]
    rw [extChartAt_source,show ⇑(extChartAt M.model x) = _ from funext (ext_value x)]
  refine ⟨i,_,patch,hx,U,ou,xu,g,fun y hy => (show ContDiffAt ℝ ∞ g y from (su hy).1).contDiffWithinAt,ig,?_⟩
  rintro _ ⟨z,rfl⟩ hz hu
  have h : e.symm (e (j z)) ∈ V := (su hu).2
  rw [e.left_inv hz] at h
  exact sv (show z ∈ j ⁻¹' V from h)

open Triangulations NormalMapSpec
lemma inverseChartsOfEmbedding {D : Manifold} {j : M → D} (dim : D.dim = M.dim)
    (hj : Embedding M D j) : InverseCharts M D j := by
  apply Restriction.inverse_charts dim hj
  intro x
  let c := extChartAt M.model x
  let e := extChartAt D.model (j x)
  let b := chartAt (CSpace D) (j x)
  have h : ∀ᶠ z in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ,Euclidean D.dim) ∞ (e ∘ j) z := by
    filter_upwards [hj.2.continuous.continuousAt.preimage_mem_nhds
      (b.open_source.mem_nhds (mem_chart_source _ _))] with z hz
    exact (contMDiffAt_extChartAt' (I := D.model) (show j z ∈ b.source from hz)).comp z
      (hj.1.1 z)
  obtain ⟨U,ou,mu,p,cp,ep⟩ := ambientChange h
  have sm : ∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ p z := by
    filter_upwards [ou.mem_nhds mu] with z hz
    exact cp.contDiffAt (ou.mem_nhds hz)
  have dp := sm.self_of_nhds.differentiableAt (by simp)
  have eq : p ∘ c =ᶠ[𝓝 x] e ∘ j := ep
  have de := eq.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,Euclidean D.dim))
  have dc : MDifferentiableAt M.model 𝓘(ℝ,Euclidean M.dim) c x :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have db : MDifferentiableAt D.model 𝓘(ℝ,Euclidean D.dim) e (j x) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  rw [mfderiv_comp x dp.mdifferentiableAt dc,
    mfderiv_comp x db ((hj.1.1 x).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    show mfderiv M.model 𝓘(ℝ,Euclidean M.dim) c x = _ from
      mfderiv_extChartAt_self (I := M.model) (x := x),
    show mfderiv D.model 𝓘(ℝ,Euclidean D.dim) e (j x) = _ from
      mfderiv_extChartAt_self (I := D.model) (x := j x)] at de
  have ip : Function.Injective (fderiv ℝ p (c x)) := by
    intro u v he
    apply hj.1.2 x
    exact (DFunLike.congr_fun de.symm u).trans (he.trans (DFunLike.congr_fun de v))
  have fd : Module.finrank ℝ (Euclidean M.dim) = Module.finrank ℝ (Euclidean D.dim) :=
    by rw [dim]
  obtain ⟨q,cq,_,lq,_⟩ := smoothInverse sm (show p (c x) = e (j x) from ep.self_of_nhds)
    ⟨ip,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank fd).mp ip⟩
  obtain ⟨V,hv,ov,yv⟩ := _root_.mem_nhds_iff.mp cq
  have eb : ⇑e = coords b := funext (ext_value (j x))
  refine ⟨b,chart_mem_atlas _ _,mem_chart_source _ _,?_⟩
  rw [← eb]
  refine ⟨V,ov,yv,q,fun y hy => (show ContDiffAt ℝ ∞ q y from hv hy).contDiffWithinAt,?_⟩
  filter_upwards [dc.continuousAt.eventually lq,ep] with y hy he
  exact (congrArg q he.symm).trans hy

/-- The old boundary is realized as the middle level of a signed collar
on a closed double with smooth local inverses for the original half. -/
theorem markedDouble (M : Manifold) [CompactSpace M] (dim : M.dim = 2*k+1) :
    ∃ (D : Manifold) (j : M → D) (Z : Set D), Closed D ∧ D.dim = M.dim ∧
      Embedding M D j ∧ InverseCharts M D j ∧ IsClosed Z ∧ range j ∪ Z = univ ∧
      range j ∩ Z = j '' bd M ∧
      ∃ (B : Manifold) (f : B × ℝ → D), Closed B ∧ B.dim = 2*k ∧ Assembly.Signed B D f ∧
        range (fun y => f (y,0)) = j '' bd M := by
  obtain ⟨B,hb,a,sur⟩ := BoundaryPresentation.face_exists M dim
  obtain ⟨c⟩ := TOP05.Collars.collars M
  obtain ⟨D,i,j,hd,dd,ei,ej,cov,meet,f,_,pos,_,_,_,sg⟩ :=
    Assembly.signed_double M hb a sur c
  refine ⟨D,j,range i,hd,dd,ej,inverseChartsOfEmbedding dd ej,
    (isCompact_range ei.2.continuous).isClosed,(union_comm _ _).trans cov,?_,B,f,hb,by have := a.dim; omega,sg,?_⟩
  · unfold bd
    rw [Assembly.boundary_eq]
    apply Subset.antisymm
    · rintro _ ⟨⟨x,rfl⟩,y,hy⟩
      obtain ⟨z,_,hz⟩ := (meet y x).mp hy
      exact ⟨x,hz ▸ (a.incl z).property,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,hz⟩ := sur ⟨x,hx⟩
      exact ⟨mem_range_self _,x,(meet x x).mpr
        ⟨z,congrArg Subtype.val hz,congrArg Subtype.val hz⟩⟩
  · have eq (z : B) : f (z,0) = j (a.incl z).val :=
      (pos z SmoothManifolds.CollarData.timeZero).trans (congrArg j (c.zero_section _))
    unfold bd
    rw [Assembly.boundary_eq]
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      exact ⟨_,(a.incl z).property,(eq z).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,hz⟩ := sur ⟨x,hx⟩
      exact ⟨z,(eq z).trans (congrArg j (congrArg Subtype.val hz))⟩

/-- Push an attaching map into the closed double. -/
def pushedTube {D : Manifold} (hd : Closed D) {j : M → D} (hj : Embedding M D j)
    (a : Tube M (k+1) (k+1)) : Tube D (k+1) (k+1) where
  ext := j ∘ a.ext
  regular p := (hj.1.1 _).comp _ (a.regular p)
  embedded := hj.2.comp a.embedded
  inside p := by
    have h := D.model.interior_union_boundary_eq_univ (M := D)
    rw [hd.2,union_empty] at h
    rw [h]
    trivial
  immersion p u v hu hv := by
    have eq := mfderiv_comp (includeFace p) ((hj.1.1 _).mdifferentiableAt (by simp))
      ((a.regular p).mdifferentiableAt (by simp))
    apply a.immersion p u v hu
    apply hj.1.2 (attach a p)
    exact ((DFunLike.congr_fun eq.symm (u,v)).trans hv).trans
      (map_zero (mfderiv M.model D.model j (attach a p))).symm

/-- Extend both inverse coordinate functions off the closed tube, without
choosing a single ambient chart for its image. -/
theorem globalCoordinates [CompactSpace M] (dim : M.dim = 2*k+1)
    (a : Tube M (k+1) (k+1)) :
    ∃ F : M → PairSpace k, ContMDiff M.model 𝓘(ℝ,PairSpace k) ∞ F ∧
      ∀ p, F (attach a p) = includeFace p := by
  let t := fun y : M => {v : PairSpace k | ∀ p, attach a p = y → v = includeFace p}
  have cv : ∀ y, Convex ℝ (t y) := by
    intro y u hu v hv r s hr hs h p hp
    rw [hu p hp,hv p hp,← add_smul,h,one_smul]
  have loc : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ g : M → PairSpace k,
      ContMDiffOn M.model 𝓘(ℝ,PairSpace k) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    intro x
    by_cases hx : x ∈ range (attach a)
    · obtain ⟨p,rfl⟩ := hx
      let x := attach a p
      let e := extChartAt M.model x
      obtain ⟨g,cg,_,hg⟩ := chartInverse a dim p
      have emb : Topology.IsEmbedding (attach a) := a.embedded
      rw [emb.isInducing.nhds_eq_comap] at hg
      obtain ⟨V,hv,sv⟩ := mem_comap.mp hg
      have ce : ContinuousAt e x := continuousAt_extChartAt x
      refine ⟨V ∩ (chartAt (CSpace M) x).source ∩ {y | ContDiffAt ℝ ∞ g (e y)},
        inter_mem (inter_mem hv ((chartAt (CSpace M) x).open_source.mem_nhds (mem_chart_source _ _))) (ce.eventually cg),g ∘ e,?_,?_⟩
      · intro y hy
        have sm : ContDiffAt ℝ ∞ g (e y) := hy.2
        exact (sm.contMDiffAt.comp y (contMDiffAt_extChartAt' (I := M.model)
          (show y ∈ (chartAt (CSpace M) x).source from hy.1.2))).contMDiffWithinAt
      · rintro _ hy q rfl
        exact sv (show q ∈ attach a ⁻¹' V from hy.1.1)
    · have cl : IsClosed (range (attach a)) := (isCompact_range a.embedded.continuous).isClosed
      exact ⟨_,cl.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,
        fun y hy p hp => (hy ⟨p,hp⟩).elim⟩
  obtain ⟨F,hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local M.model cv loc
  exact ⟨F,F.contMDiff,fun p => hF _ p rfl⟩

def coordinateDerivative (F : M → PairSpace k) (x : M) :
    Euclidean M.dim →L[ℝ] PairSpace k :=
  mfderiv M.model 𝓘(ℝ,PairSpace k) F x

/-- Recover the tangent coordinates also at the rim. Equality on the
normalized closed cylinder suffices by uniqueness of the derivative. -/
lemma tangentRecovery {a : Tube M (k+1) (k+1)} {F : M → PairSpace k}
    (sm : ContMDiff M.model 𝓘(ℝ,PairSpace k) ∞ F)
    (eq : ∀ p, F (attach a p) = includeFace p)
    (p : Face (k+1) (k+1)) (u v : E (k+1)) (hu : inner ℝ p.1.val u = 0) :
    coordinateDerivative F (attach a p)
      (mfderiv 𝓘(ℝ,PairSpace k) M.model a.ext (includeFace p) (u,v)) = (u,v) := by
  have ev : (F ∘ a.ext) ∘ normFirst =ᶠ[𝓝[cylinder (E (k+1)) k] (includeFace p)] normFirst := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [continuous_fst.continuousAt.eventually (eventually_ne_nhds (face_ne p))]
      with z hz h
    change z.1 ≠ 0 at hz
    have h₁ : unitVec z.1 ∈ sphere (0 : E (k+1)) 1 := mem_sphere_zero_iff_norm.mpr
      (by simp [unitVec,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])
    have h₂ : z.2 ∈ closedBall (0 : E (k+1)) 1 := by
      simpa using (show ‖z.2‖ ≤ 1 from h)
    exact eq (⟨_,h₁⟩,⟨_,h₂⟩)
  have dg : DifferentiableAt ℝ (F ∘ a.ext) (normFirst (includeFace p)) := by
    rw [normFirst_eq]
    exact ((sm _).comp (includeFace p) (a.regular p)).contDiffAt.differentiableAt (by simp)
  have dn := (normFirst_smooth (face_ne p)).differentiableAt (by simp)
  have du := cylinder_unique (includeFace p) (include_mem p)
  have de := ev.fderivWithin_eq_of_mem (𝕜 := ℝ) (include_mem p)
  rw [(dg.comp _ dn).fderivWithin du,dn.fderivWithin du,
    fderiv_comp _ dg dn,normFirst_eq] at de
  have he := DFunLike.congr_fun de (u,v)
  rw [ContinuousLinearMap.comp_apply,normFirst_tangent p u v hu] at he
  have e := mfderiv_comp (includeFace p) ((sm _).mdifferentiableAt (by simp))
    ((a.regular p).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at e
  exact (DFunLike.congr_fun e.symm (u,v)).trans he

/-- Add the radial coordinate to the inverse chart differential. This
makes a square isomorphism at every point of the closed tube. -/
lemma radialRank (dim : M.dim = 2*k+1)
    {a : Tube M (k+1) (k+1)} {F : M → PairSpace k}
    (sm : ContMDiff M.model 𝓘(ℝ,PairSpace k) ∞ F)
    (eq : ∀ p, F (attach a p) = includeFace p)
    (p : Face (k+1) (k+1)) :
    Function.Bijective (fun z : ℝ × Tangent M (attach a p) =>
      coordinateDerivative F (attach a p) z.2 - (z.1 • p.1.val,0)) := by
  have r := RelativeCore.radialBijective a p (by omega)
  apply (Function.Bijective.of_comp_iff _ r).mp
  suffices e : (fun z : ℝ × Tangent M (attach a p) =>
      coordinateDerivative F (attach a p) z.2 - (z.1 • p.1.val,0)) ∘
        RelativeCore.radial a p = id by
    rw [e]
    exact Function.bijective_id
  funext ⟨u,v⟩
  have ht := tangentRecovery sm eq p _ v (RelativeCore.slice_orth p.1 u)
  change coordinateDerivative F (attach a p)
      (mfderiv 𝓘(ℝ,PairSpace k) M.model a.ext (includeFace p)
        (RelativeCore.slice p.1 u,v)) - ((-inner ℝ p.1.val u) • p.1.val,0) = (u,v)
  rw [ht]
  simp [RelativeCore.slice,sub_eq_add_neg,add_assoc]

def radialMap {X : Type} (F : X → PairSpace k) (z : ℝ × X) : PairSpace k :=
  F z.2 - z.1 • ((F z.2).1,0)

lemma radialMap_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → PairSpace k} {x : X} (df : DifferentiableAt ℝ f x) (z : ℝ × X) :
    fderiv ℝ (radialMap f) (0,x) z = fderiv ℝ f x z.2 - z.1 • ((f x).1,0) := by
  have d := df.hasFDerivAt.comp ((0:ℝ),x) (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0:ℝ),x)))
  have e := d.sub ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0:ℝ),x))).smul
    (d.fst.prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : E (k+1)) ((0:ℝ),x))))
  rw [show fderiv ℝ (radialMap f) (0,x) = _ from e.fderiv]
  simp

lemma localRead {x : M} (hx : x ∈ M.model.interior M)
    {F : M → PairSpace k} (sm : ContMDiff M.model 𝓘(ℝ,PairSpace k) ∞ F) :
    let e := extChartAt M.model x
    (∀ᶠ z in 𝓝 (e x), ContDiffAt ℝ ∞ (F ∘ e.symm) z) ∧
    fderiv ℝ (F ∘ e.symm) (e x) = coordinateDerivative F x := by
  intro e
  have ht : e x ∈ interior e.target := M.model.isInteriorPoint_iff.mp hx
  have near : ∀ᶠ z in 𝓝 (e x), ContDiffAt ℝ ∞ (F ∘ e.symm) z := by
    filter_upwards [isOpen_interior.mem_nhds ht] with z hz
    exact ((sm _).comp z ((contMDiffOn_extChartAt_symm (I := M.model) x).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hz))).contDiffAt
  refine ⟨near,?_⟩
  have de : MDifferentiableAt M.model 𝓘(ℝ,Euclidean M.dim) e x :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have ev : (F ∘ e.symm) ∘ e =ᶠ[𝓝 x] F := by
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
    exact congrArg F (e.left_inv hy)
  have eq := ev.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,PairSpace k))
  rw [mfderiv_comp x (near.self_of_nhds.differentiableAt (by simp)).mdifferentiableAt de,
    mfderiv_eq_fderiv,show mfderiv M.model 𝓘(ℝ,Euclidean M.dim) e x = _ from
      mfderiv_extChartAt_self (I := M.model) (x := x)] at eq
  exact eq

lemma radialInverse (dim : M.dim = 2*k+1) {a : Tube M (k+1) (k+1)}
    {F : M → PairSpace k} (sm : ContMDiff M.model 𝓘(ℝ,PairSpace k) ∞ F)
    (eq : ∀ p, F (attach a p) = includeFace p) (p : Face (k+1) (k+1)) :
    ∃ g : PairSpace k → ℝ × M,
      (∀ᶠ z in 𝓝 (includeFace p), ContMDiffAt 𝓘(ℝ,PairSpace k) (𝓘(ℝ).prod M.model) ∞ g z) ∧
      (∀ᶠ z in 𝓝 ((0:ℝ),attach a p), g (radialMap F z) = z) ∧
      ∀ᶠ z in 𝓝 (includeFace p), radialMap F (g z) = z := by
  let x := attach a p
  let e := extChartAt M.model x
  have hx : x ∈ e.source := mem_extChartAt_source x
  let f := F ∘ e.symm
  have hfx : f (e x) = includeFace p := by
    rw [show f (e x) = F x from congrArg F (e.left_inv hx)]
    exact eq p
  obtain ⟨nf,df⟩ := localRead (a.inside p) sm
  have sr : ∀ᶠ z in 𝓝 ((0:ℝ),e x), ContDiffAt ℝ ∞ (radialMap f) z := by
    filter_upwards [continuous_snd.continuousAt.eventually nf] with z hz
    have h : ContDiffAt ℝ ∞ (f ∘ Prod.snd) z := hz.comp z contDiffAt_snd
    exact h.sub (contDiffAt_fst.smul (h.fst.prodMk contDiffAt_const))
  have val : radialMap f (0,e x) = includeFace p := by simp [radialMap,hfx]
  have bij : Function.Bijective (fderiv ℝ (radialMap f) (0,e x)) := by
    have h : ⇑(fderiv ℝ (radialMap f) (0,e x)) = fun z : ℝ × Euclidean M.dim =>
        coordinateDerivative F x z.2 - (z.1 • p.1.val,0) := by
      funext z
      rw [radialMap_deriv (show DifferentiableAt ℝ f (e x) from
        nf.self_of_nhds.differentiableAt (by simp))]
      change fderiv ℝ f (e x) z.2 - z.1 • ((f (e x)).1,0) = _
      rw [hfx,show fderiv ℝ f (e x) = _ from df]
      simp [includeFace,x,attach]
    rw [h]
    exact radialRank dim sm eq p
  obtain ⟨q,cq,_,lq,rq⟩ := smoothInverse sr val bij
  have qx : q (includeFace p) = (0,e x) := val ▸ lq.self_of_nhds
  have tq : Tendsto (Prod.snd ∘ q) (𝓝 (includeFace p)) (𝓝 (e x)) := by
    have ht := (cq.self_of_nhds.continuousAt.snd).tendsto
    rw [qx] at ht
    exact ht
  have ht : e x ∈ interior e.target := M.model.isInteriorPoint_iff.mp (a.inside p)
  refine ⟨fun z => ((q z).1,e.symm (q z).2),?_,?_,rq⟩
  · filter_upwards [cq,tq (isOpen_interior.mem_nhds ht)] with z hz hy
    exact hz.fst.contMDiffAt.prodMk (((contMDiffOn_extChartAt_symm (I := M.model) x).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hy)).comp z hz.snd.contMDiffAt)
  · have t : Tendsto (fun z : ℝ × M => (z.1,e z.2)) (𝓝 (0,x)) (𝓝 (0,e x)) :=
      continuousAt_fst.prodMk ((continuousAt_extChartAt (I := M.model) x).comp (f := @Prod.snd ℝ M) continuousAt_snd)
    filter_upwards [t.eventually lq,continuous_snd.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := M.model) x)] with z hz h
    have ef : f (e z.2) = F z.2 := congrArg F (e.left_inv h)
    have he : radialMap F z = radialMap f (z.1,e z.2) := by simp [radialMap,ef]
    rw [he,hz]
    simp [e.left_inv h]

/-- Uniform smooth extension across the rim into an open neighborhood of
the actual closed face. The extra real coordinate records the radial
correction, and the second projection is the extended parametrization. -/
theorem extendTube [CompactSpace M] (dim : M.dim = 2*k+1)
    (a : Tube M (k+1) (k+1)) :
    ∃ (F : M → PairSpace k) (g : PairSpace k → ℝ × M) (W : Set (PairSpace k)),
      ContMDiff M.model 𝓘(ℝ,PairSpace k) ∞ F ∧
      (∀ p, F (attach a p) = includeFace p) ∧
      (∀ p, ∀ᶠ z in 𝓝 ((0:ℝ),attach a p), g (radialMap F z) = z) ∧
      IsOpen W ∧ (∀ p, includeFace p ∈ W ∧ g (includeFace p) = (0,attach a p)) ∧
      ∀ z ∈ W, ContMDiffAt 𝓘(ℝ,PairSpace k) (𝓘(ℝ).prod M.model) ∞ g z ∧
        radialMap F (g z) = z ∧ (g z).1 < 1 := by
  obtain ⟨F,sm,eq⟩ := globalCoordinates dim a
  let j := fun p => ((0:ℝ),attach a p)
  have cj : Continuous j := continuous_const.prodMk a.embedded.continuous
  have val (p) : radialMap F (j p) = includeFace p := by simp [radialMap,j,eq]
  have hi : InjOn (radialMap F) (range j) := by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ h
    rw [val,val] at h
    exact congrArg j (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
  have cr : Continuous (radialMap F) := by
    have c := sm.continuous.comp (continuous_snd (X := ℝ))
    exact c.sub (continuous_fst.smul (c.fst.prodMk continuous_const))
  have loc : ∀ y ∈ range j, ∃ U ∈ 𝓝 y, InjOn (radialMap F) U := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨g,_,lg,_⟩ := radialInverse dim sm eq p
    exact ⟨{z | g (radialMap F z) = z},lg,fun _ hx _ hy h => Eq.trans (Eq.symm hx) ((congrArg g h).trans hy)⟩
  obtain ⟨U,ou,sub,iu⟩ := hi.exists_isOpen_superset (isCompact_range cj)
    (fun _ _ => cr.continuousAt) loc
  haveI : Nonempty M := by
    obtain ⟨x⟩ := (show Nonempty (CoreSpec.Sphere (k+1)) from (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort)
    exact ⟨attach a (x,center _)⟩
  let g := Function.invFunOn (radialMap F) U
  have gj (p) : g (includeFace p) = j p := by
    rw [← val]
    exact iu.leftInvOn_invFunOn (sub (mem_range_self _))
  let T := {z | ContMDiffAt 𝓘(ℝ,PairSpace k) (𝓘(ℝ).prod M.model) ∞ g z ∧
        radialMap F (g z) = z ∧ (g z).1 < 1}
  refine ⟨F,g,interior T,sm,eq,fun p => (ou.eventually_mem (sub (mem_range_self p))).mono
    (fun _ hz => iu.leftInvOn_invFunOn hz),isOpen_interior,fun p => ⟨?_,gj p⟩,fun z hz => show z ∈ T from interior_subset hz⟩
  obtain ⟨b,cb,lb,rb⟩ := radialInverse dim sm eq p
  have eb : b (includeFace p) = j p := (congrArg b (val p).symm).trans lb.self_of_nhds
  have tb : Tendsto b (𝓝 (includeFace p)) (𝓝 (j p)) := by
    rw [← eb]
    exact cb.self_of_nhds.continuousAt
  have agree : g =ᶠ[𝓝 (includeFace p)] b := by
    filter_upwards [rb,tb (ou.mem_nhds (sub (mem_range_self p)))] with z hz hu
    exact (congrArg g hz.symm).trans (iu.leftInvOn_invFunOn hu)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [cb,rb,agree.eventuallyEq_nhds,
    tb (continuous_fst.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (show (j p).1 < 1 from zero_lt_one)))] with z cz rz az hz
  exact ⟨cz.congr_of_eventuallyEq az,(congrArg (radialMap F) az.self_of_nhds).trans rz,by rw [az.self_of_nhds]; exact hz⟩

lemma readRadial {F : M → PairSpace k} {w : PairSpace k}
    {z : ℝ × M} (hz : radialMap F z = w) (lt : z.1 < 1) (hw : ‖w.1‖ = 1) :
    normFirst (F z.2) = w := by
  have e : (1-z.1) • (F z.2).1 = w.1 := by
    rw [sub_smul,one_smul]
    exact congrArg Prod.fst hz
  have h : (1-z.1) * ‖(F z.2).1‖ = 1 := by
    rwa [← e,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr lt)] at hw
  apply Prod.ext
  · change ‖(F z.2).1‖⁻¹ • (F z.2).1 = _
    rw [(mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one h)).mp h] at e
    exact e
  · simpa [radialMap,normFirst] using congrArg Prod.snd hz

def correction (F : M → PairSpace k) (x : M) : ℝ × M :=
  (1 - ‖(F x).1‖⁻¹,x)

lemma correctRadial (F : M → PairSpace k) (x : M) :
    radialMap F (correction F x) = normFirst (F x) := by
  apply Prod.ext
  · change (F x).1 - (1 - ‖(F x).1‖⁻¹) • (F x).1 = _
    rw [sub_smul,one_smul,sub_sub_cancel]
    rfl
  · simp [radialMap,correction,normFirst]

/-- Smooth coordinates on both sides of the seam, agreeing with the
original parametrization everywhere on the closed tube. -/
theorem tubeNeighborhood [CompactSpace M] (dim : M.dim = 2*k+1)
    (a : Tube M (k+1) (k+1)) :
    ∃ (f : PairSpace k → M) (q : M → PairSpace k),
      (∀ p, f (includeFace p) = attach a p ∧ q (attach a p) = includeFace p) ∧
      (∀ p, ∀ᶠ z in 𝓝 (includeFace p), ContMDiffAt 𝓘(ℝ,PairSpace k) M.model ∞ f z ∧
        (‖z.1‖ = 1 → q (f z) = z)) ∧
      ∀ p, ∀ᶠ x in 𝓝 (attach a p), ContMDiffAt M.model 𝓘(ℝ,PairSpace k) ∞ q x ∧
        ‖(q x).1‖ = 1 ∧ f (q x) = x := by
  obtain ⟨F,g,W,sm,eq,lg,ow,val,good⟩ := extendTube dim a
  refine ⟨Prod.snd ∘ g,normFirst ∘ F,fun p => ⟨congrArg Prod.snd (val p).2,
    by rw [Function.comp_apply,eq,normFirst_eq]⟩,?_,?_⟩
  · intro p
    filter_upwards [ow.mem_nhds (val p).1] with z hz
    obtain ⟨dz,hz,lt⟩ := good z hz
    exact ⟨contMDiffAt_snd.comp z dz,readRadial hz lt⟩
  · intro p
    have hn : (F (attach a p)).1 ≠ 0 := by rw [eq]; exact face_ne p
    have hc : ContinuousAt (correction F) (attach a p) :=
      (continuousAt_const.sub (sm.continuous.continuousAt.fst.norm.inv₀
        (norm_ne_zero_iff.mpr hn))).prodMk continuousAt_id
    have tc : Tendsto (correction F) (𝓝 (attach a p)) (𝓝 ((0:ℝ),attach a p)) := by
      simpa [correction,eq,includeFace,mem_sphere_zero_iff_norm.mp p.1.property] using hc.tendsto
    filter_upwards [tc.eventually (lg p),sm.continuous.continuousAt.fst.eventually
      (eventually_ne_nhds hn)] with y hy hny
    refine ⟨(normFirst_smooth hny).contMDiffAt.comp y (sm y),?_,?_⟩
    · simp [normFirst,unitVec,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hny)]
    · rw [correctRadial] at hy
      exact congrArg Prod.snd hy

/-- A uniform radial enlargement into any prescribed open set containing
the closed tube. The inverse identities hold on both sides of the seam. -/
theorem enlargedTube [CompactSpace M] (dim : M.dim = 2*k+1)
    (a : Tube M (k+1) (k+1)) {O : Set M} (op : IsOpen O)
    (sub : ∀ p, attach a p ∈ O) :
    ∃ (f : PairSpace k → M) (q : M → PairSpace k) (r : ℝ), 1 < r ∧
      (∀ p, f (includeFace p) = attach a p) ∧
      ∀ z : PairSpace k, ‖z.1‖ = 1 → ‖z.2‖ < r →
        f z ∈ O ∧ q (f z) = z ∧
        (∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ,PairSpace k) M.model ∞ f w) ∧
        ∀ᶠ y in 𝓝 (f z), ContMDiffAt M.model 𝓘(ℝ,PairSpace k) ∞ q y ∧
          ‖(q y).1‖ = 1 ∧ f (q y) = y := by
  obtain ⟨f,q,val,cf,cq⟩ := tubeNeighborhood dim a
  let Y := {y | ContMDiffAt M.model 𝓘(ℝ,PairSpace k) ∞ q y ∧
      ‖(q y).1‖ = 1 ∧ f (q y) = y}
  let W := {z | ContMDiffAt 𝓘(ℝ,PairSpace k) M.model ∞ f z ∧
    (‖z.1‖ = 1 → q (f z) = z) ∧ f z ∈ O ∩ interior Y}
  have hW (p) : includeFace p ∈ interior W := by
    have c := (cf p).self_of_nhds.1.continuousAt
    have m : f (includeFace p) ∈ O ∩ interior Y := by
      rw [(val p).1]
      exact ⟨sub p,mem_interior_iff_mem_nhds.mpr (cq p)⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [cf p,c.preimage_mem_nhds ((op.inter isOpen_interior).mem_nhds m)]
      with z hz hm
    exact ⟨hz.1,hz.2,hm⟩
  let scale := fun t : ℝ => fun p : Face (k+1) (k+1) => (p.1.val,t • p.2.val)
  have near : ∀ᶠ t in 𝓝 (1:ℝ), ∀ p ∈ (univ : Set (Face (k+1) (k+1))),
      scale t p ∈ interior W := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro p _
    have cs : Continuous (fun z : ℝ × Face (k+1) (k+1) => scale z.1 z.2) := by
      unfold scale
      fun_prop
    exact cs.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds
      (show scale 1 p ∈ interior W by simpa [scale,includeFace] using hW p))
  have pos : ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,mr⟩ := (pos.and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  change 1 < r at hr
  have rp : 0 < r := by linarith
  refine ⟨f,q,r,hr,fun p => (val p).1,?_⟩
  intro z h₁ h₂
  have hz : r⁻¹ • z.2 ∈ closedBall (0 : E (k+1)) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr rp),inv_mul_le_iff₀ rp,mul_one]
    exact h₂.le
  let p : Face (k+1) (k+1) := (⟨z.1,mem_sphere_zero_iff_norm.mpr h₁⟩,⟨_,hz⟩)
  have e : scale r p = z := Prod.ext rfl (smul_inv_smul₀ rp.ne' _)
  have mz := mr p trivial
  rw [e] at mz
  obtain ⟨_,ez,hO,my⟩ := (show z ∈ W from interior_subset mz)
  refine ⟨hO,ez h₁,?_,mem_interior_iff_mem_nhds.mp my⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp mz] with w hw
  exact hw.1

/-- An open enlargement of each marked product on the double, separated
from the other products and from a neighborhood of the other half. -/
structure Enlargement (D : Manifold) (j : M → D)
    (a : Fin m → Tube M (k+1) (k+1)) (Z : Set D) where
  old : Set D
  oldOpen : IsOpen old
  oldContains : Z ⊆ old
  region : Fin m → Set D
  regionOpen : ∀ i, IsOpen (region i)
  away : ∀ i, Disjoint old (region i)
  separate : ∀ i l, i ≠ l → Disjoint (region i) (region l)
  f : Fin m → PairSpace k → D
  q : Fin m → D → PairSpace k
  r : Fin m → ℝ
  larger : ∀ i, 1 < r i
  agrees : ∀ i p, f i (includeFace p) = j (attach (a i) p)
  regular : ∀ i (z : PairSpace k), ‖z.1‖ = 1 → ‖z.2‖ < r i →
    f i z ∈ region i ∧ q i (f i z) = z ∧
    (∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ,PairSpace k) D.model ∞ (f i) w) ∧
    ∀ᶠ y in 𝓝 (f i z), ContMDiffAt D.model 𝓘(ℝ,PairSpace k) ∞ (q i) y ∧
      ‖(q i y).1‖ = 1 ∧ f i (q i y) = y

theorem enlargeFamily (pieces : TubeSpec.pieces) (hk : 2 ≤ k) (dim : M.dim = 2*k+1)
    (a : Fin m → Tube M (k+1) (k+1))
    (inj : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2))
    {D : Manifold} (hd : Closed D) (dd : D.dim = M.dim) {j : M → D}
    (hj : Embedding M D j) {Z : Set D} (cl : IsClosed Z) (meet : range j ∩ Z = j '' bd M) :
    Nonempty (Enlargement D j a Z) := by
  letI : CompactSpace D := hd.1
  obtain ⟨_,_,_,_,_,_,dis,_⟩ := pieces a (by omega) (by omega) inj
  let T := fun i => range (fun p => j (attach (a i) p))
  have closed (i) : IsClosed (T i) :=
    (isCompact_range (hj.2.continuous.comp (a i).embedded.continuous)).isClosed
  have pair : Pairwise (fun i l => Disjoint (𝓝ˢ (T i)) (𝓝ˢ (T l))) := by
    intro i l ne
    apply disjoint_nhdsSet_nhdsSet (closed i) (closed l)
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    exact ne (congrArg Prod.fst (@inj (i,p) (l,q) (hj.2.injective hq.symm)))
  obtain ⟨U,ou,du⟩ := Pairwise.exists_mem_filter_basis_of_disjoint
    (l := fun i => 𝓝ˢ (T i)) pair (fun i => hasBasis_nhdsSet (T i))
  have sep : Disjoint Z (⋃ i, T i) := by
    apply disjoint_left.mpr
    intro y hy ht
    obtain ⟨i,p,rfl⟩ := mem_iUnion.mp ht
    have e := meet.subset ⟨mem_range_self _,hy⟩
    exact disjoint_left.mp dis (hj.2.injective.mem_set_image.mp e)
      (show attach (a i) p ∈ unionTubes a from ⟨(i,p),rfl⟩)
  obtain ⟨A,B,oa,ob,za,tb,dab⟩ := normal_separation cl (isClosed_iUnion_of_finite closed) sep
  choose f q r hr agree good using fun i =>
    enlargedTube (dd.trans dim) (pushedTube hd hj (a i)) ((ou i).1.inter ob)
      (fun p => ⟨(ou i).2 (mem_range_self p),tb (mem_iUnion.mpr ⟨i,mem_range_self p⟩)⟩)
  exact ⟨⟨A,oa,za,fun i => U i ∩ B,fun i => (ou i).1.inter ob,
    fun _ => dab.mono_right inter_subset_right,
    fun i l ne => (du ne).mono inter_subset_left inter_subset_left,f,q,r,hr,agree,good⟩⟩

/-- The outstanding triangulation problem is on a closed manifold,
with disjoint, already extended product neighborhoods. -/
def JointCollar : Prop :=
  ∀ {M D B : Manifold} {m k : ℕ} {j : M → D}
    {a : Fin m → Tube M (k+1) (k+1)} {Z : Set D},
    2 ≤ k → D.dim = 2*k+1 → Closed D → Closed B → B.dim = 2*k →
    ∀ f : B × ℝ → D, Assembly.Signed B D f →
    range (fun y => f (y,0)) = range j ∩ Z →
    Enlargement D j a Z →
    ∃ (C : Manifold) (g : C × ℝ → D), Closed C ∧ Assembly.Signed C D g ∧
      range (fun y => g (y,0)) = (range j ∩ Z) ∪ j '' seam a

theorem ofJointCollar (joint : JointCollar) : TubeAdaptedSpec.adapted := by
  intro pieces M cm m k hk dim a inj
  obtain ⟨D,j,Z,hd,dd,hj,charts,cl,cov,meet,B,f,hb,db,sg,mark⟩ := markedDouble M dim
  obtain ⟨E⟩ := enlargeFamily pieces hk dim a inj hd dd hj cl meet
  obtain ⟨C,g,hc,hg,eq⟩ := joint hk (dd.trans dim) hd hb db f sg (mark.trans meet.symm) E
  exact fromCollar pieces hk dim inj (inverseCoordinates a dim inj) hd hj.2 charts cl cov meet hc g hg eq


namespace Enlargement
variable {D : Manifold} {j : M → D} {a : Fin m → Tube M (k+1) (k+1)}
    {Z : Set D} (P : Enlargement D j a Z) (i : Fin m)

abbrev Domain := CoreSpec.Sphere (k+1) × ↥(ball (0 : E (k+1)) (P.r i))

def inc (z : P.Domain i) : PairSpace k := (z.1.val,z.2.val)

lemma inc_emb : Topology.IsEmbedding (P.inc i) :=
  Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal

lemma read (z : P.Domain i) :
    P.f i (P.inc i z) ∈ P.region i ∧ P.q i (P.f i (P.inc i z)) = P.inc i z ∧
    ContinuousAt (P.f i) (P.inc i z) ∧
    ∀ᶠ y in 𝓝 (P.f i (P.inc i z)), ContMDiffAt D.model 𝓘(ℝ,PairSpace k) ∞ (P.q i) y ∧
      ‖(P.q i y).1‖ = 1 ∧ P.f i (P.q i y) = y := by
  obtain ⟨h,e,c,v⟩ := P.regular i (P.inc i z) (mem_sphere_zero_iff_norm.mp z.1.property)
    (by simpa only [mem_ball,dist_zero_right,inc] using z.2.property)
  exact ⟨h,e,c.self_of_nhds.continuousAt,v⟩

lemma openTube : Topology.IsOpenEmbedding (P.f i ∘ P.inc i) := by
  have emb := P.inc_emb i
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_iff_continuousAt.mpr fun z =>
      (P.read i z).2.2.1.comp emb.continuous.continuousAt
  · intro x y h
    exact emb.injective ((P.read i x).2.1.symm.trans
      ((congrArg (P.q i) h).trans (P.read i y).2.1))
  intro V ov
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨_,eq,_,near⟩ := P.read i z
  have hV := ov.mem_nhds hz
  rw [emb.isInducing.nhds_eq_comap] at hV
  obtain ⟨A,na,sa⟩ := mem_comap.mp hV
  have tq : Tendsto (P.q i) (𝓝 (P.f i (P.inc i z))) (𝓝 (P.inc i z)) := by
    have h := near.self_of_nhds.1.continuousAt.tendsto
    rwa [eq] at h
  filter_upwards [near,tq na,tq (continuous_snd.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (show (P.inc i z).2 ∈ ball _ _ from z.2.property)))]
    with y hy ha hb
  let u : P.Domain i := (⟨_,mem_sphere_zero_iff_norm.mpr hy.2.1⟩,⟨_,hb⟩)
  exact ⟨u,sa (show u ∈ P.inc i ⁻¹' A from ha),hy.2.2⟩

def width := min ((P.r i - 1)/2) (1/2)
lemma width_pos : 0 < P.width i := lt_min (by linarith [P.larger i]) (by norm_num)

def radius (t : Band) := 1 + P.width i * t.val
lemma radius_bounds (t : Band) : P.radius i t ∈ Ioo 0 (P.r i) := by
  have h := P.width_pos i
  have u : P.width i ≤ (P.r i - 1)/2 := min_le_left _ _
  have v : P.width i ≤ 1/2 := min_le_right _ _
  unfold radius
  constructor <;> nlinarith [t.property.1,t.property.2,P.larger i]

abbrev Base (k : ℕ) := CoreSpec.Sphere (k+1) × CoreSpec.Sphere (k+1)

def collar (z : Base k × ℝ) := P.f i (z.1.1.val,(1 + P.width i * z.2) • z.1.2.val)
def band (z : Base k × Band) := P.collar i (z.1,z.2.val)

lemma band_open : Topology.IsOpenEmbedding (P.band i) := by
  let r : Band → Ioi (0:ℝ) := fun t => ⟨P.radius i t,(P.radius_bounds i t).1⟩
  have er : Topology.IsOpenEmbedding (P.radius i) :=
    (Homeomorph.addLeft (1:ℝ)).isOpenEmbedding.comp
      ((Homeomorph.mulLeft₀ _ (P.width_pos i).ne').isOpenEmbedding.comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have or' : Topology.IsOpenEmbedding r :=
    ⟨er.isEmbedding.codRestrict _ (fun t => (P.radius_bounds i t).1),
      (er.isOpenMap.codRestrict (fun t => (P.radius_bounds i t).1)).isOpen_range⟩
  let s := fun z : CoreSpec.Sphere (k+1) × Band => P.radius i z.2 • z.1.val
  have os : Topology.IsOpenEmbedding s :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      ((homeomorphUnitSphereProd (E (k+1))).symm.isOpenEmbedding.comp
        (Topology.IsOpenEmbedding.id.prodMap or'))
  have ms (z : CoreSpec.Sphere (k+1) × Band) : s z ∈ ball (0 : E (k+1)) (P.r i) := by
    rw [mem_ball,dist_zero_right]
    simp only [s,norm_smul,Real.norm_eq_abs,abs_of_pos (P.radius_bounds i z.2).1,
      mem_sphere_zero_iff_norm.mp z.1.property,mul_one]
    exact (P.radius_bounds i z.2).2
  have os' : Topology.IsOpenEmbedding (Set.codRestrict s _ ms) :=
    ⟨os.isEmbedding.codRestrict _ ms,(os.isOpenMap.codRestrict ms).isOpen_range⟩
  exact (P.openTube i).comp ((Topology.IsOpenEmbedding.id.prodMap os').comp
    (Homeomorph.prodAssoc _ _ _).isOpenEmbedding)

lemma band_into (z : Base k × Band) : P.band i z ∈ P.region i := by
  apply (P.regular i (z.1.1.val,P.radius i z.2 • z.1.2.val)
    (mem_sphere_zero_iff_norm.mp z.1.1.property) ?_).1
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (P.radius_bounds i z.2).1,
    mem_sphere_zero_iff_norm.mp z.1.2.property,mul_one]
  exact (P.radius_bounds i z.2).2

lemma collar_zero (x : Base k) :
    P.collar i (x,0) = j (attach (a i) (x.1,rim x.2)) := by
  simpa [collar,includeFace,rim] using P.agrees i (x.1,rim x.2)

def encode (z : Base k × Band) : PairSpace k × ℝ :=
  ((z.1.1.val,z.1.2.val),z.2.val)

def enter (z : PairSpace k × ℝ) : D :=
  P.f i (z.1.1,(1 + P.width i * z.2) • z.1.2)

def unpack (z : PairSpace k) : PairSpace k × ℝ :=
  ((z.1,unitVec z.2),(‖z.2‖-1)/P.width i)

def leave (y : D) := P.unpack i (P.q i y)

lemma bandCoordinates (z : Base k × Band) :
    P.enter i (encode z) = P.band i z ∧ P.leave i (P.band i z) = encode z ∧
    (∀ᶠ x in 𝓝 (encode z), ContMDiffAt 𝓘(ℝ,PairSpace k × ℝ) D.model ∞ (P.enter i) x) ∧
    ∀ᶠ y in 𝓝 (P.band i z), ContMDiffAt D.model 𝓘(ℝ,PairSpace k × ℝ) ∞ (P.leave i) y := by
  let L := fun w : PairSpace k × ℝ => (w.1.1,(1 + P.width i * w.2) • w.1.2)
  have cL : ContDiff ℝ ∞ L := by unfold L; fun_prop
  have e : ‖(L (encode z)).2‖ = P.radius i z.2 := by
    change ‖P.radius i z.2 • z.1.2.val‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (P.radius_bounds i z.2).1,
      mem_sphere_zero_iff_norm.mp z.1.2.property,mul_one]
  obtain ⟨_,qf,hf,hq⟩ := P.regular i (L (encode z))
    (mem_sphere_zero_iff_norm.mp z.1.1.property) (by rw [e]; exact (P.radius_bounds i z.2).2)
  change P.q i (P.band i z) = _ at qf
  refine ⟨rfl,?_,?_,?_⟩
  · unfold leave unpack
    rw [qf,e]
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · unfold unitVec
      rw [e]
      exact inv_smul_smul₀ (P.radius_bounds i z.2).1.ne' z.1.2.val
    · change (1 + P.width i * z.2.val - 1) / P.width i = z.2.val
      rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (P.width_pos i).ne']
  · filter_upwards [cL.continuous.continuousAt.eventually hf] with w hw
    exact hw.comp w (cL.contDiffAt.contMDiffAt)
  · have nz : (P.q i (P.band i z)).2 ≠ 0 := norm_ne_zero_iff.mp
      (by rw [qf,e]; exact (P.radius_bounds i z.2).1.ne')
    have cq : ContinuousAt (P.q i) (P.band i z) := hq.self_of_nhds.1.continuousAt
    filter_upwards [hq,cq.snd.eventually (eventually_ne_nhds nz)] with y hy hn
    have cu : ContDiffAt ℝ ∞ (P.unpack i) (P.q i y) :=
      (contDiffAt_fst.prodMk ((unitVec_smooth hn).comp (f := Prod.snd) _ contDiffAt_snd)).prodMk
        (((contDiffAt_snd.norm ℝ hn).sub contDiffAt_const).div_const _)
    exact cu.contMDiffAt.comp y hy.1

def tubesBand (z : Fin m × Base k × Band) := P.band z.1 z.2

lemma tubesBand_open : Topology.IsOpenEmbedding P.tubesBand := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_prod_of_discrete_left.mpr fun l => (P.band_open l).continuous
  · rintro ⟨l,x⟩ ⟨o,y⟩ h
    change P.band l x = P.band o y at h
    by_cases e : l = o
    · subst o
      exact Prod.ext rfl ((P.band_open l).injective h)
    exact False.elim (disjoint_left.mp (P.separate l o e) (P.band_into l x)
      (h.symm ▸ P.band_into o y))
  intro U hU
  have e : P.tubesBand '' U = ⋃ l, P.band l '' (Prod.mk l ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨⟨l,z⟩,hz,rfl⟩
      exact mem_iUnion.mpr ⟨l,z,hz,rfl⟩
    intro hy
    obtain ⟨l,z,hz,rfl⟩ := mem_iUnion.mp hy
    exact ⟨(l,z),hz,rfl⟩
  rw [e]
  exact isOpen_iUnion fun l => (P.band_open l).isOpenMap _
    (hU.preimage (continuous_const.prodMk continuous_id))

abbrev JointBase (B : Manifold) (m k : ℕ) := B.carrier ⊕ (Fin m × Base k)
variable {B : Manifold}

def together (f : B × ℝ → D) (s : ℝ) (z : JointBase B m k × ℝ) : D :=
  Sum.elim (fun b => f (b,s*z.2)) (fun u => P.collar u.1 (u.2,z.2)) z.1

lemma together_zero (f : B × ℝ → D) (s : ℝ) :
    range (fun y => P.together f s (y,0)) = range (fun y => f (y,0)) ∪ j '' seam a := by
  apply Subset.antisymm
  · rintro _ ⟨b|⟨l,z⟩,rfl⟩
    · exact Or.inl ⟨b,by simp [together]⟩
    · exact Or.inr ⟨_,⟨(l,z),rfl⟩,(P.collar_zero l z).symm⟩
  · rintro _ (⟨b,rfl⟩|⟨_,⟨⟨l,z⟩,rfl⟩,rfl⟩)
    · exact ⟨Sum.inl b,by simp [together]⟩
    · exact ⟨Sum.inr (l,z),P.collar_zero l z⟩

lemma together_open (hb : Closed B) (f : B × ℝ → D)
    (sg : Assembly.Signed B D f) (mark : range (fun y => f (y,0)) = range j ∩ Z) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ Topology.IsOpenEmbedding
      (fun z : JointBase B m k × Band => P.together f s (z.1,z.2.val)) := by
  letI : CompactSpace B := hb.1
  let b₀ : Band := ⟨0,by norm_num⟩
  let R := (f ∘ stripIn) ⁻¹' P.old
  have near : ∀ᶠ t in 𝓝 b₀, ∀ b ∈ (univ : Set B), (b,t) ∈ R := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro b _
    have h : (b,b₀) ∈ R := P.oldContains (mark.subset (mem_range_self b)).2
    exact continuous_swap.continuousAt.preimage_mem_nhds
      ((P.oldOpen.preimage sg.1.continuous).mem_nhds h)
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap] at near
  obtain ⟨V,hv,sv⟩ := mem_comap.mp near
  obtain ⟨r,hr,rv⟩ := Metric.mem_nhds_iff.mp hv
  let s := min r 1
  have ps : 0 < s := lt_min hr zero_lt_one
  have le : s ≤ 1 := min_le_right _ _
  have ts (t : Band) : |s*t.val| < s := by
    rw [abs_mul,abs_of_pos ps]
    exact mul_lt_of_lt_one_right ps (abs_lt.mpr t.property)
  let a₀ : Band → Band := fun t => ⟨s*t.val,abs_lt.mp ((ts t).trans_le le)⟩
  have oa : Topology.IsOpenEmbedding a₀ := by
    have o : Topology.IsOpenEmbedding (fun t : Band => s*t.val) :=
      (Homeomorph.mulLeft₀ s ps.ne').isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
    exact ⟨o.isEmbedding.codRestrict _ (fun t => (a₀ t).property),
      (o.isOpenMap.codRestrict (fun t => (a₀ t).property)).isOpen_range⟩
  let L := fun z : B × Band => f (z.1,s*z.2.val)
  let G := fun z : (Fin m × Base k) × Band => P.tubesBand (z.1.1,z.1.2,z.2)
  have ol : Topology.IsOpenEmbedding L := sg.1.comp (Topology.IsOpenEmbedding.id.prodMap oa)
  have og : Topology.IsOpenEmbedding G :=
    P.tubesBand_open.comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding
  have dis (w : B × Band) (z : (Fin m × Base k) × Band) : L w ≠ G z := by
    have h : (a₀ w.2).val ∈ V := rv (by
      change dist (s*w.2.val) 0 < r
      rw [Real.dist_eq,sub_zero]
      exact (ts w.2).trans_le (min_le_left _ _))
    have m : L w ∈ P.old := sv (show a₀ w.2 ∈ Subtype.val ⁻¹' V from h) w.1 trivial
    exact fun e => disjoint_left.mp (P.away z.1.1) (e ▸ m) (P.band_into _ _)
  refine ⟨s,ps,le,?_⟩
  have u := (ol.sumElim og (ol.injective.sumElim og.injective dis)).comp
    (Homeomorph.sumProdDistrib (X := B.carrier) (Y := Fin m × Base k) (Z := Band)).isOpenEmbedding
  have e : (fun z : JointBase B m k × Band => P.together f s (z.1,z.2.val)) =
      Sum.elim L G ∘ Homeomorph.sumProdDistrib := by
    funext z
    rcases z with ⟨b|x,t⟩ <;> rfl
  rw [e]
  exact u
end Enlargement
end IndexGeometry.TOP08.TubeAdapted

namespace IndexGeometry.TOP08.TubeAdapted
open Set Filter Topology IndexGeometry.GEO12
open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData Structures TOP05.Collars
set_option maxHeartbeats 1400000
section Local
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : X → E} {v : X → F} {w : X → G} {x : X}

def Step (u : X → E) (v : X → F) (x : X) :=
  ∃ g : E → F, (∀ᶠ z in 𝓝 (u x), ContDiffAt ℝ ∞ g z) ∧ ∀ᶠ y in 𝓝 x, g (u y) = v y

def Both (u : X → E) (v : X → F) (x : X) := Step u v x ∧ Step v u x

lemma Step.reg {g : E → F} (h : ContDiff ℝ ∞ g) (e : ∀ᶠ y in 𝓝 x, g (u y) = v y) :
    Step u v x := ⟨g,Eventually.of_forall fun _ => h.contDiffAt,e⟩

lemma Step.trans (a : Step u v x) (b : Step v w x) : Step u w x := by
  obtain ⟨g,hg,eg⟩ := a
  obtain ⟨f,hf,ef⟩ := b
  refine ⟨f ∘ g,?_,?_⟩
  · rw [← eg.self_of_nhds] at hf
    filter_upwards [hg,hg.self_of_nhds.continuousAt.eventually hf] with z hz h
    exact h.comp z hz
  filter_upwards [eg,ef] with y hy ey
  exact (congrArg f hy).trans ey

lemma Step.pair (a : Step u v x) (b : Step u w x) : Step u (fun y => (v y,w y)) x := by
  obtain ⟨g,hg,eg⟩ := a
  obtain ⟨f,hf,ef⟩ := b
  refine ⟨fun z => (g z,f z),?_,?_⟩
  · filter_upwards [hg,hf] with z hz h using hz.prodMk h
  filter_upwards [eg,ef] with y hy ey using Prod.ext hy ey

lemma Step.pull {p : Y → X} {y : Y} (a : Step u v (p y)) (h : ContinuousAt p y) :
    Step (u ∘ p) (v ∘ p) y := by
  obtain ⟨g,hg,eg⟩ := a
  exact ⟨g,hg,h.eventually eg⟩

lemma Step.descend {p : Y → X} {y : Y} (h : map p (𝓝 y) = 𝓝 (p y))
    (a : Step (u ∘ p) (v ∘ p) y) : Step u v (p y) := by
  obtain ⟨g,hg,eg⟩ := a
  exact ⟨g,hg,by rw [← h]; exact eg⟩

lemma Both.trans (a : Both u v x) (b : Both v w x) : Both u w x :=
  ⟨a.1.trans b.1,b.2.trans a.2⟩

lemma Both.symm (a : Both u v x) : Both v u x := ⟨a.2,a.1⟩

lemma Both.pull {p : Y → X} {y : Y} (a : Both u v (p y)) (h : ContinuousAt p y) :
    Both (u ∘ p) (v ∘ p) y := ⟨a.1.pull h,a.2.pull h⟩

lemma Both.descend {p : Y → X} {y : Y} (h : map p (𝓝 y) = 𝓝 (p y))
    (a : Both (u ∘ p) (v ∘ p) y) : Both u v (p y) :=
  ⟨Step.descend h a.1,Step.descend h a.2⟩

lemma Both.eq {w' : X → E} (h : ∀ᶠ y in 𝓝 x, u y = (w' y : E)) : Both u w' x :=
  ⟨Step.reg contDiff_id h,Step.reg contDiff_id (h.mono fun _ e => e.symm)⟩

lemma Both.pair {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {t : X → H}
    (a : Both u v x) (b : Both w t x) :
    Both (fun y => (u y,w y)) (fun y => (v y,t y)) x :=
  ⟨((Step.reg contDiff_fst (Eventually.of_forall fun _ => rfl)).trans a.1).pair
    ((Step.reg contDiff_snd (Eventually.of_forall fun _ => rfl)).trans b.1),
   ((Step.reg contDiff_fst (Eventually.of_forall fun _ => rfl)).trans a.2).pair
    ((Step.reg contDiff_snd (Eventually.of_forall fun _ => rfl)).trans b.2)⟩

lemma Step.change {n m : ℕ} {a : X → Euclidean n} {b : X → Euclidean m}
    (h : Step a b x) : Change a b x := by
  obtain ⟨g,hg,e⟩ := h
  obtain ⟨U,hu,ou,au⟩ := mem_nhds_iff.mp hg
  exact ⟨U,ou,au,g,fun z hz => (show ContDiffAt ℝ ∞ g z from hu hz).contDiffWithinAt,e⟩

lemma ofChange {n m : ℕ} {a : X → Euclidean n} {b : X → Euclidean m}
    (h : Change a b x) : Step a b x := by
  obtain ⟨U,ou,au,g,hg,e⟩ := h
  exact ⟨g,(ou.eventually_mem au).mono fun _ hz => hg.contDiffAt (ou.mem_nhds hz),e⟩
end Local


variable {D B : Manifold} {n k m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev DChart (D : Manifold) := ModelChart D.dim D.kind D.carrier
abbrev Plain (X : Type) [TopologicalSpace X] (n : ℕ) := OpenPartialHomeomorph X (Euclidean n)

lemma compatibleBoth {c d : DChart D} (hc : c ∈ D.presentation.smoothStructure.val)
    (hd : d ∈ D.presentation.smoothStructure.val) {x : D} (a : x ∈ c.source) (b : x ∈ d.source) :
    Both (coords c) (coords d) x :=
  ⟨ofChange (SmoothManifolds.chartContDiffAt_of_compatible
      (D.presentation.smoothStructure.property.1.2 c hc d hd) a b),
    ofChange (SmoothManifolds.chartContDiffAt_of_compatible
      (D.presentation.smoothStructure.property.1.2 d hd c hc) b a)⟩

def Nice (h : X × Band → D) (c : Plain X n) :=
  ∀ z : X × Band, z.1 ∈ c.source → ∀ d ∈ D.presentation.smoothStructure.val, h z ∈ d.source →
    Both (fun w : X × Band => (c w.1,w.2.val)) (coords d ∘ h) z

lemma Nice.lift {h : X × Band → D} {p : Y → X} (hp : IsOpenEmbedding p)
    {c : Plain Y n} (a : Nice (h ∘ Prod.map p id) c) :
    Nice h (c.lift_openEmbedding hp) := by
  rintro ⟨x,t⟩ hx d hd hy
  change x ∈ (c.lift_openEmbedding hp).source at hx
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hx
  obtain ⟨y,mem,rfl⟩ := hx
  apply Both.descend ((hp.prodMap IsOpenEmbedding.id).map_nhds_eq (y,t))
  apply Both.trans _ (a (y,t) mem d hd hy)
  apply Both.eq
  filter_upwards with w
  change ((c.lift_openEmbedding hp) (p w.1),w.2.val) = (c w.1,w.2.val)
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]

def modelChartOf (c : Plain X n) : ModelChart n .euclidean X :=
  c.trans (Homeomorph.Set.univ (Euclidean n)).symm.toOpenPartialHomeomorph

lemma modelSource (c : Plain X n) {x : X} : x ∈ (modelChartOf c).source ↔ x ∈ c.source :=
  ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩

lemma Nice.change {h : X × Band → D} {a b : Plain X n}
    (ha : Nice h a) (hb : Nice h b) {x : X} (xa : x ∈ a.source) (xb : x ∈ b.source) :
    ExtendsAt (modelChartOf a) (modelChartOf b) x := by
  let t : Band := ⟨0,by norm_num⟩
  obtain ⟨d,hd,mem⟩ := D.presentation.smoothStructure.property.1.1 (h (x,t))
  have both := (ha (x,t) xa d hd mem).trans (hb (x,t) xb d hd mem).symm
  let i := fun y : X => (y,t)
  have ci : ContinuousAt i x := (continuous_id.prodMk continuous_const).continuousAt
  have s : Step a (fun y => (a y,t.val)) x :=
    Step.reg (contDiff_id.prodMk contDiff_const) (Eventually.of_forall fun _ => rfl)
  have f : Step (fun y => (b y,t.val)) b x :=
    Step.reg contDiff_fst (Eventually.of_forall fun _ => rfl)
  exact (s.trans ((both.1.pull (p := i) ci).trans f)).change


open Triangulations

lemma vertical (r : SmoothManifolds.ModelKind) (dim : m = n+1) :
    ∃ (l : Euclidean n × Band → ModelSpace m r) (g : Euclidean n × ℝ → Euclidean m)
      (q : Euclidean m → Euclidean n × ℝ), IsOpenEmbedding l ∧ ContDiff ℝ ∞ g ∧
      Isometry g ∧ (∀ z, Function.Injective (fderiv ℝ g z)) ∧ ContDiff ℝ ∞ q ∧
      Function.LeftInverse q g ∧ ∀ z, (l z).val = g (z.1,z.2.val) := by
  subst m
  obtain ⟨q,hq,li⟩ := seamVector_recover n
  cases r with
  | halfSpace => exact ⟨liftTime,seamVector,q,liftTime_open n,seamVector_smooth n,
      Assembly.seam_iso n,Restriction.seam_rank n,hq,li,fun _ => rfl⟩
  | euclidean =>
    have ht : IsOpenEmbedding (fun t : Band => 2+t.val) :=
      (Homeomorph.addLeft (2:ℝ)).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
    have hj := (joinHomeo n).isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap ht)
    exact ⟨_,seamVector,q,(Homeomorph.Set.univ _).symm.isOpenEmbedding.comp hj,
      seamVector_smooth n,Assembly.seam_iso n,Restriction.seam_rank n,hq,li,fun _ => rfl⟩

lemma Nice.ambient {h : X × Band → D} (oh : IsOpenEmbedding h) (dim : D.dim = n+1)
    {c : Plain X n} (hc : Nice h c) :
    ∃ e ∈ D.presentation.smoothStructure.val, ∃ g : Euclidean n × ℝ → Euclidean D.dim,
      ContDiff ℝ ∞ g ∧ Isometry g ∧ (∀ z, Function.Injective (fderiv ℝ g z)) ∧
      ∀ z, (z.1 ∈ c.source → h z ∈ e.source) ∧ (e (h z)).val = g (c z.1,z.2.val) := by
  obtain ⟨l,g,q,ol,dg,iso,rank,dq,li,el⟩ := vertical D.kind dim
  let : Nonempty Band := ⟨⟨0,by norm_num⟩⟩
  let : Nonempty (ModelSpace D.dim D.kind) := ⟨l (0,⟨0,by norm_num⟩)⟩
  let e : DChart D := ((c.prod (OpenPartialHomeomorph.refl Band)).trans
    (ol.toOpenPartialHomeomorph l)).lift_openEmbedding oh
  have val (z : X × Band) : (e (h z)).val = g (c z.1,z.2.val) := by
    unfold e
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact el _
  refine ⟨e,?_,g,dg,iso,rank,fun z => ⟨fun hz => ⟨z,⟨⟨hz,trivial⟩,trivial⟩,rfl⟩,val z⟩⟩
  have mx := D.presentation.smoothStructure.property
  apply (mx.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas mx.1)
    (SmoothManifolds.subset_maximalExtension mx.1)).subset
  intro d hd
  have aux (x : D) (hx : x ∈ e.source) (hy : x ∈ d.source) : Both (coords e) (coords d) x := by
    obtain ⟨z,hz,rfl⟩ := hx
    apply Both.descend (oh.map_nhds_eq z)
    refine Both.trans ?_ (hc z hz.1.1 d hd hy)
    constructor
    · apply Step.reg dq
      filter_upwards with w
      exact (congrArg q (val w)).trans (li _)
    exact Step.reg dg (Eventually.of_forall fun w => (val w).symm)
  exact ⟨change_of_extends e d (fun x hx hy => (aux x hx hy).1.change),
    change_of_extends d e (fun x hy hx => (aux x hx hy).2.change)⟩

theorem signedOfNice [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (h : X × ℝ → D) (dim : D.dim = n+1)
    (oh : IsOpenEmbedding (fun z : X × Band => h (z.1,z.2.val)))
    (cover : ∀ x : X, ∃ c : Plain X n, x ∈ c.source ∧
      Nice (fun z : X × Band => h (z.1,z.2.val)) c) :
    ∃ (C : Manifold) (g : C × ℝ → D), Closed C ∧ Assembly.Signed C D g ∧
      range (fun y => g (y,0)) = range (fun y => h (y,0)) := by
  let S := modelChartOf '' {c : Plain X n | Nice (fun z : X × Band => h (z.1,z.2.val)) c}
  have hs : IsContDiffAtlas ⊤ S := by
    apply atlas_of_extends
    · intro x
      obtain ⟨c,xc,hc⟩ := cover x
      exact ⟨_,⟨c,hc,rfl⟩,(modelSource c).mpr xc⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ x xa xb
    exact Nice.change ha hb ((modelSource a).mp xa) ((modelSource b).mp xb)
  let C := fromAtlas (BoundaryPresentation.fullModel n) (fun _ => rfl) S hs
  refine ⟨C,h,⟨inferInstanceAs (CompactSpace X),?_⟩,⟨oh,?_⟩,rfl⟩
  · rw [Assembly.boundary_eq]
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a,ha,xa⟩ := hs.1 x
    exact (fromAtlas_boundary (BoundaryPresentation.fullModel n) (fun _ => rfl) S hs ha xa).mp hx
  intro x
  obtain ⟨c,xc,hc⟩ := cover x
  obtain ⟨e,he,g,dg,iso,rank,v⟩ := hc.ambient oh dim
  have mc : modelChartOf c ∈ C.presentation.smoothStructure.val :=
    SmoothManifolds.subset_maximalExtension hs ⟨c,hc,rfl⟩
  exact ⟨_,Assembly.base_chart ⟨e,he,rfl⟩,_,⟨_,mc,rfl⟩,(modelSource c).mpr xc,g,dg,iso,rank,
    fun z hz => ⟨fun a => (v (z.1,⟨z.2,hz⟩)).1 ((modelSource c).mp a),(v (z.1,⟨z.2,hz⟩)).2⟩⟩


def closedChart (hb : Closed B) {c : DChart B} (hc : c ∈ B.presentation.smoothStructure.val) :
    Plain B.carrier B.dim where
  toPartialEquiv := c.extend B.model
  open_source := by rw [c.extend_source]; exact c.open_source
  open_target := by
    rw [← PartialEquiv.image_source_eq_target,c.extend_source]
    have e : (c.extend B.model : B → Euclidean B.dim) = coords c := funext fun y => B.inclusion _
    rw [e]
    exact Assembly.chart_open hb (Assembly.base_chart ⟨c,hc,rfl⟩)
  continuousOn_toFun := c.continuousOn_extend
  continuousOn_invFun := c.continuousOn_extend_symm

lemma oldNice (hb : Closed B) (dim : D.dim = B.dim+1)
    {f : B × ℝ → D} (sg : Assembly.Signed B D f) {s : ℝ} (ps : 0 < s) (le : s ≤ 1)
    (x : B) : ∃ c : Plain B.carrier B.dim, x ∈ c.source ∧
      Nice (fun z : B × Band => f (z.1,s*z.2.val)) c := by
  obtain ⟨a,⟨_,e,he,sub,ec⟩,_,⟨c,hc,rfl⟩,xc,g,dg,_,rank,eq⟩ := sg.2 x
  let b := closedChart hb hc
  have src : b.source = c.source := c.extend_source
  refine ⟨b,src.symm ▸ (show x ∈ c.source from xc),?_⟩
  let h := fun z : B × Band => f (z.1,s*z.2.val)
  have ts (t : Band) : s*t.val ∈ Ioo (-1:ℝ) 1 := by
    apply abs_lt.mp
    rw [abs_mul,abs_of_pos ps]
    exact (mul_lt_of_lt_one_right ps (abs_lt.mpr t.property)).trans_le le
  have ch : Continuous h := sg.1.continuous.comp
    (continuous_fst.prodMk ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk
      (fun z : B × Band => ts z.2)))
  intro z hz d hd hy
  have ez : h z ∈ e.source := sub ((eq (z.1,s*z.2.val) (ts _)).1 (show z.1 ∈ c.source from src ▸ hz))
  refine Both.trans ?_ ((compatibleBoth he hd ez hy).pull (p := h) ch.continuousAt)
  let u := fun w : B × Band => (b w.1,s*w.2.val)
  have scale : Both (fun w : B × Band => (b w.1,w.2.val)) u z := by
    constructor
    · exact Step.reg (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
        (Eventually.of_forall fun _ => rfl)
    apply Step.reg (contDiff_fst.prodMk (contDiff_snd.div_const s))
    filter_upwards with w
    exact Prod.ext rfl (mul_div_cancel_left₀ _ ps.ne')
  refine scale.trans ?_
  have val (w : B × Band) : g (u w) = (coords e ∘ h) w := by
    have v := (eq (w.1,s*w.2.val) (ts _)).2
    rw [ec] at v
    have eb : b w.1 = (c w.1).val := B.inclusion _
    unfold u
    rw [eb]
    exact v.symm
  refine ⟨Step.reg dg (Eventually.of_forall val),?_⟩
  have dims : Module.finrank ℝ (Euclidean B.dim × ℝ) = Module.finrank ℝ (Euclidean D.dim) := by
    simp [Euclidean,Module.finrank_prod,dim]
  obtain ⟨q,hq,_,li,_⟩ := smoothInverse (f := g) (x := u z)
    (Eventually.of_forall fun _ => dg.contDiffAt) (val z)
    ⟨rank _,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp (rank _)⟩
  have cu : ContinuousAt u z := ((b.continuousAt hz).comp continuousAt_fst).prodMk
    (continuousAt_const.mul (continuous_subtype_val.continuousAt.comp continuousAt_snd))
  refine ⟨q,hq,?_⟩
  filter_upwards [cu.eventually li] with w hw
  exact (congrArg q (val w).symm).trans hw


open CoreSpec Enlargement
open SmoothManifolds.SphereTorusData (hemisphereAtlas squareSum insertRoot)

lemma sphereNice (x : CoreSpec.Sphere (k+1)) :
    ∃ c : Plain (CoreSpec.Sphere (k+1)) k, x ∈ c.source ∧
      ∀ y ∈ c.source, Both c Subtype.val y := by
  let p := RelativeCore.sphereCoordinates k
  obtain ⟨e,⟨i,s,_,et,ev,ei⟩,xe⟩ :=
    (SmoothManifolds.SphereTorus.sphereManifold k).2.1.1 (p x)
  let c : Plain (CoreSpec.Sphere (k+1)) k :=
    (p.toOpenPartialHomeomorph.trans e).trans (Homeomorph.Set.univ _).toOpenPartialHomeomorph
  have src (y) : y ∈ c.source ↔ p y ∈ e.source :=
    ⟨fun h => h.1.2,fun h => ⟨⟨trivial,h⟩,trivial⟩⟩
  refine ⟨c,(src x).mpr xe,?_⟩
  intro y hy
  constructor
  · let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (k+1) => ℝ)).symm
    have ball : squareSum (c y) < 1 := by
      have mem := e.map_source ((src y).mp hy)
      rw [et] at mem
      exact mem
    have op : IsOpen {v : Euclidean k | squareSum v < 1} :=
      isOpen_lt (SmoothManifolds.SphereTorus.continuous_squareSum k) continuous_const
    refine ⟨L ∘ insertRoot i s,?_,?_⟩
    · filter_upwards [op.mem_nhds ball] with v hv
      exact L.contDiff.contDiffAt.comp v
        ((SmoothManifolds.SphereTorus.contDiffOn_insertRoot i s).contDiffAt (op.mem_nhds hv))
    filter_upwards [c.open_source.mem_nhds hy] with w hw
    have mem := (src w).mp hw
    have h := ei _ (e.map_source mem)
    rw [e.left_inv mem] at h
    exact congrArg L h.symm
  apply Step.reg (RelativeCore.dropCoord i).contDiff
  filter_upwards [c.open_source.mem_nhds hy] with w hw
  exact (ev _ ((src w).mp hw)).symm

lemma baseNice (x : Base k) :
    ∃ c : Plain (Base k) (2*k), x ∈ c.source ∧ ∀ z : Base k × Band, z.1 ∈ c.source →
      Both (fun w : Base k × Band => (c w.1,w.2.val)) encode z := by
  obtain ⟨a,xa,ha⟩ := sphereNice x.1
  obtain ⟨b,xb,hb⟩ := sphereNice x.2
  let l : (Euclidean k × Euclidean k) ≃L[ℝ] Euclidean (2*k) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,Module.finrank_prod,two_mul])
  let c := (a.prod b).trans l.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨c,⟨⟨xa,xb⟩,trivial⟩,?_⟩
  intro z hz
  have s : Both c (fun w => (a w.1,b w.2)) z.1 :=
    ⟨Step.reg l.symm.contDiff (Eventually.of_forall fun _ => l.symm_apply_apply _),
      Step.reg l.contDiff (Eventually.of_forall fun _ => rfl)⟩
  have t := ((ha z.1.1 hz.1.1).pull (p := Prod.fst) (y := z.1) continuousAt_fst).pair
    ((hb z.1.2 hz.1.2).pull (p := Prod.snd) (y := z.1) continuousAt_snd)
  have r : Both (fun w : Base k × Band => w.2.val) (fun w => w.2.val) z :=
    Both.eq (Eventually.of_forall fun _ => rfl)
  exact ((s.trans t).pull (p := Prod.fst) (y := z) continuousAt_fst).pair r


variable {M : Manifold} {j : M → D} {a : Fin m → Tube M (k+1) (k+1)} {Z : Set D}

lemma bandBoth (hd : Closed D) (P : Enlargement D j a Z) (i : Fin m)
    (z : Base k × Band) (d : DChart D) (md : d ∈ D.presentation.smoothStructure.val)
    (yd : P.band i z ∈ d.source) : Both encode (coords d ∘ P.band i) z := by
  let y := P.band i z
  let e := fullChart hd y
  have ey : y ∈ e.source := mem_extChartAt_source y
  have b : Both e (coords d) y := by
    let c := chartAt (CSpace D) y
    have eq : (e : D → Euclidean D.dim) = coords c := funext fun w => D.inclusion _
    rw [eq]
    exact compatibleBoth (D.compatible (chart_mem_atlas _ y)) md (mem_chart_source _ y) yd
  refine Both.trans ?_ (b.pull (p := P.band i) (y := z) (P.band_open i).continuous.continuousAt)
  obtain ⟨val,_,sm,inv⟩ := P.bandCoordinates i z
  constructor
  · refine ⟨e ∘ P.enter i,?_,Eventually.of_forall fun w => congrArg e (P.bandCoordinates i w).1⟩
    have mem : P.enter i (encode z) ∈ e.source := val.symm ▸ ey
    filter_upwards [sm,sm.self_of_nhds.continuousAt.eventually (e.open_source.eventually_mem mem)]
      with w hw ew
    have ce : ContMDiffAt D.model 𝓘(ℝ,Euclidean D.dim) ∞ e (P.enter i w) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source D.model]; exact ew)
    exact (ce.comp w hw).contDiffAt
  refine ⟨P.leave i ∘ e.symm,?_,?_⟩
  · have t : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      have h := (e.symm.continuousAt (e.map_source ey)).tendsto
      rwa [e.left_inv ey] at h
    filter_upwards [t.eventually inv,e.open_target.eventually_mem (e.map_source ey)] with w hw ew
    have ce : ContMDiffAt 𝓘(ℝ,Euclidean D.dim) D.model ∞ e.symm w :=
      (contMDiffOn_extChartAt_symm y).contMDiffAt (e.open_target.mem_nhds ew)
    exact (hw.comp w ce).contDiffAt
  filter_upwards [(P.band_open i).continuous.continuousAt.eventually
    (e.open_source.eventually_mem ey)] with w hw
  exact (congrArg (P.leave i) (e.left_inv hw)).trans (P.bandCoordinates i w).2.1


lemma componentOpen (i : Fin m) :
    IsOpenEmbedding (fun x : Base k => (Sum.inr (i,x) : JointBase B m k)) := by
  have o : IsOpenEmbedding (Prod.mk i : Base k → Fin m × Base k) := by
    refine ⟨isEmbedding_prodMkRight i,?_⟩
    rw [show range (Prod.mk i : Base k → Fin m × Base k) = Prod.fst ⁻¹' {i} by
      ext ⟨j,x⟩
      simp [eq_comm]]
    exact (isOpen_discrete _).preimage continuous_fst
  exact IsOpenEmbedding.inr.comp o

theorem jointCollar : JointCollar := by
  intro M D B m k j a Z _ dim hd hb db f sg mark P
  let : CompactSpace B := hb.1
  obtain ⟨s,ps,le,oh⟩ := P.together_open hb f sg mark
  let h := fun z : JointBase B m k × Band => P.together f s (z.1,z.2.val)
  have cover : ∀ x : JointBase B m k, ∃ c : Plain (JointBase B m k) (2*k),
      x ∈ c.source ∧ Nice h c := by
    rintro (x|⟨i,x⟩)
    · rw [← db]
      obtain ⟨c,xc,hc⟩ := oldNice hb (dim.trans (congrArg Nat.succ db.symm)) sg ps le x
      refine ⟨_,?_,Nice.lift (h := h) IsOpenEmbedding.inl hc⟩
      exact ⟨x,xc,rfl⟩
    obtain ⟨c,xc,hc⟩ := baseNice x
    have nc : Nice (P.band i) c := fun z hz d md yd =>
      (hc z hz).trans (bandBoth hd P i z d md yd)
    refine ⟨_,?_,Nice.lift (h := h) (componentOpen i) nc⟩
    exact ⟨x,xc,rfl⟩
  obtain ⟨C,g,hc,hg,eq⟩ := signedOfNice (P.together f s) dim oh cover
  exact ⟨C,g,hc,hg,eq.trans ((P.together_zero f s).trans (by rw [mark]))⟩


theorem adapted : TubeAdaptedSpec.adapted := ofJointCollar jointCollar

end IndexGeometry.TOP08.TubeAdapted
