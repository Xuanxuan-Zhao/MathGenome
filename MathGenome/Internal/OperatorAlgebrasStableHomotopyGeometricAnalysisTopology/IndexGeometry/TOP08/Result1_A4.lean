import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Admissible
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import Mathlib.Analysis.Normed.Affine.Convex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CubeExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_A4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Coverage
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Metric Filter Topology Classical
namespace IndexGeometry.TOP08.Assembly
open Refinement Structures PolyMetric Coverage
open private image_nhds ball_cover from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Coverage

variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [T2Space X] {A : Set (Patch X F)} {K : Mesh E}
  {f : E → X} {a : Patch X F}

omit [T2Space X] in
/-- Control coverage in the coordinates in which the change is made.
Only the portion inside the closed working region needs estimates. -/
lemma retain (hA : ChartFamily A) (hf : Admissible A K f) (ha : a ∈ A)
    (ho : IsOpen (a.coord '' a.dom)) {T : Set X} (hc : IsCompact T)
    (ht : T ⊆ a.dom) (hi : T ⊆ interior (f '' space K)) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ y ∈ T, ∀ L, Subdivision K L → ∀ u h D,
      SmallChange L u δ → Changed (space K) D a f h u → y ∈ interior (h '' space K) := by
  obtain ⟨C,ρ,hC,hρ,_,lip⟩ := PolyMetric.metric E _ (poly_space K)
  apply hc.eventually_forall_of_forall_eventually
  intro y hy
  have hay := ht hy
  have hyi := hi hy
  obtain ⟨x,hx,rfl⟩ := interior_subset hyi
  obtain ⟨U,hu,c,b,hc',_,hl⟩ := (hf.2 a ha).1 x hx hay
  have cf := continuousOn_iff_continuous_domRestrict.mpr hf.1.continuous
  let D := space K ∩ (U ∩ ball x (ρ/2)) ∩ f ⁻¹' a.dom
  have hn : D ∈ 𝓝[space K] x :=
    inter_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (inter_mem hu (ball_mem_nhds x (half_pos hρ)))))
      ((cf x hx).preimage_mem_nhdsWithin ((hA.2.1 a ha).1.mem_nhds hay))
  have hd := image_nhds hf.1 hx (mem_interior_iff_mem_nhds.mp hyi) hn
  have hv := image_nhds (hA.2.1 a ha).2 hay (ho.mem_nhds (mem_image_of_mem _ hay))
    (mem_nhdsWithin_of_mem_nhds hd)
  rw [image_image] at hv
  obtain ⟨r,hr,hrD⟩ := nhds_basis_closedBall.mem_iff.mp hv
  let W := a.dom ∩ a.coord ⁻¹' closedBall (a.coord (f x)) (r/2)
  have hw : W ∈ 𝓝 (f x) := inter_mem ((hA.2.1 a ha).1.mem_nhds hay)
    ((coord_cont hA ha hay).preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hr)))
  let d := min (r/2) (c/2)
  have dp : 0 < d := lt_min (half_pos hr) (half_pos hc')
  have small : ∀ᶠ δ : ℝ in 𝓝 0, C*δ < d :=
    (continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds (by simpa using dp))
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (inter_mem small (gt_mem_nhds dp)) (interior_mem_nhds.mpr hw)]
    with p hp
  intro L sub u h S sc ch
  apply interior_mono _ hp.2
  have hδ : 0 ≤ p.1 := (norm_nonneg _).trans (sc.2.1 x (sub.1.symm ▸ hx)).le
  have bound := lip F L sub.1 u p.1 hδ (sub.1 ▸ sc.1) sc.bound
  have bu : Budget D u d := by
    refine ⟨1,fun _ => u,fun _ => d,by simp,by simp,fun _ => ⟨?_,?_⟩⟩
    · exact fun z hz => (sc.2.1 z (sub.1.symm ▸ hz.1.1)).le.trans (le_of_lt hp.1.2)
    intro z hz w hww
    have hdist : dist z w < ρ := by
      linarith [dist_triangle_right z w x,mem_ball.mp hz.1.2.2,mem_ball.mp hww.1.2.2]
    exact (bound z hz.1.1 w hww.1.1 hdist).trans
      (mul_le_mul_of_nonneg_right (le_of_lt hp.1.1) dist_nonneg)
  have lower : ∀ i ∈ D, ∀ j ∈ D, c * dist i j ≤ dist (a.coord (f i)) (a.coord (f j)) :=
    fun i hi j hj => (hl i ⟨hi.1.1,hi.1.2.1⟩ j ⟨hj.1.1,hj.1.2.1⟩).1
  intro z hz
  obtain ⟨i,hi,he⟩ := ball_cover hr hrD lower bu le_rfl hz.2
  obtain ⟨hm,eq⟩ := (ch.local_eq cf hA ha hi.1.1 hi.2).self_of_nhdsWithin hi.1.1
  exact ⟨i,hi.1.1,injOn_iff_injective.mpr (hA.2.1 a ha).2.injective hm hz.1 (eq.trans he)⟩

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- The small chart is a restriction of a larger chart with the same
coordinate function. This provides uniform room for coverage estimates. -/
def Box (A : Set (Patch X F)) (Z U : Set X) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a.coord = b.coord ∧ closure a.dom ⊆ b.dom ∧
    IsOpen (b.coord '' b.dom) ∧ Disjoint Z a.dom ∧
    ∃ (V : Set F) (i : F → X), IsOpen V ∧ ContinuousOn i V ∧
      MapsTo a.coord a.dom V ∧ MapsTo i V a.dom ∧ InvOn i a.coord a.dom V ∧
      ∃ Q R : Set F, Poly Q ∧ IsCompact R ∧ Q ⊆ interior R ∧ R ⊆ V ∧
        IsCompact U ∧ U ⊆ interior (i '' Q)

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Track the original protected faces using a single linear projection
back to the initial coordinates, even as the ambient space grows. -/
def Stage (A : Set (Patch X F)) (P : Set G) (p : G → X) (D : Set (Set G)) (T : Set X) :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (K : Mesh E) (f : E → X) (j : G → E) (π : E →ₗ[ℝ] G),
    Admissible A K f ∧ T ⊆ interior (f '' space K) ∧ MapsTo j P (space K) ∧
    (∀ z ∈ P, π (j z) = z ∧ f (j z) = p z) ∧
    ∀ B ∈ D, Respects K (j '' B)

variable {P : Set G} {p : G → X} {D : Set (Set G)} {T U : Set X}

lemma advance (hA : ChartFamily A) (fin : D.Finite) (hc : IsCompact T)
    (st : Stage A P p D T) (box : Box A (p '' P) U) :
    Stage A P p D (T ∪ U) := by
  obtain ⟨E,ng,ns,fd,K,f,j,π,hf,hi,hj,ep,res⟩ := st
  obtain ⟨a,ha,b,hb,eq,cl,op,dis,V,i,hv,ci,ma,mi,inv,Q,R,pq,cr,qr,rv,_,hu⟩ := box
  have fam : Family (space K) ((fun B => j '' B) '' D) := by
    refine ⟨poly_space K,fin.image _,?_⟩
    rintro _ ⟨B,hB,rfl⟩
    exact ⟨⟨part K _,K.fin.subset (fun _ hs => hs.1),res B hB⟩,(res B hB).subset⟩
  have keep := retain hA hf hb op (hc.inter_right (isClosed_closure (s := a.dom)))
    (inter_subset_right.trans cl) (inter_subset_left.trans hi)
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd,ke⟩ := (pos.and (keep.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨L,h,u,S,sub,_,_,sc,ch,_,away,M,g,l,k,_,_,el,ek,em,_,_,full,hg⟩ :=
    CubeExtension.extend E F X A hA K f hf a ha V i hv ci ma mi inv Q R pq cr qr rv
      _ fam δ hd
  have cb : Changed (space K) S b f h u := by
    refine ⟨ch.1,fun x hx => ⟨cl (subset_closure (ch.2 x hx).1),?_⟩⟩
    rw [← eq]
    exact (ch.2 x hx).2
  have ml : MapsTo l (space K) (space M) := fun x hx => by
    rw [em]; exact Or.inl ⟨x,hx,rfl⟩
  have im : h '' space K ⊆ g '' space M := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨l x,ml hx,(el x hx).2⟩
  refine ⟨_,inferInstance,inferInstance,inferInstance,M,g,l ∘ j,
    π.comp (LinearMap.fst ℝ E (F × ℝ)),hg,union_subset ?_ ?_,ml.comp hj,?_,?_⟩
  · apply Subset.trans _ (interior_mono im)
    intro y hy
    by_cases hy' : y ∈ closure a.dom
    · exact ke y ⟨hy,hy'⟩ L sub u h S sc cb
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.mp (hi hy))
      (isClosed_closure.isOpen_compl.mem_nhds hy'))
    rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x,hx,away x hx (fun h => hn (subset_closure h))⟩
  · apply hu.trans (interior_mono _)
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨k y,by rw [em]; exact Or.inr ⟨y,hy,rfl⟩,(ek y hy).2⟩
  · intro z hz
    change π (l (j z)).1 = z ∧ g (l (j z)) = p z
    rw [(el _ (hj hz)).1,(el _ (hj hz)).2,away _ (hj hz) _,(ep z hz).2]
    · exact ⟨(ep z hz).1,rfl⟩
    · rw [(ep z hz).2]
      exact disjoint_left.mp dis (mem_image_of_mem p hz)
  · intro B hB
    rw [Set.image_comp]
    exact (full _ ⟨B,hB,rfl⟩).1

theorem assemble [CompactSpace X] (hA : ChartFamily A) (fin : D.Finite)
    (hc : IsCompact T) (st : Stage A P p D T)
    (cover : ∀ x ∈ (interior T)ᶜ, ∃ U, Box A (p '' P) U ∧ x ∈ interior U) :
    Stage A P p D univ := by
  let B := {U | Box A (p '' P) U}
  have cov : (interior T)ᶜ ⊆ ⋃ U ∈ B, interior U := fun x hx =>
    by obtain ⟨U,hU,hu⟩ := cover x hx; exact mem_iUnion₂.mpr ⟨U,hU,hu⟩
  obtain ⟨C,sub,fc,cc⟩ := isOpen_interior.isClosed_compl.isCompact.elim_finite_subcover_image
    (c := interior) (fun _ _ => isOpen_interior) cov
  have aux : ∀ H : Set (Set X), H.Finite → H ⊆ B →
      IsCompact (T ∪ ⋃ U ∈ H, U) ∧ Stage A P p D (T ∪ ⋃ U ∈ H, U) := by
    intro H fh
    induction H, fh using Set.Finite.induction_on with
    | empty => simp [hc, st]
    | @insert U H _ _ ih =>
      intro su
      obtain ⟨comp,stage⟩ := ih (insert_subset_iff.mp su).2
      have box : Box A (p '' P) U := (insert_subset_iff.mp su).1
      have nextStage := advance hA fin comp stage box
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cu,_⟩ := box
      rw [biUnion_insert, ← union_assoc, union_right_comm]
      exact ⟨comp.union cu,nextStage⟩
  have eq : (T ∪ ⋃ U ∈ C, U) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ interior T
    · exact Or.inl (interior_subset h)
    obtain ⟨U,hu,hx⟩ := mem_iUnion₂.mp (cc h)
    exact Or.inr (mem_iUnion₂.mpr ⟨U,hu,interior_subset hx⟩)
  exact eq ▸ (aux C fc sub).2

open IndexGeometry.GEO12 IndexGeometry.TOP05.CollarSpec SmoothManifolds.ModelData
open scoped ContDiff
variable {M : Manifold}

lemma boundary_eq (M : Manifold) : M.model.boundary M = Boundary M := by
  ext x
  have hr : range M.model = modelSet M.dim M.kind := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      rw [M.inclusion]
      exact q.property
    · exact fun h => ⟨⟨p,h⟩,M.inclusion _⟩
  rw [SmoothManifolds.intrinsicBoundary_iff_chart M.presentation _
    (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ _),
    SmoothManifolds.mem_modelFace_iff_not_mem_interior]
  change M.model.IsBoundaryPoint x ↔ _
  rw [M.model.isBoundaryPoint_iff_not_isInteriorPoint, ModelWithCorners.IsInteriorPoint,hr,
    TOP05.Collars.ext_value]

def charts (M : Manifold) : Set (Patch M (Euclidean M.dim)) :=
  {a | IsOpen a.dom ∧ ∃ c ∈ M.presentation.smoothStructure.val,
    a.dom ⊆ c.source ∧ a.coord = fun x => (c x).val}

lemma base_chart : patches M.presentation.smoothStructure.val ⊆ charts M := by
  rintro _ ⟨c,hc,rfl⟩
  exact ⟨c.open_source,c,hc,Subset.rfl,rfl⟩

lemma chart_embed {a : Patch M (Euclidean M.dim)} (ha : a ∈ charts M) :
    IsEmbedding (a.dom.domRestrict a.coord) := by
  obtain ⟨_,c,_,sub,eq⟩ := ha
  rw [eq]
  exact IsEmbedding.subtypeVal.comp (c.isEmbedding_restrict.comp (.inclusion sub))

lemma chart_open (hm : Closed M) {a : Patch M (Euclidean M.dim)} (ha : a ∈ charts M) :
    IsOpen (a.coord '' a.dom) := by
  obtain ⟨op,c,hc,sub,eq⟩ := ha
  rw [eq]
  have h : IsOpen (c '' a.dom) := c.isOpen_image_of_subset_source op sub
  rw [show (fun x => (c x).val) = Subtype.val ∘ c from rfl, image_comp]
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hi : (c x).val ∈ interior (modelSet M.dim M.kind) := by
    by_contra hn
    have hb := (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation c hc x (sub hx)).mpr
      ((SmoothManifolds.mem_modelFace_iff_not_mem_interior _).mpr hn)
    change x ∈ Boundary M at hb
    rw [← boundary_eq,hm.2] at hb
    exact hb
  have hh := IsEmbedding.subtypeVal.isInducing.image_mem_nhdsWithin
    (h.mem_nhds (mem_image_of_mem c hx))
  rw [Subtype.range_val, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at hh
  exact hh

lemma family (hm : Closed M) : ChartFamily (charts M) := by
  refine ⟨fun x => ⟨_,base_chart ⟨_,M.compatible (chart_mem_atlas _ x),rfl⟩,
    mem_chart_source _ x⟩,fun a ha => ⟨ha.1,chart_embed ha⟩,?_⟩
  intro a ha b hb x hx
  have trans : ∀ e ∈ charts M, ∀ d ∈ charts M, x ∈ e.dom → x ∈ d.dom →
      TOP05.Collars.Change e.coord d.coord x := by
    rintro e ⟨_,c,hc,sc,ec⟩ d ⟨_,q,hq,sq,eq⟩ he hd
    rw [ec,eq]
    exact SmoothManifolds.chartContDiffAt_of_compatible
      (M.presentation.smoothStructure.property.1.2 c hc q hq) (sc he) (sq hd)
  obtain ⟨U,ou,xu,g,dg,eg⟩ := trans a ha b hb hx.1 hx.2
  obtain ⟨V,ov,xv,k,dk,ek⟩ := trans b hb a ha hx.2 hx.1
  refine ⟨g,?_,?_,eg.symm⟩
  · filter_upwards [ou.mem_nhds xu] with y hy
    exact dg.contDiffAt (ou.mem_nhds hy)
  have e : k ∘ g =ᶠ[𝓝 (a.coord x)] id := by
    have h := image_nhds (chart_embed ha) hx.1
      ((chart_open hm ha).mem_nhds (mem_image_of_mem _ hx.1))
      (mem_nhdsWithin_of_mem_nhds (eg.and ek))
    filter_upwards [h] with z hz
    obtain ⟨y,⟨h1,h2⟩,rfl⟩ := hz
    exact (congrArg k h1).trans h2
  have g' := (dg.contDiffAt (ou.mem_nhds xu)).differentiableAt (by simp)
  have k' : DifferentiableAt ℝ k (g (a.coord x)) := by
    rw [eg.eq_of_nhds]
    exact (dk.contDiffAt (ov.mem_nhds xv)).differentiableAt (by simp)
  have der := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ k' g',fderiv_id] at der
  have inj : Function.Injective (fderiv ℝ g (a.coord x)) := by
    intro v w he
    have h := congrArg (fderiv ℝ k (g (a.coord x))) he
    change ((fderiv ℝ k (g (a.coord x))).comp (fderiv ℝ g (a.coord x))) v =
      ((fderiv ℝ k (g (a.coord x))).comp (fderiv ℝ g (a.coord x))) w at h
    rwa [der] at h
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

lemma boxes (hm : Closed M) {Z : Set M} (hz : IsClosed Z) {x : M} (hx : x ∉ Z) :
    ∃ U, Box (charts M) Z U ∧ x ∈ interior U := by
  let : CompactSpace M := hm.1
  obtain ⟨b,hb,xb⟩ := (family hm).1 x
  obtain ⟨H,ch,xh,sh⟩ := exists_compact_subset (hb.1.inter hz.isOpen_compl) ⟨xb,hx⟩
  let a : Patch M (Euclidean M.dim) := ⟨interior H,b.coord⟩
  have sub : closure a.dom ⊆ b.dom ∩ Zᶜ :=
    (closure_minimal interior_subset ch.isClosed).trans sh
  obtain ⟨c,hc,sc,eq⟩ := hb.2
  have ha : a ∈ charts M :=
    ⟨isOpen_interior,c,hc,fun _ hy => sc (sh (interior_subset hy)).1,eq⟩
  let V := a.coord '' a.dom
  have ov := chart_open hm ha
  have xa : x ∈ a.dom := xh
  let e := c.extend M.model
  have se : a.dom ⊆ e.source := by
    rw [show e.source = c.source from c.extend_source]
    exact fun _ hy => sc (sh (interior_subset hy)).1
  have ev : a.coord = ⇑e := by
    change b.coord = _
    rw [eq]
    exact funext fun y => (M.inclusion (c y)).symm
  have left : LeftInvOn e.symm a.coord a.dom := by rw [ev]; exact fun _ hy => e.left_inv (se hy)
  have ci : ContinuousOn e.symm V := by
    apply c.continuousOn_extend_symm.mono
    rintro _ ⟨y,hy,rfl⟩
    rw [ev]
    exact e.map_source (se hy)
  obtain ⟨R,cr,xr,rv⟩ := exists_compact_subset ov (mem_image_of_mem _ xa)
  obtain ⟨v,xq,qr⟩ := exists_mem_interior_convexHull_affineBasis
    (mem_interior_iff_mem_nhds.mp (show a.coord x ∈ interior (interior R) by simpa using xr))
  let Q := convexHull ℝ (range v)
  have pq : Poly Q := by
    simpa [hull,Q] using poly_hull (finite_range v).toFinset
  have xi : x ∈ interior (e.symm '' Q) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (inter_mem (ha.1.mem_nhds xa)
      ((coord_cont (family hm) ha xa).preimage_mem_nhds (mem_interior_iff_mem_nhds.mp xq)))
    exact fun y hy => ⟨_,hy.2,left hy.1⟩
  obtain ⟨U,cu,xu,su⟩ := exists_compact_subset isOpen_interior xi
  refine ⟨U,⟨a,ha,b,hb,rfl,sub.trans inter_subset_left,chart_open hm hb,
    disjoint_left.mpr (fun _ h hy => (sub (subset_closure hy)).2 h),
    V,e.symm,ov,ci,fun _ hy => mem_image_of_mem _ hy,?_,⟨left,?_⟩,Q,R,pq,cr,qr,rv,cu,su⟩,xu⟩
  · rintro _ ⟨y,hy,rfl⟩
    rwa [left hy]
  · rintro _ ⟨y,hy,rfl⟩
    rw [left hy]

theorem finish (hm : Closed M) {p : G → M} {T : Set M} (fin : D.Finite)
    (hc : IsCompact T) (st : Stage (charts M) P p D T)
    (hz : IsClosed (p '' P)) (hP : p '' P ⊆ interior T) :
    Stage (charts M) P p D univ := by
  let : CompactSpace M := hm.1
  exact assemble (family hm) fin hc st fun x hx => boxes hm hz (fun h => hx (hP h))

open Admissibility

def vertices {V : Type} (L : Structures.Complex V) (h : L.faces.Finite) : Finset V :=
  h.toFinset.biUnion id

lemma vertices_sub {V : Type} {L : Structures.Complex V} (h : L.faces.Finite)
    {s : Finset V} (hs : s ∈ L.faces) : s ⊆ vertices L h :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨s,h.mem_toFinset.mpr hs,hi⟩

lemma compact_real {V : Type} {L : Structures.Complex V} (h : L.faces.Finite) :
    IsCompact (realization L) := by
  apply (isCompact_univ_pi (fun _ : V => isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
    (h.isClosed_biUnion fun s _ => closed_face s)
  intro x hx i _
  obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
  refine ⟨hx.1 i,?_⟩
  by_cases hi : i ∈ s
  · exact (Finset.single_le_sum (f := x) (fun j _ => hx.1 j) hi).trans_eq hx.2.2
  · rw [hx.2.1 _ hi]; exact zero_le_one

def eval (K : Mesh E) : (E → ℝ) →ₗ[ℝ] E :=
  ∑ i ∈ vertices K.toComplex K.fin, (LinearMap.proj i).smulRight i

lemma eval_face {s : Finset E} (hs : s ∈ K.faces) {x : E → ℝ} (hx : x ∈ faceSet s) :
    eval K x = ∑ i ∈ s, x i • i := by
  simp only [eval,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  exact (Finset.sum_subset (vertices_sub (L := K.toComplex) K.fin hs)
    (fun i _ hi => by rw [hx.2.1 i hi,zero_smul])).symm

lemma eval_hull {s : Finset E} (hs : s ∈ K.faces) :
    eval K '' faceSet s = hull s := by
  ext z
  rw [hull,Finset.mem_convexHull']
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,fun i _ => hx.1 i,hx.2.2,(eval_face hs hx).symm⟩
  rintro ⟨w,hw,sw,ew⟩
  let x := fun i => if i ∈ s then w i else 0
  have ex : ∀ i ∈ s, x i = w i := fun i hi => ite_eq_left hi
  have hx : x ∈ faceSet s := by
    refine ⟨fun i => ?_,fun i hi => ite_eq_right hi,(Finset.sum_congr rfl ex).trans sw⟩
    dsimp [x]
    split
    · exact hw _ ‹_›
    · exact le_rfl
  exact ⟨x,hx,(eval_face hs hx).trans ((Finset.sum_congr rfl
    (fun i hi => congrArg (· • i) (ex i hi))).trans ew)⟩

lemma eval_space (K : Mesh E) : eval K '' realization K.toComplex = space K := by
  unfold realization space
  rw [image_iUnion₂]
  exact iUnion₂_congr fun s hs => eval_hull (K := K) hs

lemma eval_inj_face {s : Finset E} (hs : s ∈ K.faces) : InjOn (eval K) (faceSet s) := by
  intro x hx y hy he
  rw [eval_face hs hx,eval_face hs hy] at he
  ext i
  by_cases hi : i ∈ s
  · exact (K.indep s hs).eq_of_sum_eq_sum_subtype (hx.2.2.trans hy.2.2.symm) he i hi
  rw [hx.2.1 i hi,hy.2.1 i hi]

lemma eval_inj (K : Mesh E) : InjOn (eval K) (realization K.toComplex) := by
  intro x hx y hy he
  obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨t,ht,hy⟩ := mem_iUnion₂.mp hy
  have hm : eval K x ∈ hull s ∩ hull t := by
    rw [← eval_hull hs,← eval_hull ht]
    exact ⟨⟨x,hx,rfl⟩,⟨y,hy,he.symm⟩⟩
  rw [K.meet s hs t ht,← eval_hull (K.down hs Finset.inter_subset_left)] at hm
  obtain ⟨z,hz,ez⟩ := hm
  exact (eval_inj_face hs hx (face_mono Finset.inter_subset_left hz) ez.symm).trans
    (eval_inj_face ht (face_mono Finset.inter_subset_right hz) hy (ez.trans he))

def baryMap (s : Finset E) : (↥s → ℝ) →L[ℝ] E :=
  (∑ i : ↥s, (LinearMap.proj i : (↥s → ℝ) →ₗ[ℝ] ℝ).smulRight i.val).toContinuousLinearMap

lemma bary_apply (s : Finset E) (w : ↥s → ℝ) :
    baryMap s w = ∑ i, w i • i.val := by
  simp [baryMap]

lemma bary_face {s : Finset E} (hs : s ∈ K.faces) {x : E → ℝ} (hx : x ∈ faceSet s) :
    baryMap s (coords s x) = eval K x := by
  rw [bary_apply,eval_face hs hx]
  exact s.sum_attach (fun i => x i • i)

lemma bary_dir (s : Finset E) {w : ↥s → ℝ} (hw : ∑ i, w i = 0) :
    baryMap s w ∈ directions (hull s) := by
  rw [directions,direction_affineSpan,bary_apply,← Finset.weightedVSub_eq_linear_combination _ hw]
  apply vectorSpan_mono ℝ _ (weightedVSub_mem_vectorSpan hw (fun i : ↥s => i.val))
  rintro _ ⟨i,rfl⟩
  exact subset_convexHull ℝ _ i.property

lemma triangulate {f : E → M} (_hm : Closed M) (hf : Admissible (charts M) K f)
    (sur : univ ⊆ interior (f '' space K)) :
    ∃ h : Triangulation K.toComplex M, RegularTri M K.toComplex h ∧
      ∀ x, h x = f (eval K x.val) := by
  let L := K.toComplex
  let : CompactSpace ↥(realization L) := isCompact_iff_compactSpace.mp (compact_real K.fin)
  have ce : Continuous (eval K) := by
    change Continuous (fun x => eval K x)
    simp only [eval,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    fun_prop
  have me : MapsTo (eval K) (realization L) (space K) := fun x hx => (eval_space K).subset ⟨x,hx,rfl⟩
  have cf := continuousOn_iff_continuous_domRestrict.mpr hf.1.continuous
  let q := fun x : ↥(realization L) => f (eval K x.val)
  have bij : Function.Bijective q := by
    constructor
    · intro x y he
      exact Subtype.ext (eval_inj K x.property y.property
        (injOn_iff_injective.mpr hf.1.injective (me x.property) (me y.property) he))
    · intro y
      obtain ⟨z,hz,rfl⟩ := interior_subset (sur (mem_univ y))
      rw [← eval_space K] at hz
      obtain ⟨v,hv,rfl⟩ := hz
      exact ⟨⟨v,hv⟩,rfl⟩
  let h := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q bij)
    (cf.comp_continuous (ce.comp continuous_subtype_val) (fun x => me x.property))
  refine ⟨h,⟨K.fin,?_⟩,fun _ => rfl⟩
  intro s hs a ha x hx ax
  have hx' : eval K x.val ∈ hull s := by rw [← eval_hull hs]; exact ⟨_,hx,rfl⟩
  obtain ⟨g,⟨dg,eg⟩,ig⟩ := (hf.2 a (base_chart ha)).2 s hs _ hx' ax
  have hn := (cf _ (in_space hs hx')).preimage_mem_nhdsWithin
    ((base_chart ha).1.mem_nhds ax)
  have he : ∀ᶠ z in 𝓝 (eval K x.val), ContDiffAt ℝ ∞ g z ∧
      (z ∈ hull s → f z ∈ a.dom ∧ (a.coord ∘ f) z = g z) :=
    dg.and (eventually_nhdsWithin_iff.mp
      (((show ∀ᶠ z in 𝓝[space K] (eval K x.val), f z ∈ a.dom from hn).filter_mono
        (nhdsWithin_mono _ (in_space hs))).and eg))
  have ht : Tendsto (baryMap s) (𝓝 (coords s x.val)) (𝓝 (eval K x.val)) := by
    rw [← bary_face hs hx]; exact (baryMap s).continuous.continuousAt
  obtain ⟨U,hu,ou,xu⟩ := _root_.mem_nhds_iff.mp (ht.eventually he)
  refine ⟨U,ou,xu,g ∘ baryMap s,?_,?_,?_⟩
  · exact fun z hz => ((hu hz).1.comp z (baryMap s).contDiff.contDiffAt).contDiffWithinAt
  · change InjOn (fderiv ℝ (g ∘ baryMap s) (coords s x.val)) _
    rw [fderiv_comp _ ((hu xu).1.differentiableAt (by simp)) (baryMap s).differentiableAt,
      (baryMap s).fderiv,bary_face hs hx]
    intro w hw v hv e
    have eq := ig (bary_dir s hw) (bary_dir s hv) e
    rw [bary_apply,bary_apply] at eq
    exact funext fun i => (K.indep s hs).eq_of_sum_eq_sum
      (show ∑ j, w j = ∑ j, v j from Eq.trans hw (Eq.symm hv)) eq i (Finset.mem_univ _)
  · intro y hy uy
    have hy' : eval K y.val ∈ hull s := by rw [← eval_hull hs]; exact ⟨_,hy,rfl⟩
    change coords s y.val ∈ U at uy
    have H := (hu uy).2
    change baryMap s (coords s y.val) ∈ hull s → _ at H
    rw [bary_face hs hy] at H
    change f (eval K y.val) ∈ a.dom ∧ g (baryMap s (coords s y.val)) = _
    rw [bary_face hs hy]
    exact ⟨(H hy').1,(H hy').2.symm⟩

theorem closed : Specs.IndexGeometry.TOP08.Assembly.closed := by
  intro M hm
  have pe : Poly (∅ : Set ℝ) := ⟨∅,finite_empty,by simp⟩
  obtain ⟨K,ek,_⟩ := common ℝ ∅ ∅ ⟨pe,finite_empty,by simp⟩
  have emp : IsEmpty ↥(space K) := by rw [ek]; infer_instance
  have er : IsEmpty ↥(realization K.toComplex) :=
    ⟨fun x => emp.false ⟨_,(eval_space K).subset ⟨x.val,x.property,rfl⟩⟩⟩
  cases isEmpty_or_nonempty M with
  | inl he =>
    exact ⟨ℝ,K.toComplex,Homeomorph.empty,⟨K.fin,fun _ _ _ _ x => isEmptyElim x⟩⟩
  | inr hn =>
    obtain ⟨y⟩ := hn
    let p := fun _ : ℝ => y
    have hp : Admissible (charts M) K p := by
      refine ⟨(continuous_const.isClosedEmbedding (fun x _ _ => isEmptyElim x)).isEmbedding,?_⟩
      intro a ha
      exact ⟨fun x hx => emp.false ⟨x,hx⟩ |>.elim,
        fun s hs x hx => emp.false ⟨x,in_space hs hx⟩ |>.elim⟩
    have st : Stage (charts M) ∅ p ∅ ∅ :=
      ⟨ℝ,inferInstance,inferInstance,inferInstance,K,p,id,LinearMap.id,hp,empty_subset _,by simp [MapsTo],by simp,by simp⟩
    obtain ⟨E,ng,ns,fd,L,f,_,_,hf,sur,_⟩ :=
      finish hm finite_empty isCompact_empty st (by simp) (by simp)
    obtain ⟨h,reg,_⟩ := triangulate hm hf sur
    exact ⟨E,L.toComplex,h,reg⟩

open scoped Manifold
open TOP05.Collars
variable {B : Manifold} {V : Type} {L : Structures.Complex V}
  {b : Triangulation L B}

def Signed (B M : Manifold) (f : B × ℝ → M) :=
  IsOpenEmbedding (f ∘ stripIn) ∧
  ∀ x : B, ∃ a ∈ charts M, ∃ c ∈ patches B.presentation.smoothStructure.val,
    x ∈ c.dom ∧ ∃ g : Euclidean B.dim × ℝ → Euclidean M.dim,
      ContDiff ℝ ∞ g ∧ Isometry g ∧ (∀ z, Function.Injective (fderiv ℝ g z)) ∧
      ∀ z : B × ℝ, z.2 ∈ Ioo (-1) 1 →
        (z.1 ∈ c.dom → f z ∈ a.dom) ∧ a.coord (f z) = g (c.coord z.1,z.2)

lemma seam_iso (d : ℕ) : Isometry (@seamVector d) := by
  apply Isometry.of_dist_eq
  rintro ⟨x,t⟩ ⟨y,u⟩
  rw [Prod.dist_eq]
  apply le_antisymm
  · apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    cases i using Fin.lastCases with
    | last => simp [seamVector,joinTime]
    | cast i => simpa [seamVector,joinTime] using
        (dist_le_pi_dist x y i).trans (le_max_left _ (dist t u))
  apply max_le
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    simpa [seamVector,joinTime] using
      dist_le_pi_dist (seamVector (x,t)) (seamVector (y,u)) i.castSucc
  · simpa [seamVector,joinTime] using
      dist_le_pi_dist (seamVector (x,t)) (seamVector (y,u)) (Fin.last d)

lemma signed_double (A : Manifold) [CompactSpace A] (hm : Closed B)
    (a : Face B A) (sur : Function.Surjective a.incl) (c : Collar A) :
    ∃ (Y : Manifold) (i j : A → Y), Closed Y ∧ Y.dim = A.dim ∧
      Embedding A Y i ∧ Embedding A Y j ∧ range i ∪ range j = univ ∧
      (∀ x y, i x = j y ↔ ∃ z, (a.incl z).val = x ∧ (a.incl z).val = y) ∧
      ∃ f : B × ℝ → Y,
        (∀ x t, f (x, -(t : SmoothManifolds.CollarData.CollarTime).val) = i (atTime c (a.incl x) t)) ∧
        (∀ x t, f (x, (t : SmoothManifolds.CollarData.CollarTime).val) = j (atTime c (a.incl x) t)) ∧
        ContMDiffOn (B.model.prod 𝓘(ℝ)) Y.model ∞ f (univ ×ˢ Ioo (-1) 1) ∧
        IsOpen (f '' (univ ×ˢ Ioo (-1) 1)) ∧
        (∀ p ∈ univ ×ˢ Ioo (-1) 1, Function.Bijective
          (mfderiv (B.model.prod 𝓘(ℝ)) Y.model f p)) ∧ Signed B Y f := by
  let : CompactSpace B := hm.1
  obtain ⟨J⟩ := joined_exists a a
  obtain ⟨f,hl,hr,hf,hc,ho⟩ := J.signed c c
  obtain ⟨S,hs,hA,hB,hS⟩ := construct_atlas hm J c c hf
    (fun z => hl z.1 z.2) (fun z => hr z.1 z.2)
  let Y := fromAtlas (lastModel B.dim) (lastModel_val _) S hs
  have empty : Boundary A \ range (faceMap a) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx,hn⟩
    obtain ⟨z,hz⟩ := sur ⟨x,hx⟩
    exact hn ⟨z,congrArg Subtype.val hz⟩
  have h1 := assembly_side a c J.left J.left_closed hm hs hA f hf hc hS
    (fun t => -t) contDiff_id.neg neg_neg neg_zero hl
  have h2 := assembly_side a c J.right J.right_closed hm hs hB f hf hc hS
    id contDiff_id (fun _ => rfl) rfl hr
  have h3 := seam_regular S hs hm hf hc hS
  refine ⟨Y,J.left,J.right,⟨J.compact,?_⟩,a.dim.symm,h1.1,h2.1,J.cover,J.seam,
    f,hl,hr,h3.1,ho,h3.2,hf,?_⟩
  · rw [boundary_eq]
    apply eq_empty_of_forall_notMem
    intro y hy
    rcases J.cover.symm.subset (mem_univ y) with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact (h1.2.trans empty).subset (show x ∈ J.left ⁻¹' Boundary Y from hy)
    · exact (h2.2.trans empty).subset (show x ∈ J.right ⁻¹' Boundary Y from hy)
  intro x
  have ha : seamChart hf hm x ∈ Y.presentation.smoothStructure.val :=
    SmoothManifolds.subset_maximalExtension hs (hS x)
  refine ⟨_,base_chart ⟨_,ha,rfl⟩,_,⟨_,B.compatible (chart_mem_atlas _ x),rfl⟩,
    mem_chart_source _ x,seamVector,seamVector_smooth _,seam_iso _,?_,?_⟩
  · intro z
    obtain ⟨k,dk,lk⟩ := seamVector_recover B.dim
    have e : k ∘ seamVector = id := funext lk
    have der := congrArg (fun q => fderiv ℝ q z) e
    change fderiv ℝ (k ∘ seamVector) z = fderiv ℝ id z at der
    change Function.Injective (fderiv ℝ (@seamVector B.dim) z)
    rw [fderiv_comp _ (dk.differentiable (by simp) _) ((seamVector_smooth _).differentiable (by simp) _),fderiv_id] at der
    exact Function.Injective.of_comp (g := fderiv ℝ seamVector z) (f := fderiv ℝ k (seamVector z)) (show Function.Injective ((fderiv ℝ k (seamVector z)).comp (fderiv ℝ seamVector z)) by rw [der]; exact Function.injective_id)
  intro z hz
  refine ⟨fun h => (seamChart_source hf hm x (z.1,⟨z.2,hz⟩)).mpr ?_,?_⟩
  · rw [extChartAt_source]; exact h
  · have eq := seamChart_apply hf hm x (z.1,⟨z.2,hz⟩)
    rw [ext_value] at eq
    exact eq

abbrev Plane (S : Finset V) := (↥S → ℝ) × ℝ
def prism (S s : Finset V) (r : ℝ) : Set (Plane S) :=
  (coords S '' faceSet s) ×ˢ Icc (-r) r

def tube (L : Structures.Complex V) (S : Finset V) (r : ℝ) : Set (Plane S) :=
  range (R (K := L) S) ×ˢ Icc (-r) r

variable {S s : Finset V} {r : ℝ}

lemma prism_poly (S s : Finset V) (hr : 0 ≤ r) : Poly (prism S s r) := by
  let v := fun i : V => fun j : V => if i = j then (1:ℝ) else 0
  have eq : faceSet s = convexHull ℝ (v '' (s : Set V)) := by
    apply Subset.antisymm
    · intro x hx
      apply mem_convexHull_of_exists_fintype (s := v '' (s : Set V)) (coords s x) (fun i : ↥s => v i.val)
        (fun i => hx.1 _) (sum_coords hx) (fun i => ⟨_,i.property,rfl⟩)
      ext j
      erw [s.sum_attach (fun i => x i • v i),Finset.sum_apply]
      by_cases hj : j ∈ s
      · simp [v,hj]
      · simp [v,hj,hx.2.1 j hj]
    · apply convexHull_min _ (convex_face s)
      rintro _ ⟨i,hi,rfl⟩
      change i ∈ s at hi
      refine ⟨fun j => by dsimp [v]; split <;> norm_num,fun j hj => ?_,by simp [v,hi]⟩
      exact ite_eq_right (fun e : i = j => hj (e ▸ hi))
  let p : (V → ℝ) →ₗ[ℝ] (↥S → ℝ) := LinearMap.pi (fun i => LinearMap.proj i.val)
  let T := p '' (v '' (s : Set V))
  have fin := ((s.finite_toSet.image v).image p).prod ((finite_singleton r).insert (-r))
  have he : prism S s r = hull fin.toFinset := by
    unfold prism hull
    rw [Finite.coe_toFinset,convexHull_prod,convexHull_pair,segment_eq_Icc (neg_le_self hr),
      eq,← p.image_convexHull]
    rfl
  rw [he]; exact poly_hull _

lemma tube_iff {z : Plane S} :
    z ∈ tube L S r ↔ ∃ t ∈ L.faces, z ∈ prism S t r := by
  constructor
  · rintro ⟨⟨x,hx⟩,ht⟩
    obtain ⟨t,hs,hy⟩ := mem_iUnion₂.mp x.property
    exact ⟨t,hs,⟨x.val,hy,hx⟩,ht⟩
  · rintro ⟨t,hs,⟨y,hy,he⟩,ht⟩
    exact ⟨⟨⟨y,mem_iUnion₂.mpr ⟨t,hs,hy⟩⟩,he⟩,ht⟩

lemma tube_poly (fin : L.faces.Finite) (S : Finset V) (hr : 0 ≤ r) :
    Poly (tube L S r) := by
  have eq : tube L S r = ⋃ t ∈ L.faces, prism S t r := by
    ext z; rw [tube_iff,mem_iUnion₂]; simp
  rw [eq]
  generalize L.faces = H at fin ⊢
  induction H,fin using Set.Finite.induction_on with
  | empty => exact ⟨∅,finite_empty,by simp⟩
  | @insert t H _ _ ih =>
    rw [biUnion_insert]
    exact CubeExtension.polyUnion (prism_poly S t hr) ih

def panels (L : Structures.Complex V) (S : Finset V) (r : ℝ) :=
  insert (tube L S 0) (insert (tube L S r) ((fun t => prism S t r) '' L.faces))

lemma panels_family (fin : L.faces.Finite) (S : Finset V) (hr : 0 ≤ r) :
    Family (tube L S r) (panels L S r) := by
  have hp := tube_poly fin S hr
  have fam : Family (tube L S r) ((fun t => prism S t r) '' L.faces) := by
    refine ⟨hp,fin.image _,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨prism_poly S t hr,fun z hz => tube_iff.mpr ⟨t,ht,hz⟩⟩
  exact (fam.insert hp Subset.rfl).insert (tube_poly fin S le_rfl)
    (prod_mono Subset.rfl (Icc_subset_Icc (neg_le_neg hr) hr))

lemma carrier {K : Mesh E} {s : Finset E} (hs : s ∈ K.faces) (ne : s.Nonempty)
    (_fin : L.faces.Finite) {j : Plane S → E}
    (res : ∀ U ∈ panels L S r, Respects K (j '' U))
    (sub : hull s ⊆ j '' tube L S r) :
    ∃ t ∈ L.faces, hull s ⊆ j '' prism S t r := by
  obtain ⟨z,hz,he⟩ := sub (s.centroid_mem_convexHull ne)
  obtain ⟨t,ht,htz⟩ := tube_iff.mp hz
  exact ⟨t,ht,hull_of_centroid_mem (res _ (Or.inr (Or.inr ⟨t,ht,rfl⟩))) hs ne ⟨z,htz,he⟩⟩

def cut (sub : s ⊆ S) : Plane S →L[ℝ] (↥s → ℝ) :=
  (LinearMap.pi (fun i : ↥s => (LinearMap.proj (⟨i.val,sub i.property⟩ : ↥S)).comp
    (LinearMap.fst ℝ (↥S → ℝ) ℝ))).toContinuousLinearMap

lemma cut_dir (sub : s ⊆ S) {z : Plane S} (hz : z ∈ directions (prism S s r)) :
    (∑ i, cut sub z i) = 0 ∧ ∀ i : ↥S, i.val ∉ s → z.1 i = 0 := by
  rw [directions,direction_affineSpan,vectorSpan_def] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨x,t⟩,⟨⟨u,hu,rfl⟩,_⟩,⟨y,w⟩,⟨⟨v,hv,rfl⟩,_⟩,rfl⟩ := hz
    constructor
    · change (∑ i, (Admissibility.coords s u i - Admissibility.coords s v i)) = 0
      rw [Finset.sum_sub_distrib,sum_coords hu,sum_coords hv,sub_self]
    · intro i hi
      change u i.val - v i.val = 0
      rw [hu.2.1 _ hi,hv.2.1 _ hi,sub_self]
  | zero => simp
  | add x y _ _ h k =>
    simp only [map_add,Pi.add_apply,Finset.sum_add_distrib,h.1,k.1,add_zero,Prod.fst_add]
    exact ⟨trivial,fun i hi => by rw [h.2 i hi,k.2 i hi,add_zero]⟩
  | smul a x _ h =>
    simp only [map_smul,Pi.smul_apply,← Finset.smul_sum,h.1,smul_zero,Prod.smul_fst]
    exact ⟨trivial,fun i hi => by rw [h.2 i hi,smul_zero]⟩

variable {f₀ : B × ℝ → M} {d : (↥S → ℝ) → ↥(realization L)}

def param (b : Triangulation L B) (f₀ : B × ℝ → M) (d : (↥S → ℝ) → ↥(realization L))
    (z : Plane S) := f₀ (b (d z.1),z.2)

lemma prism_rank (reg : RegularTri B L b) (hs : s ∈ L.faces) (sub : s ⊆ S)
    (left : Function.LeftInverse d (R S)) (hr : r < 1)
    {a : Patch M (Euclidean M.dim)} {c : Patch B (Euclidean B.dim)}
    (hc : c ∈ patches B.presentation.smoothStructure.val)
    {g : Euclidean B.dim × ℝ → Euclidean M.dim} (dg : ContDiff ℝ ∞ g)
    (ig : ∀ z, Function.Injective (fderiv ℝ g z))
    (eg : ∀ z : B × ℝ, z.2 ∈ Ioo (-1) 1 → a.coord (f₀ z) = g (c.coord z.1,z.2))
    {z : Plane S} (hz : z ∈ prism S s r) (xc : b (d z.1) ∈ c.dom) :
    RegularAt (prism S s r) (a.coord ∘ param b f₀ d) z := by
  have face : ∀ w ∈ prism S s r, (d w.1).val ∈ faceSet s ∧
      Admissibility.coords s (d w.1).val = cut sub w := by
    rintro ⟨u,t⟩ ⟨⟨v,hv,rfl⟩,_⟩
    let y : ↥(realization L) := ⟨v,mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩
    change (d (R S y)).val ∈ faceSet s ∧ Admissibility.coords s (d (R S y)).val = _
    rw [left y]
    exact ⟨hv,rfl⟩
  obtain ⟨U,ou,xu,k,dk,ik,ek⟩ := reg.2 s hs c hc _ (face z hz).1 xc
  change Admissibility.coords s (d z.1).val ∈ U at xu
  rw [(face z hz).2] at xu
  let snd := ContinuousLinearMap.snd ℝ (↥S → ℝ) ℝ
  let q := fun w => (k (cut sub w),snd w)
  have near := (cut sub).continuous.continuousAt.preimage_mem_nhds (x := z) (ou.mem_nhds xu)
  have dq : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ q w := by
    filter_upwards [near] with w hw
    exact ((dk.contDiffAt (ou.mem_nhds hw)).comp w (cut sub).contDiff.contDiffAt).prodMk
      snd.contDiff.contDiffAt
  refine ⟨g ∘ q,⟨dq.mono fun w hw => dg.contDiffAt.comp w hw,?_⟩,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds near] with w hw hu
    have h := ek _ (face w hw).1
    change Admissibility.coords s (d w.1).val ∈ U → _ at h
    have he := (h (by rwa [(face w hw).2])).2
    change k (Admissibility.coords s (d w.1).val) = _ at he
    rw [(face w hw).2] at he
    exact (eg (b (d w.1),w.2) ⟨lt_of_lt_of_le (neg_lt_neg hr) hw.2.1,
      lt_of_le_of_lt hw.2.2 hr⟩).trans (congrArg g (Prod.ext he.symm rfl))
  · have kd := (dk.contDiffAt (ou.mem_nhds xu)).differentiableAt (by simp)
    rw [fderiv_comp _ (dg.differentiable (by simp) _) (dq.self_of_nhds.differentiableAt (by simp))]
    have der : fderiv ℝ q z = ((fderiv ℝ k (cut sub z)).comp (cut sub)).prod snd :=
      ((kd.hasFDerivAt.comp z (cut sub).hasFDerivAt).prodMk snd.hasFDerivAt).fderiv
    rw [der]
    intro v hv w hw e
    have h := ig _ e
    obtain ⟨sv,v0⟩ := cut_dir sub hv
    obtain ⟨sw,w0⟩ := cut_dir sub hw
    change InjOn (fderiv ℝ k (Admissibility.coords s (d z.1).val)) _ at ik
    rw [(face z hz).2] at ik
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have eq : cut sub v = cut sub w := ik sv sw h1
    refine Prod.ext (funext fun i => ?_) h2
    by_cases hi : i.val ∈ s
    · exact congrFun eq ⟨i.val,hi⟩
    rw [v0 i hi,w0 i hi]

lemma param_bi (reg : RegularTri B L b) (sub : ∀ t ∈ L.faces, t ⊆ S)
    (left : Function.LeftInverse d (R S)) (emb : IsEmbedding (R (K := L) S)) (hr : r < 1)
    {a : Patch M (Euclidean M.dim)} {c : Patch B (Euclidean B.dim)}
    (hc : c ∈ patches B.presentation.smoothStructure.val)
    {g : Euclidean B.dim × ℝ → Euclidean M.dim} (ig : Isometry g)
    (eg : ∀ z : B × ℝ, z.2 ∈ Ioo (-1) 1 → a.coord (f₀ z) = g (c.coord z.1,z.2))
    {z : Plane S} (hz : z ∈ tube L S r) (xc : b (d z.1) ∈ c.dom)
    (hb : Closed B) :
    BiAt (tube L S r) (a.coord ∘ param b f₀ d) z := by
  obtain ⟨U,hu,l,u,hl,hu',bounds⟩ :=
    (smooth_admissible V L reg.1 B hb.1 b reg.2).2.1 S sub c hc _ xc
  obtain ⟨W,hw,ws⟩ := mem_comap.mp (show U ∈ comap (R S) (𝓝 (R S (d z.1))) by
    rw [← emb.isInducing.nhds_eq_comap]; exact hu)
  have rd : ∀ y ∈ tube L S r, R S (d y.1) = y.1 :=
    fun _ h => left.rightInvOn_range h.1
  rw [rd z hz] at hw
  refine ⟨Prod.fst ⁻¹' W,continuous_fst.continuousAt.preimage_mem_nhds hw,
    min l 1,max u 1,lt_min hl one_pos,lt_of_lt_of_le hu' (le_max_left ..),?_⟩
  have aux : ∀ y ∈ tube L S r, (a.coord ∘ param b f₀ d) y = g (c.coord (b (d y.1)),y.2) :=
    fun y hy => eg _ ⟨lt_of_lt_of_le (neg_lt_neg hr) hy.2.1,lt_of_le_of_lt hy.2.2 hr⟩
  rintro y ⟨hy,hwy⟩ w ⟨hw',hww⟩
  have uy : d y.1 ∈ U := ws (by rw [mem_preimage,rd y hy]; exact hwy)
  have uw : d w.1 ∈ U := ws (by rw [mem_preimage,rd w hw']; exact hww)
  have h := bounds _ uy _ uw
  change l * dist (R S (d y.1)) (R S (d w.1)) ≤ _ ∧ _ ≤
    u * dist (R S (d y.1)) (R S (d w.1)) at h
  rw [rd y hy,rd w hw'] at h
  rw [aux y hy,aux w hw',ig.dist_eq,Prod.dist_eq,Prod.dist_eq,
    mul_max_of_nonneg _ _ (le_min hl.le zero_le_one),
    mul_max_of_nonneg _ _ (le_trans hu'.le (le_max_left ..))]
  exact ⟨max_le_max ((mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg).trans h.1)
      (mul_le_of_le_one_left dist_nonneg (min_le_right _ _)),
    max_le_max (h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
      (le_mul_of_one_le_left dist_nonneg (le_max_right _ _))⟩

lemma param_admissible (hm : Closed M) (hb : Closed B) (reg : RegularTri B L b)
    (sg : Signed B M f₀) (sub : ∀ t ∈ L.faces, t ⊆ S)
    (left : Function.LeftInverse d (R S)) (emb : IsEmbedding (R (K := L) S)) (hr : r < 1)
    {N : Mesh (Plane S)} (sn : space N = tube L S r)
    (res : ∀ U ∈ panels L S r, Respects N U) :
    Admissible (charts M) N (param b f₀ d) := by
  have rd : ∀ y ∈ space N, R S (d y.1) = y.1 :=
    fun _ h => left.rightInvOn_range ((sn.subset h).1)
  have ht : ∀ y ∈ space N, y.2 ∈ Ioo (-1) 1 :=
    fun _ h => ⟨lt_of_lt_of_le (neg_lt_neg hr) (sn.subset h).2.1,
      lt_of_le_of_lt (sn.subset h).2.2 hr⟩
  have cd : ContinuousOn (fun y : Plane S => d y.1) (space N) :=
    emb.isInducing.continuousOn_iff.mpr (continuous_fst.continuousOn.congr rd)
  let q : ↥(space N) → Strip B := fun y => (b (d y.val.1),⟨y.val.2,ht _ y.property⟩)
  have cq : Continuous q := (b.continuous.comp
    (continuousOn_iff_continuous_domRestrict.mp cd)).prodMk
    (continuous_subtype_val.snd.subtype_mk _)
  have cp : Continuous ((space N).domRestrict (param b f₀ d)) := sg.1.continuous.comp cq
  have cf := continuousOn_iff_continuous_domRestrict.mpr cp
  let : CompactSpace ↥(space N) := isCompact_iff_compactSpace.mp (poly_space N).compact
  refine ⟨(cp.isClosedEmbedding ?_).isEmbedding,?_⟩
  · intro y w e
    have h : q y = q w := sg.1.injective e
    have eq := congrArg (R S) (b.injective (congrArg Prod.fst h))
    change R S (d y.val.1) = R S (d w.val.1) at eq
    rw [rd _ y.property,rd _ w.property] at eq
    exact Subtype.ext (Prod.ext eq (congrArg Subtype.val (congrArg Prod.snd h)))
  intro a ha
  constructor
  · intro z hz hza
    obtain ⟨e,he,c,hc,xc,g,_,ig,_,eg⟩ := sg.2 (b (d z.1))
    exact transfer_bi (family hm) he ha hz cf ⟨(eg _ (ht z hz)).1 xc,hza⟩
      (by rw [sn]; exact param_bi reg sub left emb hr hc ig (fun z hz => (eg z hz).2) (sn.subset hz) xc hb)
  intro t ht' z hz hza
  have zn := in_space ht' hz
  obtain ⟨e,he,c,hc,xc,g,dg,_,ig,eg⟩ := sg.2 (b (d z.1))
  obtain ⟨s,hs,zs⟩ := tube_iff.mp (sn.subset zn)
  have ne : t.Nonempty := by
    by_contra! h
    simp [h,hull] at hz
  obtain ⟨s,hs,subt⟩ := carrier ht' ne reg.1 (j := id) (r := r) (S := S)
    (fun U h => by rw [image_id]; exact res U h) (by rw [image_id,← sn];exact in_space ht')
  rw [image_id] at subt
  apply transfer_rank (family hm) he ha hz (cf.mono (in_space ht')) ⟨(eg _ (ht z zn)).1 xc,hza⟩
  exact (prism_rank reg hs (sub _ hs) left hr hc dg ig (fun z hz => (eg z hz).2)
    (subt hz) xc).restrict subt EventuallyEq.rfl

lemma tube_image (b : Triangulation L B) (f₀ : B × ℝ → M)
    (left : Function.LeftInverse d (R S)) (r : ℝ) :
    param b f₀ d '' tube L S r = f₀ '' (univ ×ˢ Icc (-r) r) := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,⟨trivial,hz.2⟩,rfl⟩
  rintro _ ⟨⟨x,t⟩,hx,rfl⟩
  refine ⟨(R S (b.symm x),t),⟨mem_range_self _,hx.2⟩,?_⟩
  simp [param,left _]

lemma tube_mono {r u : ℝ} (h : r ≤ u) : tube L S r ⊆ tube L S u :=
  prod_mono Subset.rfl (Icc_subset_Icc (neg_le_neg h) h)

lemma assemble_collar (hm : Closed M) (hb : Closed B) (reg : RegularTri B L b)
    (sg : Signed B M f₀) (sub : ∀ t ∈ L.faces, t ⊆ S)
    (left : Function.LeftInverse d (R S)) (emb : IsEmbedding (R (K := L) S)) :
    Stage (charts M) (tube L S (1/4)) (param b f₀ d) (panels L S (1/4)) univ := by
  let : CompactSpace M := hm.1
  have small := panels_family reg.1 S (r := 1/4) (by norm_num)
  have big := panels_family reg.1 S (r := 1/2) (by norm_num)
  have incl : tube L S (1/4) ⊆ tube L S (1/2) := tube_mono (by norm_num)
  have fam := big.union (G := panels L S (1/4))
    ⟨big.1,small.2.1,fun U hu => ⟨(small.2.2 U hu).1,(small.2.2 U hu).2.trans incl⟩⟩
  obtain ⟨N,sn,res⟩ := common _ _ _ fam
  have adm := param_admissible hm hb reg sg sub left emb (by norm_num : (1:ℝ)/2 < 1)
    sn (fun U hu => (res U (Or.inl hu)).1)
  have ct : IsCompact (param b f₀ d '' tube L S (1/4)) :=
    small.1.compact.image_of_continuousOn
      ((continuousOn_iff_continuous_domRestrict.mpr adm.1.continuous).mono (incl.trans sn.symm.subset))
  have mid : param b f₀ d '' tube L S (1/4) ⊆ interior (param b f₀ d '' space N) := by
    rw [sn,tube_image b f₀ left,tube_image b f₀ left]
    let U := {z : Strip B | z.2.val ∈ Ioo (-(1/2)) (1/2)}
    have op : IsOpen U := isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
    refine Subset.trans (b := (f₀ ∘ stripIn) '' U) ?_ (interior_maximal ?_ (sg.1.isOpenMap _ op))
    · rintro _ ⟨⟨x,t⟩,⟨_,ht⟩,rfl⟩
      change t ∈ Icc (-(1/4:ℝ)) (1/4) at ht
      refine ⟨(x,⟨t,?_⟩),?_,rfl⟩
      · constructor <;> linarith [ht.1,ht.2]
      · change t ∈ Ioo (-(1/2:ℝ)) (1/2)
        constructor <;> linarith [ht.1,ht.2]
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨stripIn z,⟨trivial,⟨hz.1.le,hz.2.le⟩⟩,rfl⟩
  obtain ⟨T,tc,pt,ti⟩ := exists_compact_between ct isOpen_interior mid
  apply finish hm small.2.1 tc _ ct.isClosed pt
  exact ⟨Plane S,inferInstance,inferInstance,inferInstance,N,param b f₀ d,id,LinearMap.id,
    adm,ti,incl.trans sn.symm.subset,fun _ _ => ⟨rfl,rfl⟩,fun U hu => by
      rw [image_id]; exact (res U (Or.inr hu)).1⟩

def subcomplex (K : Mesh E) (A : Set E) : Structures.Complex E where
  faces := part K A
  empty := ⟨K.empty,by simp [hull]⟩
  down := fun ht h => ⟨K.down ht.1 h,(hull_mono h).trans ht.2⟩
  finiteStar _ := K.fin.subset fun _ h => h.1.1

lemma mem_subcomplex {A : Set E} (ha : Respects K A) (x : ↥(realization K.toComplex)) :
    x.val ∈ realization (subcomplex K A) ↔ eval K x.val ∈ A := by
  constructor
  · intro hx
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
    exact hs.2 ((eval_hull hs.1).subset ⟨_,hx,rfl⟩)
  intro hx
  obtain ⟨s,hs,hy⟩ := mem_iUnion₂.mp (ha.symm.subset hx)
  obtain ⟨y,hy,he⟩ := (eval_hull hs.1).symm.subset hy
  have eq := eval_inj K (mem_iUnion₂.mpr ⟨s,hs.1,hy⟩) x.property he
  exact mem_iUnion₂.mpr ⟨s,hs,eq ▸ hy⟩

def unpack (S : Finset V) : Plane S →ₗ[ℝ] ((V → ℝ) × ℝ) :=
  (LinearMap.pi (fun i : V => if h : i ∈ S then
    (LinearMap.proj (⟨i,h⟩ : ↥S)).comp (LinearMap.fst ℝ (↥S → ℝ) ℝ) else 0)).prod
    (LinearMap.snd ℝ (↥S → ℝ) ℝ)

lemma unpack_eq {x : V → ℝ} (hx : x ∈ faceSet s) (hs : s ⊆ S) (t : ℝ) :
    unpack S (Admissibility.coords S x,t) = (x,t) := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i ∈ S
  · simp [unpack,hi,Admissibility.coords]
  · simp [unpack,hi,hx.2.1 _ (fun h => hi (hs h))]

lemma strip_of_stage (hm : Closed M) (reg : RegularTri B L b)
    (sub : ∀ t ∈ L.faces, t ⊆ S) (left : Function.LeftInverse d (R S))
    (st : Stage (charts M) (tube L S (1/4)) (param b f₀ d) (panels L S (1/4)) univ) :
    ∃ (W : Type) (N : Structures.Complex W) (h : Triangulation N M), RegularTri M N h ∧
      ∃ r ∈ Ioo (0:ℝ) 1, ProductStrip b f₀ h r := by
  obtain ⟨E,ng,ns,fd,K,f,j,π,hf,sur,mj,ej,res⟩ := st
  obtain ⟨h,reg',eh⟩ := triangulate hm hf sur
  let A := j '' tube L S (1/4)
  let Z := j '' tube L S 0
  have ra : Respects K A := res _ (Or.inr (Or.inl rfl))
  have rz : Respects K Z := res _ (Or.inl rfl)
  have az : Z ⊆ A := image_mono (tube_mono (by norm_num))
  have test : ∀ u : ℝ, u ≤ 1/4 → ∀ x : ↥(realization K.toComplex),
      eval K x.val ∈ j '' tube L S u ↔ h x ∈ f₀ '' (univ ×ˢ Icc (-u) u) := by
    intro u hu x
    rw [← tube_image b f₀ left,eh]
    constructor
    · rintro ⟨z,hz,ez⟩
      exact ⟨z,hz,((ej z (tube_mono hu hz)).2).symm.trans (congrArg f ez)⟩
    rintro ⟨z,hz,ez⟩
    have hz' := tube_mono hu hz
    exact ⟨z,hz,injOn_iff_injective.mpr hf.1.injective (mj hz')
      ((eval_space K).subset ⟨_,x.property,rfl⟩) ((ej z hz').2.trans ez)⟩
  refine ⟨E,K.toComplex,h,reg',1/4,by constructor <;> norm_num,subcomplex K A,
    subcomplex K Z,fun _ hs => ⟨hs.1,hs.2.trans az⟩,fun _ hs => hs.1,?_,?_,?_⟩
  · intro x
    rw [mem_subcomplex rz]
    unfold Z
    rw [test 0 (by norm_num),neg_zero,Icc_self]
    constructor
    · rintro ⟨⟨y,t⟩,⟨_,ht⟩,eq⟩
      change t = 0 at ht
      subst t
      exact ⟨y,eq⟩
    · rintro ⟨y,eq⟩
      exact ⟨(y,0),⟨trivial,rfl⟩,eq⟩
  · intro x
    exact (mem_subcomplex ra x).trans (test _ le_rfl x)
  intro s hs
  let a := ((unpack S).comp (π.comp (eval K))).toAffineMap
  by_cases ne : s.Nonempty
  · obtain ⟨t,ht,st⟩ := carrier hs.1 ne reg.1 res hs.2
    refine ⟨t,ht,a,?_⟩
    intro x hx
    obtain ⟨⟨w,u⟩,⟨⟨v,hv,ev⟩,hu⟩,ex⟩ := st ((eval_hull hs.1).subset ⟨_,hx,rfl⟩)
    change Admissibility.coords S v = w at ev
    subst w
    let y : ↥(realization L) := ⟨v,mem_iUnion₂.mpr ⟨t,ht,hv⟩⟩
    have hz : (R S y,u) ∈ tube L S (1/4) := ⟨⟨y,rfl⟩,hu⟩
    obtain ⟨proj,e⟩ := ej _ hz
    have eq : a x.val = (v,u) := by
      change unpack S (π (eval K x.val)) = _
      rw [← ex]
      exact (congrArg (unpack S) proj).trans (unpack_eq hv (sub t ht) u)
    refine ⟨y,hv,by rw [eq],by rw [eq];exact hu,?_⟩
    rw [eq,eh,← ex]
    exact e.trans (congrArg (fun z => f₀ (b z,u)) (left y))
  · refine ⟨∅,L.empty,a,fun x hx => ?_⟩
    have h0 := hx.2.2
    simp [Finset.not_nonempty_iff_eq_empty.mp ne] at h0

lemma empty_strip [IsEmpty B] (b : Triangulation L B) (f₀ : B × ℝ → M)
    {W : Type} {N : Structures.Complex W} (h : Triangulation N M) :
    ProductStrip b f₀ h (1/4) := by
  let C : Structures.Complex W := {
    faces := {∅}
    empty := rfl
    down := by
      intro s t ht hs
      change t = ∅ at ht
      subst t
      exact Finset.subset_empty.mp hs
    finiteStar := fun _ => (finite_singleton _).subset fun _ hs => hs.1 }
  have no : ∀ x, x ∉ realization C := by
    intro x hx
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
    change s = ∅ at hs
    have sum := hx.2.2
    simp [hs] at sum
  refine ⟨C,C,Subset.rfl,fun s hs => ?_,fun x => ⟨fun hx => (no _ hx).elim,?_⟩,
    fun x => ⟨fun hx => (no _ hx).elim,?_⟩,?_⟩
  · change s = ∅ at hs
    exact hs.symm ▸ N.empty
  · rintro ⟨y,_⟩
    exact isEmptyElim y
  · rintro ⟨y,_,_⟩
    exact isEmptyElim y.1
  · intro s hs
    change s = ∅ at hs
    subst s
    refine ⟨∅,L.empty,0,fun x hx => ?_⟩
    have sum := hx.2.2
    simp at sum

theorem double : Specs.IndexGeometry.TOP08.Assembly.double := by
  intro A _ B hb a sur V L b reg c
  obtain ⟨M,i,j,hm,dim,ei,ej,cov,eq,f,neg,pos,sm,op,bj,sg⟩ := signed_double A hb a sur c
  refine ⟨M,i,j,hm,dim,ei,ej,cov,eq,f,neg,pos,sm,op,bj,?_⟩
  cases isEmpty_or_nonempty B with
  | inl he =>
    obtain ⟨W,N,h,reg'⟩ := closed M hm
    exact ⟨W,N,h,reg',1/4,by constructor <;> norm_num,empty_strip b f h⟩
  | inr hn =>
    let : Nonempty ↥(realization L) := hn.map b.symm
    let : CompactSpace ↥(realization L) := isCompact_iff_compactSpace.mp (compact_real reg.1)
    obtain ⟨S,sub,emb⟩ := finite_coordinates reg.1
    have left := Function.leftInverse_invFun emb.injective
    exact strip_of_stage hm reg sub left (assemble_collar hm hb reg sg sub left emb)

end IndexGeometry.TOP08.Assembly
