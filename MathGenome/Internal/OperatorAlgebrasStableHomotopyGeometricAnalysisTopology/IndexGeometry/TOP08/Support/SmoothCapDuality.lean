import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothCapDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DualCells

noncomputable section
open Classical Filter Topology Set SmoothManifolds.ModelData IndexGeometry.GEO12
namespace IndexGeometry.TOP08.SmoothCapDuality
open Structures Refinement PolyMetric Comparison Admissibility Links
set_option maxHeartbeats 1800000

variable {M : Manifold} {V : Type} {K : Structures.Complex V}
  {f : Triangulation K M} {S : Finset V}
abbrev GraphSpace (S : Finset V) (M : Manifold) := AmbientGraph ↥S M.dim

structure LocalGraph (f : Triangulation K M) (S : Finset V) where
  c : ModelChart M.dim M.kind M
  edge : ∀ x ∈ c.source, x ∈ M.model.boundary M ↔
    (c x).val ∉ interior (modelSet M.dim M.kind)
  P : Set (GraphSpace S M)
  poly : Poly P
  left : InjOn Prod.fst P
  right : InjOn Prod.snd P
  G : Tests (GraphSpace S M)
  fin : G.Finite
  graph : Bands.region P G = (fun x : M => (R S (f.symm x), (c x).val)) '' c.source

namespace LocalGraph
variable (a b : LocalGraph f S)

lemma pair (x : M) (hx : x ∈ a.c.source) :
    (R S (f.symm x), (a.c x).val) ∈ Bands.region a.P a.G :=
  a.graph.ge ⟨x,hx,rfl⟩

lemma triangulates (hp : ∀ x : ↥(realization K), pad S (R S x) = x.val) :
    PLOn (f ⁻¹' a.c.source) Subtype.val (fun x => (a.c (f x)).val) ∧
    PLOn a.c.source (fun x => (a.c x).val) (fun x => (f.symm x).val) := by
  have hi : InjOn (srcMap (pad S) M.dim) a.P :=
    fun _ hx _ hy e => a.left hx hy (pad_inj S e)
  constructor
  · refine Bands.plOn a.poly a.fin (srcMap (pad S) M.dim) AffineMap.snd
      (ChartGraph.continuous_src _ _) hi ?_ ?_
    · intro x hx
      refine ⟨_,a.pair _ hx,?_,rfl⟩
      change pad S (R S (f.symm (f x))) = x.val
      rw [f.symm_apply_apply,hp]
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := a.graph.le hz
      exact ⟨f.symm x,by simpa using hx,(hp _).symm⟩
  · refine Bands.plOn a.poly a.fin AffineMap.snd (srcMap (pad S) M.dim)
      continuous_snd a.right ?_ ?_
    · intro x hx
      exact ⟨_,a.pair x hx,rfl,hp _⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := a.graph.le hz
      exact ⟨x,hx,rfl⟩

def joint := {z ∈ a.P ×ˢ b.P | z.1.1 = z.2.1}

lemma poly_joint : Poly (a.joint b) := by
  let F : (GraphSpace S M × GraphSpace S M) →ᵃ[ℝ] (↥S → ℝ) :=
    (AffineMap.fst.comp AffineMap.fst) - (AffineMap.fst.comp AffineMap.snd)
  have e : a.joint b = (a.P ×ˢ b.P) ∩ F ⁻¹' {0} := by
    ext z
    exact and_congr_right fun _ => sub_eq_zero.symm
  rw [e]
  apply inverseImage _ _ _ _ F
  · obtain ⟨T,ht,he⟩ := polyProd a.poly b.poly
    exact ⟨T,ht,he,fun _ _ => ⟨F,Set.eqOn_refl _ _⟩⟩
  · simpa [hull] using (poly_hull ({0} : Finset (↥S → ℝ)))

lemma transition (hi : Function.Injective (R (K := K) S)) :
    PLOn (a.c.source ∩ b.c.source) (fun x => (a.c x).val) (fun x => (b.c x).val) := by
  let A : (GraphSpace S M × GraphSpace S M) →ᵃ[ℝ] Euclidean M.dim :=
    AffineMap.snd.comp AffineMap.fst
  let B : (GraphSpace S M × GraphSpace S M) →ᵃ[ℝ] Euclidean M.dim :=
    AffineMap.snd.comp AffineMap.snd
  let T : Tests (GraphSpace S M × GraphSpace S M) :=
    (fun g => AffineMap.comp g AffineMap.fst) '' a.G ∪
    (fun g => AffineMap.comp g AffineMap.snd) '' b.G
  have ft : T.Finite := (a.fin.image _).union (b.fin.image _)
  have inj : InjOn A (a.joint b) := by
    intro x hx y hy e
    have h := a.right hx.1.1 hy.1.1 e
    exact Prod.ext h (b.left hx.1.2 hy.1.2 (hx.2.symm.trans ((congrArg Prod.fst h).trans hy.2)))
  have eq (z) : z ∈ Bands.region (a.joint b) T ↔
      z.1 ∈ Bands.region a.P a.G ∧ z.2 ∈ Bands.region b.P b.G ∧ z.1.1 = z.2.1 := by
    simp only [Bands.region,T,joint,Set.mem_setOf_eq,Set.mem_prod,Set.forall_mem_union,Set.forall_mem_image,AffineMap.comp_apply]
    tauto
  refine Bands.plOn (a.poly_joint b) ft A B A.continuous_of_finiteDimensional inj ?_ ?_
  · rintro x ⟨hx,hy⟩
    exact ⟨_,(eq (_, _)).mpr ⟨a.pair x hx,b.pair x hy,rfl⟩,rfl,rfl⟩
  · rintro ⟨u,v⟩ hz
    obtain ⟨hu,hv,h⟩ := (eq _).mp hz
    obtain ⟨x,hx,rfl⟩ := a.graph.le hu
    obtain ⟨y,hy,rfl⟩ := b.graph.le hv
    have : x = y := f.symm.injective (hi h)
    subst y
    exact ⟨x,⟨hx,hy⟩,rfl⟩
end LocalGraph

lemma ball_tests (p : ↥S → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ G : Tests (GraphSpace S M), G.Finite ∧
      ∀ z : GraphSpace S M, (∀ g ∈ G, 0 < g z) ↔ z.1 ∈ Metric.ball p r := by
  let D (i : ↥S) : GraphSpace S M →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj i : (↥S → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp AffineMap.fst) -
      AffineMap.const ℝ _ (p i)
  let C : GraphSpace S M →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ r
  refine ⟨range (fun i => C + D i) ∪ range (fun i => C - D i),
    (finite_range _).union (finite_range _),?_⟩
  intro z
  rw [Set.forall_mem_union,Set.forall_mem_range,Set.forall_mem_range,
    Metric.mem_ball,dist_pi_lt_iff hr]
  change ((∀ i, 0 < r + (z.1 i - p i)) ∧ (∀ i, 0 < r - (z.1 i - p i))) ↔ _
  simp only [Real.dist_eq, abs_lt, ← forall_and]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

lemma graph_poly {Q : Set (Euclidean M.dim)} {u : Euclidean M.dim → (↥S → ℝ)}
    (h : Piecewise Q u) : Poly ((fun y => (u y,y)) '' Q) := by
  apply Poly.image
  obtain ⟨T,ht,e,af⟩ := h
  refine ⟨T,ht,e,?_⟩
  intro t h
  obtain ⟨b,hb⟩ := af t h
  exact ⟨b.prod (AffineMap.id ℝ _),fun y hy => Prod.ext (hb hy) rfl⟩

lemma chart_graph (emb : IsEmbedding (R (K := K) S))
    (x : M) (g : Triangulation K M)
    (bd : ∀ z, g z ∈ M.model.boundary M ↔ f z ∈ M.model.boundary M)
    {a : Patch M (Euclidean M.dim)} (ha : a ∈ charts M) {Q : Set (Euclidean M.dim)}
    (gx : g (f.symm x) ∈ interior (region a Q)) (sub : Q ⊆ a.coord '' a.dom)
    {u : Euclidean M.dim → (↥S → ℝ)} (pl : Piecewise Q u)
    (eq : ∀ z : ↥(realization K), g z ∈ region a Q → u (a.coord (g z)) = R S z) :
    ∃ l : LocalGraph f S, x ∈ l.c.source := by
  obtain ⟨op,d,hd,ds,ed⟩ := ha
  let t := f.symm.trans g
  let j := R S ∘ f.symm
  have ej : IsEmbedding j := emb.comp f.symm.isEmbedding
  obtain ⟨U,ho,he⟩ := ej.isInducing.isOpen_iff.mp (isOpen_interior.preimage
    (f := t) (t := interior (region a Q)) t.continuous)
  have hx : j x ∈ U := show x ∈ j ⁻¹' U by rw [he]; exact gx
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let W := j ⁻¹' Metric.ball (j x) r
  have ow : IsOpen W := Metric.isOpen_ball.preimage ej.continuous
  have good (y : M) (hy : y ∈ W) : t y ∈ region a Q := by
    have h : y ∈ j ⁻¹' U := small hy
    rw [he] at h
    exact interior_subset h
  let c := (t.toOpenPartialHomeomorph.trans d).restrOpen W ow
  have src (y : M) (hy : y ∈ W) : y ∈ c.source := ⟨⟨trivial,ds (good y hy).1⟩,hy⟩
  have read (y : M) : (c y).val = a.coord (t y) := by rw [ed]; rfl
  have edge (y : M) (hy : y ∈ c.source) :
      y ∈ M.model.boundary M ↔ (c y).val ∉ interior (modelSet M.dim M.kind) := by
    have h := bd (f.symm y)
    rw [f.apply_symm_apply] at h
    rw [← h,Assembly.boundary_eq,read,ed]
    exact (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation d
      (M.compatible hd) _ (ds (good y hy.2).1)).trans
      (SmoothManifolds.mem_modelFace_iff_not_mem_interior _)
  have rep (q) (hq : q ∈ Q) : ∃ y : M, t y ∈ a.dom ∧ a.coord (t y) = q ∧ j y = u q := by
    obtain ⟨z,hz,rfl⟩ := sub hq
    refine ⟨t.symm z,by rwa [t.apply_symm_apply],by rw [t.apply_symm_apply],?_⟩
    have h := eq (f.symm (t.symm z)) (show t (t.symm z) ∈ region a Q by
      rw [t.apply_symm_apply]; exact ⟨hz,hq⟩)
    change u (a.coord (t (t.symm z))) = _ at h
    rw [t.apply_symm_apply] at h
    exact h.symm
  obtain ⟨G,fin,test⟩ := ball_tests (M := M) (j x) hr
  refine ⟨⟨c,edge,_,graph_poly pl,?_,?_,G,fin,?_⟩,src x (Metric.mem_ball_self hr)⟩
  · rintro _ ⟨q,hq,rfl⟩ _ ⟨p,hp,rfl⟩ e
    obtain ⟨y,_,ey,hy⟩ := rep q hq
    obtain ⟨z,_,ez,hz⟩ := rep p hp
    have h := ej.injective (hy.trans (e.trans hz.symm))
    subst z
    rw [ey.symm.trans ez]
  · rintro _ ⟨q,hq,rfl⟩ _ ⟨p,hp,rfl⟩ e
    change q = p at e
    rw [e]
  · ext z
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,h⟩
      obtain ⟨y,_,ey,hy⟩ := rep q hq
      exact ⟨y,src y (by unfold W; rw [mem_preimage,hy]; exact (test _).mp h),
        Prod.ext hy ((read y).trans ey)⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨a.coord (t y),(good y hy.2).2,Prod.ext (eq _ (good y hy.2)) (read y).symm⟩,
        (test _).mpr hy.2⟩

/-- Perturb the parametrization separately at each point. The encoding
of the original complex stays fixed for all the overlap comparisons. -/
lemma graphs [CompactSpace M] (fin : K.faces.Finite)
    (sm : SmoothTriangulation (patches M.presentation.smoothStructure.val) K f) :
    ∃ S : Finset V, Function.Injective (R (K := K) S) ∧
      (∀ z : ↥(realization K), pad S (R S z) = z.val) ∧
      ∀ x : M, ∃ l : LocalGraph f S, x ∈ l.c.source := by
  cases isEmpty_or_nonempty M with
  | inl em =>
    have no (z : ↥(realization K)) : False := isEmptyElim (f z)
    exact ⟨∅,fun z => (no z).elim,fun z => (no z).elim,fun x => isEmptyElim x⟩
  | inr ne =>
    obtain ⟨S,L,u,a⟩ := encode fin sm
    refine ⟨S,a.emb.injective,a.pad_eq,?_⟩
    intro x
    have : TopologicalSpace.MetrizableSpace M := (a.emb.comp f.symm.isEmbedding).metrizableSpace
    let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
    obtain ⟨w,hw⟩ := work_at isClosed_empty x (notMem_empty _)
    obtain ⟨ε,he,small⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hw)
    obtain ⟨δ,hd,ctrl⟩ := w.control ε he
    obtain ⟨P,D,j,p,d,old,_⟩ := initial a a (empty_agreement f f)
    obtain ⟨_,_,H,_,_,s,_⟩ := pairInterpolation _ _ _ M _ (chart_family M) w.chart w.mem _
      w.height w.V w.box w.win L L u u a.adm a.adm a.surj a.surj a.bd a.bd P D j p d old δ hd
    obtain ⟨adm,sur,keep⟩ := s.slices 1 (right_mem_Icc.mpr zero_le_one)
    have emb : IsEmbedding ((space L).domRestrict (H 1)) := by
      rw [← s.sub.1]
      exact adm.1
    let g := a.homeo.trans (emb.toHomeomorphOfSurjective (by
      intro y
      obtain ⟨z,hz,e⟩ := sur (mem_univ y)
      exact ⟨⟨z,hz⟩,e⟩))
    have near := (step_route s w.safe he ctrl).2 _ (a.mem (f.symm x))
    rw [a.eq,f.apply_symm_apply,dist_comm] at near
    have edge (z) : g z ∈ M.model.boundary M ↔ f z ∈ M.model.boundary M := by
      rw [← a.eq]
      exact keep _ (a.mem z)
    refine chart_graph a.emb x g edge w.mem (small near) w.win.inside
      (inverse_pl s.affine s.onto) ?_
    intro z hz
    exact s.onto.injOn.leftInvOn_invFunOn (show R S z ∈ tiles L (H 1) w.chart w.box
      from ⟨a.mem z,hz⟩)

open DualCells

theorem smooth : SmoothCapDualitySpec.smooth := by
  intro M compact P
  let := P.cw
  intro z hz L
  obtain ⟨S,hi,hp,all⟩ := graphs P.finite P.smooth
  choose l hl using all
  let A := range (fun x => (l x).c)
  have cover : TopologicalAtlas A := fun x => ⟨_,mem_range_self x,hl x⟩
  have compat : PLAtlas A := by
    refine ⟨cover,?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (l x).transition (l y) hi
  let N : PLManifold := ⟨⟨M.dim,M.kind,M.carrier,
    ⟨inferInstance,inferInstance,A,cover⟩⟩,compat⟩
  have bd_eq : bd N = M.model.boundary M := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,h,k⟩
      exact ((l y).edge x h).mpr k
    · intro hx
      exact ⟨(l x).c,⟨x,rfl⟩,hl x,((l x).edge x (hl x)).mp hx⟩
  have tri : PLTriangulation (patches A) P.K P.h := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact (l x).triangulates hp
  have hN : fundamental (bd N) z.val := bd_eq.symm ▸ hz
  let : CompactSpace N := compact
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ :=
    (capDualities.{0} N P.K P.finite P.h tri).2 z.val hN
  obtain ⟨_,_,h₁,h₂,_⟩ := h L
  have eq : P.sub.carrier = bd N := P.carrier.trans bd_eq.symm
  exact ⟨(congrArg (fun B : Set M => duality L B ∅ z.val) eq).mpr h₁,
    (congrArg (fun B : Set M => duality L ∅ B z.val) eq).mpr h₂⟩

end IndexGeometry.TOP08.SmoothCapDuality
