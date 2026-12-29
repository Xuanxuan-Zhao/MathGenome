import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPlanarTriangulate
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GTriangulateComplex

namespace A056.Geometry.Stellar
open Pulling
universe u
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P F G S T K Q : Set V} {v x y z : V} {C : Set (Set V)}

def cone (v : V) (F : Set V) := convexHull ℝ (insert v F)

theorem apex : v ∈ cone v F := subset_convexHull ℝ _ (Set.mem_insert _ _)

theorem base_sub : F ⊆ cone v F := (Set.subset_insert _ _).trans (subset_convexHull ℝ _)

structure Base (C : Set (Set V)) (v : V) (P F : Set V) : Prop where
  cell : P ∈ C
  point : v ∈ P
  face : IsFace P F
  off : v ∉ F

theorem Base.sub (b : Base C v P F) (hc : IsPolytopeComplex C) : cone v F ⊆ P :=
  convexHull_min (Set.insert_subset b.point b.face.2.subset) (hc.2.1 _ b.cell).1.1.convex

theorem Base.data (b : Base C v P F) (h : IsTriangulation C K) :
    ∃ A : Set V, A.Finite ∧ AffineIndepOn ℝ id (insert v A) ∧ F = convexHull ℝ A := by
  rcases F.eq_empty_or_nonempty with rfl|hn
  · refine ⟨∅,Set.finite_empty,?_,convexHull_empty.symm⟩
    apply (affineIndepOn_empty ℝ (id : V → V)).id_insert
    simp
    exact AffineSubspace.notMem_bot _ _ _
  obtain ⟨A,ha,_,hi,e⟩ := h.2.1 F (h.1.2.2.1 _ b.cell _ b.face hn)
  refine ⟨A,ha,(show AffineIndepOn ℝ id A from hi).id_insert ?_,e⟩
  intro hv
  have hf : IsFace (cone v F) F := ⟨b.face.1,b.face.2.mono (b.sub h.1) base_sub⟩
  have lt := hf.dim_lt (convex_convexHull _ _) hn (fun eq => b.off (eq.symm ▸ apex (F := F)))
  have hs : A ⊆ F := e.symm ▸ subset_convexHull ℝ A
  have he : affineSpan ℝ (cone v F) = affineSpan ℝ F := by
    apply le_antisymm _ (affineSpan_mono ℝ base_sub)
    rw [cone,affineSpan_convexHull]
    exact affineSpan_le.mpr (Set.insert_subset (affineSpan_mono ℝ hs hv) (subset_affineSpan ℝ _))
  unfold affineDim at lt
  rw [he] at lt
  exact (lt_irrefl _ lt)

theorem Base.simple (b : Base C v P F) (h : IsTriangulation C K) : IsSimplex (cone v F) := by
  obtain ⟨A,ha,hi,e⟩ := b.data h
  exact ⟨_,ha.insert v,Set.insert_nonempty _ _,hi,by rw [cone,e,cone_eq]⟩

theorem Base.liftFace (b : Base C v P F) (h : IsTriangulation C K) (hg : IsFace F G) :
    IsFace (cone v F) (cone v G) := by
  obtain ⟨A,ha,hi,rfl⟩ := b.data h
  rw [cone,cone_eq,cone,face_hull ha hg,cone_eq]
  exact simplex_face (ha.insert _) hi (Set.insert_subset_insert Set.inter_subset_left)

theorem Base.tip (b : Base C v P F) (hx : x ∈ cone v F) (ne : x ≠ v) :
    ∃ y ∈ F, Last P v x y := by
  rcases F.eq_empty_or_nonempty with rfl|hn
  · simp [cone] at hx
    contradiction
  rw [cone,convexHull_insert hn,convexJoin_singleton_left,b.face.1.convexHull_eq] at hx
  obtain ⟨y,hy,hs⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨y,hy,last_face b.point b.face b.off hy hs⟩

theorem Base.restrict (b : Base C v P F) (hc : IsPolytopeComplex C)
    (hq : Q ∈ C) (hx : x ∈ Q) (hy : y ∈ F) (hs : x ∈ segment ℝ v y) (ne : x ≠ v) :
    y ∈ Q ∧ (x ≠ y → v ∈ Q) := by
  rw [← insert_endpoints_openSegment] at hs
  rcases hs with e|e|e
  · exact (ne e).elim
  · subst x
    exact ⟨hx,fun n => (n rfl).elim⟩
  have m := (meet hc b.cell hq).2
  have hm : x ∈ P ∩ Q := ⟨(hc.2.1 _ b.cell).1.1.convex.openSegment_subset b.point
    (b.face.2.subset hy) e,hx⟩
  exact ⟨(m.right_mem_of_mem_openSegment b.point (b.face.2.subset hy) hm e).2,
    fun _ => (m.left_mem_of_mem_openSegment b.point (b.face.2.subset hy) hm e).2⟩

theorem Base.inter (b : Base C v P F) (d : Base C v Q G) (hc : IsPolytopeComplex C) :
    cone v F ∩ cone v G = cone v (F ∩ G) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono (Set.insert_subset_insert Set.inter_subset_left))
    (convexHull_mono (Set.insert_subset_insert Set.inter_subset_right)))
  rintro x ⟨hx,hx'⟩
  by_cases ne : x = v
  · subst x; exact apex
  obtain ⟨y,hy,ly⟩ := b.tip hx ne
  obtain ⟨z,hz,lz⟩ := d.tip hx' ne
  have yq := (b.restrict hc d.cell (d.sub hc hx') hy ly.2.1 ne).1
  have zp := (d.restrict hc b.cell (b.sub hc hx) hz lz.2.1 ne).1
  have e : y = z := last_unique (P := P ∩ Q) ne
    ⟨⟨ly.1,yq⟩,ly.2.1,fun w hw => ly.2.2 w hw.1⟩
    ⟨⟨zp,lz.1⟩,lz.2.1,fun w hw => lz.2.2 w hw.2⟩
  subst z
  exact (convex_convexHull ℝ (insert v (F ∩ G))).segment_subset apex
    (base_sub ⟨hy,hz⟩) ly.2.1

theorem Base.compat (b : Base C v P F) (d : Base C v Q G) (h : IsTriangulation C K) :
    IsFace (cone v F) (cone v F ∩ cone v G) := by
  rw [b.inter d h.1]
  apply b.liftFace h
  rcases F.eq_empty_or_nonempty with rfl|hf
  · rw [Set.empty_inter]; exact ⟨convex_empty,IsExtreme.rfl⟩
  rcases G.eq_empty_or_nonempty with rfl|hg
  · rw [Set.inter_empty]
    exact ⟨convex_empty,Set.empty_subset _,fun _ _ _ _ _ hz => False.elim hz⟩
  exact meet h.1 (h.1.2.2.1 _ b.cell _ b.face hf) (h.1.2.2.1 _ d.cell _ d.face hg)

theorem Base.old (b : Base C v P F) (h : IsTriangulation C K) (hq : Q ∈ C) (ho : v ∉ Q) :
    IsFace (cone v F) (cone v F ∩ Q) ∧ IsFace Q (cone v F ∩ Q) := by
  have e : cone v F ∩ Q = F ∩ Q := by
    refine Set.Subset.antisymm ?_ (Set.inter_subset_inter base_sub (Set.Subset.refl Q))
    rintro x ⟨hx,hx'⟩
    have ne : x ≠ v := by rintro rfl; contradiction
    obtain ⟨y,hy,ly⟩ := b.tip hx ne
    have eq : x = y := by
      by_contra n
      exact ho ((b.restrict h.1 hq hx' hy ly.2.1 ne).2 n)
    exact ⟨eq.symm ▸ hy,hx'⟩
  rw [e]
  rcases F.eq_empty_or_nonempty with rfl|hf
  · rw [Set.empty_inter]
    constructor <;> exact ⟨convex_empty,Set.empty_subset _,fun _ _ _ _ _ hz => False.elim hz⟩
  have m := h.1.2.2.1 _ b.cell _ b.face hf
  exact ⟨face_trans ⟨b.face.1,b.face.2.mono (b.sub h.1) base_sub⟩ (meet h.1 m hq),
    Set.inter_comm Q F ▸ meet h.1 hq m⟩

def split (C : Set (Set V)) (v : V) : Set (Set V) :=
  {S | (S ∈ C ∧ v ∉ S) ∨ ∃ P F, Base C v P F ∧ S = cone v F}

theorem Base.down (b : Base C v P F) (h : IsTriangulation C K)
    (hg : IsFace (cone v F) G) (hn : G.Nonempty) : G ∈ split C v := by
  obtain ⟨A,ha,hi,rfl⟩ := b.data h
  rw [cone,cone_eq] at hg
  have eq := face_hull (ha.insert v) hg
  have hf : IsFace P (convexHull ℝ (A ∩ G)) :=
    face_trans b.face (simplex_face ha (hi.mono (Set.subset_insert _ _)) Set.inter_subset_left)
  have ho : v ∉ convexHull ℝ (A ∩ G) :=
    fun hv => b.off (convexHull_mono Set.inter_subset_left hv)
  by_cases hv : v ∈ G
  · right
    refine ⟨P,_,⟨b.cell,b.point,hf,ho⟩,?_⟩
    rw [cone,cone_eq]
    exact eq.trans (congrArg (convexHull ℝ) (by ext; simp; grind))
  have e : G = convexHull ℝ (A ∩ G) :=
    eq.trans (congrArg (convexHull ℝ) (by ext; simp; grind))
  left
  exact ⟨h.1.2.2.1 _ b.cell _ (e.symm ▸ hf) hn,hv⟩

theorem split_simple (h : IsTriangulation C K) (hs : S ∈ split C v) : IsSimplex S := by
  rcases hs with ⟨hs,_⟩|⟨P,F,b,rfl⟩
  · exact h.2.1 _ hs
  exact b.simple h

theorem split_complex (h : IsTriangulation C K) (v : V) : IsPolytopeComplex (split C v) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (h.1.1.union ((h.1.1.insert ∅).image (cone v))).subset
    rintro S (⟨hs,_⟩|⟨P,F,b,rfl⟩)
    · exact Or.inl hs
    right
    refine ⟨F,?_,rfl⟩
    exact F.eq_empty_or_nonempty.imp id (h.1.2.2.1 _ b.cell _ b.face)
  · intro S hs
    obtain ⟨A,ha,hn,_,rfl⟩ := split_simple h hs
    exact ⟨isPolytope_convexHull ha,convexHull_nonempty_iff.mpr hn⟩
  · rintro S (⟨hs,ho⟩|⟨P,F,b,rfl⟩) G hg hn
    · exact Or.inl ⟨h.1.2.2.1 _ hs _ hg hn,fun hv => ho (hg.2.subset hv)⟩
    exact b.down h hg hn
  rintro S hs T ht
  right
  rcases hs with ⟨hs,ho⟩|⟨P,F,b,rfl⟩ <;> rcases ht with ⟨ht,hv⟩|⟨Q,G,d,rfl⟩
  · exact ⟨meet h.1 hs ht,Set.inter_comm T S ▸ meet h.1 ht hs⟩
  · rw [Set.inter_comm]; exact (d.old h hs ho).symm
  · exact b.old h ht hv
  exact ⟨b.compat d h,Set.inter_comm (cone v G) (cone v F) ▸ d.compat b h⟩

theorem insertPoint {C : Set (Set V)} {K : Set V} {v : V} (h : IsTriangulation C K) (hv : v ∈ K) :
    ∃ D : Set (Set V), IsTriangulation D K ∧ complexVertices D = insert v (complexVertices C) ∧
      ∀ S, S ∈ D ↔ S = {v} ∨ (S ∈ C ∧ v ∉ S) ∨
        ∃ P ∈ C, v ∈ P ∧ ∃ F ∈ C, F ⊆ P ∧ v ∉ F ∧ S = convexHull ℝ (insert v F) := by
  rw [← h.2.2] at hv
  obtain ⟨R,hr,vr⟩ := hv
  have one : {v} ∈ split C v := by
    right
    exact ⟨R,∅,⟨hr,vr,⟨convex_empty,Set.empty_subset _,fun _ _ _ _ _ hz => False.elim hz⟩,
      Set.notMem_empty _⟩,by simp [cone]⟩
  refine ⟨split C v,⟨split_complex h v,fun _ => split_simple h,?_⟩,?_,?_⟩
  · rw [← h.2.2]
    ext x
    constructor
    · rintro ⟨S,(⟨hs,_⟩|⟨P,F,b,rfl⟩),hx⟩
      · exact ⟨_,hs,hx⟩
      exact ⟨_,b.cell,b.sub h.1 hx⟩
    rintro ⟨P,hp,hx⟩
    by_cases vp : v ∈ P
    · by_cases ne : x = v
      · exact ⟨_,one,ne⟩
      obtain ⟨y,⟨ly,F,hf,ho,hy⟩,_⟩ := ray (h.1.2.1 _ hp).1 vp hx ne
      exact ⟨cone v F,Or.inr ⟨P,F,⟨hp,vp,hf.1,ho⟩,rfl⟩,
        (convex_convexHull ℝ (insert v F)).segment_subset apex (base_sub hy) ly.2.1⟩
    exact ⟨P,Or.inl ⟨hp,vp⟩,hx⟩
  · ext x
    change {x} ∈ split C v ↔ x = v ∨ {x} ∈ C
    constructor
    · rintro (⟨hs,_⟩|⟨P,F,b,e⟩)
      · exact Or.inr hs
      have m : v ∈ ({x} : Set V) := e.symm ▸ apex (F := F)
      exact Or.inl (Eq.symm m)
    rintro (rfl|hs)
    · exact one
    by_cases e : v = x
    · subst x; exact one
    exact Or.inl ⟨hs,e⟩
  intro S
  constructor
  · rintro (hs|⟨P,F,b,rfl⟩)
    · exact Or.inr (Or.inl hs)
    rcases F.eq_empty_or_nonempty with rfl|hn
    · left; simp [cone]
    exact Or.inr (Or.inr ⟨P,b.cell,b.point,F,h.1.2.2.1 _ b.cell _ b.face hn,
      b.face.2.subset,b.off,rfl⟩)
  rintro (rfl|hs|⟨P,hp,vp,F,hf,sub,ho,rfl⟩)
  · exact one
  · exact Or.inl hs
  have m := meet h.1 hp hf
  rw [Set.inter_eq_self_of_subset_right sub] at m
  exact Or.inr ⟨P,F,⟨hp,vp,m,ho⟩,rfl⟩

/-- Start with the nonempty faces of the hull, including the hull itself
when nonempty. Pulling introduces only extreme points. -/
theorem initial (hp : P.Finite) :
    ∃ D : Set (Set V), IsTriangulation D (convexHull ℝ P) ∧ complexVertices D ⊆ P := by
  let H := convexHull ℝ P
  let B := {F : Set V | IsFace H F ∧ F.Nonempty}
  have poly := isPolytope_convexHull hp
  have hc : IsPolytopeComplex B := by
    refine ⟨?_,?_,?_,?_⟩
    · apply (hp.powerset.image (convexHull ℝ)).subset
      rintro F ⟨hf,_⟩
      exact ⟨P ∩ F,Set.inter_subset_left,(face_hull hp hf).symm⟩
    · rintro F ⟨hf,hn⟩
      exact ⟨⟨face_polyhedral poly.1 hf,poly.2.subset hf.2.subset⟩,hn⟩
    · rintro F ⟨hf,_⟩ G hg hn
      exact ⟨face_trans hf hg,hn⟩
    rintro F ⟨hf,_⟩ G ⟨hg,_⟩
    have m : IsFace H (F ∩ G) := ⟨hf.1.inter hg.1,hf.2.inter hg.2⟩
    exact Or.inr ⟨face_nested hf m Set.inter_subset_left,face_nested hg m Set.inter_subset_right⟩
  have he : complexSupport B = H := by
    ext x
    constructor
    · rintro ⟨F,⟨hf,_⟩,hx⟩
      exact hf.2.subset hx
    intro hx
    exact ⟨H,⟨⟨convex_convexHull _ _,IsExtreme.rfl⟩,⟨x,hx⟩⟩,hx⟩
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  have hr : Ordered B (· ≤ ·) :=
    ⟨fun x _ y _ => le_total x y,fun _ _ _ _ => le_antisymm,fun _ _ _ _ _ _ => le_trans⟩
  obtain ⟨D,hd,eq,_⟩ := Pulling.triangulate _ hc hr
  rw [he] at hd
  refine ⟨D,hd,?_⟩
  rw [eq]
  intro x hx
  have m : {x} ∈ B := hx
  exact extremePoints_convexHull_subset (isExtreme_singleton.mp m.1.2)

theorem insertFinite (h : IsTriangulation C K) (hp : P.Finite) (hs : P ⊆ K) :
    ∃ D : Set (Set V), IsTriangulation D K ∧ complexVertices D = P ∪ complexVertices C := by
  induction P, hp using Set.Finite.induction_on with
  | empty => exact ⟨C,h,by rw [Set.empty_union]⟩
  | @insert v P _ _ ih =>
    obtain ⟨D,hd,eq⟩ := ih ((Set.subset_insert _ _).trans hs)
    obtain ⟨T,ht,et,_⟩ := insertPoint hd (hs (Set.mem_insert v P))
    exact ⟨T,ht,by rw [et,eq,Set.insert_union]⟩

theorem triangulate (hp : P.Finite) :
    ∃ D : Set (Set V), IsTriangulation D (convexHull ℝ P) ∧ complexVertices D = P := by
  obtain ⟨C,hc,hs⟩ := initial hp
  obtain ⟨D,hd,eq⟩ := insertFinite hc hp (subset_convexHull ℝ P)
  exact ⟨D,hd,eq.trans (Set.union_eq_self_of_subset_right hs)⟩

end A056.Geometry.Stellar
