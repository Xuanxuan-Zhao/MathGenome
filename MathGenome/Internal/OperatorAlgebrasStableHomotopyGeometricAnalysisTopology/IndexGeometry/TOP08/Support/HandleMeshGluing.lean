import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairInterpolation
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAbsorbLowerStrip
import Mathlib.Analysis.Calculus.TangentCone.Real
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMeshGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandlePrismMesh
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleCollarProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_A4

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Models
open JointTopology HandleData Set Structures
open SmoothManifolds.ModelData TOP05.Collars
open scoped Manifold ContDiff

/-- Use the same subset model, also in dimension zero. -/
def model (n : ℕ) (k : SmoothManifolds.ModelKind) :
    ModelWithCorners ℝ (Euclidean n) (ModelSpace n k) :=
  match k, n with
  | .halfSpace, m+1 => lastModel m
  | .halfSpace, 0 =>
    let e := Homeomorph.Set.univ (Euclidean 0)
    ModelWithCorners.ofConvexRange e.toPartialEquiv rfl convex_univ
      e.continuous e.symm.continuous (by change (interior (univ : Set (Euclidean 0))).Nonempty; simp)
  | .euclidean, m =>
    let e := Homeomorph.Set.univ (Euclidean m)
    ModelWithCorners.ofConvexRange e.toPartialEquiv rfl convex_univ
      e.continuous e.symm.continuous (by change (interior (univ : Set (Euclidean m))).Nonempty; simp)

theorem inclusion (n k) (x : ModelSpace n k) : model n k x = x.val := by
  cases k <;> cases n <;> rfl

variable {n : ℕ}

def present (B : Body.{0} n) : GEO12.Manifold where
  dim := n
  kind := B.kind
  carrier := B.X
  presentation := B.smooth
  model := model n B.kind
  inclusion := inclusion _ _
  charts := gluedCharts B.smooth.smoothStructure.val B.smooth.smoothStructure.property.1
  compatible := Subset.rfl
  regular := by
    refine @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (model n B.kind) ∞ B.X _
      (gluedCharts _ B.smooth.smoothStructure.property.1) ?_
    intro e e' he he'
    exact transition_smooth (inclusion _ _) (B.smooth.smoothStructure.property.1.2 e he e' he').1

theorem closed (B : Closed.{0} n) : GEO12.Closed (present B.toBody) :=
  ⟨B.closed.1,(Assembly.boundary_eq _).trans B.closed.2⟩

theorem triangulate (B : Closed.{0} n) :
    ∃ P : Simplices B.X, SmoothTriangulation (patches B.smooth.smoothStructure.val) P.K P.h := by
  obtain ⟨V,K,h,fin,reg⟩ := Assembly.closed _ (closed B)
  exact ⟨⟨V,K,fin,h⟩,reg⟩

theorem extended (B : Body.{0} n) (compact : CompactSpace B.X) :
    ∃ (D : Widen.Extension B) (P : Simplices D.L.X),
      SmoothTriangulation (patches D.L.smooth.smoothStructure.val) P.K P.h := by
  obtain ⟨D⟩ := Widen.extension B compact
  exact ⟨D,triangulate D.L⟩

theorem level {X : Type} [TopologicalSpace X] {A : Atlas X (n+1)} {Y : Set X}
    (h : Trace.smoothLevel (A := A) (S := ∅) Y) :
    ∃ (B : Closed.{0} n) (j : B.X → X) (P : Simplices B.X),
      Topology.IsEmbedding j ∧ range j = Y ∧
      (∀ x, matchesAt (charts B.smooth) (tests A) j x) ∧
      SmoothTriangulation (patches B.smooth.smoothStructure.val) P.K P.h := by
  obtain ⟨B,j,c,e,a,b,u⟩ := h
  let M : Closed.{0} n := ⟨B,c,u.symm.trans (preimage_empty)⟩
  obtain ⟨P,s⟩ := triangulate M
  exact ⟨M,j,P,e,a,b,s⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Models

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Structures Admissibility JointTopology HandleData Subdivision
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {P : Simplices X}
  {B C D W : Set X}

private theorem support_inside (h : P.carries D) {s : Finset P.V}
    {x : ↥(realization P.K)} (hx : P.h x ∈ D) (pos : ∀ i ∈ s, 0 < x.val i)
    (y : ↥(realization P.K)) (hy : y.val ∈ faceSet s) : P.h y ∈ D := by
  obtain ⟨_,L,_,mem⟩ := h
  obtain ⟨t,ht,xt⟩ := mem_iUnion₂.mp ((mem x).mpr hx)
  have st : s ⊆ t := fun i hi => by
    by_contra hn
    exact (pos i hi).ne' (xt.2.1 i hn)
  exact (mem y).mp (mem_iUnion₂.mpr ⟨t,ht,face_mono st hy⟩)

private theorem carries_of_dense (cl : IsClosed B) {U : Set X} (dense : B ⊆ closure U)
    (h : ∀ x : ↥(realization P.K), P.h x ∈ U → ∀ s ∈ P.K.faces,
      x.val ∈ faceSet s → (∀ i ∈ s, 0 < x.val i) →
      ∀ y : ↥(realization P.K), y.val ∈ faceSet s → P.h y ∈ B) :
    P.carries B := by
  let L : Structures.Complex P.V := {
    faces := {s ∈ P.K.faces | ∀ y : ↥(realization P.K), y.val ∈ faceSet s → P.h y ∈ B}
    empty := ⟨P.K.empty,fun _ hx => by simpa using hx.2.2⟩
    down := fun ht st => ⟨P.K.down ht.1 st,fun y hy => ht.2 y (face_mono st hy)⟩
    finiteStar := fun v => (P.K.finiteStar v).subset fun _ e => ⟨e.1.1,e.2⟩ }
  have sub : L.faces ⊆ P.K.faces := fun _ e => e.1
  have closed : IsClosed (realization L) :=
    (P.finite.subset sub).isClosed_biUnion fun s _ => closed_face s
  have incl : U ⊆ (fun z => (P.h.symm z).val) ⁻¹' realization L := by
    intro z hz
    obtain ⟨s,hs,hx,pos⟩ := support_face (P.h.symm z)
    exact mem_iUnion₂.mpr ⟨s,⟨hs,h _ (by rwa [P.h.apply_symm_apply]) s hs hx pos⟩,hx⟩
  refine ⟨cl,L,sub,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
    exact hs.2 x hx
  · intro hx
    have e : (P.h.symm (P.h x)).val ∈ realization L :=
      closure_minimal incl (closed.preimage
        (continuous_subtype_val.comp P.h.symm.continuous)) (dense hx)
    rwa [P.h.symm_apply_apply] at e

theorem carries_inter (a : P.carries B) (b : P.carries C) : P.carries (B ∩ C) := by
  apply carries_of_dense (a.1.inter b.1) subset_closure
  intro x hx s _ _ pos y hy
  exact ⟨support_inside a hx.1 pos y hy,support_inside b hx.2 pos y hy⟩

private theorem end_mem {U : Set I} (cl : IsClosed U) (h : Iio (1 : I) ⊆ U) :
    (1 : I) ∈ U := by
  apply closure_minimal h cl
  rw [closure_Iio' (show (Iio (1 : I)).Nonempty from ⟨0,(show (0 : I) < 1 from Real.zero_lt_one)⟩)]
  exact self_mem_Iic

/-- A closed piece can be recovered from the marked partition even if no
triangulation inside the piece was specified. -/
private theorem carries_partition (hd : P.carries D) (hw : P.carries W) (hb : IsClosed B)
    (hc : IsClosed C) (cover : D = B ∪ C) (meet : B ∩ C ⊆ W)
    (h : W ⊆ B ∨ B ⊆ closure (B \ W)) : P.carries B := by
  classical
  let U := if W ⊆ B then B else B \ W
  have dense : B ⊆ closure U := by
    unfold U
    split
    · exact subset_closure
    · exact h.resolve_left ‹_›
  apply carries_of_dense hb dense
  intro x hu s hs fx pos y fy
  by_cases hwx : P.h x ∈ W
  · unfold U at hu
    split at hu
    · exact (show W ⊆ B from by assumption) (support_inside hw hwx pos y fy)
    · exact (hu.2 hwx).elim
  have hx : P.h x ∈ B \ W := by
    unfold U at hu
    split at hu
    · exact ⟨hu,hwx⟩
    · exact hu
  let path : I → ↥(realization P.K) := fun t =>
    ⟨(1-t.val) • x.val + t.val • y.val, mem_iUnion₂.mpr ⟨s,hs,
      convex_face s fx fy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩⟩
  have fp (t : I) : (path t).val ∈ faceSet s :=
    convex_face s fx fy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have cp : Continuous (P.h ∘ path) := P.h.continuous.comp (by unfold path; fun_prop)
  have start : path 0 = x := by ext; simp [path]
  have stop : path 1 = y := by ext; simp [path]
  have all : Iio (1 : I) ⊆ (P.h ∘ path) ⁻¹' B := by
    intro t ht
    by_contra hn
    have cov : Iio (1 : I) ⊆ (P.h ∘ path) ⁻¹' B ∪ (P.h ∘ path) ⁻¹' C := by
      intro u _
      have hu := support_inside hd (show P.h x ∈ D by rw [cover]; exact Or.inl hx.1)
        pos (path u) (fp u)
      rw [cover] at hu
      exact hu
    obtain ⟨u,hu,ub,uc⟩ := isPreconnected_closed_iff.mp isPreconnected_Iio _ _
      (hb.preimage cp) (hc.preimage cp) cov
      ⟨0,(show (0 : I) < 1 from Real.zero_lt_one),show P.h (path 0) ∈ B by rw [start]; exact hx.1⟩
      ⟨t,ht,(cov ht).resolve_left hn⟩
    have pu : ∀ i ∈ s, 0 < (path u).val i := by
      intro i hi
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (show u.val < 1 from hu)) (pos i hi))
        (mul_nonneg u.property.1 (fy.1 i))
    exact hx.2 (support_inside hw (show P.h (path u) ∈ W from meet ⟨ub,uc⟩) pu x fx)
  have h : P.h (path 1) ∈ B := end_mem (hb.preimage cp) all
  rwa [stop] at h

theorem carries_piece (hd : P.carries D) (hw : P.carries W) (hb : IsClosed B)
    (hc : IsClosed C) (cover : D = B ∪ C) (meet : B ∩ C ⊆ W)
    (dense : B ⊆ closure (B \ W)) : P.carries B :=
  carries_partition hd hw hb hc cover meet (Or.inr dense)

theorem carries_split (hd : P.carries D) (hw : P.carries W) (hb : IsClosed B)
    (hc : IsClosed C) (cover : D = B ∪ C) (meet : B ∩ C = W) :
    P.carries B ∧ P.carries C := by
  subst W
  exact ⟨carries_partition hd hw hb hc cover Subset.rfl (Or.inl inter_subset_left),
    carries_partition hd hw hc hb (cover.trans (union_comm _ _))
      (inter_comm _ _).subset (Or.inl inter_subset_right)⟩

theorem carries_union (a : P.carries B) (b : P.carries C) : P.carries (B ∪ C) := by
  apply carries_of_dense (a.1.union b.1) subset_closure
  intro x hx s _ _ pos y hy
  exact hx.imp (fun e => support_inside a e pos y hy) (fun e => support_inside b e pos y hy)

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Structures JointTopology HandleData Subdivision
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {P : Simplices X}
  {d k q m : ℕ} {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
  (E : T.Enlargement)

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

private theorem on_block (i : Fin m) (p : T.N.X × I) :
    T.cyl p ∈ E.block i ↔ p.1 ∈ E.footprint i := by
  constructor
  · rintro (⟨z,hz,he⟩|⟨z,he⟩)
    · rwa [← T.cylinder.injective he]
    obtain ⟨w,rfl,_⟩ := (T.glue i p z).mp he.symm
    exact Or.inl ⟨w,rfl⟩
  · exact fun h => Or.inl ⟨p,h,rfl⟩

private theorem on_wall (i : Fin m) : E.block i ∩ E.exterior = E.wallSide i := by
  haveI := T.N.smooth.topologicalManifold.hausdorff
  have cl : IsClosed (E.footprint i) :=
    (isCompact_range (T.framed i).1.continuous).isClosed.union
      (isCompact_range (E.emb i).continuous).isClosed
  ext x
  constructor
  · rintro ⟨hb,p,hp,rfl⟩
    exact ⟨p,⟨subset_closure ((on_block E i p).mp hb),fun h => hp (mem_iUnion.mpr ⟨i,h⟩)⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    change p.1 ∈ frontier (E.footprint i) at hp
    have hm := cl.closure_subset hp.1
    refine ⟨(on_block E i p).mpr hm,p,?_,rfl⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases e : i = j
    · subst j; exact hp.2 hj
    exact disjoint_left.mp (E.apart e) hm (interior_subset hj)

private theorem block_dense (i : Fin m) :
    E.block i ⊆ closure (E.block i \ E.exterior) := by
  intro x hx
  by_cases h : x ∈ E.exterior
  · have hw : x ∈ E.wallSide i := (on_wall E i).subset ⟨hx,h⟩
    obtain ⟨⟨y,t⟩,hy,rfl⟩ := hw
    change y ∈ frontier (E.footprint i) at hy
    rw [Trace.Enlargement.footprint,E.frontier_eq] at hy
    obtain ⟨z,rfl⟩ := hy
    let f : I → X := fun u => T.cyl (E.band i (z,u),t)
    have cf : Continuous f :=
      T.cylinder.continuous.comp (((E.emb i).continuous.comp
        (continuous_const.prodMk continuous_id)).prodMk continuous_const)
    apply end_mem (U := f ⁻¹' closure (E.block i \ E.exterior)) (isClosed_closure.preimage cf)
    intro u hu
    have mem : E.band i (z,u) ∈ E.footprint i := Or.inr ⟨_,rfl⟩
    apply subset_closure
    refine ⟨(on_block E i _).mpr mem,?_⟩
    rintro ⟨p,hp,ep⟩
    obtain rfl := T.cylinder.injective ep
    have fr : E.band i (z,u) ∈ frontier (E.footprint i) :=
      ⟨subset_closure mem,fun h => hp (mem_iUnion.mpr ⟨i,h⟩)⟩
    rw [Trace.Enlargement.footprint,E.frontier_eq] at fr
    obtain ⟨w,he⟩ := fr
    exact (ne_of_lt hu) (congrArg Prod.snd ((E.emb i).injective he)).symm
  exact subset_closure ⟨hx,h⟩

variable [T2Space X]

private theorem closed_block (i : Fin m) : IsClosed (E.block i) := by
  have comp : IsCompact (E.footprint i) :=
    (isCompact_range (T.framed i).1.continuous).union (isCompact_range (E.emb i).continuous)
  have pc : IsCompact {z : T.N.X × I | z.1 ∈ E.footprint i} := by
    simpa only [prod_univ] using! comp.prod (isCompact_univ (X := I))
  exact (pc.image T.cylinder.continuous).isClosed.union
    (isCompact_range (T.disks i).continuous).isClosed

theorem block_marks (region : P.carries T.region) (low : P.carries T.low)
    (outside : P.carries E.exterior) (i : Fin m) :
    P.carries (E.block i) ∧ P.carries (E.base i) ∧ P.carries (E.wallSide i) := by
  let C := E.exterior ∪ ⋃ j : {j // j ≠ i}, E.block j.val
  have hc : IsClosed C := outside.1.union
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => closed_block E j.val)
  have sub (j) : E.block j ⊆ T.region := by
    rintro x (⟨p,_,rfl⟩|h)
    · exact Or.inl ⟨p,rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨j,h⟩)
  have cov : T.region = E.block i ∪ C := by
    have incl (j) : E.block j ⊆ E.block i ∪ C := by
      by_cases e : j = i
      · subst j; exact subset_union_left
      exact fun x h => Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,h⟩))
    apply Subset.antisymm
    · rintro x (⟨p,rfl⟩|h)
      · by_cases hp : p.1 ∈ E.outside
        · exact Or.inr (Or.inl ⟨p,hp,rfl⟩)
        obtain ⟨j,hj⟩ := mem_iUnion.mp (not_not.mp hp)
        exact incl j ((on_block E j p).mpr (interior_subset hj))
      exact iUnion_subset (fun j x h => incl j (Or.inr h)) h
    exact union_subset (sub i) (union_subset (by rintro _ ⟨p,_,rfl⟩; exact Or.inl ⟨p,rfl⟩)
      (iUnion_subset fun j => sub j.val))
  have meet : E.block i ∩ C ⊆ E.exterior := by
    rintro x ⟨hi,h|h⟩
    · exact h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exfalso
    rcases hi with ⟨p,hp,rfl⟩|⟨z,rfl⟩
    · exact disjoint_left.mp (E.apart j.property) ((on_block E _ p).mp hj) hp
    rcases hj with ⟨p,hp,e⟩|hd
    · exact disjoint_left.mp (E.apart j.property) hp ((on_block E i p).mp
        (Or.inr ⟨z,e.symm⟩))
    exact disjoint_left.mp (T.separate j.property) hd ⟨z,rfl⟩
  have block := carries_piece region outside (closed_block E i) hc cov meet (block_dense E i)
  have base : E.base i = E.block i ∩ T.low := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(on_block E i (y,0)).mpr hy,y,rfl⟩
    rintro ⟨hb,y,rfl⟩
    exact ⟨y,(on_block E i (y,0)).mp hb,rfl⟩
  rw [base,← on_wall E i]
  exact ⟨block,carries_inter block low,carries_inter block outside⟩
end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Structures JointTopology HandleData Subdivision
open scoped unitInterval
variable {X : Type} [TopologicalSpace X]
  {d k q m : ℕ} {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
  (E : T.Enlargement)

theorem exterior_at (x : ↥E.outside) (t : I) :
    (exteriorProduct E).map (floorCoord E x,t) = T.cyl (x.val,t) := by
  simp [exteriorProduct]

theorem exterior_coords (x) (hx : x ∈ E.outside) (t) :
    ∃ y : ↥(exteriorProduct E).base, y.val = T.cyl (x,0) ∧
      (exteriorProduct E).map (y,t) = T.cyl (x,t) :=
  ⟨floorCoord E ⟨x,hx⟩,rfl,exterior_at E _ _⟩

theorem exterior_range : range (exteriorProduct E).map = E.exterior := by
  ext x
  constructor
  · rintro ⟨⟨y,t⟩,rfl⟩
    exact ⟨(((floorCoord E).symm y).val,t),((floorCoord E).symm y).property,rfl⟩
  · rintro ⟨⟨y,t⟩,hy,rfl⟩
    exact ⟨(floorCoord E ⟨y,hy⟩,t),exterior_at E _ _⟩

theorem exterior_regular : (exteriorProduct E).regular A := by
  intro z n s f x hz
  let g : s → T.N.X := fun y => ((floorCoord E).symm (f y).1).val
  have eq : (fun w => T.cyl (w,0)) ∘ g = Subtype.val ∘ Prod.fst ∘ f :=
    funext fun y => congrArg Subtype.val ((floorCoord E).apply_symm_apply (f y).1)
  have hg := T.bottom _ n s g x rfl
  rw [eq] at hg
  have out : g x ∉ ⋃ i, range (T.foot i) := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ((floorCoord E).symm (f x).1).property
      (mem_iUnion.mpr ⟨i,Widen.foot_inside E i hi⟩)
  exact (and_congr_left' hg.symm).trans
    (T.product (g x,(f x).2) out n s (fun y => (g y,(f y).2)) x rfl)

theorem exterior_side (z) : (exteriorProduct E).map z ∈ S ↔ z.1.val ∈ S := by
  obtain ⟨y,t⟩ := z
  obtain ⟨x,rfl⟩ := (floorCoord E).surjective y
  rw [exterior_at,T.fixed]
  exact (T.fixed (x.val,0)).symm

theorem exterior_side_eq :
    (exteriorProduct E).vertical S = S ∩ T.region := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(exterior_side E z).mpr hz,Or.inl ⟨_,rfl⟩⟩
  rintro ⟨hs,⟨⟨y,t⟩,rfl⟩|h⟩
  · have hb := (T.fixed (y,t)).mp hs
    have hy : y ∈ E.outside := by
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rcases interior_subset hi with h|h
      · exact disjoint_left.mp (T.interiorFeet i) h hb
      exact disjoint_left.mp (E.inside i) h hb
    exact ⟨(floorCoord E ⟨y,hy⟩,t),(T.fixed (y,0)).mpr hb,exterior_at E _ _⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact (disjoint_left.mp (T.away i) hi hs).elim

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Structures JointTopology HandleData Subdivision
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [T2Space X]
  {d k q m : ℕ} {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
  {P : Simplices X} (D : Schedule A L U S c)

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

theorem region_closed (T : Trace A S k q m) : IsClosed T.region := by
  letI := T.compact
  exact (isCompact_range T.cylinder.continuous).isClosed.union
    (isClosed_iUnion_of_finite fun i => (isCompact_range (T.disks i).continuous).isClosed)

theorem strip_closed (R : ProductRegion X) (hr : R = D.initial ∨ R ∈ range D.after) :
    IsClosed (range R.map) := by
  letI : CompactSpace ↥R.base := isCompact_iff_compactSpace.mp (D.regular R hr).2.1
  exact (isCompact_range R.emb.continuous).isClosed

theorem past_closed (n : ℕ) : IsClosed (D.past n) := by
  induction n with
  | zero =>
    rw [D.begin_eq]
    exact strip_closed D _ (Or.inl rfl)
  | succ n ih =>
    by_cases hn : n < d+2
    · let i : Fin (d+2) := ⟨n,hn⟩
      rw [D.step i]
      exact (ih.union (region_closed _)).union (strip_closed D _ (Or.inr ⟨i,rfl⟩))
    rw [D.full _ (by omega)]
    exact isClosed_univ

theorem trace_marks
    (lo : ∀ n, P.carries (D.trace n).low)
    (hi : ∀ n, P.carries (D.trace n).high) :
    ∀ n, P.carries (D.trace n).region := by
  have split (i : Fin (d+2)) (h : P.carries (D.past (i.val+1))) :
      P.carries (D.past i.val) ∧ P.carries (D.trace i).region := by
    have pre := (carries_split h (hi i) ((past_closed D _).union (region_closed _))
      (strip_closed D _ (Or.inr ⟨i,rfl⟩)) (D.step i) (D.join i)).1
    exact carries_split pre (lo i) (past_closed D _) (region_closed _) rfl (D.meet i)
  have past (n) (hn : n ≤ d+2) : P.carries (D.past n) := by
    induction hn using Nat.decreasingInduction with
    | self =>
      rw [D.full _ le_rfl]
      exact ⟨isClosed_univ,P.K,Subset.rfl,fun x => iff_of_true x.property (mem_univ _)⟩
    | of_succ n hn ih => exact (split ⟨n,hn⟩ ih).1
  exact fun i => (split i (past _ i.isLt)).2

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Structures JointTopology HandleData Subdivision
open scoped unitInterval
variable {X : Type} [TopologicalSpace X]
  {d k q m : ℕ} {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
  {P : Simplices X} {T : Trace A S k q m} {R : ProductRegion X}

def ProductFit (P : Simplices X) (S : Set X) (R : ProductRegion X) : Prop :=
  ∃ (B : Simplices ↥R.base) (H : CylinderMesh B),
    B.carries {x | x.val ∈ S} ∧ P.Fits H.toSimplices R.map

theorem ProductFit.side (h : ProductFit P S R) : P.carries (R.vertical S) := by
  obtain ⟨B,H,mark,fit⟩ := h
  exact fit.carries (H.vertical _ mark)

theorem ProductFit.bottom (h : ProductFit P S R) : P.carries R.base := by
  obtain ⟨B,H,mark,fit⟩ := h
  have eq : R.map '' {z | z.2 = 0} = R.base := by
    ext x
    constructor
    · rintro ⟨⟨y,t⟩,ht,rfl⟩
      change t = 0 at ht
      rw [ht,R.zero]
      exact y.property
    exact fun hx => ⟨(⟨x,hx⟩,0),rfl,R.zero _⟩
  rw [← eq]
  exact fit.carries (H.ends 0 (Or.inl rfl))

def StripFit (P : Simplices X) (S : Set X) (R : ProductRegion X) : Prop :=
  ∃ V : ProductRegion X, V.base = R.base ∧ V.top = R.top ∧ range V.map = range R.map ∧
    V.vertical S = S ∩ range R.map ∧ ProductFit P S V

theorem StripFit.side (h : StripFit P S R) : P.carries (S ∩ range R.map) := by
  obtain ⟨V,_,_,_,e,f⟩ := h
  rw [← e]
  exact f.side

def EndFits (P : Simplices X) (T : Trace A S k q m) : Prop :=
  ∀ Y, Y = T.low ∨ Y = T.high →
    ∃ R : ProductRegion X, IsEnd A S Y T.region R ∧ ProductFit P S R

theorem EndFits.mark (h : EndFits P T) (Y) (e : Y = T.low ∨ Y = T.high) :
    P.carries Y := by
  obtain ⟨V,he,f⟩ := h Y e
  exact he.1 ▸ f.bottom

variable [T2Space X]

theorem ProductFit.prism (h : ProductFit P S R) :
    letI := P.cw
    Nonempty (Prism P.tri S R) := by
  obtain ⟨B,H,mark,fit⟩ := h
  exact Simplices.Fits.prism (H := H) fit mark

theorem StripFit.slab (h : StripFit P S R) :
    letI := P.cw
    Nonempty (Slab P.tri S R) := by
  obtain ⟨V,a,b,c,e,f⟩ := h
  letI := P.cw
  exact ⟨V,a,b,c,e,f.prism.some⟩

theorem layer_of_fit (E : T.Enlargement) (h : ProductFit P S (exteriorProduct E))
    (ends : EndFits P T) (region : P.carries T.region) :
    letI := P.cw
    Nonempty (Layer P.tri T) := by
  letI := P.cw
  have lo := ends.mark _ (Or.inl rfl)
  have hi := ends.mark _ (Or.inr rfl)
  have outside : P.carries E.exterior := by
    rw [← exterior_range]
    obtain ⟨B,H,mark,fit⟩ := h
    exact fit.2.1
  refine ⟨E,exteriorProduct E,exterior_range E,exterior_coords E,h.prism.some,
    exterior_regular E,⟨P.cellular lo,P.cellular hi,P.cellular region⟩,?_,?_⟩
  · intro i
    obtain ⟨b,a,w⟩ := block_marks E region lo outside i
    exact ⟨P.cellular b,P.cellular a,P.cellular w⟩
  intro Y e
  obtain ⟨V,⟨a,b,c,d,_⟩,f⟩ := ends Y e
  exact ⟨V,a,b,f.prism,c,d⟩

theorem assemble_fits (D : Schedule A L U S c) (smooth : SmoothTriangulation A P.K P.h)
    (initial : StripFit P S D.initial) (after : ∀ i, StripFit P S (D.after i))
    (ends : ∀ i, EndFits P (D.trace i))
    (outside : ∀ i, ∃ E : (D.trace i).Enlargement, ProductFit P S (exteriorProduct E)) :
    Nonempty (AssemblyData D) := by
  letI := P.cw
  have regions := trace_marks D (fun i => (ends i).mark _ (Or.inl rfl))
    (fun i => (ends i).mark _ (Or.inr rfl))
  have marks (i) : P.carries (S ∩ (D.trace i).region) := by
    obtain ⟨E,h⟩ := outside i
    rw [← exterior_side_eq E]
    exact h.side
  have sides (n : ℕ) (hn : n ≤ d+2) : P.carries (S ∩ D.past n) := by
    induction n with
    | zero => rw [D.begin_eq]; exact initial.side
    | succ n ih =>
      let i : Fin (d+2) := ⟨n,hn⟩
      rw [D.step i,inter_union_distrib_left,inter_union_distrib_left]
      exact carries_union (carries_union (ih (by omega)) (marks i)) (after i).side
  have side := sides (d+2) le_rfl
  rw [D.full _ le_rfl,inter_univ] at side
  let B := initial.slab.some
  let F := fun i => (after i).slab.some
  refine ⟨P.cw,P.tri,smooth,⟨?_,?_,P.cellular side⟩,B,?_,F⟩
  · rw [← D.start,← B.bottom]
    exact B.prisms.baseCells
  · rw [← D.last,← (F _).top]
    exact (F _).prisms.topCells
  intro i
  exact (layer_of_fit (outside i).choose (outside i).choose_spec (ends i) (regions i)).some

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Structures JointTopology HandleData Widen
open scoped unitInterval ContDiff
variable {X : Type} [TopologicalSpace X]
  {d k q m : ℕ} {A : Atlas X (d+1)} {S : Set X}
  {T : Trace A S k q m}

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

abbrev Time := Ico (0:ℝ) 1

def shorten {r : ℝ} (hr : r ∈ Ioo 0 1) (z : Rim k q × I) : Rim k q × Time :=
  (z.1,⟨r*z.2.val,mul_nonneg hr.1.le z.2.property.1,
    (mul_le_of_le_one_right hr.1.le z.2.property.2).trans_lt hr.2⟩)

theorem shorten_emb {r : ℝ} (hr : r ∈ Ioo 0 1) :
    IsEmbedding (shorten (k := k) (q := q) hr) := by
  have co : Continuous (shorten (k := k) (q := q) hr) := by unfold shorten; fun_prop
  refine (co.isClosedEmbedding ?_).isEmbedding
  intro x y e
  exact Prod.ext (congrArg (fun z : Rim k q × Time => z.1) e) (Subtype.ext (mul_left_cancel₀ hr.1.ne'
    (congrArg (fun z : Rim k q × Time => z.2.val) e)))

theorem shorten_smooth {r : ℝ} (hr : r ∈ Ioo 0 1) (z : Rim k q × I) :
    matchesAt (bandTests k q) (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
      (shorten hr) z := by
  intro n s f x _
  let E := V k × V q × ℝ
  let mul : E → E := fun p => (p.1,p.2.1,r*p.2.2)
  let inv : E → E := fun p => (p.1,p.2.1,p.2.2/r)
  have cm : ContDiff ℝ ∞ mul := by unfold mul E; fun_prop
  have ci : ContDiff ℝ ∞ inv := by unfold inv E; fun_prop
  constructor
  · intro h
    exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) cm.contDiffOn
  · intro h
    have hi := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) ci.contDiffOn
    let a : Rim k q × Time → E := fun p => (p.1.1.val,p.1.2.val,p.2.val)
    change ambient (inv ∘ a ∘ shorten hr) s f x at hi
    have e : inv ∘ a ∘ shorten (k := k) (q := q) hr =
        fun p => (p.1.1.val,p.1.2.val,p.2.val) := by
      funext p
      simp [inv,a,shorten,hr.1.ne']
    rw [e] at hi
    exact hi

private theorem rim_cover (E : T.Enlargement) (i : Fin m)
    (f : Rim k q × Time → T.N.X)
    (start : ∀ z, z.2.val = 0 → f z = T.foot i (rim z.1)) :
    range (T.foot i) ⊆ interior (range (T.foot i)) ∪ range f := by
  letI := T.N.smooth.topologicalManifold.hausdorff
  intro x hx
  by_cases h : x ∈ range (E.band i)
  · obtain ⟨p,rfl⟩ := h
    have e := (E.meet i p).mp hx
    right
    refine ⟨(p.1,⟨0,le_rfl,zero_lt_one⟩),?_⟩
    rw [start _ rfl,← E.start]
    exact congrArg (E.band i) (Prod.ext rfl e.symm)
  left
  have op := (isCompact_range (E.emb i).continuous).isClosed.isOpen_compl
  exact interior_maximal (show interior (E.footprint i) ∩ (range (E.band i))ᶜ ⊆
    range (T.foot i) from fun _ p => (interior_subset p.1).resolve_right p.2)
    (isOpen_interior.inter op) ⟨foot_inside E i hx,h⟩

private theorem truncate_band (E : T.Enlargement) (C : AttachmentCharts T) (i : Fin m)
    (K : Set T.N.X) (hc : IsCompact K) (hk : K ⊆ C.tube i) :
    ∃ B : BandData T.N (T.foot i) (C.tube i),
      K ⊆ interior (range (T.foot i) ∪ range B.b) := by
  letI := T.N.smooth.topologicalManifold.hausdorff
  obtain ⟨f,emb,sm,start,meet,tube⟩ := C.collared i
  let D := K \ interior (range (T.foot i))
  have sub : D ⊆ range f := by
    intro x h
    have a := hk h.1
    rw [tube] at a
    exact a.elim (fun b => (rim_cover E i f start b).resolve_left h.2) id
  have cp := emb.isInducing.isCompact_preimage' (hc.diff isOpen_interior) sub
  obtain ⟨r,hr,small⟩ : ∃ r ∈ Ioo (0:ℝ) 1, ∀ p ∈ f ⁻¹' D, p.2.val < r := by
    by_cases h : (f ⁻¹' D).Nonempty
    · obtain ⟨p,hp,ma⟩ := cp.exists_isMaxOn h
        (show Continuous (fun p : Rim k q × Time => p.2.val) by fun_prop).continuousOn
      obtain ⟨r,l,u⟩ := exists_between p.2.property.2
      exact ⟨r,⟨p.2.property.1.trans_lt l,u⟩,fun z hz => (ma hz).trans_lt l⟩
    exact ⟨1/2,by constructor <;> norm_num,fun p hp => (h ⟨p,hp⟩).elim⟩
  let b := f ∘ shorten hr
  have be : IsEmbedding b := emb.comp (shorten_emb hr)
  let F := range (T.foot i) ∪ range b
  have iff (p) : f p ∈ F ↔ p.2.val ≤ r := by
    unfold F b
    rw [mem_union,meet,range_comp,emb.injective.mem_set_image]
    constructor
    · rintro (h|⟨z,rfl⟩)
      · exact h.le.trans hr.1.le
      exact mul_le_of_le_one_right hr.1.le z.2.property.2
    intro h
    exact Or.inr ⟨(p.1,⟨p.2.val/r,div_nonneg p.2.property.1 hr.1.le,
      (div_le_one hr.1).mpr h⟩),Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hr.1.ne'))⟩
  have inside (p) (hp : p.2.val < r) : f p ∈ interior F := by
    have op : IsOpen {p : Rim k q × Time | p.2.val < r} :=
      isOpen_lt (by fun_prop) continuous_const
    obtain ⟨V,hv,e⟩ := emb.isInducing.isOpen_iff.mp op
    refine interior_maximal (show C.tube i ∩ V ⊆ F from ?_) ((C.room i).1.inter hv) ?_
    swap
    · exact ⟨by rw [tube]; exact Or.inr ⟨_,rfl⟩,show p ∈ f ⁻¹' V by rw [e]; exact hp⟩
    rintro x ⟨hx,v⟩
    rw [tube] at hx
    rcases hx with a|⟨z,rfl⟩
    · exact Or.inl a
    exact (iff z).mpr (le_of_lt (show z ∈ {p : Rim k q × Time | p.2.val < r} by rwa [← e]))
  have foot (x) (hx : x ∈ range (T.foot i)) : x ∈ interior F := by
    rcases rim_cover E i f start hx with h|⟨p,rfl⟩
    · exact interior_mono subset_union_left h
    exact inside p (((meet p).mp hx).trans_lt hr.1)
  refine ⟨⟨b,be,?_,?_,?_,?_,?_⟩,?_⟩
  · intro z n s g x e
    exact (shorten_smooth hr z n s g x e).trans (sm _ n s (shorten hr ∘ g) x rfl)
  · intro z
    exact start _ (by simp [shorten])
  · intro z
    rw [show b z = f (shorten hr z) from rfl,meet]
    change r*z.2.val = 0 ↔ z.2 = 0
    rw [mul_eq_zero,or_iff_right hr.1.ne']
    exact ⟨fun h => Subtype.ext h,fun h => by simp [h]⟩
  · rintro _ ⟨z,rfl⟩
    rw [tube]
    exact Or.inr ⟨_,rfl⟩
  · have cl : IsClosed F := (isCompact_range (T.framed i).1.continuous).isClosed.union
      (isCompact_range be.continuous).isClosed
    ext x
    constructor
    · intro h
      rcases cl.closure_subset h.1 with a|⟨z,rfl⟩
      · exact (h.2 (foot _ a)).elim
      have eq : z.2 = 1 := by
        by_contra ne
        exact h.2 (inside (shorten hr z) (mul_lt_of_lt_one_right hr.1
          (lt_of_le_of_ne z.2.property.2 (fun e => ne (Subtype.ext e)))))
      exact ⟨z.1,congrArg b (Prod.ext rfl eq.symm)⟩
    rintro ⟨z,rfl⟩
    refine ⟨subset_closure (Or.inr ⟨_,rfl⟩),?_⟩
    let t : Time := ⟨r,hr.1.le,hr.2⟩
    have eq : b (z,1) = f (z,t) := congrArg f (Prod.ext rfl (Subtype.ext (mul_one r)))
    change b (z,1) ∉ interior F
    rw [eq]
    intro h
    have ht : t ∈ closure (Ioi t) := by
      obtain ⟨u,l,v⟩ := exists_between hr.2
      rw [closure_Ioi' (show (Ioi t).Nonempty from ⟨⟨u,hr.1.le.trans l.le,v⟩,l⟩)]
      exact self_mem_Ici
    have co : Continuous (fun s : Time => f (z,s)) := emb.continuous.comp
      (continuous_const.prodMk continuous_id)
    obtain ⟨u,hu,lt⟩ := mem_closure_iff.mp ht _ (isOpen_interior.preimage co) h
    exact (not_lt_of_ge ((iff (z,u)).mp (interior_subset hu))) lt
  · intro x hx
    by_cases h : x ∈ interior (range (T.foot i))
    · exact foot x (interior_subset h)
    obtain ⟨p,rfl⟩ := sub (show x ∈ D from ⟨hx,h⟩)
    exact inside p (small p ⟨hx,h⟩)


theorem enclosing (C : AttachmentCharts T) (K : Fin m → Set T.N.X)
    (hc : ∀ i, IsCompact (K i)) (hk : ∀ i, K i ⊆ C.tube i) :
    ∃ F : T.Enlargement, ∀ i, K i ⊆ interior (F.footprint i) ∧ F.footprint i ⊆ C.tube i := by
  obtain ⟨E⟩ := enlarge T C.dim
  choose B sub using fun i => truncate_band E C i _ (hc i) (hk i)
  have all (i) : range (T.foot i) ∪ range (B i).b ⊆ C.tube i :=
    union_subset (C.room i).2 (B i).small
  exact ⟨⟨fun i => (B i).b,fun i => (B i).emb,fun i => (B i).smooth,fun i => (B i).base,
    fun i => (B i).meets,fun i j h => (C.apart h).mono
      ((all i).trans subset_closure) ((all j).trans subset_closure),
    fun i => (C.inside i).mono_left ((B i).small.trans subset_closure),fun i => (B i).edge⟩,
    fun i => ⟨sub i,all i⟩⟩

/-- The smaller enlargement contains the entire closed rounding support on the
cylinder. Its exterior is a neighborhood of the retained exterior. -/
theorem nested (C : AttachmentCharts T) :
    ∃ F E : T.Enlargement,
      (∀ i z, T.cyl z ∈ closure (C.rimChart i).zone → z.1 ∈ interior (F.footprint i)) ∧
      (∀ i, F.footprint i ⊆ interior (E.footprint i)) ∧
      (∀ i, E.footprint i ⊆ C.tube i) ∧ E.outside ⊆ interior F.outside := by
  letI := T.compact
  letI := T.N.smooth.topologicalManifold.hausdorff
  let K := fun i => Prod.fst '' (T.cyl ⁻¹' closure (C.rimChart i).zone)
  have cp (i) : IsCompact (K i) :=
    (isClosed_closure.preimage T.cylinder.continuous).isCompact.image continuous_fst
  obtain ⟨F,hf⟩ := enclosing C K cp (by rintro i _ ⟨z,hz,rfl⟩; exact C.localize i z hz)
  have compact (i) : IsCompact (F.footprint i) :=
    (isCompact_range (T.framed i).1.continuous).union (isCompact_range (F.emb i).continuous)
  obtain ⟨E,he⟩ := enclosing C F.footprint compact (fun i => (hf i).2)
  refine ⟨F,E,fun i z hz => (hf i).1 ⟨z,hz,rfl⟩,fun i => (he i).1,fun i => (he i).2,?_⟩
  have op := (isClosed_iUnion_of_finite (fun i => (compact i).isClosed)).isOpen_compl
  exact (compl_subset_compl.mpr (iUnion_mono (fun i => (he i).1))).trans
    (interior_maximal (compl_subset_compl.mpr (iUnion_mono fun _ => interior_subset)) op)

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Structures Refinement Assembly
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M : GEO12.Manifold} {P : Set G} {p : G → M} {D : Set (Set G)}

/-- Coordinates of a protected piece in the initial parametrization.
The affine decoder is defined on the entire ambient space. -/
def Recorded {Y : Type} [TopologicalSpace Y] (P : Set G) (p : G → M)
    (D : Set (Set G)) (B : Simplices Y) (i : Y → M) :=
  IsEmbedding i ∧ ∃ (code : Y → G) (a : G →ᵃ[ℝ] (B.V → ℝ)),
    range code ⊆ P ∧ (∀ y, p (code y) = i y ∧ a (code y) = (B.h.symm y).val) ∧
    range code ∈ D ∧ ∀ t ∈ B.K.faces, code '' {y | (B.h.symm y).val ∈ faceSet t} ∈ D

/-- All recorded pieces use the very same smooth triangulation. Centroids
select a coarse face, and the projection stored in the stage decodes the
coordinates on the whole fine face. -/
theorem stage_fits (hm : GEO12.Closed M) (st : Stage (Assembly.charts M) P p D univ) :
    ∃ Q : Simplices M, SmoothTriangulation (patches M.presentation.smoothStructure.val) Q.K Q.h ∧
      (∀ W ∈ D, W ⊆ P → IsClosed (p '' W) → Q.carries (p '' W)) ∧
      ∀ {Y : Type} [TopologicalSpace Y] (B : Simplices Y) (i : Y → M),
        Recorded P p D B i → Q.Fits B i := by
  obtain ⟨E,ng,ns,fd,K,f,j,π,hf,sur,mj,ej,res⟩ := st
  obtain ⟨h,reg,eh⟩ := Assembly.triangulate hm hf sur
  refine ⟨⟨E,K.toComplex,K.fin,h⟩,reg.2,?_,?_⟩
  · intro W hw sub cl
    refine ⟨cl,subcomplex K (j '' W),fun _ hs => hs.1,?_⟩
    intro x
    apply (mem_subcomplex (res W hw) x).trans
    change eval K x.val ∈ j '' W ↔ h x ∈ p '' W
    rw [eh]
    constructor
    · rintro ⟨z,hz,e⟩
      exact ⟨z,hz,((ej z (sub hz)).2).symm.trans (congrArg f e)⟩
    rintro ⟨z,hz,e⟩
    exact ⟨z,hz,injOn_iff_injective.mpr hf.1.injective (mj (sub hz))
      ((eval_space K).subset ⟨_,x.property,rfl⟩) ((ej z (sub hz)).2.trans e)⟩
  intro Y _ B i recd
  obtain ⟨emb,code,a,sub,eq,whole,faces⟩ := recd
  let A := j '' range code
  have resp : Respects K A := res _ whole
  have key (y : Y) : j (code y) = eval K (h.symm (i y)).val := by
    apply injOn_iff_injective.mpr hf.1.injective (mj (sub (mem_range_self _)))
      ((eval_space K).subset ⟨_,(h.symm (i y)).property,rfl⟩)
    rw [(ej _ (sub (mem_range_self y))).2,(eq y).1,← eh,h.apply_symm_apply]
  have test (x : ↥(realization K.toComplex)) : eval K x.val ∈ A ↔ h x ∈ range i := by
    constructor
    · rintro ⟨_,⟨y,rfl⟩,e⟩
      exact ⟨y,by rw [eh,← e,(ej _ (sub (mem_range_self y))).2,(eq y).1]⟩
    rintro ⟨y,e⟩
    exact ⟨_,mem_range_self y,by rw [key,e,h.symm_apply_apply]⟩
  have compact : CompactSpace ↥(realization B.K) :=
    isCompact_iff_compactSpace.mp (compact_real B.finite)
  letI : CompactSpace Y := B.h.compactSpace
  refine ⟨emb,⟨(isCompact_range emb.continuous).isClosed,subcomplex K A,
    fun _ hs => hs.1,fun x => (mem_subcomplex resp x).trans (test x)⟩,?_⟩
  intro s hs inside
  change s ∈ K.faces at hs
  let b := a.comp (π.comp (eval K)).toAffineMap
  have decode (y) : b (h.symm (i y)).val = (B.h.symm y).val := by
    change a (π (eval K (h.symm (i y)).val)) = _
    rw [← key,(ej _ (sub (mem_range_self y))).1,(eq y).2]
  by_cases ne : s.Nonempty
  · obtain ⟨v,hv,ev⟩ := (eval_hull hs).symm.subset (s.centroid_mem_convexHull ne)
    let x : ↥(realization K.toComplex) := ⟨v,mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩
    obtain ⟨y,hy⟩ := inside x hv
    change i y = h x at hy
    obtain ⟨t,ht,hty⟩ := mem_iUnion₂.mp (B.h.symm y).property
    have all := hull_of_centroid_mem (res _ (faces t ht)) hs ne
      ⟨_,⟨y,hty,rfl⟩,by rw [key,hy,h.symm_apply_apply]; exact ev⟩
    refine ⟨t,ht,b,?_⟩
    intro z hz
    refine ⟨?_,decode z⟩
    obtain ⟨_,⟨u,hu,rfl⟩,eu⟩ := all ((eval_hull hs).subset
      ⟨(h.symm (i z)).val,hz,rfl⟩)
    have e : i u = i z := by
      rw [← (eq u).1,← (ej _ (sub (mem_range_self u))).2,eu,← eh,h.apply_symm_apply]
    exact emb.injective e ▸ (show (B.h.symm u).val ∈ faceSet t from hu)
  refine ⟨∅,B.K.empty,b,?_⟩
  intro y hy
  have zero := hy.2.2
  simp [Finset.not_nonempty_iff_eq_empty.mp ne] at zero

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Structures
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {Q : Simplices X} {i : Y → X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Set (Patch X E)} {B : Set (Patch Y E)}

/-- Restrict a triangulation along a marked embedding. The same face
coordinates work for every product in the restricted space. -/
theorem restrict_piece (ei : IsEmbedding i) (car : Q.carries (range i))
    (smooth : SmoothTriangulation A Q.K Q.h)
    (patch : ∀ b ∈ B, ∀ y ∈ b.dom, ∃ a ∈ A, i y ∈ a.dom ∧
      ∀ z, i z ∈ a.dom → z ∈ b.dom ∧ a.coord (i z) = b.coord z) :
    ∃ P : Simplices Y, SmoothTriangulation B P.K P.h ∧
      (∀ D : Set Y, Q.carries (i '' D) → P.carries D) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (H : Simplices Z) (j : Z → Y),
        Q.Fits H (i ∘ j) → P.Fits H j := by
  obtain ⟨_,L,sub,test⟩ := car
  have incl : realization L ⊆ realization Q.K := by
    intro x hx
    obtain ⟨s,hs,hy⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨s,sub hs,hy⟩
  let r := Set.inclusion incl
  have emb : IsEmbedding (Q.h ∘ r) := Q.h.isEmbedding.comp (IsEmbedding.inclusion incl)
  have same : range (Q.h ∘ r) = range i := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (test (r z)).mp z.property
    intro h
    have hx := (test (Q.h.symm x)).mpr (by rwa [Q.h.apply_symm_apply])
    exact ⟨⟨_,hx⟩,Q.h.apply_symm_apply x⟩
  let h : Triangulation L Y :=
    emb.toHomeomorph.trans ((Homeomorph.setCongr same).trans ei.toHomeomorph.symm)
  have eq (z) : i (h z) = Q.h (r z) :=
    congrArg Subtype.val (ei.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr same (emb.toHomeomorph z)))
  have back (y) : Q.h.symm (i y) = r (h.symm y) := by
    apply Q.h.injective
    rw [Q.h.apply_symm_apply,← eq,h.apply_symm_apply]
  let P : Simplices Y := ⟨Q.V,L,Q.finite.subset sub,h⟩
  have mark (D : Set Y) (hd : Q.carries (i '' D)) : P.carries D := by
    have cl : IsClosed D := by
      rw [← ei.injective.preimage_image D]
      exact hd.1.preimage ei.continuous
    apply carries_of_dense cl subset_closure
    intro x hx s hs fx pos y hy
    apply (ei.injective.mem_set_image).mp
    change i (h y) ∈ _
    rw [eq]
    exact support_inside hd (show Q.h (r x) ∈ i '' D by rw [← eq]; exact mem_image_of_mem _ hx)
      (s := s) pos (r y) hy
  refine ⟨P,?_,mark,?_⟩
  · intro s hs b hb x hx hdom
    obtain ⟨a,ha,mem,co⟩ := patch b hb (h x) hdom
    rw [eq] at mem
    obtain ⟨U,op,hu,g,dg,rank,localEq⟩ := smooth s (sub hs) a ha (r x) hx mem
    refine ⟨U,op,hu,g,dg,rank,?_⟩
    intro y hy uy
    obtain ⟨m,e⟩ := localEq (r y) hy uy
    rw [← eq] at m e
    exact ⟨(co _ m).1,e.trans (co _ m).2⟩
  intro Z _ H j fit
  have mc := fit.2.1
  rw [range_comp] at mc
  refine ⟨ei.of_comp_iff.mp fit.1,mark _ mc,?_⟩
  intro s hs all
  have cov (x : ↥(realization Q.K)) (hx : x.val ∈ faceSet s) : Q.h x ∈ range (i ∘ j) := by
    let y : ↥(realization L) := ⟨x.val,mem_iUnion₂.mpr ⟨s,hs,hx⟩⟩
    obtain ⟨z,hz⟩ := all y hx
    exact ⟨z,(congrArg i hz).trans (eq y)⟩
  obtain ⟨t,ht,a,aff⟩ := fit.2.2 s (sub hs) cov
  refine ⟨t,ht,a,?_⟩
  intro z hz
  have az := aff z
  rw [Function.comp_apply,back] at az
  exact az hz

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Structures Assembly
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M : GEO12.Manifold} {P : Set G} {p : G → M} {D : Set (Set G)}
  {X : Type} [TopologicalSpace X] {i : X → M} {A : Atlas X M.dim}

/-- Complete a protected initial stage on the closed ambient manifold, then
cut it along a recorded seam. The original side of the cut inherits the
smooth simplices and all the affine comparisons. -/
theorem finish_piece (hm : GEO12.Closed M) {T C : Set M} {W : Set G}
    (fin : D.Finite) (hc : IsCompact T) (st : Stage (Assembly.charts M) P p D T)
    (hz : IsClosed (p '' P)) (hP : p '' P ⊆ interior T)
    (ei : IsClosedEmbedding i) (cl : IsClosed C) (cover : univ = range i ∪ C)
    (seam : range i ∩ C = p '' W) (hw : W ∈ D) (sw : W ⊆ P)
    (patch : ∀ b ∈ A, ∀ y ∈ b.dom, ∃ a ∈ patches M.presentation.smoothStructure.val,
      i y ∈ a.dom ∧ ∀ z, i z ∈ a.dom → z ∈ b.dom ∧ a.coord (i z) = b.coord z) :
    ∃ Q : Simplices X, SmoothTriangulation A Q.K Q.h ∧
      ∀ {Y : Type} [TopologicalSpace Y] (B : Simplices Y) (j : Y → X),
        Recorded P p D B (i ∘ j) → Q.Fits B j := by
  obtain ⟨R,smooth,marks,fits⟩ := stage_fits hm (Assembly.finish hm fin hc st hz hP)
  have all : R.carries univ :=
    ⟨isClosed_univ,R.K,Subset.rfl,fun x => iff_of_true x.property (mem_univ _)⟩
  have cut := marks W hw sw (by rw [← seam]; exact ei.isClosed_range.inter cl)
  have piece := (carries_split all cut ei.isClosed_range cl cover seam).1
  obtain ⟨Q,reg,_,fit⟩ := restrict_piece ei.isEmbedding piece smooth patch
  exact ⟨Q,reg,fun B j h => fit B j (fits B _ h)⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology PolyMetric
variable {E F G : Type} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]

/-- At a reentrant corner the mixed point belongs to both boxes. The
two inverse estimates add with the sum of the two coordinate distances. -/
theorem boxes_lower {f : E → F × G} {A B : Set E} {U V : Set F} {S T : Set G}
    (inc : U ⊆ V) (sub : T ⊆ S) (left : f '' A = U ×ˢ S) (right : f '' B = V ×ˢ T)
    (inj : InjOn f (A ∪ B)) {c : ℝ} (hc : 0 < c)
    (a : ∀ x ∈ A, ∀ y ∈ A, c * dist x y ≤ dist (f x) (f y))
    (b : ∀ x ∈ B, ∀ y ∈ B, c * dist x y ≤ dist (f x) (f y))
    {x y : E} (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) :
    c * dist x y ≤ dist (f x).1 (f y).1 + dist (f x).2 (f y).2 := by
  have cross (u) (hu : u ∈ A) (v) (hv : v ∈ B) :
      c * dist u v ≤ dist (f u).1 (f v).1 + dist (f u).2 (f v).2 := by
    have h₁ := (left.subset (mem_image_of_mem f hu)).1
    have h₂ := (right.subset (mem_image_of_mem f hv)).2
    obtain ⟨z,hz,ez⟩ := left.symm.subset (show ((f u).1,(f v).2) ∈ U ×ˢ S from ⟨h₁,sub h₂⟩)
    obtain ⟨w,hw,ew⟩ := right.symm.subset (show ((f u).1,(f v).2) ∈ V ×ˢ T from ⟨inc h₁,h₂⟩)
    have e := inj (Or.inl hz) (Or.inr hw) (ez.trans ew.symm)
    subst w
    have aa := a u hu z hz
    have bb := b z hw v hv
    rw [ez,Prod.dist_eq] at aa bb
    simp only [dist_self,max_eq_right dist_nonneg,max_eq_left dist_nonneg] at aa bb
    calc
      _ ≤ c * (dist u z + dist z v) := mul_le_mul_of_nonneg_left (dist_triangle ..) hc.le
      _ ≤ _ := by rw [mul_add,add_comm]; exact add_le_add bb aa
  have same : dist (f x) (f y) ≤ dist (f x).1 (f y).1 + dist (f x).2 (f y).2 := by
    rw [Prod.dist_eq]
    exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact (a _ hx _ hy).trans same
  · exact cross _ hx _ hy
  · simpa only [dist_comm y x,dist_comm (f y).1 (f x).1,dist_comm (f y).2 (f x).2]
      using cross _ hy _ hx
  exact (b _ hx _ hy).trans same

section
variable {H J K : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem boxes_bi {P A B : Set H} {x : H} {f : H → J × K}
    {U V : Set J} {S T : Set K} (inc : U ⊆ V) (sub : T ⊆ S)
    (left : f '' A = U ×ˢ S) (right : f '' B = V ×ˢ T) (inj : InjOn f (A ∪ B))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (a : ∀ u ∈ A, ∀ v ∈ A, c * dist u v ≤ dist (f u) (f v))
    (b : ∀ u ∈ B, ∀ v ∈ B, c * dist u v ≤ dist (f u) (f v))
    {W : Set H} (hw : W ∈ 𝓝 x) (cover : P ∩ W ⊆ A ∪ B)
    (upper : ∀ u ∈ P ∩ W, ∀ v ∈ P ∩ W, dist (f u) (f v) ≤ C * dist u v) :
    BiAt P f x := by
  refine ⟨W,hw,c/2,C,half_pos hc,hC,fun u hu v hv => ⟨?_,upper u hu v hv⟩⟩
  have l := boxes_lower inc sub left right inj hc a b (cover hu) (cover hv)
  rw [Prod.dist_eq]
  have d := add_le_add (le_max_left (dist (f u).1 (f v).1) (dist (f u).2 (f v).2))
    (le_max_right (dist (f u).1 (f v).1) (dist (f u).2 (f v).2))
  linarith
end
end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData SmoothManifolds.ModelData SmoothManifolds.CornerData
open Set Filter Topology Structures
open scoped ContDiff unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Transition extensions on the embedded set. No ambient rank condition
is imposed away from the embedded set. -/
def Extends (u : X → E) (v : X → F) (x : X) :=
  ∃ U : Set E, IsOpen U ∧ u x ∈ U ∧ ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧
    ∀ᶠ y in 𝓝 x, g (u y) = v y

theorem test_extension [FiniteDimensional ℝ E] {u : X → E} {v : X → F} {x : X}
    {D : Set X} (op : IsOpen D) (hx : x ∈ D) (emb : IsEmbedding (D.domRestrict u))
    (h : ∀ d (s : Set (Euclidean d)) (f : s → X) (z : s), f z = x →
      ContinuousAt f z → ambient u s f z → ambient v s f z) :
    Extends u v x := by
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] Euclidean d := ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,d])
  let j := e ∘ D.domRestrict u
  let a := (e.toHomeomorph.isEmbedding.comp emb).toHomeomorph
  let f : ↥(range j) → X := Subtype.val ∘ a.symm
  let y : ↥D := ⟨x,hx⟩
  have eq (z) : e.symm z.val = u (f z) := by
    have b : e (u (f z)) = z.val := congrArg Subtype.val (a.apply_symm_apply z)
    rw [← b,e.symm_apply_apply]
  have fx : f (a y) = x := congrArg Subtype.val (a.symm_apply_apply y)
  have cf : Continuous f := continuous_subtype_val.comp a.symm.continuous
  obtain ⟨U,o,hu,g,hg,eg⟩ := h d _ f _ fx cf.continuousAt
    ⟨univ,isOpen_univ,trivial,e.symm,e.symm.contDiff.contDiffOn,Eventually.of_forall eq⟩
  refine ⟨e ⁻¹' U,o.preimage e.continuous,hu,g ∘ e,
    hg.comp e.contDiff.contDiffOn (mapsTo_preimage _ _),?_⟩
  have m : map (Subtype.val : ↥D → X) (𝓝 y) = 𝓝 x :=
    op.isOpenMap_subtype_val.map_nhds_eq continuousAt_subtype_val
  rw [← m,eventually_map]
  filter_upwards [a.continuous.continuousAt.eventually eg] with z hz
  have fz : f (a z) = z.val := congrArg Subtype.val (a.symm_apply_apply z)
  change g (a z).val = v (f (a z)) at hz
  rw [fz] at hz
  exact hz

theorem describes_of_changes {A : Atlas X n}
    (cover : ∀ x, ∃ a ∈ A, x ∈ a.dom)
    (chart : ∀ a ∈ A, IsOpen a.dom ∧ IsEmbedding (a.dom.domRestrict a.coord))
    (changes : ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ a.dom ∩ b.dom, Extends a.coord b.coord x) :
    Describes (tests A) A := by
  refine ⟨cover,chart,?_⟩
  intro a ha d s f z hz cf
  refine ⟨fun h => h.2 a ha hz,fun h => ⟨cf,?_⟩⟩
  intro b hb hzb
  obtain ⟨U,o,m,g,dg,eq⟩ := changes a ha b hb _ ⟨hz,hzb⟩
  obtain ⟨V,v,w,k,dk,e⟩ := Surgery.Radial.ambient_comp h o m dg
  refine ⟨V,v,w,k,dk,e.trans ?_⟩
  exact cf.eventually eq

theorem describes_body (N : Body.{0} n) :
    Describes (charts N.smooth) (patches N.smooth.smoothStructure.val) := by
  rw [← body_tests]
  apply describes_of_changes
  · intro x
    obtain ⟨c,hc,hx⟩ := N.smooth.smoothStructure.property.1.1 x
    exact ⟨_,⟨c,hc,rfl⟩,hx⟩
  · rintro _ ⟨c,_,rfl⟩
    exact ⟨c.open_source,IsEmbedding.subtypeVal.comp c.isEmbedding_restrict⟩
  rintro _ ⟨c,hc,rfl⟩ _ ⟨b,hb,rfl⟩ x ⟨hx,hy⟩
  exact SmoothManifolds.chartContDiffAt_of_compatible
    (N.smooth.smoothStructure.property.1.2 c hc b hb) hx hy

theorem describes_corner (W : CornerManifold n X) :
    Describes (tests (cornerAtlas W)) (cornerAtlas W) := by
  apply describes_of_changes
  · intro x
    obtain ⟨c,hc,hx⟩ := W.maximal.1.1 x
    exact ⟨_,⟨c,hc,rfl⟩,hx⟩
  · rintro _ ⟨c,_,rfl⟩
    exact ⟨c.2.open_source,IsEmbedding.subtypeVal.comp c.2.isEmbedding_restrict⟩
  rintro _ ⟨c,hc,rfl⟩ _ ⟨b,hb,rfl⟩ x ⟨hx,hy⟩
  have mem (y) (h : y ∈ c.2.source) (k : y ∈ b.2.source) :
      c.2 y ∈ (c.2.symm.trans b.2).source :=
    ⟨c.2.map_source h,by change c.2.symm (c.2 y) ∈ b.2.source; rw [c.2.left_inv h]; exact k⟩
  obtain ⟨U,o,m,g,dg,e⟩ := (W.maximal.1.2 c hc b hb).1 ⟨_,mem x hx hy⟩
  refine ⟨U,o,m,g,dg,?_⟩
  have co := continuousAt_subtype_val.comp (c.2.continuousAt hx)
  filter_upwards [c.2.open_source.mem_nhds hx,b.2.open_source.mem_nhds hy,
    co.preimage_mem_nhds (o.mem_nhds m)] with y h k v
  have eq := e ⟨_,mem y h k⟩ v
  change g (c.2 y).val = (b.2 (c.2.symm (c.2 y))).val at eq
  rw [c.2.left_inv h] at eq
  exact eq

theorem Describes.product {P : Plots X} {A : Set (Patch X E)} (h : Describes P A) :
    Describes (pair P (ambient (Subtype.val : I → ℝ))) (Panels.productPatch '' A) := by
  constructor
  · intro x
    obtain ⟨a,ha,m⟩ := h.cover x.1
    exact ⟨_,⟨a,ha,rfl⟩,m⟩
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨o,emb⟩ := h.chart a ha
    let g : ↥(Panels.productPatch a).dom → ↥a.dom × I :=
      fun z => (⟨z.val.1,z.property⟩,z.val.2)
    have eg : IsEmbedding g :=
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).of_comp_iff.mp IsEmbedding.subtypeVal
    exact ⟨o.preimage continuous_fst,(emb.prodMap IsEmbedding.subtypeVal).comp eg⟩
  rintro _ ⟨a,ha,rfl⟩ d s f z hz cf
  exact (and_congr_left' (h.test a ha d s (Prod.fst ∘ f) z hz cf.fst)).trans
    (Quadratic.ambientPair (i := fun p : X × I => a.coord p.1)
      (j := fun p => p.2.val) f).symm

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData SmoothManifolds.ModelData Set Filter Topology Structures Admissibility
open scoped ContDiff unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

theorem Describes.changes [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {P : Plots X} {Q : Plots Y} {A : Set (Patch X E)} {B : Set (Patch Y F)}
    (h : Describes P A) (k : Describes Q B) {j : X → Y} (emb : IsEmbedding j)
    {x : X} (test : matchesAt P Q j x)
    {a : Patch X E} (ha : a ∈ A) (hx : x ∈ a.dom)
    {b : Patch Y F} (hb : b ∈ B) (hy : j x ∈ b.dom) :
    Extends a.coord (b.coord ∘ j) x ∧ Extends (b.coord ∘ j) a.coord x := by
  have iff (d) (s : Set (Euclidean d)) (f : s → X) (z : s) (e : f z = x)
      (cf : ContinuousAt f z) :
      ambient a.coord s f z ↔ ambient (b.coord ∘ j) s f z :=
    (h.test a ha d s f z (e.symm ▸ hx) cf).symm.trans ((test d s f z e).trans
      (k.test b hb d s (j ∘ f) z (by rw [Function.comp_apply,e]; exact hy)
        (emb.continuous.continuousAt.comp cf)))
  obtain ⟨oa,ea⟩ := h.chart a ha
  obtain ⟨ob,eb⟩ := k.chart b hb
  have ej : IsEmbedding (fun z : ↥(j ⁻¹' b.dom) => (⟨j z.val,z.property⟩ : ↥b.dom)) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (emb.comp IsEmbedding.subtypeVal)
  exact ⟨test_extension oa hx ea (fun d s f z e cf => (iff d s f z e cf).mp),
    test_extension (ob.preimage emb.continuous) hy (eb.comp ej)
      (fun d s f z e cf => (iff d s f z e cf).mpr)⟩

variable {V : Type} {s : Finset V}

open Classical
private theorem coords_vertex (i : ↥s) :
    ∃ y ∈ faceSet s, coords s y = (fun j : ↥s => if j = i then (1 : ℝ) else 0) := by
  classical
  refine ⟨(fun j : V => if j = i.val then (1 : ℝ) else 0),⟨?_,?_,?_⟩,?_⟩
  · intro j
    dsimp
    split <;> norm_num
  · intro j hj
    exact ite_eq_right (show j ≠ i.val from fun h => hj (h.symm ▸ i.property))
  · simp [i.property]
  · funext j
    by_cases h : j = i
    · subst j; simp [coords]
    simp [coords,h,show j.val ≠ i.val from fun e => h (Subtype.ext e)]

private theorem sum_vertex (v x : ↥s → ℝ) (hv : ∑ i, v i = 0) :
    ∑ i, v i • ((fun j : ↥s => if j = i then (1 : ℝ) else 0) - x) = v := by
  classical
  rw [Finset.sum_congr rfl (g := fun i => v i • (fun j : ↥s => if j = i then (1 : ℝ) else 0) - v i • x)
    (fun i _ => smul_sub _ _ _),Finset.sum_sub_distrib,← Finset.sum_smul,hv,zero_smul,sub_zero]
  funext j
  simp [Finset.sum_apply]

/-- Directional uniqueness at any point of a closed simplex, including a
vertex. The mass-zero space is spanned by the directions to the vertices. -/
theorem face_derivative {x : V → ℝ} (hx : x ∈ faceSet s)
    {f g : (↥s → ℝ) → E} (df : DifferentiableAt ℝ f (coords s x))
    (dg : DifferentiableAt ℝ g (coords s x))
    (eq : f =ᶠ[𝓝[coords s '' faceSet s] coords s x] g) :
    EqOn (fderiv ℝ f (coords s x)) (fderiv ℝ g (coords s x)) {v | ∑ i, v i = 0} := by
  classical
  let D := coords s '' faceSet s
  have cv : Convex ℝ D := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb e
    exact ⟨_,convex_face s hu hv ha hb e,rfl⟩
  have m : coords s x ∈ D := mem_image_of_mem _ hx
  have cone := df.hasFDerivAt.hasFDerivWithinAt.unique_on
    (dg.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq eq (eq.eq_of_nhdsWithin m))
  intro v hv
  rw [← sum_vertex v (coords s x) hv,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  exact congrArg (v i • ·) (cone (mem_tangentConeAt_of_segment_subset
    (cv.segment_subset m (coords_vertex i))))

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData SmoothManifolds.ModelData Set Filter Topology Structures Admissibility
open scoped ContDiff unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Type} {K : Structures.Complex V}

theorem face_near (fin : K.faces.Finite) {s : Finset V} {x : ↥(realization K)}
    (hx : x.val ∈ faceSet s) {p : ↥(realization K) → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : Set (↥s → ℝ), IsOpen U ∧ R s x ∈ U ∧
      ∀ y : ↥(realization K), y.val ∈ faceSet s → R s y ∈ U → p y := by
  let D := {y : ↥(realization K) | y.val ∈ faceSet s}
  letI : CompactSpace ↥(realization K) := isCompact_iff_compactSpace.mp (Assembly.compact_real fin)
  letI : CompactSpace ↥D := isCompact_iff_compactSpace.mp
    ((closed_face s).preimage continuous_subtype_val).isCompact
  have emb : IsEmbedding (D.domRestrict (R s)) := by
    refine (((contR s).comp continuous_subtype_val).isClosedEmbedding ?_).isEmbedding
    intro y z e
    exact Subtype.ext (Subtype.ext (coords_inj y.property z.property e))
  let z : ↥D := ⟨x,hx⟩
  have ev : ∀ᶠ y in 𝓝 z, p y.val := continuousAt_subtype_val.eventually h
  rw [emb.isInducing.nhds_eq_comap] at ev
  obtain ⟨U,u,m⟩ := mem_comap.mp ev
  exact ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr u,
    fun y hy e => @m ⟨y,hy⟩ (show R s y ∈ U from interior_subset e)⟩

theorem RegularFaces.onFace {A : Set (Patch X E)} {h : ↥(realization K) → X}
    (reg : RegularFaces A K h) (s : Finset V) (hs : s ∈ K.faces) (a : Patch X E)
    (ha : a ∈ A) (x : ↥(realization K)) (hx : x.val ∈ faceSet s) (m : h x ∈ a.dom) :
    ∃ U : Set (↥s → ℝ), IsOpen U ∧ R s x ∈ U ∧
      ∃ g : (↥s → ℝ) → E, ContDiffOn ℝ ∞ g U ∧
        InjOn (fderiv ℝ g (R s x)) {w | ∑ i, w i = 0} ∧
        ∀ y : ↥(realization K), y.val ∈ faceSet s → R s y ∈ U →
          h y ∈ a.dom ∧ g (R s y) = a.coord (h y) :=
  reg s hs a ha x hx m

set_option maxHeartbeats 800000 in
theorem RegularFaces.map [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {P : Plots X} {Q : Plots Y} {A : Set (Patch X E)} {B : Set (Patch Y F)}
    (da : Describes P A) (db : Describes Q B) {j : X → Y} (emb : IsEmbedding j)
    (test : ∀ x, matchesAt P Q j x) (fin : K.faces.Finite)
    {h : ↥(realization K) → X} (ch : Continuous h) (reg : RegularFaces A K h) :
    RegularFaces B K (j ∘ h) := by
  intro s hs b hb x hx hy
  obtain ⟨a,ha,xa⟩ := da.cover (h x)
  obtain ⟨⟨W,ow,mw,w,dw,ew⟩,⟨T,ot,mt,t,dt,et⟩⟩ :=
    da.changes db emb (test (h x)) ha xa hb hy
  obtain ⟨U,ou,mu,u,du,inj,eu⟩ := reg.onFace s hs a ha x hx xa
  have ux := (eu x hx mu).2
  have wx : w (u (R s x)) = b.coord (j (h x)) := by rw [ux]; exact ew.self_of_nhds
  rw [← ux] at mw
  change b.coord (j (h x)) ∈ T at mt
  rw [← wx] at mt
  have mem : ∀ᶠ y in 𝓝 x, j (h y) ∈ b.dom :=
    (emb.continuous.comp ch).continuousAt.eventually ((db.chart b hb).1.eventually_mem hy)
  obtain ⟨O,oo,mo,near⟩ := face_near fin hx
    (mem.and (ch.continuousAt.eventually (ew.and et)))
  let D := (U ∩ u ⁻¹' W) ∩ O
  have op : IsOpen D := (du.continuousOn.isOpen_inter_preimage ou ow).inter oo
  have md : R s x ∈ D := ⟨⟨mu,mw⟩,mo⟩
  have dg : ContDiffOn ℝ ∞ (w ∘ u) D :=
    dw.comp (du.mono (fun _ m => m.1.1)) (fun _ m => m.1.2)
  have agree (y : ↥(realization K)) (fy : y.val ∈ faceSet s) (my : R s y ∈ D) :
      (w ∘ u) (R s y) = b.coord (j (h y)) := by
    rw [Function.comp_apply,(eu y fy my.1.1).2]
    exact (near y fy my.2).2.1
  refine ⟨D,op,md,w ∘ u,dg,?_,fun y fy m => ⟨(near y fy m.2).1,agree y fy m⟩⟩
  have df := (du.contDiffAt (ou.mem_nhds mu)).differentiableAt (by simp)
  have dg' := (dg.contDiffAt (op.mem_nhds md)).differentiableAt (by simp)
  have dt' := (dt.contDiffAt (ot.mem_nhds mt)).differentiableAt (by simp)
  have e : u =ᶠ[𝓝[coords s '' faceSet s] R s x] t ∘ (w ∘ u) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds md),self_mem_nhdsWithin]
      with z mz hz
    obtain ⟨v,fv,rfl⟩ := hz
    let y : ↥(realization K) := ⟨v,mem_iUnion₂.mpr ⟨s,hs,fv⟩⟩
    change u (R s y) = t ((w ∘ u) (R s y))
    rw [agree y fv mz,(eu y fv mz.1.1).2]
    exact (near y fv mz.2).2.2.symm
  change DifferentiableAt ℝ t ((w ∘ u) (R s x)) at dt'
  have de := face_derivative hx df (dt'.comp (R s x) dg') e
  rw [fderiv_comp (R s x) dt' dg'] at de
  intro v hv z hz eq
  apply inj hv hz
  rw [de hv,de hz]
  exact congrArg (fderiv ℝ t ((w ∘ u) (R s x))) eq

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData SmoothManifolds.ModelData Set Filter Topology Structures
open scoped ContDiff unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Type} {K : Structures.Complex V}

def pullPatch (i : X → Y) (a : Patch Y E) : Patch X E :=
  ⟨i ⁻¹' a.dom,a.coord ∘ i⟩

theorem Describes.pull {P : Plots X} {Q : Plots Y} {A : Set (Patch Y E)}
    (da : Describes Q A) {i : X → Y} (emb : IsEmbedding i) (test : ∀ x, matchesAt P Q i x) :
    Describes P (pullPatch i '' A) := by
  constructor
  · intro x
    obtain ⟨a,ha,m⟩ := da.cover (i x)
    exact ⟨_,⟨a,ha,rfl⟩,m⟩
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨o,e⟩ := da.chart a ha
    have ej : IsEmbedding (fun z : ↥(i ⁻¹' a.dom) => (⟨i z.val,z.property⟩ : ↥a.dom)) :=
      IsEmbedding.subtypeVal.of_comp_iff.mp (emb.comp IsEmbedding.subtypeVal)
    exact ⟨o.preimage emb.continuous,e.comp ej⟩
  rintro _ ⟨a,ha,rfl⟩ d s f z hz cf
  exact (test _ d s f z rfl).trans (da.test a ha d s (i ∘ f) z hz
    (emb.continuous.continuousAt.comp cf))

theorem restrict_smooth [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {P : Plots X} {Q : Plots Y} {A : Set (Patch X E)} {B : Set (Patch Y F)}
    (da : Describes P A) (db : Describes Q B) {i : X → Y} (emb : IsEmbedding i)
    (test : ∀ x, matchesAt P Q i x) {R : Simplices Y}
    (car : R.carries (range i)) (reg : SmoothTriangulation B R.K R.h) :
    ∃ H : Simplices X, SmoothTriangulation A H.K H.h ∧
      (∀ D : Set X, R.carries (i '' D) → H.carries D) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (G : Simplices Z) (j : Z → X),
        R.Fits G (i ∘ j) → H.Fits G j := by
  have patch : ∀ b ∈ pullPatch i '' B, ∀ y ∈ b.dom, ∃ a ∈ B, i y ∈ a.dom ∧
      ∀ z, i z ∈ a.dom → z ∈ b.dom ∧ a.coord (i z) = b.coord z := by
    rintro _ ⟨a,ha,rfl⟩ y hy
    exact ⟨a,ha,hy,fun z h => ⟨h,rfl⟩⟩
  obtain ⟨H,hr,marks,fit⟩ := restrict_piece emb car reg patch
  exact ⟨H,RegularFaces.map (db.pull emb test) da IsEmbedding.id
    (fun _ _ _ _ _ _ => Iff.rfl) H.finite H.h.continuous hr,marks,fit⟩

open SmoothManifolds in
theorem natural_face {n : ℕ} (W : Body.{0} (n+1))
    (M : Manifold n .euclidean (boundary W.smooth))
    (h : BoundaryRegularLevelData.IsNaturalBoundaryStructure W.smooth M) :
    GEO12.Embedding (Models.present (⟨_,.euclidean,M⟩ : Body n))
      (Models.present W) Subtype.val := by
  apply (IndexGeometry.TOP08.Atlas.embeddings _ _ _).mpr
  refine ⟨h.1,Subtype.val_injective,?_,IsEmbedding.subtypeVal.toHomeomorph,fun _ => rfl⟩
  intro x
  let L := differential M W.smooth Subtype.val h.1 x
  have d := differential_spec M W.smooth Subtype.val h.1 x
  apply (MapClasses.smooth_tangent_invariants M W.smooth Subtype.val h.1 x L d).2.1.mpr
  exact BoundaryRegularLevels.natural_boundary_inclusion_injective W.smooth M h x L d

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData SmoothManifolds.ModelData SmoothManifolds.CollarData
open Set Topology Structures TOP05.CollarSpec
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem empty_mark (Q : Simplices X) : Q.carries ∅ := by
  apply carries_of_dense isClosed_empty (U := ∅) subset_closure
  exact fun _ hx => hx.elim

set_option maxHeartbeats 1200000 in
/-- Smooth triangulation of a compact level with its actual boundary
marked. The two halves of the smooth double are recovered from the seam. -/
theorem compact_level (W : Body.{0} n) (cw : CompactSpace W.X) :
    ∃ Q : Simplices W.X, SmoothTriangulation (patches W.smooth.smoothStructure.val) Q.K Q.h ∧
      Q.carries (boundary W.smooth) := by
  cases n with
  | zero =>
    have e := SmoothManifolds.intrinsicBoundary_zero W.smooth
    obtain ⟨Q,reg⟩ := Models.triangulate (⟨W,cw,e⟩ : Closed 0)
    exact ⟨Q,reg,by rw [show boundary W.smooth = ∅ from e]; exact empty_mark _⟩
  | succ n =>
    letI := W.smooth.topologicalManifold.hausdorff
    obtain ⟨M,hM⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists W.smooth
    let L : Closed.{0} n := ⟨⟨_,.euclidean,M⟩,
      isCompact_iff_compactSpace.mp (SmoothManifolds.isClosed_intrinsicBoundary W.smooth).isCompact,
      SmoothManifolds.intrinsicBoundary_euclidean M⟩
    let A := Models.present W
    let B := Models.present L.toBody
    letI : CompactSpace A := cw
    let a : TOP05.CollarSpec.Face B A :=
      ⟨id,natural_face W M hM,by exact (show IsClopen (range (@id ↥(boundary W.smooth))) by rw [range_id]; exact isClopen_univ),rfl⟩
    obtain ⟨c⟩ := TOP05.Collars.collars A
    obtain ⟨P,reg⟩ := Models.triangulate L
    obtain ⟨D,i,j,_,_,ei,ej,cov,meet,f,neg,_,_,_,_,V,K,h,⟨fin,sm⟩,r,_,strip⟩ :=
      Assembly.double A B (Models.closed L) a (Function.surjective_id) P.V P.K P.h
        ⟨P.finite,reg⟩ c
    let R : Simplices D := ⟨V,K,fin,h⟩
    have seam : range (fun y => f (y,0)) = i '' boundary W.smooth := by
      have e (y : B) : f (y,0) = i (a.incl y).val := by
        have eq := neg y timeZero
        change f (y,-(0:ℝ)) = i (c.toHomeomorph (a.incl y,timeZero)).val at eq
        rwa [neg_zero,c.zero_section] at eq
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨_,(a.incl y).property,(e y).symm⟩
      rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,e _⟩
    have common : range i ∩ range j = i '' boundary W.smooth := by
      ext x
      constructor
      · rintro ⟨⟨y,rfl⟩,z,hz⟩
        obtain ⟨u,hu,_⟩ := (meet y z).mp hz.symm
        exact ⟨_,(a.incl u).property,congrArg i hu⟩
      rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,rfl⟩,y,((meet y y).mpr ⟨⟨y,hy⟩,rfl,rfl⟩).symm⟩
    have ci := (isCompact_range ei.2.continuous).isClosed
    have cj := (isCompact_range ej.2.continuous).isClosed
    have marked : R.carries (i '' boundary W.smooth) := by
      obtain ⟨C,S,sc,ck,mark,_⟩ := strip
      rw [← seam]
      exact ⟨by rw [seam,← common]; exact ci.inter cj,S,sc.trans ck,mark⟩
    have all : R.carries univ :=
      ⟨isClosed_univ,K,Subset.rfl,fun x => iff_of_true x.property (mem_univ _)⟩
    have car := (carries_split all marked ci cj cov.symm common).1
    let N : Body D.dim := ⟨D,D.kind,D.presentation⟩
    have plots := (Surgery.Strip.embeddingPlots (A := W) (B := N) (i := i)
      ((IndexGeometry.TOP08.Atlas.embeddings A D i).mp ei)).2
    obtain ⟨Q,hq,mq,_⟩ := restrict_smooth (describes_body W) (describes_body N)
      ei.2 plots car sm
    exact ⟨Q,hq,mq _ marked⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData Set Topology Structures
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {n d k q m : ℕ}
  {A : Atlas X (d+1)} {Y L U S : Set X} {c : ℕ → ℕ} {R : ProductRegion X}

abbrev onSet (A : Atlas X n) (Y : Set X) :=
  pullPatch (Subtype.val : ↥Y → X) '' A

theorem describes_set {B : Atlas X n} (da : Describes (tests B) B) (Y : Set X) :
    Describes (restricted B Y) (onSet B Y) :=
  da.pull IsEmbedding.subtypeVal (fun _ _ _ _ _ _ => Iff.rfl)

/-- The level parametrization identifies its intrinsic boundary with the
specified side. This transports the seam of the double to the actual mark. -/
theorem marked_level (da : Describes (tests A) A)
    (h : Trace.smoothLevel (A := A) (S := S) Y) :
    ∃ B : Simplices ↥Y, SmoothTriangulation (onSet A Y) B.K B.h ∧
      B.carries {x | x.val ∈ S} := by
  obtain ⟨N,j,cw,emb,image,test,side⟩ := h
  subst Y
  obtain ⟨P,sm,mark⟩ := compact_level N cw
  let e := emb.toHomeomorph
  let B : Simplices ↥(range j) := ⟨P.V,P.K,P.finite,P.h.trans e⟩
  have he : ∀ x, matchesAt (charts N.smooth) (restricted A (range j)) e x := test
  refine ⟨B,RegularFaces.map (describes_body N) (describes_set da _) e.isEmbedding he
    P.finite P.h.continuous sm,?_⟩
  rw [← side] at mark
  obtain ⟨cl,K,sub,eq⟩ := mark
  have closed : IsClosed {x : ↥(range j) | x.val ∈ S} := by
    have eq : e '' (j ⁻¹' S) = {x | x.val ∈ S} := by
      change e '' (e ⁻¹' {x | x.val ∈ S}) = _
      exact image_preimage_eq _ e.surjective
    rw [← eq]
    exact e.isClosedMap _ cl
  exact ⟨closed,K,sub,eq⟩

theorem cylinder_regular {B : Simplices ↥R.base}
    (da : Describes (tests A) A) (reg : R.regular A)
    (sm : SmoothTriangulation (onSet A R.base) B.K B.h) (H : CylinderMesh B) :
    RegularFaces A H.K (R.map ∘ H.h) :=
  RegularFaces.map (describes_set da R.base).product da R.emb reg
    H.finite H.h.continuous (H.regular sm)

/-- A single prescribed strip or collar has a mesh with its true interval
coordinate and with smooth full-rank simplex maps in the ambient charts. -/
def HasPanel (A : Atlas X n) (S : Set X) (R : ProductRegion X) :=
  ∃ (B : Simplices ↥R.base) (H : CylinderMesh B),
    SmoothTriangulation (onSet A R.base) B.K B.h ∧ B.carries {x | x.val ∈ S} ∧
      RegularFaces A H.K (R.map ∘ H.h)

theorem panel (da : Describes (tests A) A) (reg : R.regular A)
    (base : Trace.smoothLevel (A := A) (S := S) R.base) : HasPanel A S R := by
  obtain ⟨B,sm,mark⟩ := marked_level da base
  obtain ⟨H⟩ := cylinderMesh_exists B
  exact ⟨B,H,sm,mark,cylinder_regular da reg sm H⟩

theorem strip_panels (da : Describes (tests A) A)
    (D : Schedule A L U S c) (hs : SmoothSchedule D) :
    HasPanel A S D.initial ∧ ∀ i, HasPanel A S (D.after i) := by
  constructor
  · apply panel da (D.regular _ (Or.inl rfl)).1
    rw [D.start]
    exact (hs.1.2.2.2.1 L (Or.inl rfl)).1
  intro i
  apply panel da (D.regular _ (Or.inr ⟨i,rfl⟩)).1
  rw [D.face]
  exact D.cuts i

theorem end_panels (da : Describes (tests A) A) {T : Trace A S k q m}
    (C : AttachmentCharts T) :
    HasPanel A S C.start ∧ HasPanel A S C.finish := by
  constructor
  · apply panel da C.bottom.2.1
    rw [C.bottom.1]
    exact ⟨T.N,fun y => T.cyl (y,0),T.compact,T.cylinder.comp
      (isEmbedding_graph continuous_const),rfl,T.bottom,Set.ext fun y => T.fixed (y,0)⟩
  apply panel da C.top.2.1
  rw [C.top.1]
  exact ⟨C.H.M,C.H.upper,C.H.compact,C.H.emb,C.H.image,C.H.smooth,C.H.side⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData Set Topology Structures
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
  {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}

theorem exterior_level {T : Trace A S k q m} (E : T.Enlargement)
    (whole : ∀ i, E.footprint i = ∅) :
    Trace.smoothLevel (A := A) (S := S) (exteriorProduct E).base := by
  have all (x : T.N.X) : x ∈ E.outside := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have hx := interior_subset hi
    rw [whole i] at hx
    exact hx
  refine ⟨T.N,fun y => T.cyl (y,0),T.compact,T.cylinder.comp
    (isEmbedding_graph continuous_const),?_,T.bottom,Set.ext fun y => T.fixed (y,0)⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨y,all y⟩,rfl⟩
  rintro ⟨y,rfl⟩
  exact ⟨y.val,rfl⟩

theorem separate_panel (da : Describes (tests A) A) {T : Trace A S k q m}
    (E : T.Enlargement) (vacant : m = 0 ∨ k = 0) :
    HasPanel A S (exteriorProduct E) := by
  apply panel da (exterior_regular E)
  apply exterior_level E
  intro i
  rcases vacant with rfl|rfl
  · exact Fin.elim0 i
  have none (x : HandleData.Sphere 0) : False := by
    have h := x.property
    rw [Subsingleton.elim x.val 0,norm_zero] at h
    exact zero_ne_one h
  apply eq_empty_of_forall_notMem
  rintro _ (⟨z,_⟩|⟨z,_⟩)
  · exact none z.1
  exact none z.1.1

theorem closed_charts (W : Body.{0} d) :
    Describes (tests (patches W.smooth.smoothStructure.val)) (patches W.smooth.smoothStructure.val) := by
  rw [body_tests]
  exact describes_body W

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Filter Structures Admissibility Classical
open scoped ContDiff
variable {V W : Type} {s : Finset V} {t : Finset W}

def spread (s : Finset V) : (↥s → ℝ) →ₗ[ℝ] (V → ℝ) :=
  LinearMap.pi fun i => if h : i ∈ s then LinearMap.proj (⟨i,h⟩ : ↥s) else 0

def gather (s : Finset V) : (V → ℝ) →ₗ[ℝ] (↥s → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj i.val

theorem spread_at (v : ↥s → ℝ) (i : V) :
    spread s v i = if h : i ∈ s then v ⟨i,h⟩ else 0 := by
  simp only [spread,LinearMap.pi_apply]
  split <;> rfl

theorem spread_coords {x : V → ℝ} (h : x ∈ faceSet s) :
    spread s (coords s x) = x := by
  ext i
  rw [spread_at]
  split
  · rfl
  · exact (h.2.1 _ ‹_›).symm

private theorem near_bary {x : V → ℝ} (hx : x ∈ faceSet s) (pos : ∀ i ∈ s, 0 < x i)
    {v : ↥s → ℝ} (hv : ∑ i, v i = 0) :
    ∀ᶠ r : ℝ in 𝓝 0, r • v + coords s x ∈ coords s '' faceSet s := by
  have small : ∀ᶠ r : ℝ in 𝓝 0, ∀ i : ↥s, 0 < (r • v + coords s x) i := by
    apply eventually_all.mpr
    intro i
    exact (show Continuous (fun r : ℝ => (r • v + coords s x) i) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa [coords] using pos i.val i.property))
  filter_upwards [small] with r hr
  let z := r • v + coords s x
  have e : coords s (spread s z) = z := by
    ext i
    simp [coords,spread_at,i.property]
  refine ⟨spread s z,⟨?_,?_,?_⟩,e⟩
  · intro i
    rw [spread_at]
    split
    · exact (hr _).le
    exact le_rfl
  · intro i hi
    simp [spread_at,hi]
  · rw [← s.sum_attach (spread s z)]
    change ∑ i, coords s (spread s z) i = 1
    rw [e]
    simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,hv,sum_coords hx,mul_zero,zero_add]

theorem affine_tangent (a : (↥s → ℝ) →ᴬ[ℝ] (↥t → ℝ)) (ne : s.Nonempty)
    (maps : MapsTo a (coords s '' faceSet s) (coords t '' faceSet t))
    (inj : InjOn a (coords s '' faceSet s)) :
    MapsTo a.contLinear {v | ∑ i, v i = 0} {w | ∑ i, w i = 0} ∧
      InjOn a.contLinear {v | ∑ i, v i = 0} := by
  obtain ⟨x,hx,pos⟩ := bary ne
  have mass (u) (hu : u ∈ coords s '' faceSet s) : ∑ i, a u i = 1 := by
    obtain ⟨z,hz,e⟩ := maps hu
    rw [← e]
    exact sum_coords hz
  have line (v : ↥s → ℝ) (r : ℝ) :
      a (r • v + coords s x) = r • a.contLinear v + a (coords s x) := by
    simpa only [vadd_eq_add,map_smul] using a.map_vadd (coords s x) (r • v)
  constructor
  · intro v hv
    obtain ⟨r,hr,h⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
      ((near_bary hx pos hv).filter_mono nhdsWithin_le_nhds)).exists
    have e := mass _ h
    rw [line] at e
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,mass _ (mem_image_of_mem _ hx),add_eq_right] at e
    exact (mul_eq_zero.mp e).resolve_left (ne_of_gt hr)
  intro v hv w hw e
  obtain ⟨r,hr,hv',hw'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    (((near_bary hx pos hv).and (near_bary hx pos hw)).filter_mono nhdsWithin_le_nhds)).exists
  exact smul_right_injective _ (ne_of_gt hr) (add_right_cancel
    (inj hv' hw' (by rw [line,line,e])))

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Filter Structures Admissibility Classical
open scoped ContDiff
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Set (Patch X E)} {P : Simplices X} {H : Simplices Y} {j : Y → X}

theorem affine_face {s : Finset P.V} (hs : s ∈ P.K.faces)
    (inside : ∀ x : ↥(realization P.K), x.val ∈ faceSet s → P.h x ∈ range j)
    (fit : P.Fits H j) :
    ∃ t ∈ H.K.faces, ∃ a : (↥s → ℝ) →ᴬ[ℝ] (↥t → ℝ),
      MapsTo a (coords s '' faceSet s) (coords t '' faceSet t) ∧
      InjOn a (coords s '' faceSet s) ∧
      ∀ x : ↥(realization P.K), x.val ∈ faceSet s → ∃ y : ↥(realization H.K),
        y.val ∈ faceSet t ∧ a (R s x) = R t y ∧ j (H.h y) = P.h x := by
  obtain ⟨t,ht,b,hb⟩ := fit.2.2 s hs inside
  let l := (gather t).toAffineMap.comp (b.comp (spread s).toAffineMap)
  let a : (↥s → ℝ) →ᴬ[ℝ] (↥t → ℝ) := ⟨l,l.continuous_of_finiteDimensional⟩
  have lift (x : ↥(realization P.K)) (hx : x.val ∈ faceSet s) :
      ∃ y : ↥(realization H.K), y.val ∈ faceSet t ∧ a (R s x) = R t y ∧
        j (H.h y) = P.h x := by
    obtain ⟨z,hz⟩ := inside x hx
    have e := hb z (by rwa [hz,P.h.symm_apply_apply])
    rw [hz,P.h.symm_apply_apply] at e
    refine ⟨H.h.symm z,e.1,?_,by rwa [H.h.apply_symm_apply]⟩
    change coords t (b (spread s (coords s x.val))) = _
    rw [spread_coords hx,e.2]
  refine ⟨t,ht,a,?_,?_,lift⟩
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨y,hy,ey,_⟩ := lift ⟨v,mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩ hv
    exact ⟨y.val,hy,ey.symm⟩
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ e
  let x : ↥(realization P.K) := ⟨v,mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩
  let z : ↥(realization P.K) := ⟨w,mem_iUnion₂.mpr ⟨s,hs,hw⟩⟩
  obtain ⟨y,hy,ey,py⟩ := lift x hv
  obtain ⟨u,hu,eu,pu⟩ := lift z hw
  have eq : y = u := Subtype.ext (coords_inj hy hu (ey.symm.trans (e.trans eu)))
  rw [eq,pu] at py
  exact congrArg (R s) (P.h.injective py.symm)

/-- Refining a cover by smooth embedded triangulated pieces preserves the
simplex rank. A piece containing the barycenter contains the whole face. -/
theorem smooth_cover
    (cov : ∀ x : X, ∃ (Y : Type) (_ : TopologicalSpace Y) (H : Simplices Y)
      (j : Y → X), x ∈ range j ∧ P.Fits H j ∧ RegularFaces A H.K (j ∘ H.h)) :
    SmoothTriangulation A P.K P.h := by
  intro s hs c hc x hx hx'
  have ne : s.Nonempty := by
    by_contra! h
    simpa [h] using hx.2.2
  obtain ⟨v,hv,pv⟩ := bary ne
  let z : ↥(realization P.K) := ⟨v,mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩
  obtain ⟨Y,top,H,j,hz,fit,reg⟩ := cov (P.h z)
  have inside := support_inside fit.2.1 hz (s := s) pv
  obtain ⟨t,ht,a,ma,ia,lift⟩ := affine_face hs inside fit
  obtain ⟨y,hy,ay,ey⟩ := lift x hx
  obtain ⟨U,o,m,g,dg,ig,eg⟩ := reg.onFace t ht c hc y hy (by rwa [Function.comp_apply,ey])
  rw [← ay] at m ig
  refine ⟨a ⁻¹' U,o.preimage a.continuous,m,g ∘ a,
    dg.comp a.contDiff.contDiffOn (mapsTo_preimage _ _),?_,?_⟩
  · have d := (dg.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)
    change InjOn (fderiv ℝ (g ∘ a) (R s x)) _
    rw [fderiv_comp _ d a.differentiableAt,a.fderiv]
    obtain ⟨map,inj⟩ := affine_tangent a ne ma ia
    exact fun _ hv _ hw e => inj hv hw (ig (map hv) (map hw) e)
  intro u hu mu
  obtain ⟨w,hw,aw,ew⟩ := lift u hu
  change a (R s u) ∈ U at mu
  change P.h u ∈ c.dom ∧ g (a (R s u)) = c.coord (P.h u)
  rw [aw,← ew]
  exact eg w hw (aw ▸ mu)

theorem smooth_refinement (fit : P.Fits H j) (sur : Function.Surjective j)
    (reg : RegularFaces A H.K (j ∘ H.h)) : SmoothTriangulation A P.K P.h :=
  smooth_cover fun x => ⟨Y,_,H,j,sur x,fit,reg⟩


open Subdivision

theorem face_carried (H : Simplices Y) (u : Finset H.V) :
    H.carries {y | (H.h.symm y).val ∈ faceSet u} := by
  apply carries_of_dense ((closed_face u).preimage
    (continuous_subtype_val.comp H.h.symm.continuous)) subset_closure
  intro x hx s _ _ pos w hw
  change (H.h.symm (H.h x)).val ∈ faceSet u at hx
  change (H.h.symm (H.h w)).val ∈ faceSet u
  rw [H.h.symm_apply_apply] at hx ⊢
  apply face_mono _ hw
  intro i hi
  by_contra hn
  exact (pos i hi).ne' (hx.2.1 i hn)

/-- Affine comparisons persist through a second refinement. -/
theorem fits_comp {G : Simplices Z} {k : Z → Y}
    (a : P.Fits H j) (b : H.Fits G k) : P.Fits G (j ∘ k) := by
  refine ⟨a.1.comp b.1,by rw [range_comp]; exact a.carries b.2.1,?_⟩
  intro s hs inside
  by_cases ne : s.Nonempty
  · obtain ⟨v,hv,pv⟩ := bary ne
    let x : ↥(realization P.K) := ⟨v,mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩
    obtain ⟨z,hz⟩ := inside x hv
    obtain ⟨u,hu,hy,py⟩ := support_face (H.h.symm (k z))
    have inK : H.h (H.h.symm (k z)) ∈ range k := by simp
    obtain ⟨w,hw,g,hg⟩ := b.2.2 u hu (support_inside b.2.1 inK py)
    obtain ⟨_,_,f,hf⟩ := a.2.2 s hs (fun t ht => by
      obtain ⟨r,hr⟩ := inside t ht
      exact ⟨k r,hr⟩)
    have mem : P.h x ∈ j '' {y | (H.h.symm y).val ∈ faceSet u} := ⟨k z,hy,hz⟩
    refine ⟨w,hw,g.comp f,?_⟩
    intro r hr
    obtain ⟨y,hy,ey⟩ := support_inside (a.carries (face_carried H u)) mem pv _ hr
    rw [P.h.apply_symm_apply] at ey
    have eq : y = k r := a.1.injective ey
    subst y
    obtain ⟨mr,er⟩ := hg r hy
    exact ⟨mr,(congrArg g (hf (k r) hr).2).trans er⟩
  rw [Finset.not_nonempty_iff_eq_empty] at ne
  refine ⟨∅,G.K.empty,0,fun r hr => ?_⟩
  simpa [ne] using hr.2.2

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData Set Topology Structures
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
  {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}

theorem closed_mark {P : Simplices X} {D : Set X} (cl : IsClosed D)
    (wall : P.carries (frontier D)) : P.carries D := by
  have all : P.carries univ :=
    ⟨isClosed_univ,P.K,Subset.rfl,fun x => iff_of_true x.property (mem_univ _)⟩
  refine (carries_split all wall cl (isClosed_closure (s := Dᶜ)) ?_ ?_).1
  · exact univ_subset_iff.mp (by
      intro x _
      exact or_iff_not_imp_left.mpr fun h => subset_closure h) |>.symm
  rw [frontier_eq_closure_inter_closure,cl.closure_eq]

theorem outside_panel (da : Describes (tests A) A) (E : T.Enlargement)
    (P : Simplices T.N.X) (sm : SmoothTriangulation (patches T.N.smooth.smoothStructure.val) P.K P.h)
    (bd : P.carries (boundary T.N.smooth)) (wall : P.carries (frontier E.outside)) :
    HasPanel A S (exteriorProduct E) := by
  have car := closed_mark (D := E.outside) (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl wall
  let j : ↥(exteriorProduct E).base → T.N.X := Subtype.val ∘ (floorCoord E).symm
  have jr : range j = E.outside := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ((floorCoord E).symm x).property
    intro hy
    exact ⟨floorCoord E ⟨y,hy⟩,congrArg Subtype.val ((floorCoord E).symm_apply_apply _)⟩
  have test : ∀ x, matchesAt (restricted A (exteriorProduct E).base) (charts T.N.smooth) j x := by
    intro x n s f z hz
    have e : (fun w => T.cyl (w,0)) ∘ (j ∘ f) = Subtype.val ∘ f :=
      funext fun y => congrArg Subtype.val ((floorCoord E).apply_symm_apply (f y))
    have h := T.bottom _ n s (j ∘ f) z rfl
    rw [e] at h
    exact h.symm
  obtain ⟨B,reg,marks,_⟩ := restrict_smooth (describes_set da _) (describes_body T.N)
    (i := j) (IsEmbedding.subtypeVal.comp (floorCoord E).symm.isEmbedding) test (jr ▸ car) sm
  obtain ⟨H⟩ := cylinderMesh_exists B
  refine ⟨B,H,reg,marks _ ?_,cylinder_regular da (exterior_regular E) reg H⟩
  have eq : j '' {x | x.val ∈ S} = E.outside ∩ boundary T.N.smooth := by
    have e (x : ↥(exteriorProduct E).base) : x.val ∈ S ↔ j x ∈ boundary T.N.smooth := by
      have h := T.fixed (j x,0)
      rwa [show T.cyl (j x,0) = x.val from congrArg Subtype.val
        ((floorCoord E).apply_symm_apply x)] at h
    ext y
    rw [← jr]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mem_range_self _,(e x).mp hx⟩
    rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,(e x).mpr h,rfl⟩
  rw [eq]
  exact carries_inter car bd

theorem top_panel (da : Describes (tests A) A) {T : Trace A S k 0 m}
    (E : T.Enlargement) : HasPanel A S (exteriorProduct E) := by
  obtain ⟨P,sm,bd⟩ := compact_level T.N T.compact
  apply outside_panel da E P sm bd
  have cl (i) : IsClopen (E.footprint i) := by
    rw [isClopen_iff_frontier_eq_empty, Trace.Enlargement.footprint,E.frontier_eq]
    apply eq_empty_of_forall_notMem
    rintro _ ⟨x,_⟩
    have h := x.2.property
    rw [Subsingleton.elim x.2.val 0,norm_zero] at h
    exact zero_ne_one h
  have o : IsClopen E.outside := by
    apply IsClopen.compl
    refine ⟨isClosed_iUnion_of_finite fun i => ?_,isOpen_iUnion fun _ => isOpen_interior⟩
    rw [(cl i).isOpen.interior_eq]
    exact (cl i).isClosed
  rw [o.frontier_eq]
  exact empty_mark P

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData Set Topology Structures
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {d k q m : ℕ} {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
  {P : Simplices X} {T : Trace A S k q m} {R : ProductRegion X}

theorem LocalProduct.transfer {H : Simplices Y} {j : Y → X}
    (prod : LocalProduct H j S R) (fit : P.Fits H j) : ProductFit P S R := by
  obtain ⟨B,G,f,mark,eq,h⟩ := prod
  refine ⟨B,G,mark,?_⟩
  rw [← eq]
  exact fits_comp fit h

def RefinesPiece (A : Atlas X (d+1)) (P : Simplices X) (D : Set X)
    (prop : ∀ {Y : Type} [TopologicalSpace Y], Simplices Y → (Y → X) → Prop) :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (H : Simplices Y) (j : Y → X),
    range j = D ∧ P.Fits H j ∧ RegularFaces A H.K (j ∘ H.h) ∧ prop H j

theorem strip_transfer (h : RefinesPiece A P (range R.map) (LocalStrip S R)) :
    StripFit P S R := by
  obtain ⟨Y,top,H,j,_,fit,_,V,b,t,r,v,prod⟩ := h
  exact ⟨V,b,t,r,v,prod.transfer fit⟩

theorem assemble_local [T2Space X] (D : Schedule A L U S c)
    (initial : RefinesPiece A P (range D.initial.map) (LocalStrip S D.initial))
    (after : ∀ i, RefinesPiece A P (range (D.after i).map) (LocalStrip S (D.after i)))
    (trace : ∀ i, RefinesPiece A P (D.trace i).region (LocalTrace A S (D.trace i))) :
    Nonempty (AssemblyData D) := by
  apply assemble_fits D (P := P) _ (strip_transfer initial) (fun i => strip_transfer (after i))
  · intro i B h
    obtain ⟨Y,top,H,j,_,fit,_,ends,_⟩ := trace i
    obtain ⟨R,e,prod⟩ := ends B h
    exact ⟨R,e,prod.transfer fit⟩
  · intro i
    obtain ⟨Y,top,H,j,_,fit,_,_,E,prod⟩ := trace i
    exact ⟨E,prod.transfer fit⟩
  apply smooth_cover
  intro x
  suffices ∀ n ≤ d+2, x ∈ D.past n →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (H : Simplices Y) (j : Y → X),
        x ∈ range j ∧ P.Fits H j ∧ RegularFaces A H.K (j ∘ H.h) from
    this _ le_rfl (by rw [D.full _ le_rfl]; trivial)
  intro n hn hx
  induction n with
  | zero =>
    rw [D.begin_eq] at hx
    obtain ⟨Y,top,H,j,e,fit,reg,_⟩ := initial
    exact ⟨Y,top,H,j,e.symm ▸ hx,fit,reg⟩
  | succ n ih =>
    let i : Fin (d+2) := ⟨n,hn⟩
    rw [D.step i] at hx
    rcases hx with (hx|hx)|hx
    · exact ih (by omega) hx
    · obtain ⟨Y,top,H,j,e,fit,reg,_⟩ := trace i
      exact ⟨Y,top,H,j,e.symm ▸ hx,fit,reg⟩
    obtain ⟨Y,top,H,j,e,fit,reg,_⟩ := after i
    exact ⟨Y,top,H,j,e.symm ▸ hx,fit,reg⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Structures Refinement Comparison Classical
variable {X : Type} [TopologicalSpace X]

/-- Straight coordinates on one closed piece of the ambient space.
Values off the piece play no role. -/
structure Frame (X : Type) [TopologicalSpace X] where
  E : Type
  [ng : NormedAddCommGroup E]
  [ns : NormedSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  D : Set X
  cl : IsClosed D
  code : X → E
  cont : ContinuousOn code D
  inj : InjOn code D
  poly : Refinement.Poly (code '' D)

attribute [instance] Frame.ng Frame.ns Frame.fd

namespace Frame
variable {P Q R : Frame X}

def MatchOn (P Q : Frame X) (U : Set X) :=
  ∃ j : P.E → Q.E, Piecewise (P.code '' U) j ∧ EqOn (j ∘ P.code) Q.code U

def Matches (P Q : Frame X) := P.MatchOn Q (P.D ∩ Q.D)

/-- Keep a linear projection back to each chart even after later gluings. -/
def Includes (Q P : Frame X) :=
  P.D ⊆ Q.D ∧ P.MatchOn Q P.D ∧
    ∃ a : Q.E →ₗ[ℝ] P.E, EqOn (a ∘ Q.code) P.code P.D

theorem MatchOn.trans {U V : Set X} (a : P.MatchOn Q U) (b : Q.MatchOn R V)
    (sub : U ⊆ V) : P.MatchOn R U := by
  obtain ⟨i,hi,ei⟩ := a
  obtain ⟨j,hj,ej⟩ := b
  have m : MapsTo i (P.code '' U) (Q.code '' V) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,sub hx,(ei hx).symm⟩
  exact ⟨j ∘ i,compose_pl hi hj m,fun x hx => (congrArg j (ei hx)).trans (ej (sub hx))⟩

theorem Includes.trans (a : R.Includes Q) (b : Q.Includes P) : R.Includes P := by
  obtain ⟨u,v,i,hi⟩ := a
  obtain ⟨s,t,j,hj⟩ := b
  exact ⟨s.trans u,t.trans v s,j.comp i,fun x hx => (congrArg j (hi (s hx))).trans (hj hx)⟩

theorem MatchOn.union {U V : Set X} (a : P.MatchOn Q U) (b : P.MatchOn Q V)
    (sub : U ∪ V ⊆ P.D) : P.MatchOn Q (U ∪ V) := by
  obtain ⟨i,hi,ei⟩ := a
  obtain ⟨j,hj,ej⟩ := b
  let k := (P.code '' U).piecewise i j
  have ki : EqOn k i (P.code '' U) := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have kj : EqOn k j (P.code '' V) := by
    rintro _ ⟨y,hy,rfl⟩
    by_cases h : P.code y ∈ P.code '' U
    · rw [ki h]
      obtain ⟨x,hx,e⟩ := h
      have eq := P.inj (sub (.inl hx)) (sub (.inr hy)) e
      subst x
      exact (ei hx).trans (ej hy).symm
    exact piecewise_eq_of_notMem _ _ _ h
  refine ⟨k,by rw [image_union]; exact union_pl (pl_eq hi ki) (pl_eq hj kj),?_⟩
  rintro x (hx|hx)
  · exact (ki (mem_image_of_mem _ hx)).trans (ei hx)
  exact (kj (mem_image_of_mem _ hx)).trans (ej hx)

theorem MatchOn.symm {U : Set X} (a : P.MatchOn Q U) (p : U ⊆ P.D) (q : U ⊆ Q.D) :
    Q.MatchOn P U := by
  obtain ⟨j,hj,ej⟩ := a
  have b : BijOn j (P.code '' U) (Q.code '' U) := by
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,(ej hx).symm⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
      exact congrArg P.code (Q.inj (q hx) (q hy) ((ej hx).symm.trans (e.trans (ej hy))))
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,mem_image_of_mem _ hx,ej hx⟩
  refine ⟨_,inverse_pl hj b,fun x hx => ?_⟩
  rw [Function.comp_apply,← ej hx]
  exact b.invOn_invFunOn.1 (mem_image_of_mem _ hx)

theorem MatchOn.lift {U : Set X} (h : P.MatchOn Q U) (sub : U ⊆ P.D) :
    ∃ (i : P.E → Q.E) (u : P.E → ℝ), Piecewise (P.code '' P.D) (fun x => (i x,u x)) ∧
      EqOn (i ∘ P.code) Q.code U ∧ ∀ x ∈ P.D, u (P.code x) = 0 ↔ x ∈ U := by
  obtain ⟨j,hj,ej⟩ := h
  obtain ⟨K,e,_⟩ := common P.E (P.code '' P.D) ∅ ⟨P.poly,finite_empty,by simp⟩
  have he : P.code '' U ⊆ space K := by rw [e]; exact image_mono sub
  obtain ⟨L,i,u,sl,_,ai,ei,au,eu⟩ := lift_data K _ (domain_poly hj) he hj he
  have el := sl.1.trans e
  refine ⟨i,u,⟨L.faces,L.fin,el,?_⟩,fun x hx => (ei (mem_image_of_mem _ hx)).trans (ej hx),?_⟩
  · intro s hs
    obtain ⟨a,ha⟩ := ai s hs
    obtain ⟨b,hb⟩ := au s hs
    exact ⟨a.prod b,fun x hx => Prod.ext (ha hx) (hb hx)⟩
  intro x hx
  rw [eu _ (el.symm ▸ mem_image_of_mem _ hx)]
  exact ⟨by rintro ⟨y,hy,ey⟩; exact P.inj (sub hy) hx ey ▸ hy,mem_image_of_mem _⟩

private theorem cont_pl {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Set E} {f : E → F} (h : Piecewise D f) : ContinuousOn f D := by
  obtain ⟨K,rfl,_⟩ := common E D ∅ ⟨domain_poly h,finite_empty,by simp⟩
  obtain ⟨L,s,a⟩ := on_subdivision K h
  rw [← s.1]
  exact Interpolation.AffinePieces.continuous a

set_option maxHeartbeats 1000000 in
theorem glue (h : P.Matches Q) :
    ∃ R : Frame X, R.D = P.D ∪ Q.D ∧ R.Includes P ∧ R.Includes Q := by
  unfold Matches at h
  obtain ⟨i,u,hi,ei,hu⟩ := h.lift inter_subset_left
  obtain ⟨j,v,hj,ej,_⟩ := (h.symm inter_subset_left inter_subset_right).lift inter_subset_right
  let E := P.E × Q.E × ℝ
  let f : P.E → E := fun z => (z,i z,u z)
  let g : Q.E → E := fun z => (j z,z,0)
  have pf : Piecewise (P.code '' P.D) f := by
    obtain ⟨T,ht,et,at'⟩ := hi
    refine ⟨T,ht,et,fun s hs => ?_⟩
    obtain ⟨a,ha⟩ := at' s hs
    exact ⟨(AffineMap.id ℝ P.E).prod a,fun x hx => Prod.ext rfl (ha hx)⟩
  have pg : Piecewise (Q.code '' Q.D) g := by
    obtain ⟨T,ht,et,at'⟩ := hj
    refine ⟨T,ht,et,fun s hs => ?_⟩
    obtain ⟨a,ha⟩ := at' s hs
    let b := (LinearMap.fst ℝ P.E ℝ).toAffineMap.comp a
    exact ⟨b.prod ((AffineMap.id ℝ Q.E).prod (0 : Q.E →ᵃ[ℝ] ℝ)),
      fun x hx => Prod.ext (congrArg (fun z : P.E × ℝ => z.1) (ha hx)) rfl⟩
  let k := P.D.piecewise (f ∘ P.code) (g ∘ Q.code)
  have kf : EqOn k (f ∘ P.code) P.D := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have kg : EqOn k (g ∘ Q.code) Q.D := by
    intro x hx
    by_cases p : x ∈ P.D
    · rw [kf p]
      exact Prod.ext (ej ⟨p,hx⟩).symm (Prod.ext (ei ⟨p,hx⟩) ((hu x p).mpr ⟨p,hx⟩))
    exact piecewise_eq_of_notMem _ _ _ p
  have pc : ContinuousOn k P.D :=
    ((cont_pl pf).comp P.cont (mapsTo_image _ _)).congr kf
  have qc : ContinuousOn k Q.D :=
    ((cont_pl pg).comp Q.cont (mapsTo_image _ _)).congr kg
  have l : InjOn k P.D := by
    intro x hx y hy e
    exact P.inj hx hy (congrArg Prod.fst ((kf hx).symm.trans (e.trans (kf hy))))
  have r : InjOn k Q.D := by
    intro x hx y hy e
    exact Q.inj hx hy (congrArg (fun z : E => z.2.1) ((kg hx).symm.trans (e.trans (kg hy))))
  have both {x y} (hx : x ∈ P.D) (hy : y ∈ Q.D) (e : k x = k y) : x = y := by
    have he : u (P.code x) = 0 :=
      congrArg (fun z : E => z.2.2) ((kf hx).symm.trans (e.trans (kg hy)))
    exact r ((hu x hx).mp he).2 hy e
  have inj : InjOn k (P.D ∪ Q.D) := by
    rintro x (hx|hx) y (hy|hy) e
    · exact l hx hy e
    · exact both hx hy e
    · exact (both hy hx e.symm).symm
    exact r hx hy e
  have poly : Refinement.Poly (k '' (P.D ∪ Q.D)) := by
    rw [image_union,kf.image_eq,kg.image_eq,image_comp,image_comp]
    exact poly_union (Poly.image pf) (Poly.image pg)
  let R : Frame X := ⟨E,P.D ∪ Q.D,P.cl.union Q.cl,k,pc.union_of_isClosed qc P.cl Q.cl,inj,poly⟩
  exact ⟨R,rfl,⟨subset_union_left,⟨f,pf,kf.symm⟩,LinearMap.fst ℝ P.E (Q.E × ℝ),
    fun x hx => congrArg Prod.fst (kf hx)⟩,
    ⟨subset_union_right,⟨g,pg,kg.symm⟩,(LinearMap.fst ℝ Q.E ℝ).comp
      (LinearMap.snd ℝ P.E (Q.E × ℝ)),fun x hx => congrArg (fun z : E => z.2.1) (kg hx)⟩⟩

theorem MatchOn.empty (P Q : Frame X) : P.MatchOn Q ∅ := by
  exact ⟨0,⟨∅,finite_empty,by simp,by simp⟩,by simp⟩

theorem match_union {D : Set (Frame X)} (fin : D.Finite)
    (a : ∀ T ∈ D, P.Matches T) (b : ∀ T ∈ D, Q.Includes T) :
    P.MatchOn Q (P.D ∩ ⋃ T ∈ D, T.D) := by
  induction D, fin using Set.Finite.induction_on with
  | empty => simpa using MatchOn.empty P Q
  | @insert T D _ _ ih =>
    rw [biUnion_insert,inter_union_distrib_left]
    have h := a T (mem_insert _ _)
    apply MatchOn.union (Q := Q) (U := P.D ∩ T.D)
    · exact MatchOn.trans h (b T (mem_insert _ _)).2.1 inter_subset_right
    · exact ih (fun t ht => a t (Or.inr ht)) (fun t ht => b t (Or.inr ht))
    exact union_subset inter_subset_left inter_subset_left

theorem join_finite {D : Set (Frame X)} (fin : D.Finite)
    (a : ∀ P ∈ D, ∀ Q ∈ D, P.Matches Q) :
    ∃ R : Frame X, R.D = (⋃ T ∈ D, T.D) ∧ ∀ T ∈ D, R.Includes T := by
  induction D, fin using Set.Finite.induction_on with
  | empty =>
    let R : Frame X := ⟨ℝ,∅,isClosed_empty,fun _ => 0,continuousOn_const,
      by simp [InjOn],⟨∅,finite_empty,by simp⟩⟩
    exact ⟨R,by simp [R]⟩
  | @insert P D _ fin ih =>
    obtain ⟨Q,e,b⟩ := ih (fun T ht U hu => a T (Or.inr ht) U (Or.inr hu))
    have h : P.Matches Q := by
      unfold Matches
      rw [e]
      exact match_union fin (fun T ht => a P (Or.inl rfl) T (Or.inr ht)) b
    obtain ⟨R,d,p,q⟩ := glue h
    refine ⟨R,by rw [d,e,biUnion_insert],?_⟩
    rintro T (rfl|ht)
    · exact p
    exact q.trans (b T ht)

end Frame
end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Structures Refinement Comparison Classical Assembly Admissibility
variable {X : Type} [TopologicalSpace X]

namespace Piece
variable (P : Piece X)

theorem code_at (y) : P.code (P.j y) = (R P.labels (P.H.h.symm y),0) :=
  P.emb.injective.extend_apply _ _ _

theorem code_cont : ContinuousOn P.code (range P.j) := by
  rw [continuousOn_iff_continuous_restrict]
  have e : (range P.j).restrict P.code ∘ P.emb.toHomeomorph =
      fun y => (R P.labels (P.H.h.symm y),0) := funext P.code_at
  exact P.emb.toHomeomorph.isQuotientMap.continuous_iff.mpr
    (e.symm ▸ ((contR P.labels).comp P.H.h.symm.continuous).prodMk continuous_const)

def read : Plane P.labels →ₗ[ℝ] (P.H.V → ℝ) :=
  (spread P.labels).comp (LinearMap.fst ℝ _ _)

theorem read_code (y) : P.read (P.code (P.j y)) = (P.H.h.symm y).val := by
  rw [P.code_at]
  obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp (P.H.h.symm y).property
  exact spread_coords (face_mono (vertices_sub P.H.finite hs) hx)

theorem code_inj : InjOn P.code (range P.j) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  have e := congrArg P.read h
  rw [P.read_code,P.read_code] at e
  exact congrArg P.j (P.H.h.symm.injective (Subtype.ext e))

theorem code_poly : Refinement.Poly (P.code '' range P.j) := by
  have e : P.code '' range P.j = tube P.H.K P.labels 0 := by
    ext z
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      rw [P.code_at]
      exact ⟨mem_range_self _,by simp⟩
    rintro ⟨⟨v,hv⟩,h⟩
    have hz : z.2 = 0 := by simpa using h
    refine ⟨_,mem_range_self (P.H.h v),?_⟩
    rw [P.code_at,P.H.h.symm_apply_apply]
    exact Prod.ext hv hz.symm
  rw [e]
  exact tube_poly P.H.finite _ le_rfl

def face (s : Finset P.H.V) := P.j '' {y | (P.H.h.symm y).val ∈ faceSet s}

theorem face_poly {s : Finset P.H.V} (hs : s ∈ P.H.K.faces) :
    Refinement.Poly (P.code '' P.face s) := by
  have e : P.code '' P.face s = prism P.labels s 0 := by
    ext z
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rw [P.code_at]
      exact ⟨⟨_,hy,rfl⟩,by simp⟩
    rintro ⟨⟨v,hv,ev⟩,h⟩
    have hz : z.2 = 0 := by simpa using h
    let w : ↥(realization P.H.K) := ⟨v,mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩
    refine ⟨P.j (P.H.h w),⟨P.H.h w,?_,rfl⟩,?_⟩
    · change (P.H.h.symm (P.H.h w)).val ∈ faceSet s
      rwa [P.H.h.symm_apply_apply]
    rw [P.code_at,P.H.h.symm_apply_apply]
    exact Prod.ext ev hz.symm
  rw [e]
  exact prism_poly _ _ le_rfl

variable [T2Space X]
theorem closed_range : IsClosed (range P.j) := by
  letI : CompactSpace ↥(realization P.H.K) :=
    isCompact_iff_compactSpace.mp (compact_real P.H.finite)
  letI : CompactSpace P.Y := P.H.h.compactSpace
  exact (isCompact_range P.emb.continuous).isClosed

def frame : Frame X := ⟨Plane P.labels,range P.j,P.closed_range,P.code,P.code_cont,
  P.code_inj,P.code_poly⟩

def marks := insert (range P.j) (P.face '' P.H.K.faces)

theorem marks_fin : P.marks.Finite := (P.H.finite.image _).insert _

theorem marks_image {D : Set X} (h : D ∈ P.marks) {Q : Frame X} (i : Q.Includes P.frame) :
    Refinement.Poly (Q.code '' D) := by
  have aux : D ⊆ range P.j ∧ Refinement.Poly (P.code '' D) := by
    rcases h with rfl|⟨s,hs,rfl⟩
    · exact ⟨Subset.rfl,P.code_poly⟩
    exact ⟨image_subset_range _ _,P.face_poly hs⟩
  obtain ⟨f,hf,ef⟩ := i.2.1
  have e : Q.code '' D = f '' (P.code '' D) := by
    change Q.code '' D = f '' (P.frame.code '' D)
    rw [image_image]
    exact (ef.mono aux.1).symm.image_eq
  rw [e]
  exact Poly.image (restrict_pl hf aux.2 (image_mono aux.1))

end Piece

variable [T2Space X]

theorem cutMatch_iff (P Q : Piece X) (U : Set X) :
    CutMatch P Q U ↔ P.frame.MatchOn Q.frame U := Iff.rfl


theorem Piece.fits_of_marks (B : Piece X) {P : Simplices X}
    (marks : ∀ D ∈ B.marks, P.carries D)
    (a : (P.V → ℝ) →ₗ[ℝ] (B.H.V → ℝ))
    (decode : ∀ y, a (P.h.symm (B.j y)).val = (B.H.h.symm y).val) :
    P.Fits B.H B.j := by
  refine ⟨B.emb,marks _ (Or.inl rfl),?_⟩
  intro s hs inside
  rcases s.eq_empty_or_nonempty with rfl|ne
  · exact ⟨∅,B.H.K.empty,a.toAffineMap,fun _ h => by simpa using h.2.2⟩
  obtain ⟨v,hv,pv⟩ := bary ne
  let x : ↥(realization P.K) := ⟨v,mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩
  obtain ⟨y,ey⟩ := inside x hv
  obtain ⟨t,ht,hy⟩ := mem_iUnion₂.mp (B.H.h.symm y).property
  have h := marks (B.face t) (Or.inr ⟨t,ht,rfl⟩)
  have hx : P.h x ∈ B.face t := ⟨y,hy,ey⟩
  refine ⟨t,ht,a.toAffineMap,fun z hz => ⟨?_,decode z⟩⟩
  obtain ⟨w,hw,ew⟩ := support_inside h hx pv _ hz
  rw [P.h.apply_symm_apply] at ew
  exact B.emb.injective ew ▸ (show (B.H.h.symm w).val ∈ faceSet t from hw)

theorem frame_mesh [CompactSpace X] (R : Frame X) (full : R.D = univ) (D : Set (Set X)) (fin : D.Finite)
    (poly : ∀ A ∈ D, Refinement.Poly (R.code '' A)) :
    ∃ P : Simplices X, (∀ A ∈ D, IsClosed A → P.carries A) ∧
      ∃ b : (P.V → ℝ) →ₗ[ℝ] R.E, ∀ x, b (P.h.symm x).val = R.code x := by
  have fam : Family (R.code '' R.D) ((fun A => R.code '' A) '' D) := by
    refine ⟨R.poly,fin.image _,?_⟩
    rintro _ ⟨A,ha,rfl⟩
    exact ⟨poly A ha,image_mono (by rw [full]; exact subset_univ _)⟩
  obtain ⟨K,e,r⟩ := common _ _ _ fam
  rw [full,image_univ] at e
  let f : ↥(realization K.toComplex) → R.E := fun x => eval K x.val
  have cf : Continuous f := by
    have c : Continuous (eval K) := by
      change Continuous (fun x => eval K x)
      simp only [eval,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
      fun_prop
    exact c.comp continuous_subtype_val
  have eq : range f = range R.code := (image_eq_range (eval K) _).symm.trans
    ((eval_space K).trans e)
  have inj : Function.Injective R.code := injOn_univ.mp (full ▸ R.inj)
  let h : ↥(realization K.toComplex) → X := fun x =>
    (eq.subset (mem_range_self (f := f) x)).choose
  have eh (x) : R.code (h x) = f x := (eq.subset (mem_range_self (f := f) x)).choose_spec
  have bij : Function.Bijective h := by
    constructor
    · intro x y he
      exact Subtype.ext (eval_inj K x.property y.property
        ((eh x).symm.trans ((congrArg R.code he).trans (eh y))))
    intro x
    obtain ⟨y,hy⟩ := eq.symm.subset (mem_range_self x)
    exact ⟨y,inj ((eh y).trans hy)⟩
  letI : CompactSpace ↥(realization K.toComplex) :=
    isCompact_iff_compactSpace.mp (compact_real K.fin)
  have emb := ((continuousOn_univ.mp (full ▸ R.cont)).isClosedEmbedding inj).isEmbedding
  have ch : Continuous (Equiv.ofBijective h bij) := by
    change Continuous h
    apply emb.continuous_iff.mpr
    rwa [show R.code ∘ h = f from funext eh]
  let H := ch.homeoOfEquivCompactToT2
  refine ⟨⟨_,K.toComplex,K.fin,H⟩,?_,eval K,?_⟩
  · intro A ha cl
    refine ⟨cl,Assembly.subcomplex K (R.code '' A),fun _ hs => hs.1,fun x => ?_⟩
    apply (mem_subcomplex (r _ ⟨A,ha,rfl⟩).1 x).trans
    change f x ∈ R.code '' A ↔ h x ∈ A
    rw [← eh,inj.mem_set_image]
  intro x
  change f (H.symm x) = R.code x
  rw [← eh]
  exact congrArg R.code (H.apply_symm_apply x)

theorem Piece.closed_mark (B : Piece X) {D : Set X} (h : D ∈ B.marks) : IsClosed D := by
  rcases h with rfl|⟨s,_,rfl⟩
  · exact B.closed_range
  exact (show IsClosedEmbedding B.j from ⟨B.emb,B.closed_range⟩).isClosedMap _
    (face_carried B.H s).1

/-- Glue a finite cover along PL identifications of the actual overlaps.
The output compares affinely to every member of the family. -/
theorem common_mesh [CompactSpace X] (D : Set (Piece X)) (fin : D.Finite)
    (cover : ∀ x : X, ∃ B ∈ D, x ∈ range B.j)
    (compat : ∀ B ∈ D, ∀ C ∈ D, B.frame.Matches C.frame) :
    ∃ P : Simplices X, ∀ B ∈ D, P.Fits B.H B.j := by
  obtain ⟨R,e,i⟩ := Frame.join_finite (D := (fun B : Piece X => B.frame) '' D) (fin.image (fun B : Piece X => B.frame)) (by
    rintro _ ⟨B,hb,rfl⟩ _ ⟨C,hc,rfl⟩
    exact compat B hb C hc)
  have full : R.D = univ := by
    rw [e]
    apply eq_univ_of_forall
    intro x
    obtain ⟨B,hb,hx⟩ := cover x
    exact mem_iUnion₂.mpr ⟨B.frame,mem_image_of_mem _ hb,hx⟩
  obtain ⟨P,m,b,hb⟩ := frame_mesh R full (⋃ B ∈ D, B.marks) (fin.biUnion fun B _ => B.marks_fin) (by
    intro A ha
    obtain ⟨B,hd,hm⟩ := mem_iUnion₂.mp ha
    exact B.marks_image hm (i _ (mem_image_of_mem _ hd)))
  refine ⟨P,fun B hd => ?_⟩
  obtain ⟨a,ha⟩ := (i _ (mem_image_of_mem _ hd)).2.2
  apply B.fits_of_marks (fun A h => m A (mem_iUnion₂.mpr ⟨B,hd,h⟩) (B.closed_mark h))
    (B.read.comp (a.comp b))
  intro y
  change B.read (a (b (P.h.symm (B.j y)).val)) = _
  rw [hb]
  exact (congrArg B.read (ha (show B.j y ∈ B.frame.D from mem_range_self _))).trans
    (B.read_code y)

theorem Frame.refl (P : Frame X) : P.Matches P := by
  unfold Frame.Matches
  rw [inter_self]
  obtain ⟨T,ht,et⟩ := P.poly
  exact ⟨id,⟨T,ht,et,fun _ _ => ⟨AffineMap.id ℝ P.E,fun _ _ => rfl⟩⟩,fun _ _ => rfl⟩

theorem Frame.disjoint {P Q : Frame X} (h : Disjoint P.D Q.D) : P.Matches Q := by
  unfold Frame.Matches
  rw [disjoint_iff_inter_eq_empty.mp h]
  exact Frame.MatchOn.empty _ _

theorem Frame.reverse {P Q : Frame X} (h : P.Matches Q) : Q.Matches P := by
  unfold Frame.Matches at *
  rw [inter_comm]
  exact h.symm inter_subset_left inter_subset_right

/-- Record the last cut of a sequence. Earlier pieces avoid this cut. -/
structure Chain (D : Set (Piece X)) (A : Set X) (B : Piece X) (U : Set X) : Prop where
  fin : D.Finite
  cover : ∀ x, x ∈ A ↔ ∃ C ∈ D, x ∈ range C.j
  compat : ∀ P ∈ D, ∀ Q ∈ D, P.frame.Matches Q.frame
  last : B ∈ D
  cut : U ⊆ range B.j
  away : ∀ P ∈ D, P ≠ B → Disjoint (range P.j) U

theorem Chain.start {B : Piece X} {U A : Set X} (eq : range B.j = A) (cut : U ⊆ A) :
    Chain {B} A B U := by
  subst A
  refine ⟨finite_singleton _,by simp,?_,by simp,cut,by simp⟩
  rintro P rfl Q rfl
  exact Frame.refl _

theorem Chain.step {D : Set (Piece X)} {A U V Z : Set X} {B C : Piece X}
    (h : Chain D A B U) (eq : range C.j = V) (meet : A ∩ V = U)
    (cut : Z ⊆ V) (sep : Disjoint U Z) (comp : B.frame.MatchOn C.frame U) :
    Chain (insert C D) (A ∪ V) C Z := by
  subst V
  have sub {P} (hp : P ∈ D) : range P.j ⊆ A :=
    fun x hx => (h.cover x).mpr ⟨P,hp,hx⟩
  have aux : ∀ P ∈ D, P.frame.Matches C.frame := by
    intro P hp
    have s : range P.j ∩ range C.j ⊆ U := (inter_subset_inter (sub hp) (Subset.rfl)).trans meet.subset
    by_cases e : P = B
    · subst P
      have eq : range B.j ∩ range C.j = U :=
        Subset.antisymm s (subset_inter h.cut (meet.symm.subset.trans inter_subset_right))
      change B.frame.MatchOn C.frame (range B.j ∩ range C.j)
      rwa [eq]
    apply Frame.disjoint
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp (h.away _ hp e) hx (s ⟨hx,hy⟩)
  refine ⟨h.fin.insert _,?_,?_,mem_insert _ _,cut,?_⟩
  · intro x
    rw [mem_union,h.cover]
    simp only [exists_mem_insert,or_comm]
  · rintro P (rfl|hp) Q (rfl|hq)
    · exact Frame.refl _
    · exact Frame.reverse (aux _ hq)
    · exact aux _ hp
    exact h.compat _ hp _ hq
  rintro P (rfl|hp) ne
  · exact (ne rfl).elim
  exact disjoint_left.mpr fun x hx hz => disjoint_left.mp sep
    (meet.subset ⟨sub hp hx,cut hz⟩) hz

open JointTopology HandleData
open scoped unitInterval
variable {d k q m : ℕ} {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}

theorem trace_separated (T : Trace A S k q m) : Disjoint T.low T.high := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ (⟨z,hz,e⟩|h)
  · exact zero_ne_one ((congrArg Prod.snd (T.cylinder.injective e)).symm.trans hz.1)
  obtain ⟨i,y,_,e⟩ := mem_iUnion.mp h
  obtain ⟨w,p,_⟩ := (T.glue i (x,0) y).mp e.symm
  exact zero_ne_one (congrArg Prod.snd p)

theorem strip_separated (R : ProductRegion X) : Disjoint R.base R.top := by
  apply disjoint_left.mpr
  rintro _ hx ⟨y,rfl⟩
  exact zero_ne_one (congrArg Prod.snd (R.emb.injective (R.zero ⟨_,hx⟩)))

theorem chain_mesh [CompactSpace X] (D : Schedule A L U S c)
    (B : Piece X) (T R : Fin (d+2) → Piece X)
    (b : range B.j = range D.initial.map)
    (t : ∀ i, range (T i).j = (D.trace i).region)
    (r : ∀ i, range (R i).j = range (D.after i).map)
    (first : B.frame.MatchOn (T 0).frame D.initial.top)
    (next : ∀ i : Fin (d+1), (R i.castSucc).frame.MatchOn (T i.succ).frame
      (D.after i.castSucc).top)
    (top : ∀ i, (T i).frame.MatchOn (R i).frame (D.trace i).high) :
    ∃ P : Simplices X, P.Fits B.H B.j ∧
      (∀ i, P.Fits (T i).H (T i).j) ∧ ∀ i, P.Fits (R i).H (R i).j := by
  have step (n : ℕ) (hn : n ≤ d+2) :
      ∃ (F : Set (Piece X)) (M : Piece X) (Z : Set X),
        Chain F (D.past n) M Z ∧ B ∈ F ∧
        (∀ i : Fin (d+2), i.val < n → T i ∈ F ∧ R i ∈ F) ∧
        ∀ i : Fin (d+2), i.val = n → (D.trace i).low = Z ∧ M.frame.MatchOn (T i).frame Z := by
    induction n with
    | zero =>
      rw [D.begin_eq]
      refine ⟨{B},B,D.initial.top,Chain.start b ?_,by simp,by simp,?_⟩
      · rintro _ ⟨x,rfl⟩
        exact mem_range_self _
      intro i hi
      have e : i = 0 := Fin.ext hi
      subst i
      exact ⟨D.first,first⟩
    | succ n ih =>
      let i : Fin (d+2) := ⟨n,hn⟩
      obtain ⟨F,M,Z,h,hb,mem,prev⟩ := ih (by omega)
      obtain ⟨eq,match'⟩ := prev i rfl
      subst Z
      have high : (D.trace i).high ⊆ (D.trace i).region := by
        rintro _ (⟨z,_,rfl⟩|hx)
        · exact Or.inl (mem_range_self _)
        obtain ⟨j,y,_,rfl⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨j,mem_range_self _⟩)
      have c₁ := h.step (t i) (D.meet i) high
        (trace_separated (D.trace i)) match'
      have sep := strip_separated (D.after i)
      rw [D.face] at sep
      have c₂ := c₁.step (r i) (D.join i) (Z := (D.after i).top)
        (by rintro _ ⟨x,rfl⟩; exact mem_range_self _) sep (top i)
      rw [D.step i]
      refine ⟨_,_,_,c₂,Or.inr (Or.inr hb),?_,?_⟩
      · intro j hj
        by_cases e : j = i
        · subst j
          exact ⟨Or.inr (Or.inl rfl),Or.inl rfl⟩
        have ne : j.val ≠ n := fun he => e (Fin.ext he)
        obtain ⟨a,b'⟩ := mem j (by omega)
        exact ⟨Or.inr (Or.inr a),Or.inr (Or.inr b')⟩
      intro j hj
      let u : Fin (d+1) := ⟨n,by omega⟩
      have e : j = u.succ := Fin.ext hj
      rw [e]
      exact ⟨D.next u,next u⟩
  obtain ⟨F,M,Z,h,hb,mem,_⟩ := step _ le_rfl
  obtain ⟨P,fit⟩ := common_mesh F h.fin
    (fun x => (h.cover x).mp (by rw [D.full _ le_rfl]; trivial)) h.compat
  exact ⟨P,fit _ hb,fun i => fit _ (mem i i.isLt).1,fun i => fit _ (mem i i.isLt).2⟩

/-- No compatibility is required between nonadjacent pieces. All three
comparisons concern the identity map of the actual shared level. -/
theorem assemble_cuts [CompactSpace X] (D : Schedule A L U S c)
    {B : Piece X} {T R : Fin (d+2) → Piece X}
    (b : StripMesh A S D.initial B)
    (t : ∀ i, TraceMesh A S (D.trace i) (T i))
    (r : ∀ i, StripMesh A S (D.after i) (R i))
    (first : CutMatch B (T 0) D.initial.top)
    (next : ∀ i : Fin (d+1), CutMatch (R i.castSucc) (T i.succ) (D.after i.castSucc).top)
    (top : ∀ i, CutMatch (T i) (R i) (D.trace i).high) :
    Nonempty (AssemblyData D) := by
  obtain ⟨P,fit,ft,fr⟩ := chain_mesh D B T R b.1 (fun i => (t i).1) (fun i => (r i).1)
    first next top
  exact assemble_local (P := P) D
    ⟨B.Y,B.top,B.H,B.j,b.1,fit,b.2⟩
    (fun i => ⟨(R i).Y,(R i).top,(R i).H,(R i).j,(r i).1,fr i,(r i).2⟩)
    (fun i => ⟨(T i).Y,(T i).top,(T i).H,(T i).j,(t i).1,ft i,(t i).2⟩)


theorem fits_id {Y : Type} [TopologicalSpace Y] (P : Simplices Y) : P.Fits P id := by
  refine ⟨IsEmbedding.id,?_,fun s hs _ => ⟨s,hs,AffineMap.id ℝ _,fun _ h => ⟨h,rfl⟩⟩⟩
  rw [range_id]
  exact ⟨isClosed_univ,P.K,Subset.rfl,fun x => iff_of_true x.property (mem_univ _)⟩

theorem strip_mesh {R : ProductRegion X} (p : HasPanel A S R)
    (side : ∀ z, R.map z ∈ S ↔ z.1.val ∈ S) : ∃ B : Piece X, StripMesh A S R B := by
  obtain ⟨B,H,_,mark,reg⟩ := p
  refine ⟨⟨_,H.toSimplices,R.map,R.emb⟩,rfl,reg,R,rfl,rfl,rfl,?_,B,H,id,mark,rfl,
    fits_id H.toSimplices⟩
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(side z).mpr hz,mem_range_self _⟩
  rintro ⟨hx,z,rfl⟩
  exact ⟨z,(side z).mp hx,rfl⟩

theorem match_faces (P Q : Piece X) (L : Set (Finset P.H.V))
    (sub : L ⊆ P.H.K.faces)
    (aff : ∀ s ∈ L, ∃ a : (P.H.V → ℝ) →ᵃ[ℝ] (Q.H.V → ℝ),
      ∀ y, (P.H.h.symm y).val ∈ faceSet s →
        ∃ z, Q.j z = P.j y ∧ a (P.H.h.symm y).val = (Q.H.h.symm z).val) :
    P.frame.MatchOn Q.frame (⋃ s ∈ L, P.face s) := by
  have fin := P.H.finite.subset sub
  induction L,fin using Set.Finite.induction_on with
  | empty => simpa using Frame.MatchOn.empty P.frame Q.frame
  | @insert s L _ _ ih =>
    rw [biUnion_insert]
    apply Frame.MatchOn.union
    · obtain ⟨a,ha⟩ := aff s (Or.inl rfl)
      let b := ((gather Q.labels).toAffineMap.comp
        (a.comp P.read.toAffineMap)).prod (0 : Plane P.labels →ᵃ[ℝ] ℝ)
      obtain ⟨T,ht,et⟩ := P.face_poly (sub (Or.inl rfl))
      refine ⟨b,⟨T,ht,et,fun _ _ => ⟨b,fun _ _ => rfl⟩⟩,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨z,ez,az⟩ := ha y hy
      change (gather Q.labels (a (P.read (P.code (P.j y)))),(0:ℝ)) = Q.code (P.j y)
      rw [P.read_code,az,← ez,Q.code_at]
      rfl
    · exact ih (fun t ht => sub (Or.inr ht)) (fun t ht => aff t (Or.inr ht))
    exact union_subset (image_subset_range _ _) (iUnion₂_subset fun _ _ => image_subset_range _ _)

theorem match_of_fit (P Q : Piece X) {f : Q.Y → P.Y} (eq : P.j ∘ f = Q.j)
    (fit : P.H.Fits Q.H f) : P.frame.MatchOn Q.frame (range Q.j) := by
  obtain ⟨_,L,sub,mem⟩ := fit.2.1
  have inside (s) (hs : s ∈ L.faces) (x : ↥(realization P.H.K)) (hx : x.val ∈ faceSet s) :
      P.H.h x ∈ range f := (mem x).mp (mem_iUnion₂.mpr ⟨s,hs,hx⟩)
  have e : range Q.j = ⋃ s ∈ L.faces, P.face s := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      have z := (mem (P.H.h.symm (f y))).mpr (by rw [P.H.h.apply_symm_apply]; exact mem_range_self _)
      obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp z
      exact mem_iUnion₂.mpr ⟨s,hs,f y,hx,congrFun eq y⟩
    intro h
    obtain ⟨s,hs,y,hy,rfl⟩ := mem_iUnion₂.mp h
    have m := inside s hs (P.H.h.symm y) hy
    rw [P.H.h.apply_symm_apply] at m
    obtain ⟨z,rfl⟩ := m
    exact ⟨z,(congrFun eq z).symm⟩
  rw [e]
  apply match_faces P Q _ sub
  intro s hs
  obtain ⟨_,_,a,ha⟩ := fit.2.2 s (sub hs) (inside s hs)
  refine ⟨a,fun y hy => ?_⟩
  have m := inside s hs (P.H.h.symm y) hy
  rw [P.H.h.apply_symm_apply] at m
  obtain ⟨z,rfl⟩ := m
  exact ⟨z,(congrFun eq z).symm,(ha z hy).2⟩

theorem slice_fit {Y : Type} [TopologicalSpace Y] {B : Simplices Y}
    (H : CylinderMesh B) (t : I) (ht : t = 0 ∨ t = 1) :
    H.toSimplices.Fits B (fun y => (y,t)) := by
  refine ⟨isEmbedding_graph continuous_const,?_,?_⟩
  · have e : range (fun y : Y => (y,t)) = {z : Y × I | z.2 = t} := by
      ext ⟨y,u⟩
      exact ⟨by rintro ⟨z,e⟩; exact (congrArg Prod.snd e).symm,
        fun h => ⟨y,Prod.ext rfl (Eq.symm h)⟩⟩
    rw [e]
    exact H.ends t ht
  intro s hs _
  obtain ⟨u,hu,a,ha⟩ := H.affine s hs
  refine ⟨u,hu,(LinearMap.fst ℝ (B.V → ℝ) ℝ).toAffineMap.comp a,fun y hy => ?_⟩
  have h := ha (H.h.symm (y,t)) hy
  rw [H.h.apply_symm_apply] at h
  exact ⟨h.1,congrArg Prod.fst h.2⟩

def slicePiece (R : ProductRegion X) (B : Simplices ↥R.base) (t : I) : Piece X :=
  ⟨_,B,fun y => R.map (y,t),R.emb.comp (isEmbedding_graph continuous_const)⟩

theorem product_cuts {P : Piece X} {R : ProductRegion X}
    (h : LocalProduct P.H P.j S R) :
    ∃ B : Simplices ↥R.base, B.carries {x | x.val ∈ S} ∧
      P.frame.MatchOn (slicePiece R B 0).frame R.base ∧
      P.frame.MatchOn (slicePiece R B 1).frame R.top := by
  obtain ⟨B,H,f,m,e,fit⟩ := h
  have aux (t : I) (ht : t = 0 ∨ t = 1) :=
    match_of_fit P (slicePiece R B t)
      (f := f ∘ fun y => (y,t)) (funext fun y => congrFun e (y,t))
      (fits_comp fit (slice_fit H t ht))
  have eq : range (slicePiece R B 0).j = R.base := by
    change range (fun y => R.map (y,0)) = R.base
    simp only [R.zero,Subtype.range_val]
  exact ⟨B,m,eq ▸ aux 0 (Or.inl rfl),aux 1 (Or.inr rfl)⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Structures Admissibility Panels JointTopology HandleData
open scoped ContDiff unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def reflectTime (E : Type) [AddCommGroup E] [Module ℝ E] :
    E × ℝ →ᵃ[ℝ] E × ℝ :=
  (LinearMap.fst ℝ E ℝ).toAffineMap.prod
    (AffineMap.const ℝ (E × ℝ) 1 - (LinearMap.snd ℝ E ℝ).toAffineMap)

theorem reflect_apply {E : Type} [AddCommGroup E] [Module ℝ E] (x : E × ℝ) :
    reflectTime E x = (x.1,1-x.2) := rfl

def turn (e : X ≃ₜ Y) : X × I ≃ₜ Y × I := e.prodCongr unitInterval.symmHomeomorph

def moveBase (B : Simplices X) (e : X ≃ₜ Y) : Simplices Y :=
  ⟨B.V,B.K,B.finite,B.h.trans e⟩

theorem move_mark {B : Simplices X} {e : X ≃ₜ Y} {D : Set Y}
    (h : B.carries (e ⁻¹' D)) : (moveBase B e).carries D := by
  obtain ⟨cl,L,s,m⟩ := h
  exact ⟨e.isQuotientMap.isClosed_preimage.mp cl,L,s,m⟩

variable {B : Simplices X} (H : CylinderMesh B) (e : X ≃ₜ Y)

theorem turn_regular {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set (Patch Y F)} (sm : SmoothTriangulation A (moveBase B e).K (moveBase B e).h) :
    SmoothTriangulation (productPatch '' A) H.K (H.h.trans (turn e)) := by
  have base : SmoothTriangulation (pullPatch e '' A) B.K B.h := by
    rintro s hs _ ⟨a,ha,rfl⟩
    exact sm s hs a ha
  let r : F × ℝ →ᴬ[ℝ] F × ℝ :=
    ⟨reflectTime F,continuous_fst.prodMk (continuous_const.sub continuous_snd)⟩
  have ri : Function.Injective r.linear := by
    apply (reflectTime F).linear_injective_iff.mpr
    intro x y h
    change (x.1,1-x.2) = (y.1,1-y.2) at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (by linarith)
  rintro s hs _ ⟨a,ha,rfl⟩ x hx hx'
  obtain ⟨U,o,m,g,dg,ig,eg⟩ := H.regular base s hs _ (mem_image_of_mem _ (mem_image_of_mem _ ha)) x hx hx'
  refine ⟨U,o,m,r ∘ g,r.contDiff.comp_contDiffOn dg,?_,?_⟩
  · change R s x ∈ U at m
    have d := (dg.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)
    change InjOn (fderiv ℝ (r ∘ g) (R s x)) _
    rw [fderiv_comp _ r.differentiableAt d,r.fderiv]
    exact fun _ hv _ hw h => ig hv hw (ri h)
  intro y hy my
  obtain ⟨dom,eq⟩ := eg y hy my
  exact ⟨dom,congrArg r eq⟩

def turned : CylinderMesh (moveBase B e) where
  toSimplices := moveBase H.toSimplices (turn e)
  ends t ht := by
    apply move_mark
    have eq : (turn e) ⁻¹' {z | z.2 = t} = {z | z.2 = unitInterval.symm t} := by
      ext z
      change unitInterval.symm z.2 = t ↔ z.2 = unitInterval.symm t
      exact unitInterval.symmHomeomorph.apply_eq_iff_eq_symm_apply
    rw [eq]
    apply H.ends
    rcases ht with rfl|rfl <;> simp
  vertical D h := by
    apply move_mark
    exact H.vertical (e ⁻¹' D) ⟨h.1.preimage e.continuous,h.2⟩
  affine s hs := by
    obtain ⟨t,ht,a,ha⟩ := H.affine s hs
    refine ⟨t,ht,(reflectTime _).comp a,fun x hx => ?_⟩
    obtain ⟨m,eq⟩ := ha x hx
    change (B.h.symm (e.symm (e (H.h x).1))).val ∈ faceSet t ∧
      reflectTime _ (a x.val) = ((B.h.symm (e.symm (e (H.h x).1))).val,_)
    rw [e.symm_apply_apply,eq]
    exact ⟨m,rfl⟩
  regular := turn_regular H e

variable {d k q : ℕ} {A : Atlas X (d+1)} {S : Set X}

theorem back_product {R : ProductRegion X} {B : Simplices ↥R.base} (H : CylinderMesh B)
    (m : B.carries {x | x.val ∈ S}) (side : ∀ z, R.map z ∈ S ↔ z.1.val ∈ S) :
    LocalProduct H.toSimplices R.map S R.reverse := by
  refine ⟨moveBase B R.up,turned H R.up,(turn R.up).symm,?_,rfl,?_⟩
  · apply move_mark
    have eq : R.up ⁻¹' {x | x.val ∈ S} = {x | x.val ∈ S} := by
      ext x
      exact side (x,1)
    exact (congrArg B.carries eq).mpr m
  refine ⟨(turn R.up).symm.isEmbedding,?_,?_⟩
  · apply (congrArg H.toSimplices.carries (turn R.up).symm.surjective.range_eq).mpr
    exact ⟨isClosed_univ,H.K,Subset.rfl,fun x => iff_of_true x.property (mem_univ _)⟩
  exact fun s hs _ => ⟨s,hs,AffineMap.id ℝ _,fun y h => ⟨h,rfl⟩⟩

theorem vacant_trace (da : Describes (tests A) A) {T : Trace A S k q 0}
    (C : AttachmentCharts T) : ∃ P : Piece X, TraceMesh A S T P := by
  obtain ⟨_,E,_⟩ := nested C
  let R := exteriorProduct E
  have whole (x : T.N.X) : x ∈ E.outside := by
    intro h
    obtain ⟨i,_⟩ := mem_iUnion.mp h
    exact Fin.elim0 i
  have low : R.base = T.low := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,rfl⟩
    rintro ⟨y,rfl⟩
    exact ⟨⟨y,whole y⟩,rfl⟩
  have high : R.top = T.high := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      refine Or.inl ⟨(_,1),⟨rfl,?_⟩,rfl⟩
      simp
    rintro (⟨⟨y,t⟩,hy,rfl⟩|hx)
    · have e : t = 1 := hy.1
      subst t
      exact ⟨floorCoord E ⟨y,whole y⟩,exterior_at E _ _⟩
    obtain ⟨i,_⟩ := mem_iUnion.mp hx
    exact Fin.elim0 i
  have reg : range R.map = T.region := by
    rw [exterior_range]
    ext x
    constructor
    · rintro ⟨z,_,rfl⟩
      exact Or.inl (mem_range_self _)
    rintro (⟨z,rfl⟩|hx)
    · exact ⟨z,whole _,rfl⟩
    obtain ⟨i,_⟩ := mem_iUnion.mp hx
    exact Fin.elim0 i
  obtain ⟨B,H,_,mark,smooth⟩ := separate_panel da E (Or.inl rfl)
  have prod : LocalProduct H.toSimplices R.map S R := ⟨B,H,id,mark,rfl,fits_id _⟩
  refine ⟨⟨_,H.toSimplices,R.map,R.emb⟩,reg,smooth,?_,E,prod⟩
  rintro Y (rfl|rfl)
  · exact ⟨R,⟨low,exterior_regular E,reg.subset,fun _ _ => by rw [reg]; exact self_mem_nhdsWithin,
      exterior_side E⟩,prod⟩
  have rev := R.reverse_range.trans reg
  exact ⟨R.reverse,⟨high,R.reverse_regular (exterior_regular E),rev.subset,
    fun _ _ => by rw [rev]; exact self_mem_nhdsWithin,R.reverse_side (exterior_side E)⟩,
    back_product H mark (exterior_side E)⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
