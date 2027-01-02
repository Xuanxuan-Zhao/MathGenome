import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleRelativeSlabs
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMeshGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_A5
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Structures JointTopology HandleData
open scoped unitInterval
open private carries_of_dense support_inside from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMeshGluing
set_option maxHeartbeats 1200000

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {d k q m : ℕ} {A : Atlas X (d+1)} {L U S Y : Set X} {c : ℕ → ℕ}
  {P : Piece X} {R : ProductRegion X}

def levelPiece (B : Simplices ↥Y) : Piece X :=
  ⟨_,B,Subtype.val,IsEmbedding.subtypeVal⟩

def LevelMesh (A : Atlas X (d+1)) (S : Set X) (P : Piece X) (Y : Set X) :=
  ∃ B : Simplices ↥Y, SmoothTriangulation (onSet A Y) B.K B.h ∧
    B.carries {x | x.val ∈ S} ∧ (levelPiece B).frame.MatchOn P.frame Y

theorem level_of_mark (reg : RegularFaces A P.H.K (P.j ∘ P.H.h))
    (sub : Y ⊆ range P.j) (car : P.H.carries (P.j ⁻¹' Y))
    (side : P.H.carries (P.j ⁻¹' (Y ∩ S))) : LevelMesh A S P Y := by
  obtain ⟨_,K,hK,mem⟩ := car
  have inc : realization K ⊆ realization P.H.K := by
    intro x hx
    obtain ⟨s,hs,hy⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨s,hK hs,hy⟩
  let i := Set.inclusion inc
  have emb := P.emb.comp (P.H.h.isEmbedding.comp (IsEmbedding.inclusion inc))
  have eq : range (P.j ∘ P.H.h ∘ i) = Y := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (mem (i z)).mp z.property
    intro hx
    obtain ⟨y,rfl⟩ := sub hx
    have m := (mem (P.H.h.symm y)).mpr (by rwa [P.H.h.apply_symm_apply])
    exact ⟨⟨_,m⟩,congrArg P.j (P.H.h.apply_symm_apply y)⟩
  let h := emb.toHomeomorph.trans (Homeomorph.setCongr eq)
  let B : Simplices ↥Y := ⟨_,K,P.H.finite.subset hK,h⟩
  have val (x) : (h x).val = P.j (P.H.h (i x)) := rfl
  refine ⟨B,?_,?_,?_⟩
  · rintro s hs _ ⟨a,ha,rfl⟩ x hx hd
    exact reg s (hK hs) a ha (i x) hx hd |>.imp fun _ hu =>
      ⟨hu.1,hu.2.1,by
        obtain ⟨g,dg,r,e⟩ := hu.2.2
        exact ⟨g,dg,r,fun y hy => e (i y) hy⟩⟩
  · have test (x) : h x ∈ {y : ↥Y | y.val ∈ S} ↔ P.H.h (i x) ∈ P.j ⁻¹' (Y ∩ S) :=
      ⟨fun hx => ⟨(h x).property,hx⟩,fun hx => hx.2⟩
    have cl : IsClosed {y : ↥Y | y.val ∈ S} := by
      apply h.isQuotientMap.isClosed_preimage.mp
      rw [show h ⁻¹' {y : ↥Y | y.val ∈ S} = (P.H.h ∘ i) ⁻¹' (P.j ⁻¹' (Y ∩ S)) from Set.ext test]
      exact side.1.preimage (P.H.h.continuous.comp (IsEmbedding.inclusion inc).continuous)
    apply carries_of_dense cl subset_closure
    intro x hx s _ _ pos y hy
    exact (test y).mpr (support_inside side ((test x).mp hx) (s := s) pos (i y) hy)
  · have cover : Y = ⋃ s ∈ K.faces, (levelPiece B).face s := by
      ext x
      constructor
      · intro hx
        let y : ↥Y := ⟨x,hx⟩
        obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp (h.symm y).property
        exact mem_iUnion₂.mpr ⟨s,hs,y,hx,rfl⟩
      intro hx
      obtain ⟨s,_,y,_,rfl⟩ := mem_iUnion₂.mp hx
      exact y.property
    refine (congrArg ((levelPiece B).frame.MatchOn P.frame) cover).mpr (match_faces (levelPiece B) P K.faces Subset.rfl ?_)
    intro s hs
    refine ⟨AffineMap.id ℝ (P.H.V → ℝ),fun y _ => ⟨P.H.h (i (h.symm y)),?_,?_⟩⟩
    · exact (val _).symm.trans (congrArg Subtype.val (h.apply_symm_apply y))
    · rw [P.H.h.symm_apply_apply]
      rfl

theorem trace_level {T : Trace A S k q m} (h : TraceMesh A S T P)
    (e : Y = T.low ∨ Y = T.high) : LevelMesh A S P Y := by
  obtain ⟨V,endV,B,H,f,mark,eq,fit⟩ := h.2.2.1 Y e
  have start (x : ↥V.base) : P.j (f (x,0)) = x.val :=
    (congrFun eq (x,0)).trans (V.zero x)
  rw [← endV.1]
  have pre (D : Set X) : P.j ⁻¹' (V.base ∩ D) =
      (fun x : ↥V.base => f (x,0)) '' {x | x.val ∈ D} := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨_,hy.1⟩,hy.2,P.emb.injective (start _)⟩
    rintro ⟨x,hx,rfl⟩
    exact show P.j (f (x,0)) ∈ V.base ∩ D by rw [start]; exact ⟨x.property,hx⟩
  have sl := fits_comp fit (slice_fit H 0 (Or.inl rfl))
  apply level_of_mark h.2.1
  · exact fun x hx => ⟨_,start ⟨x,hx⟩⟩
  · have z := pre univ
    simp only [inter_univ,mem_univ,ofPred_true,image_univ] at z
    rw [z]
    exact sl.2.1
  · rw [pre S]
    exact sl.carries mark

theorem vertical_eq (side : ∀ z, R.map z ∈ S ↔ z.1.val ∈ S) :
    R.vertical S = S ∩ range R.map := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(side z).mpr hz,mem_range_self _⟩
  rintro ⟨hx,z,rfl⟩
  exact ⟨z,(side z).mp hx,rfl⟩

theorem from_base (da : Describes (tests A) A) (reg : R.regular A)
    (side : ∀ z, R.map z ∈ S ↔ z.1.val ∈ S)
    (level : LevelMesh A S P R.base) :
    ∃ Q, StripMesh A S R Q ∧ CutMatch Q P R.base := by
  obtain ⟨B,sm,mark,cmp⟩ := level
  obtain ⟨H⟩ := cylinderMesh_exists B
  let Q : Piece X := ⟨_,H.toSimplices,R.map,R.emb⟩
  refine ⟨Q,⟨rfl,cylinder_regular da reg sm H,R,rfl,rfl,rfl,vertical_eq side,
    B,H,id,mark,rfl,fits_id _⟩,?_⟩
  have m := match_of_fit Q (levelPiece B) (f := fun x => (x,0))
    (funext R.zero) (slice_fit H 0 (Or.inl rfl))
  change Q.frame.MatchOn _ (range (Subtype.val : ↥R.base → X)) at m
  rw [Subtype.range_val] at m
  exact m.trans cmp Subset.rfl

theorem from_top (da : Describes (tests A) A) (reg : R.regular A)
    (side : ∀ z, R.map z ∈ S ↔ z.1.val ∈ S)
    (level : LevelMesh A S P R.top) :
    ∃ Q, StripMesh A S R Q ∧ CutMatch Q P R.top := by
  obtain ⟨B,sm,mark,cmp⟩ := level
  obtain ⟨H⟩ := cylinderMesh_exists B
  let Q : Piece X := ⟨_,H.toSimplices,R.reverse.map,R.reverse.emb⟩
  have prod := back_product (R := R.reverse) H mark (R.reverse_side side)
  have img := R.reverse.reverse_range.trans R.reverse_range
  refine ⟨Q,⟨R.reverse_range,cylinder_regular da (R.reverse_regular reg) sm H,
    R.reverse.reverse,R.reverse_top,R.reverse.reverse_top,img,?_,prod⟩,?_⟩
  · rw [vertical_eq (R.reverse.reverse_side (R.reverse_side side)),img]
  have m := match_of_fit Q (levelPiece B) (f := fun x => (x,0))
    (funext R.reverse.zero) (slice_fit H 0 (Or.inl rfl))
  change Q.frame.MatchOn _ (range (Subtype.val : ↥R.top → X)) at m
  rw [Subtype.range_val] at m
  exact m.trans cmp Subset.rfl

/-- The local problem with triangulations on both end levels. -/
def InterpolateEnds (A : Atlas X (d+1)) (S : Set X) (R : ProductRegion X) :=
  ∀ (B : Simplices ↥R.base) (C : Simplices ↥R.top),
    SmoothTriangulation (onSet A R.base) B.K B.h → B.carries {x | x.val ∈ S} →
    SmoothTriangulation (onSet A R.top) C.K C.h → C.carries {x | x.val ∈ S} →
    ∃ Q, StripMesh A S R Q ∧ Q.frame.MatchOn (levelPiece B).frame R.base ∧
      Q.frame.MatchOn (levelPiece C).frame R.top

theorem finite_match (Q : Piece X) (fin : Y.Finite) (sub : Y ⊆ P.frame.D) :
    P.frame.MatchOn Q.frame Y := by
  induction Y,fin using Set.Finite.induction_on with
  | empty => exact Frame.MatchOn.empty _ _
  | @insert x Y _ _ ih =>
    rw [show insert x Y = {x} ∪ Y by simp]
    apply Frame.MatchOn.union
    · let a := AffineMap.const ℝ P.frame.E (Q.code x)
      refine ⟨a,⟨{({P.code x} : Finset P.frame.E)},finite_singleton _,?_,
        fun _ _ => ⟨a,fun _ _ => rfl⟩⟩,?_⟩
      · rw [biUnion_singleton, image_singleton]; simp [Refinement.hull]; rfl
      · rintro _ rfl
        rfl
    · exact ih (fun _ h => sub (Or.inr h))
    exact sub

theorem finite_ends (da : Describes (tests A) A) (reg : R.regular A)
    (side : ∀ z, R.map z ∈ S ↔ z.1.val ∈ S) (fin : R.top.Finite) :
    InterpolateEnds A S R := by
  intro B C sm mark _ _
  have idm : (levelPiece B).frame.MatchOn (levelPiece B).frame R.base := by
    have h := Frame.refl (levelPiece B).frame
    have e : (levelPiece B).frame.D = R.base := Subtype.range_val
    unfold Frame.Matches at h
    rwa [inter_self,e] at h
  obtain ⟨Q,hQ,m⟩ := from_base da reg side ⟨B,sm,mark,idm⟩
  exact ⟨Q,hQ,m,finite_match _ fin (R.top_subset.trans hQ.1.symm.subset)⟩

theorem trace_high_subset {T : Trace A S k q m} (h : TraceMesh A S T P) :
    T.high ⊆ P.frame.D := by
  change T.high ⊆ range P.j
  rw [h.1]
  rintro _ (⟨z,_,rfl⟩|hx)
  · exact Or.inl (mem_range_self _)
  obtain ⟨i,z,_,rfl⟩ := mem_iUnion.mp hx
  exact Or.inr (mem_iUnion.mpr ⟨i,mem_range_self _⟩)

theorem schedule_of_interpolation (da : Describes (tests A) A)
    (D : Schedule A L U S c) (T : Fin (d+2) → Piece X)
    (h : ∀ i, TraceMesh A S (D.trace i) (T i))
    (middle : ∀ i : Fin (d+1), InterpolateEnds A S (D.after i.castSucc)) :
    ∃ (B : Piece X) (R : Fin (d+2) → Piece X),
      StripMesh A S D.initial B ∧
      (∀ i, StripMesh A S (D.after i) (R i)) ∧
      CutMatch B (T 0) D.initial.top ∧
      (∀ i : Fin (d+1), CutMatch (R i.castSucc) (T i.succ) (D.after i.castSucc).top) ∧
      ∀ i, CutMatch (T i) (R i) (D.trace i).high := by
  obtain ⟨reg,_,side⟩ := D.regular _ (Or.inl rfl)
  obtain ⟨B,b,first⟩ := from_top da reg side (trace_level (h 0) (Or.inl D.first.symm))
  have pieces (i : Fin (d+2)) : ∃ Q, StripMesh A S (D.after i) Q ∧
      Q.frame.MatchOn (T i).frame (D.after i).base ∧
      ∀ j : Fin (d+1), i = j.castSucc → Q.frame.MatchOn (T j.succ).frame (D.after i).top := by
    have base := trace_level (h i) (Or.inr (D.face i))
    by_cases hi : i.val < d+1
    · let j : Fin (d+1) := ⟨i.val,hi⟩
      obtain ⟨F,sm,m,mb⟩ := base
      obtain ⟨G,sn,n,mt⟩ := trace_level (h j.succ) (Or.inl (D.next j).symm)
      obtain ⟨Q,s,u,v⟩ := middle j F G sm m sn n
      refine ⟨Q,s,u.trans mb Subset.rfl,?_⟩
      intro k eq
      have e : j = k := Fin.ext (congrArg (fun i : Fin (d+2) => i.val) eq)
      rw [← e]
      exact v.trans mt Subset.rfl
    obtain ⟨r,_,s⟩ := D.regular _ (Or.inr ⟨i,rfl⟩)
    obtain ⟨Q,g,u⟩ := from_base da r s base
    exact ⟨Q,g,u,fun j eq => (hi (eq ▸ j.isLt)).elim⟩
  choose R mesh low up using pieces
  refine ⟨B,R,b,mesh,first,fun i => up _ i rfl,?_⟩
  intro i
  rw [← D.face]
  apply (low i).symm
  · change _ ⊆ range (R i).j
    rw [(mesh i).1]
    exact fun x hx => ⟨(⟨x,hx⟩,0),(D.after i).zero _⟩
  · rw [D.face]
    exact trace_high_subset (h i)

theorem finite_slabs (da : Describes (tests A) A)
    (D : Schedule A L U S c) (T : Fin (d+2) → Piece X)
    (h : ∀ i, TraceMesh A S (D.trace i) (T i))
    (fin : ∀ i : Fin (d+1), (D.after i.castSucc).top.Finite) :
    ∃ (B : Piece X) (R : Fin (d+2) → Piece X),
      StripMesh A S D.initial B ∧
      (∀ i, StripMesh A S (D.after i) (R i)) ∧
      CutMatch B (T 0) D.initial.top ∧
      (∀ i : Fin (d+1), CutMatch (R i.castSucc) (T i.succ) (D.after i.castSucc).top) ∧
      ∀ i, CutMatch (T i) (R i) (D.trace i).high := by
  apply schedule_of_interpolation da D T h
  intro i
  obtain ⟨reg,_,side⟩ := D.regular _ (Or.inr ⟨i.castSucc,rfl⟩)
  exact finite_ends da reg side (fin i)

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Filter Topology Structures Refinement Comparison PolyMetric Interpolation Classical
open scoped ContDiff unitInterval
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {E G F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [T2Space X]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [FiniteDimensional ℝ F]
  {A : Set (Patch X F)} {a : Patch X F} {B : Set X} {l : F →L[ℝ] ℝ} {V Q : Set F}
  {K L : Mesh E} {J : Mesh G} {f : E → X} {g : G → X} {P : Set E} {R : Set G}
  {j : E → G} {ε : ℝ}

lemma scale_small {u : E → F} (sm : Small P u ε) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Small P (t • u) ε := by
  intro x hx
  obtain ⟨v,p,c,e,b⟩ := sm x hx
  have h : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2
  refine ⟨?_,t • p,c.mono (fun y hy => contDiffAt_const.smul hy),
    e.mono (fun y hy => congrArg (t • ·) hy),?_⟩
  · rw [Pi.smul_apply,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt v
  rw [fderiv_const_smul_field,Pi.smul_apply,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt b

/-- Keep the endpoint chosen by shared interpolation but run a straight
chart segment to it. The displacement is small enough for that entire
segment to stay in the open chart window. -/
lemma linear_motion (hA : ChartFamily A) (ha : a ∈ A) (w : Window a B l V Q)
    {U D : Set E} (dom : ∀ x ∈ space K, x ∈ U ↔ f x ∈ a.dom)
    (data : LocalData K (a.coord ∘ f) U (space K ∩ f ⁻¹' region a Q) D V l) :
    ∃ S : Set E, IsCompact S ∧ S ⊆ space K ∩ f ⁻¹' a.dom ∧
      ∀ ε : ℝ, 0 < ε → ∃ L u, Motion K L f a l Q S (fun t : ℝ => t • u) ε := by
  obtain ⟨S,hc,sd,build⟩ := shared hA ha w dom data
  have su : S ⊆ space K ∩ U := fun x hx =>
    ⟨(sd hx).1,(dom x (sd hx).1).mpr (sd hx).2⟩
  obtain ⟨r,hr,near⟩ := (hc.image_of_continuousOn (data.cont.mono su)).exists_thickening_subset_open
    w.opened (image_subset_iff.mpr fun _ hx => data.into (su hx))
  refine ⟨S,hc,sd,?_⟩
  intro ε he
  obtain ⟨L,v,H⟩ := build _ (lt_min hr he)
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  let u := v 1
  let p := fun t : ℝ => t • u
  have small (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (s) (hs : s ∈ L.faces) :=
    scale_small (H.sm 1 one s hs) ht
  have inside (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ S) :
      update a f p t x ∈ a.dom ∧ a.coord (update a f p t x) = a.coord (f x) + p t x ∧
      (l (a.coord (update a f p t x)) = 0 ↔ l (a.coord (f x)) = 0) := by
    obtain ⟨s,hs,hsx⟩ := mem_iUnion₂.mp (show x ∈ space L by rw [H.sub.1]; exact (sd hx).1)
    have vv : a.coord (f x) + p t x ∈ V := by
      apply near
      apply Metric.mem_thickening_iff.mpr
      refine ⟨a.coord (f x),mem_image_of_mem _ hx,?_⟩
      rw [dist_eq_norm,add_sub_cancel_left]
      exact ((small t ht s hs x hsx).1).trans_le (min_le_left _ _)
    let b := fun x => a.coord (update a f v 1 x)
    obtain ⟨hd,eq⟩ := (H.change 1 one).2 x hx
    have bd : 0 ≤ l (b x) := by
      have z := mem_image_of_mem a.coord hd
      rw [w.image] at z
      exact z.2
    have height := move_height (f := a.coord ∘ f) (p := b) (χ := fun _ => 1)
      (height := l) (B := D) (x := x) ht one
      ⟨data.positive x (su hx),data.boundary x (su hx)⟩
      ⟨bd,(H.strata 1 one x hx).trans (data.boundary x (su hx))⟩
    have e : move (a.coord ∘ f) b (fun _ => 1) t x = p t x := by
      simp [move,b,eq,p,u]
    rw [e,Function.comp_apply] at height
    have mem : ∃ y ∈ a.dom, a.coord y = a.coord (f x) + p t x := by
      change _ ∈ a.coord '' a.dom
      rw [w.image]
      exact ⟨vv,height.1⟩
    simp only [update,ite_eq_left (show f x ∈ a.dom from (sd hx).2),dite_eq_left mem]
    exact ⟨mem.choose_spec.1,mem.choose_spec.2,by rw [mem.choose_spec.2,height.2]; exact
      (data.boundary x (su hx)).symm⟩
  refine ⟨L,u,H.sub,by simp,?_,?_,?_,fun t ht x hx => (inside t ht x hx).2.2,?_⟩
  · exact continuous_fst.continuousOn.smul (H.cont.comp
      (continuousOn_const.prodMk continuous_snd.continuousOn) (fun _ hz => ⟨one,hz.2⟩))
  · intro t ht s hs x hx
    obtain ⟨z,k,c,e,b⟩ := small t ht s hs x hx
    exact ⟨z.trans_le (min_le_right _ _),k,c,e,b.trans_le (min_le_right _ _)⟩
  · intro t ht
    refine ⟨?_,fun x hx => ⟨(inside t ht x hx).1,(inside t ht x hx).2.1⟩⟩
    intro x hx
    obtain ⟨z,eq⟩ := (H.change 1 one).1 x hx
    have zero : p t x = 0 := by simp [p,u,z]
    refine ⟨zero,?_⟩
    change update a f p t x = _
    unfold update at eq ⊢
    rwa [zero,← z]
  · have e : update a f p 1 = update a f v 1 := by
      funext x
      simp [update,p,u]
    change Piecewise (tiles K (update a f p 1) a Q) (a.coord ∘ update a f p 1)
    rw [e]
    exact H.pl

def Chord (P : Set E) (a : Patch X F) (f : E → X) (H : ℝ → E → X) :=
  ∃ D : Set E, IsCompact D ∧ D ⊆ P ∩ f ⁻¹' a.dom ∧
    ∃ u : E → F, ∀ t ∈ Icc (0:ℝ) 1, Changed P D a f (H t) (t • u)

lemma chord_pull {M N : Mesh G} {m : G → X} {S : Set G} {u : G → F}
    (motion : Motion M N m a l Q S (fun t : ℝ => t • u) ε)
    (hc : IsCompact S) (sd : S ⊆ space M ∩ m ⁻¹' a.dom)
    {e : E → G} (ce : ContinuousOn e (space K)) (maps : MapsTo e (space K) (space M))
    (agree : EqOn (m ∘ e) f (space K)) :
    Chord (space K) a f (fun t => update a m (fun r : ℝ => r • u) t ∘ e) := by
  refine ⟨space K ∩ e ⁻¹' S,(poly_space K).compact.of_isClosed_subset
    (ce.preimage_isClosed_of_isClosed (poly_space K).compact.isClosed hc.isClosed) inter_subset_left,
    fun x hx => ⟨hx.1,?_⟩,u ∘ e,?_⟩
  · change f x ∈ a.dom
    rw [← agree hx.1]
    exact (sd hx.2).2
  intro t ht
  constructor
  · intro x hx
    obtain ⟨v,z⟩ := (motion.change t ht).1 _ ⟨maps hx.1,fun h => hx.2 ⟨hx.1,h⟩⟩
    exact ⟨v,z.trans (agree hx.1)⟩
  intro x hx
  rw [← agree hx.1]
  exact (motion.change t ht).2 _ hx.2

/-- A comparison step with an explicit chart chord on each side, so
the time parameter is available in smooth extensions on prisms. -/
lemma advance (hA : ChartFamily A) (ha : a ∈ A) (w : Window a B l V Q)
    (hf : Admissible A K f) (hg : Admissible A J g)
    (sf : SurjOn f (space K) univ) (sg : SurjOn g (space J) univ)
    (bf : Poly (space K ∩ f ⁻¹' B)) (bg : Poly (space J ∩ g ⁻¹' B))
    (p : P ⊆ space K) (r : R ⊆ space J) (old : Joined P R f g j) (he : 0 < ε) :
    ∃ L N H I' k, Step A a B Q K L f H ε ∧ Step A a B Q J N g I' ε ∧
      Chord (space K) a f H ∧ Chord (space J) a g I' ∧
      Joined (P ∪ tiles K (H 1) a Q) (R ∪ tiles J (I' 1) a Q) (H 1) (I' 1) k := by
  obtain ⟨K₀,J₀,e,i,sk,sj,left,right,matchOn,coherent⟩ := glue_lifts bf bg p r old
  have f₀ := admissible_sub hf sk
  have g₀ := admissible_sub hg sj
  obtain ⟨M,m,U,D,cover,ef,ig,dom,data⟩ := glue_chart hA ha w f₀ g₀ left right coherent
  obtain ⟨S,hc,sd,make⟩ := linear_motion hA ha w dom data
  have ei : MapsTo e (space K₀) (space M) := by
    rw [cover]; exact fun _ hx => .inl (mem_image_of_mem e hx)
  have ii : MapsTo i (space J₀) (space M) := by
    rw [cover]; exact fun _ hx => .inr (mem_image_of_mem i hx)
  obtain ⟨d,hd,leftStep⟩ := side_step hA ha w f₀ (sk.1.symm ▸ sf) left ei ef hc sd he
  obtain ⟨b,hb,rightStep⟩ := side_step hA ha w g₀ (sj.1.symm ▸ sg) right ii ig hc sd he
  obtain ⟨W,u,hu⟩ := make _ (lt_min hd hb)
  have c := chord_pull hu hc sd (AffinePieces.continuous left.aff) ei ef
  have c' := chord_pull hu hc sd (AffinePieces.continuous right.aff) ii ig
  rw [sk.1] at c
  rw [sj.1] at c'
  obtain ⟨_,hL⟩ := leftStep W _ _ (min_le_left _ _) hu
  obtain ⟨_,hN⟩ := rightStep W _ _ (min_le_right _ _) hu
  obtain ⟨L,N,k,s,t,_,joined,_⟩ := finish hA ha p r old.1 old.2.1
    (step_pre sk hL) (step_pre sj hN)
    (fun _ hx => congrArg (update a m (fun t : ℝ => t • u) 1) (matchOn hx))
  exact ⟨L,N,_,_,k,s,t,c,c',joined⟩

inductive Sweep (A : Set (Patch X F)) (B : Set X) :
    Mesh E → (E → X) → (E → X) → Prop where
  | stop {K : Mesh E} {f : E → X} (adm : Admissible A K f) (onto : SurjOn f (space K) univ) : Sweep A B K f f
  | cons {K L : Mesh E} {f u : E → X} {H : ℝ → E → X} {a : Patch X F} {Q : Set F} {δ : ℝ} (ha : a ∈ A) (st : Step A a B Q K L f H δ)
      (ch : Chord (space K) a f H) (rest : Sweep A B L (H 1) u) : Sweep A B K f u

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Structures Refinement Comparison PolyMetric Metric
set_option maxHeartbeats 1300000
variable {E G F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MetricSpace X] [CompactSpace X]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [FiniteDimensional ℝ F]
  {A : Set (Patch X F)} {B : Set X} {K : Mesh E} {J : Mesh G} {f : E → X}
  {g : G → X} {P : Set E} {R : Set G} {j : E → G}

lemma compare_sweeps (hA : ChartFamily A) (T : Finset (Work A B ∅))
    (hf : Admissible A K f) (hg : Admissible A J g)
    (sf : SurjOn f (space K) univ) (sg : SurjOn g (space J) univ)
    (bf : Poly (space K ∩ f ⁻¹' B)) (bg : Poly (space J ∩ g ⁻¹' B))
    (p : P ⊆ space K) (r : R ⊆ space J) (old : Joined P R f g j)
    (cov : (⋃ w ∈ T, w.core)ᶜ ⊆ interior (f '' P)) :
    ∃ u v k, Sweep A B K f u ∧ Sweep A B J g v ∧ Joined (space K) (space J) u v k := by
  classical
  induction T using Finset.induction_on generalizing K J f g P R j with
  | empty =>
    have all (x : X) : x ∈ f '' P := interior_subset (cov (by simp))
    have eqP : space K = P := by
      refine Subset.antisymm (fun x hx => ?_) p
      obtain ⟨z,hz,e⟩ := all (f x)
      exact inj hf.1 (p hz) hx e ▸ hz
    have eqR : space J = R := by
      refine Subset.antisymm (fun y hy => ?_) r
      obtain ⟨x,hx,e⟩ := all (g y)
      have t := old.2.1.mapsTo hx
      exact inj hg.1 (r t) hy ((old.2.2 hx).symm.trans e) ▸ t
    exact ⟨f,g,j,.stop hf sf,.stop hg sg,by rwa [eqP,eqR]⟩
  | @insert w T _ ih =>
    let D := (⋃ b ∈ insert w T, b.core)ᶜ
    have cd : IsCompact D := (isOpen_biUnion (fun _ _ => isOpen_interior)).isClosed_compl.isCompact
    obtain ⟨ρ,hρ,room⟩ := cd.exists_thickening_subset_open isOpen_interior cov
    obtain ⟨δ,hδ,ctrl⟩ := w.control _ (half_pos hρ)
    obtain ⟨L,N,H,I',k,s,t,ch,ch',joined⟩ :=
      advance hA w.mem w.win hf hg sf sg bf bg p r old hδ
    have one := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
    obtain ⟨af,sf',_⟩ := s.slices 1 one
    obtain ⟨ag,sg',_⟩ := t.slices 1 one
    have next : (⋃ b ∈ T, b.core)ᶜ ⊆ interior (H 1 '' (P ∪ tiles K (H 1) w.chart w.box)) := by
      intro y hy
      by_cases hw : y ∈ w.core
      · refine interior_mono ?_ hw
        intro z hz
        obtain ⟨x,hx,rfl⟩ := sf' (mem_univ z)
        exact ⟨x,.inr ⟨hx,hz⟩,rfl⟩
      have dy : y ∈ D := by simpa [D,hw] using hy
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [ball_mem_nhds y (half_pos hρ)] with z hz
      obtain ⟨x,hx,rfl⟩ := sf' (mem_univ z)
      have close := (step_route s w.safe (half_pos hρ) ctrl).2 x hx
      have near : f x ∈ thickening ρ D := mem_thickening_iff.mpr
        ⟨y,dy,(dist_triangle _ (H 1 x) _).trans_lt
          ((add_lt_add close (mem_ball.mp hz)).trans_eq (add_halves ρ))⟩
      obtain ⟨b,hb,e⟩ := interior_subset (room near)
      exact ⟨x,.inl (inj hf.1 (p hb) hx e ▸ hb),rfl⟩
    obtain ⟨u,v,i,left,right,endEq⟩ := ih af ag (by rwa [s.sub.1]) (by rwa [t.sub.1])
      (next_boundary s) (next_boundary t)
      (by rw [s.sub.1]; exact union_subset p inter_subset_left)
      (by rw [t.sub.1]; exact union_subset r inter_subset_left) joined next
    rw [s.sub.1,t.sub.1] at endEq
    exact ⟨u,v,i,.cons w.mem s ch left,.cons w.mem t ch' right,endEq⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Filter Structures Refinement Comparison PolyMetric
open scoped ContDiff unitInterval
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {E G F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [T2Space X]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [FiniteDimensional ℝ F]
  {A : Set (Patch X F)} {a : Patch X F} {B : Set X} {Q : Set F}
  {K L : Mesh E} {f u : E → X} {H : ℝ → E → X} {ε : ℝ}

lemma chord_smooth (hA : ChartFamily A) (ha : a ∈ A)
    (st : Step A a B Q K L f H ε) (ch : Chord (space K) a f H)
    {s} (hs : s ∈ L.faces) {x} (hx : x ∈ hull s)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {b} (hb : b ∈ A) (hd : H t x ∈ b.dom) :
    ∃ g, ExtensionAt (hull s ×ˢ Icc (0:ℝ) 1)
      (fun z : E × ℝ => b.coord (H z.2 z.1)) (x,t) g := by
  obtain ⟨D,hc,sd,v,h⟩ := ch
  have zero : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have sub : hull s ⊆ space K := by rw [← st.sub.1]; exact in_space hs
  let P := hull s ×ˢ Icc (0:ℝ) 1
  have fst : Tendsto Prod.fst (𝓝[P] (x,t)) (𝓝[hull s] x) :=
    continuousAt_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hz => hz.1)
  by_cases xd : x ∈ D
  · have dom (r) (hr : r ∈ Icc (0:ℝ) 1) := ((h r hr).2 x xd).1
    obtain ⟨g₀,⟨c₀,e₀⟩,_⟩ :=
      ((st.slices 0 zero).1.2 a ha).2 s hs x hx (dom 0 zero)
    obtain ⟨g₁,⟨c₁,e₁⟩,_⟩ :=
      ((st.slices 1 one).1.2 a ha).2 s hs x hx (dom 1 one)
    let g := fun z : E × ℝ => g₀ z.1 + z.2 • (g₁ z.1 - g₀ z.1)
    have smooth : ∀ᶠ z in 𝓝 (x,t), ContDiffAt ℝ ∞ g z := by
      filter_upwards [continuousAt_fst.eventually c₀,continuousAt_fst.eventually c₁] with z z₀ z₁
      have d₀ := z₀.comp z (contDiffAt_fst (𝕜 := ℝ))
      have d₁ := z₁.comp z (contDiffAt_fst (𝕜 := ℝ))
      exact d₀.add (contDiffAt_snd.smul (d₁.sub d₀))
    have agree : ∀ᶠ z in 𝓝[P] (x,t), a.coord (H z.2 z.1) = g z := by
      filter_upwards [self_mem_nhdsWithin,fst.eventually e₀,fst.eventually e₁] with z hz z₀ z₁
      have eq (r) (hr : r ∈ Icc (0:ℝ) 1) :
          a.coord (H r z.1) = a.coord (f z.1) + r • v z.1 := by
        by_cases d : z.1 ∈ D
        · exact ((h r hr).2 _ d).2
        obtain ⟨e,i⟩ := (h r hr).1 _ ⟨sub hz.1,d⟩
        change r • v z.1 = 0 at e
        rw [i,e,add_zero]
      simp only [g,← z₀,← z₁,Function.comp_apply,eq _ hz.2,eq 0 zero,eq 1 one,
        zero_smul,one_smul,add_zero,add_sub_cancel_left]
    obtain ⟨k,ck,_,ek⟩ := hA.2.2 a ha b hb _ ⟨dom t ht,hd⟩
    have ct : ContinuousOn (fun z : E × ℝ => H z.2 z.1) P :=
      st.cont.comp continuous_swap.continuousOn (fun _ hz => ⟨hz.2,sub hz.1⟩)
    have eq := agree.self_of_nhdsWithin (show (x,t) ∈ P from ⟨hx,ht⟩)
    rw [eq] at ck
    refine ⟨k ∘ g,?_,?_⟩
    · filter_upwards [smooth,smooth.self_of_nhds.continuousAt.eventually ck] with z dz dk
      exact dk.comp z dz
    filter_upwards [agree,(ct (x,t) ⟨hx,ht⟩).tendsto.eventually ek] with z e e'
    exact e'.trans (congrArg k e)
  · have e (r) (hr : r ∈ Icc (0:ℝ) 1) := ((h r hr).1 x ⟨sub hx,xd⟩).2
    obtain ⟨g,⟨cg,eg⟩,_⟩ := ((st.slices 0 zero).1.2 b hb).2 s hs x hx
      (by rwa [e 0 zero,← e t ht])
    refine ⟨g ∘ Prod.fst,?_,?_⟩
    · filter_upwards [continuousAt_fst.eventually cg] with z hz
      exact hz.comp z contDiffAt_fst
    filter_upwards [self_mem_nhdsWithin,fst.eventually eg,
      fst.eventually (eventually_nhdsWithin_of_eventually_nhds
        (hc.isClosed.isOpen_compl.eventually_mem xd))] with z hz eq out
    exact (congrArg b.coord (((h z.2 hz.2).1 z.1 ⟨sub hz.1,out⟩).2.trans
      ((h 0 zero).1 z.1 ⟨sub hz.1,out⟩).2.symm)).trans eq

/-- Agreement on a convex set determines the differential on its direction
space even at boundary points. -/
lemma deriv_agree {P : Set E} (cv : Convex ℝ P) {x : E} (hx : x ∈ P)
    {g k : E → F} (dg : DifferentiableAt ℝ g x) (dk : DifferentiableAt ℝ k x)
    (e : g =ᶠ[𝓝[P] x] k) :
    EqOn (fderiv ℝ g x) (fderiv ℝ k x) (directions P) := by
  have cone := dg.hasFDerivAt.hasFDerivWithinAt.unique_on
    (dk.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq e (e.eq_of_nhdsWithin hx))
  have sub : directions P ≤ LinearMap.eqLocus (fderiv ℝ g x).toLinearMap
      (fderiv ℝ k x).toLinearMap := by
    rw [directions,direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ hx,Submodule.span_le]
    rintro _ ⟨y,hy,rfl⟩
    exact cone (mem_tangentConeAt_of_segment_subset (cv.segment_subset hx hy))
  exact fun _ hv => sub hv

lemma prism_rank {P : Set E} (cv : Convex ℝ P) {x : E} {t : ℝ} (hx : x ∈ P)
    {g : E × ℝ → F} (dg : DifferentiableAt ℝ g (x,t))
    (reg : RegularAt P (fun y => g (y,t)) x) :
    InjOn (fderiv ℝ (fun z : E × ℝ => (g z,z.2)) (x,t))
      {v | v.1 ∈ directions P} := by
  let i := fun y : E => (y,t)
  have di : DifferentiableAt ℝ i x := differentiableAt_id.prodMk (differentiableAt_const t)
  have eq (v) : fderiv ℝ i x v = (v,0) := by
    simp [i,DifferentiableAt.fderiv_prodMk]
  obtain ⟨k,⟨ck,ek⟩,ik⟩ := reg
  have same := deriv_agree cv hx (dg.comp x di)
    (ck.self_of_nhds.differentiableAt (by simp)) ek
  rw [fderiv_comp x dg di] at same
  rw [dg.fderiv_prodMk differentiableAt_snd]
  rintro ⟨v,r⟩ hv ⟨w,s⟩ hw h
  have rs : r = s := by simpa [fderiv_snd] using congrArg Prod.snd h
  subst s
  have vw : fderiv ℝ g (x,t) (v,r) = fderiv ℝ g (x,t) (w,r) := congrArg Prod.fst h
  have a := same (show v ∈ directions P from hv)
  have b := same (show w ∈ directions P from hw)
  refine Prod.ext (ik hv hw ?_) rfl
  change fderiv ℝ k x v = fderiv ℝ k x w
  rw [← a,← b,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,eq,eq]
  apply add_right_cancel (b := fderiv ℝ g (x,t) (0,r))
  rw [← map_add,← map_add]
  simpa [i] using vw

/-- Smoothness and rank on a closed prism, including at times zero and one. -/
def PanelRegular (A : Set (Patch X F)) (P : Set E) (H : ℝ → E → X) :=
  ∀ b ∈ A, ∀ x ∈ P, ∀ t ∈ Icc (0:ℝ) 1, H t x ∈ b.dom →
    ∃ g, ExtensionAt (P ×ˢ Icc (0:ℝ) 1)
      (fun z : E × ℝ => (b.coord (H z.2 z.1),z.2)) (x,t) g ∧
      InjOn (fderiv ℝ g (x,t)) {v | v.1 ∈ directions P}

lemma chord_regular (hA : ChartFamily A) (ha : a ∈ A)
    (st : Step A a B Q K L f H ε) (ch : Chord (space K) a f H)
    {s} (hs : s ∈ L.faces) : PanelRegular A (hull s) H := by
  intro b hb x hx t ht hd
  obtain ⟨g,cg,eg⟩ := chord_smooth hA ha st ch hs hx ht hb hd
  refine ⟨fun z => (g z,z.2),⟨cg.mono (fun _ dz => dz.prodMk contDiffAt_snd),
    eg.mono (fun _ eq => Prod.ext eq rfl)⟩,?_⟩
  have r : RegularAt (hull s) (b.coord ∘ H t) x :=
    ((st.slices t ht).1.2 b hb).2 s hs x hx hd
  apply prism_rank (convex_convexHull ℝ _) hx (cg.self_of_nhds.differentiableAt (by simp))
  apply r.restrict Subset.rfl
  have i : Tendsto (fun y => (y,t)) (𝓝[hull s] x) (𝓝[hull s ×ˢ Icc (0:ℝ) 1] (x,t)) :=
    (continuousAt_id.prodMk continuousAt_const).continuousWithinAt.tendsto_nhdsWithin
      (fun _ hy => ⟨hy,ht⟩)
  exact i.eventually eg.symm

open Admissibility Classical
open private near_bary from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMeshGluing

lemma tangent_into {V : Type} {s : Finset V} (ne : s.Nonempty)
    {P : Set E} (a : (↥s → ℝ) →ᴬ[ℝ] E)
    (maps : MapsTo a (coords s '' faceSet s) P)
    (inj : InjOn a (coords s '' faceSet s)) :
    MapsTo a.contLinear {v | ∑ i, v i = 0} (directions P) ∧
      InjOn a.contLinear {v | ∑ i, v i = 0} := by
  obtain ⟨x,hx,pos⟩ := bary ne
  have line (v : ↥s → ℝ) (r : ℝ) :
      a (r • v + coords s x) = r • a.contLinear v + a (coords s x) := by
    simpa only [vadd_eq_add,map_smul] using a.map_vadd (coords s x) (r • v)
  constructor
  · intro v hv
    obtain ⟨r,hr,h⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
      ((near_bary hx pos hv).filter_mono nhdsWithin_le_nhds)).exists
    have d : a (r • v + coords s x) - a (coords s x) ∈ directions P :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (maps h))
        (subset_affineSpan ℝ _ (maps (mem_image_of_mem _ hx)))
    rw [line,add_sub_cancel_right] at d
    exact (directions P).smul_mem_iff (ne_of_gt hr) |>.mp d
  intro v hv w hw e
  obtain ⟨r,hr,hv',hw'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    (((near_bary hx pos hv).and (near_bary hx pos hw)).filter_mono nhdsWithin_le_nhds)).exists
  exact smul_right_injective _ (ne_of_gt hr) (add_right_cancel
    (inj hv' hw' (by rw [line,line,e])))

lemma fst_direction {P : Set E} {D : Set ℝ} {v : E × ℝ}
    (h : v ∈ directions (P ×ˢ D)) : v.1 ∈ directions P := by
  have sub : directions (P ×ˢ D) ≤ (directions P).comap (LinearMap.fst ℝ E ℝ) := by
    rw [directions,direction_affineSpan,vectorSpan_def,Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (show x.1 ∈ P from hx.1))
      (subset_affineSpan ℝ _ (show y.1 ∈ P from hy.1))
  exact sub h

def FaceRegular (A : Set (Patch X F)) {V : Type} (s : Finset V)
    (h : (↥s → ℝ) → X × ℝ) :=
  ∀ b ∈ A, ∀ x ∈ coords s '' faceSet s, (h x).1 ∈ b.dom →
    ∃ g, ExtensionAt (coords s '' faceSet s) (fun y => (b.coord (h y).1,(h y).2)) x g ∧
      InjOn (fderiv ℝ g x) {v | ∑ i, v i = 0}

def Cell (A : Set (Patch X F)) (P : Set E) (h : E → X × ℝ) :=
  ∀ {V : Type} (s : Finset V) (a : (↥s → ℝ) →ᵃ[ℝ] E),
    MapsTo a (coords s '' faceSet s) P → InjOn a (coords s '' faceSet s) →
      FaceRegular A s (h ∘ a)

lemma panel_cell {P : Set E} (r : PanelRegular A P H) :
    Cell A (P ×ˢ Icc (0:ℝ) 1) (fun z => (H z.2 z.1,z.2)) := by
  intro V s a maps inj b hb x hx hd
  have ne : s.Nonempty := by
    obtain ⟨y,hy,_⟩ := hx
    by_contra h
    simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hy.2.2
  let c : (↥s → ℝ) →ᴬ[ℝ] E × ℝ := ⟨a,a.continuous_of_finiteDimensional⟩
  obtain ⟨g,⟨cg,eg⟩,ig⟩ := r b hb _ (maps hx).1 _ (maps hx).2 hd
  obtain ⟨sub,hi⟩ := tangent_into ne c maps inj
  change ∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ g z at cg
  refine ⟨g ∘ c,⟨?_,?_⟩,?_⟩
  · filter_upwards [c.continuous.continuousAt.eventually cg] with y hy
    exact hy.comp y c.contDiff.contDiffAt
  · exact (c.continuous.continuousWithinAt.tendsto_nhdsWithin maps).eventually eg
  rw [fderiv_comp x (cg.self_of_nhds.differentiableAt (by simp)) c.differentiableAt,c.fderiv]
  exact fun _ hv _ hw e => hi hv hw (ig (fst_direction (sub hv)) (fst_direction (sub hw)) e)

def Tiled (A : Set (Patch X F)) (P : Set E) (h : E → X × ℝ) :=
  ∃ D : Set (Set E), D.Finite ∧ ⋃₀ D = P ∧ ∀ S ∈ D, Poly S ∧ Cell A S h

variable {P : Set E} {W : Set G} {h : E → X × ℝ} {k : G → X × ℝ}

lemma FaceRegular.retime {V : Type} {s : Finset V} {p q : (↥s → ℝ) → X × ℝ}
    (hp : FaceRegular A s p) (a : ℝ →ᵃ[ℝ] ℝ) (inj : Function.Injective a)
    (eq : EqOn q (fun z => ((p z).1,a (p z).2)) (coords s '' faceSet s)) :
    FaceRegular A s q := by
  intro b hb x hx hd
  rw [eq hx] at hd
  obtain ⟨g,⟨cg,eg⟩,ig⟩ := hp b hb x hx hd
  let f : F × ℝ →ᵃ[ℝ] F × ℝ :=
    (LinearMap.fst ℝ F ℝ).toAffineMap.prod (a.comp (LinearMap.snd ℝ F ℝ).toAffineMap)
  let d : F × ℝ →ᴬ[ℝ] F × ℝ := ⟨f,f.continuous_of_finiteDimensional⟩
  have di : Function.Injective d.linear := f.linear_injective_iff.mpr
    (by intro x y e; obtain ⟨p,q⟩ := Prod.mk.inj (show (x.1,a x.2) = (y.1,a y.2) from e); exact Prod.ext p (inj q))
  refine ⟨d ∘ g,⟨cg.mono (fun y cy => d.contDiff.contDiffAt.comp y cy),?_⟩,?_⟩
  · filter_upwards [self_mem_nhdsWithin,eg] with y hy ey
    rw [eq hy]
    exact congrArg d ey
  rw [fderiv_comp x d.differentiableAt (cg.self_of_nhds.differentiableAt (by simp)),d.fderiv]
  exact fun _ hv _ hw e => ig hv hw (di e)

lemma Tiled.pull (hk : Tiled A W k) {j : E → G} (pl : Piecewise P j)
    (maps : MapsTo j P W) (inj : InjOn j P)
    (a : ℝ →ᵃ[ℝ] ℝ) (ai : Function.Injective a)
    (eq : EqOn h (fun z => ((k (j z)).1,a (k (j z)).2)) P) : Tiled A P h := by
  obtain ⟨D,fin,rfl,reg⟩ := hk
  obtain ⟨T,ft,union,aff⟩ := pl
  let cut := fun v : Finset E × Set G => hull v.1 ∩ j ⁻¹' v.2
  have sub (s) (hs : s ∈ T) : hull s ⊆ P :=
    fun _ hx => union.subset (mem_iUnion₂.mpr ⟨s,hs,hx⟩)
  refine ⟨cut '' (T ×ˢ D),(ft.prod fin).image _,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨_,⟨⟨s,u⟩,⟨hs,_⟩,rfl⟩,hx⟩
      exact sub s hs hx.1
    intro hx
    obtain ⟨s,hs,m⟩ := mem_iUnion₂.mp (union.symm.subset hx)
    obtain ⟨u,hu,n⟩ := maps hx
    exact ⟨_,⟨(s,u),⟨hs,hu⟩,rfl⟩,m,n⟩
  rintro _ ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
  obtain ⟨b,hb⟩ := aff s hs
  have pl : Piecewise (hull s) j :=
    ⟨{s},finite_singleton _,by rw [biUnion_singleton],by rintro _ rfl; exact ⟨b,hb⟩⟩
  refine ⟨inverseImage E G _ _ _ pl (reg u hu).1,?_⟩
  intro V t c mc ic
  have iden : EqOn (b.comp c) (j ∘ c) (coords t '' faceSet t) :=
    fun _ hy => (hb (mc hy).1).symm
  have mi : MapsTo (b.comp c) (coords t '' faceSet t) u := by
    intro x hx
    rw [iden hx]
    exact (mc hx).2
  have ii : InjOn (b.comp c) (coords t '' faceSet t) := by
    intro x hx y hy e
    rw [iden hx,iden hy] at e
    exact ic hx hy (inj (sub s hs (mc hx).1) (sub s hs (mc hy).1) e)
  apply ((reg u hu).2 t _ mi ii).retime a ai
  intro y hy
  simp only [Function.comp_apply,iden hy]
  exact eq (sub s hs (mc hy).1)

lemma Tiled.congr (r : Tiled A P h) {h' : E → X × ℝ} (eq : EqOn h' h P) :
    Tiled A P h' := by
  obtain ⟨D,fin,rfl,reg⟩ := r
  refine ⟨D,fin,rfl,fun S hs => ⟨(reg S hs).1,?_⟩⟩
  intro V s a ma ia
  exact ((reg S hs).2 s a ma ia).retime (AffineMap.id ℝ ℝ) Function.injective_id
    (fun _ hy => eq (mem_sUnion_of_mem (ma hy) hs))

lemma Tiled.union {U : Set E} (r : Tiled A P h) (s : Tiled A U h) :
    Tiled A (P ∪ U) h := by
  obtain ⟨D,fin,rfl,reg⟩ := r
  obtain ⟨C,fc,rfl,rc⟩ := s
  exact ⟨_,fin.union fc,sUnion_union _ _,fun S hs => hs.elim (reg S) (rc S)⟩

lemma prism_polytope (s : Finset E) {a b : ℝ} (ab : a ≤ b) :
    Refinement.Poly (hull s ×ˢ Icc a b) := by
  have fin := s.finite_toSet.prod ((finite_singleton b).insert a)
  have e : hull fin.toFinset = hull s ×ˢ Icc a b := by
    rw [hull,Finite.coe_toFinset,convexHull_prod,convexHull_pair,segment_eq_Icc ab]
    rfl
  rw [← e]
  exact poly_hull _

def timed (H : ℝ → E → X) (z : E × ℝ) := (H z.2 z.1,z.2)

lemma tiled_panels (reg : ∀ s ∈ K.faces, PanelRegular A (hull s) H) :
    Tiled A (space K ×ˢ Icc (0:ℝ) 1) (timed H) := by
  let W := fun s : Finset E => hull s ×ˢ Icc (0:ℝ) 1
  refine ⟨W '' K.faces,K.fin.image _,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨_,⟨s,hs,rfl⟩,hz⟩
      exact ⟨in_space hs hz.1,hz.2⟩
    intro hz
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hz.1
    exact ⟨_,⟨s,hs,rfl⟩,hx,hz.2⟩
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨prism_polytope s zero_le_one,panel_cell (reg s hs)⟩

structure Run (A : Set (Patch X F)) (B : Set X) (P : Set E) (f u : E → X)
    (H : ℝ → E → X) (l r : ℝ) : Prop where
  cont : ContinuousOn (fun z : E × ℝ => H z.2 z.1) (P ×ˢ Icc l r)
  start : EqOn (H l) f P
  finish : EqOn (H r) u P
  bij : ∀ t ∈ Icc l r, BijOn (H t) P univ
  side : ∀ t ∈ Icc l r, ∀ x ∈ P, H t x ∈ B ↔ f x ∈ B
  tiles : Tiled A (P ×ˢ Icc l r) (timed H)

variable {l r m : ℝ} {v : E → X} {J : ℝ → E → X}

lemma prism_pl {j : E → G} (pl : Piecewise P j) (a : ℝ →ᵃ[ℝ] ℝ) (lr : l ≤ r) :
    Piecewise (P ×ˢ Icc l r) (fun z => (j z.1,a z.2)) := by
  obtain ⟨T,fin,e,aff⟩ := pl
  let z := fun s : Finset E => (s.finite_toSet.prod ((finite_singleton r).insert l)).toFinset
  have hz (s) : hull (z s) = hull s ×ˢ Icc l r := by
    rw [hull,show (z s : Set (E × ℝ)) = _ from Finite.coe_toFinset _,
      convexHull_prod,convexHull_pair,segment_eq_Icc lr]
    rfl
  refine ⟨z '' T,fin.image _,?_,?_⟩
  · rw [biUnion_image]
    simp only [hz,← e,iUnion_prod_const]
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨b,hb⟩ := aff s hs
  rw [hz]
  exact ⟨(b.comp (LinearMap.fst ℝ E ℝ).toAffineMap).prod (a.comp
    (LinearMap.snd ℝ E ℝ).toAffineMap),fun _ hx => Prod.ext (hb hx.1) rfl⟩

lemma Run.changeTime (run : Run A B P f u H 0 1) (pp : Refinement.Poly P)
    (lr : l ≤ r) (a b : ℝ →ᵃ[ℝ] ℝ) (ai : Function.Injective a)
    (bi : Function.Injective b) (ba : Function.LeftInverse b a)
    (into : MapsTo a (Icc l r) (Icc 0 1)) (al : a l = 0) (ar : a r = 1) :
    Run A B P f u (H ∘ a) l r := by
  have idp : Piecewise P (id : E → E) := by
    obtain ⟨T,fin,e⟩ := pp
    exact ⟨T,fin,e,fun _ _ => ⟨AffineMap.id ℝ E,fun _ _ => rfl⟩⟩
  refine ⟨run.cont.comp (continuous_fst.prodMk
    (a.continuous_of_finiteDimensional.comp continuous_snd)).continuousOn
      (fun _ hz => ⟨hz.1,into hz.2⟩),by simpa [al] using run.start,
    by simpa [ar] using run.finish,fun _ ht => run.bij _ (into ht),
    fun _ ht => run.side _ (into ht),?_⟩
  apply run.tiles.pull (prism_pl idp a lr) (fun _ hz => ⟨hz.1,into hz.2⟩)
    (fun _ _ _ _ e => Prod.ext (Prod.mk.inj e).1 (ai (Prod.mk.inj e).2)) b bi
  exact fun z _ => Prod.ext rfl (ba z.2).symm

lemma Run.join (s : Run A B P f u H l m) (t : Run A B P u v J m r)
    (pp : Refinement.Poly P) (lm : l ≤ m) (mr : m ≤ r) :
    ∃ G, Run A B P f v G l r := by
  let G := fun y => if y ≤ m then H y else J y
  have left (y) (hy : y ∈ Icc l m) : G y = H y := ite_eq_left hy.2
  have right (y) (hy : y ∈ Icc m r) : EqOn (G y) (J y) P := by
    rcases hy.1.eq_or_lt with e|e
    · subst y
      rw [left _ ⟨lm,le_rfl⟩]
      exact s.finish.trans t.start.symm
    rw [show G y = J y from ite_eq_right e.not_ge]
    exact fun _ _ => rfl
  have e : P ×ˢ Icc l r = P ×ˢ Icc l m ∪ P ×ˢ Icc m r := by
    rw [← prod_union,Icc_union_Icc_eq_Icc lm mr]
  have e₁ : EqOn (timed G) (timed H) (P ×ˢ Icc l m) :=
    fun z hz => Prod.ext (congrFun (left _ hz.2) z.1) rfl
  have e₂ : EqOn (timed G) (timed J) (P ×ˢ Icc m r) :=
    fun z hz => Prod.ext (right _ hz.2 hz.1) rfl
  refine ⟨G,?_,by rw [left l ⟨le_rfl,lm⟩]; exact s.start,
    (right r ⟨mr,le_rfl⟩).trans t.finish,?_,?_,?_⟩
  · rw [e]
    exact (s.cont.congr (fun _ hz => congrArg Prod.fst (e₁ hz))).union_of_isClosed
      (t.cont.congr (fun _ hz => congrArg Prod.fst (e₂ hz))) (pp.compact.isClosed.prod isClosed_Icc)
      (pp.compact.isClosed.prod isClosed_Icc)
  · intro y hy
    rcases le_total y m with h|h
    · rw [left _ ⟨hy.1,h⟩]; exact s.bij _ ⟨hy.1,h⟩
    exact (t.bij y ⟨h,hy.2⟩).congr (right _ ⟨h,hy.2⟩).symm
  · intro y hy x hx
    rcases le_total y m with h|h
    · rw [left _ ⟨hy.1,h⟩]; exact s.side _ ⟨hy.1,h⟩ x hx
    rw [right _ ⟨h,hy.2⟩ hx,t.side _ ⟨h,hy.2⟩ x hx,← s.finish hx]
    exact s.side m ⟨lm,le_rfl⟩ x hx
  rw [e]
  exact (s.tiles.congr e₁).union (t.tiles.congr e₂)

def clockMap (c d : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  c • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ d

@[simp] lemma clockMap_apply (c d x : ℝ) : clockMap c d x = c*x+d := rfl

lemma clock_inj {c d : ℝ} (hc : c ≠ 0) : Function.Injective (clockMap c d) :=
  fun _ _ h => mul_left_cancel₀ hc (add_right_cancel h)

lemma Run.append (s : Run A B P f u H 0 1) (t : Run A B P u v J 0 1)
    (pp : Refinement.Poly P) : ∃ G, Run A B P f v G 0 1 := by
  have a := s.changeTime pp (show (0:ℝ) ≤ 1/2 by norm_num) (clockMap 2 0)
    (clockMap (1/2) 0) (clock_inj (by norm_num)) (clock_inj (by norm_num))
    (by intro x; simp) (by rintro x ⟨h,k⟩; simp; constructor <;> linarith)
    (by norm_num) (by norm_num)
  have b := t.changeTime pp (show (1:ℝ)/2 ≤ 1 by norm_num) (clockMap 2 (-1))
    (clockMap (1/2) (1/2)) (clock_inj (by norm_num)) (clock_inj (by norm_num))
    (by intro x; simp; ring) (by rintro x ⟨h,k⟩; simp; constructor <;> linarith)
    (by norm_num) (by norm_num)
  exact a.join b pp (by norm_num) (by norm_num)

lemma Run.back (s : Run A B P f u H 0 1) (pp : Refinement.Poly P) :
    ∃ G, Run A B P u f G 0 1 := by
  let a := clockMap (-1) 1
  have ai : Function.Injective a := clock_inj (by norm_num)
  have into : MapsTo a (Icc 0 1) (Icc 0 1) := by
    rintro x ⟨h,k⟩
    simp only [a,clockMap_apply,mem_Icc]
    constructor <;> linarith
  have idp : Piecewise P (id : E → E) := by
    obtain ⟨T,fin,e⟩ := pp
    exact ⟨T,fin,e,fun _ _ => ⟨AffineMap.id ℝ E,fun _ _ => rfl⟩⟩
  refine ⟨H ∘ a,s.cont.comp (continuous_fst.prodMk
    (a.continuous_of_finiteDimensional.comp continuous_snd)).continuousOn
      (fun _ hz => ⟨hz.1,into hz.2⟩),by simpa [a] using s.finish,by simpa [a] using s.start,
    fun _ ht => s.bij _ (into ht),?_,?_⟩
  · intro y hy x hx
    exact (s.side _ (into hy) x hx).trans (by
      rw [← s.finish hx]; exact (s.side 1 ⟨zero_le_one,le_rfl⟩ x hx).symm)
  apply s.tiles.pull (prism_pl idp a zero_le_one) (fun _ hz => ⟨hz.1,into hz.2⟩)
    (fun _ _ _ _ e => Prod.ext (Prod.mk.inj e).1 (ai (Prod.mk.inj e).2)) a ai
  intro z _
  exact Prod.ext rfl (show z.2 = a (a z.2) by simp [a])

lemma Run.relabel {g v : G → X} {N : ℝ → G → X}
    (s : Run A B W g v N 0 1) {j : E → G} (pl : Piecewise P j) (bj : BijOn j P W) :
    Run A B P (g ∘ j) (v ∘ j) (fun t => N t ∘ j) 0 1 := by
  obtain ⟨K,e,_⟩ := common E P ∅ ⟨domain_poly pl,finite_empty,by simp⟩
  subst P
  obtain ⟨L,sl,aff⟩ := on_subdivision K pl
  have cj : ContinuousOn j (space K) := sl.1 ▸ Interpolation.AffinePieces.continuous aff
  refine ⟨s.cont.comp ((cj.comp continuous_fst.continuousOn
    (fun _ hz => hz.1)).prodMk continuous_snd.continuousOn)
    (fun _ hz => ⟨bj.mapsTo hz.1,hz.2⟩),
    fun _ hx => s.start (bj.mapsTo hx),fun _ hx => s.finish (bj.mapsTo hx),
    fun _ ht => (s.bij _ ht).comp bj,fun _ ht _ hx => s.side _ ht _ (bj.mapsTo hx),?_⟩
  exact s.tiles.pull (prism_pl pl (AffineMap.id ℝ ℝ) zero_le_one)
    (fun _ hz => ⟨bj.mapsTo hz.1,hz.2⟩)
    (fun _ hx _ hy e => Prod.ext (bj.injOn hx.1 hy.1 (Prod.mk.inj e).1) (Prod.mk.inj e).2)
    (AffineMap.id ℝ ℝ) Function.injective_id (fun _ _ => rfl)

lemma Sweep.run (s : Sweep A B K f u) (hA : ChartFamily A) :
    ∃ H, Run A B (space K) f u H 0 1 := by
  induction s with
  | @stop K f ad onto =>
    refine ⟨fun _ => f,(continuousOn_iff_continuous_domRestrict.mpr ad.1.continuous).comp
      continuous_fst.continuousOn (fun _ hz => hz.1),fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ => ⟨mapsTo_univ _ _,inj ad.1,onto⟩,fun _ _ _ _ => Iff.rfl,tiled_panels ?_⟩
    intro s hs b hb x hx t ht hd
    obtain ⟨g,⟨cg,eg⟩,ig⟩ := (ad.2 b hb).2 s hs x hx hd
    have fst : Tendsto Prod.fst (𝓝[hull s ×ˢ Icc (0:ℝ) 1] (x,t)) (𝓝[hull s] x) :=
      continuousAt_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hz => hz.1)
    refine ⟨fun z => (g z.1,z.2),⟨?_,(fst.eventually eg).mono (fun _ e => Prod.ext e rfl)⟩,?_⟩
    · filter_upwards [continuousAt_fst.eventually cg] with y dy
      exact (dy.comp y contDiffAt_fst).prodMk contDiffAt_snd
    exact prism_rank (g := g ∘ Prod.fst) (convex_convexHull ℝ _) hx
      ((cg.self_of_nhds.differentiableAt (by simp)).comp _ differentiableAt_fst)
      ⟨g,⟨cg,EventuallyEq.rfl⟩,ig⟩
  | @cons K L f u H a Q δ ha st ch rest ih =>
    obtain ⟨J,hj⟩ := ih
    rw [st.sub.1] at hj
    have r : Run A B (space K) f (H 1) H 0 1 := by
      refine ⟨st.cont.comp continuous_swap.continuousOn (fun _ hz => ⟨hz.2,hz.1⟩),
        st.start,fun _ _ => rfl,?_,fun _ ht => (st.slices _ ht).2.2,?_⟩
      · intro t ht
        obtain ⟨ad,sur,_⟩ := st.slices t ht
        exact ⟨mapsTo_univ _ _,st.sub.1 ▸ inj ad.1,sur⟩
      rw [← st.sub.1]
      exact tiled_panels (fun _ hs => chord_regular hA ha st ch hs)
    exact r.append hj (poly_space K)

open Geometry
lemma comparison_run {M : Space} [CompactSpace M] {V W : Type}
    {K : Structures.Complex V} {J : Structures.Complex W}
    {f : Triangulation K M} {g : Triangulation J M}
    {S : Finset V} {T : Finset W}
    {L : Mesh (↥S → ℝ)} {N : Mesh (↥T → ℝ)}
    {u : (↥S → ℝ) → M} {v : (↥T → ℝ) → M}
    (a : Encoding f S L u) (b : Encoding g T N v) :
    ∃ k H, Piecewise (space L) k ∧ BijOn k (space L) (space N) ∧
      Run (Comparison.charts M) (M.model.boundary M) (space L) u (v ∘ k) H 0 1 := by
  have : TopologicalSpace.MetrizableSpace M := (a.emb.comp f.symm.isEmbedding).metrizableSpace
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let WorkSet := Work (Comparison.charts M) (M.model.boundary M) ∅
  obtain ⟨D,cov⟩ := isCompact_univ.elim_finite_subcover (s := (univ : Set M))
    (fun w : WorkSet => w.core) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr (work_at isClosed_empty x (notMem_empty _)))
  obtain ⟨P,Q,j,p,q,old,_⟩ := initial a b (empty_agreement f g)
  have cover : (⋃ w ∈ D, w.core)ᶜ ⊆ interior (u '' P) :=
    fun x hx => (hx (cov (mem_univ x))).elim
  have family := chart_family M
  obtain ⟨u',v',k,left,right,pl,bj,eq⟩ := compare_sweeps family D a.adm b.adm
    a.surj b.surj a.bd b.bd p q old cover
  obtain ⟨H,hH⟩ := left.run family
  obtain ⟨I',hI⟩ := right.run family
  obtain ⟨R,hR⟩ := hI.back (poly_space N)
  have rev := hR.relabel pl bj
  have back : Run (Comparison.charts M) (M.model.boundary M) (space L) u' (v ∘ k)
      (fun t => R t ∘ k) 0 1 :=
    { rev with start := rev.start.trans eq.symm
               side := fun t ht x hx => (rev.side t ht x hx).trans (by rw [eq hx]) }
  obtain ⟨Z,r⟩ := hH.append back (poly_space L)
  exact ⟨k,Z,pl,bj,r⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Filter Structures Refinement Admissibility Panels Classical
open scoped ContDiff unitInterval
set_option maxHeartbeats 1500000
variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : Set (Patch X F)}

open private support_inside from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMeshGluing
def selfPiece (H : Simplices Y) : Piece Y := ⟨_,H,id,IsEmbedding.id⟩

lemma tiled_regular {P : Simplices Y} {code : Y → E} (ci : Function.Injective code)
    (b : (P.V → ℝ) →ₗ[ℝ] E) (read : ∀ y, b (P.h.symm y).val = code y)
    {q : E → X × ℝ} {h : Y → X × I} (ch : Continuous h)
    (eq : ∀ y, q (code y) = ((h y).1,(h y).2.val))
    (cover : ∀ y, ∃ D, code y ∈ D ∧ Cell A D q ∧ P.carries (code ⁻¹' D))
    (op : ∀ a ∈ A, IsOpen a.dom) :
    RegularFaces (productPatch '' A) P.K (h ∘ P.h) := by
  rintro s hs _ ⟨a,ha,rfl⟩ x hx hd
  have ne : s.Nonempty := by
    by_contra he
    simpa [Finset.not_nonempty_iff_eq_empty.mp he] using hx.2.2
  obtain ⟨v,hv,pos⟩ := bary ne
  let z : ↥(realization P.K) := ⟨v,mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩
  obtain ⟨D,m,r,mark⟩ := cover (P.h z)
  let c := (b.comp (spread s)).toAffineMap
  have val (y : ↥(realization P.K)) (hy : y.val ∈ faceSet s) :
      c (R s y) = code (P.h y) := by
    change b (spread s (coords s y.val)) = _
    rw [spread_coords hy,← read,P.h.symm_apply_apply]
  have image : MapsTo c (coords s '' faceSet s) D := by
    rintro _ ⟨w,hw,rfl⟩
    let y : ↥(realization P.K) := ⟨w,mem_iUnion₂.mpr ⟨s,hs,hw⟩⟩
    rw [show c (coords s w) = _ from val y hw]
    exact support_inside mark (x := z) m (s := s) pos y hw
  have inj : InjOn c (coords s '' faceSet s) := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨w,hw,rfl⟩ e
    let y : ↥(realization P.K) := ⟨u,mem_iUnion₂.mpr ⟨s,hs,hu⟩⟩
    let t : ↥(realization P.K) := ⟨w,mem_iUnion₂.mpr ⟨s,hs,hw⟩⟩
    exact congrArg (R s) (P.h.injective (ci ((val y hu).symm.trans (e.trans (val t hw)))))
  have decode (y : ↥(realization P.K)) (hy : y.val ∈ faceSet s) :
      (q ∘ c) (R s y) = ((h (P.h y)).1,(h (P.h y)).2.val) := by
    rw [Function.comp_apply,val y hy,eq]
  obtain ⟨g,⟨cg,eg⟩,ig⟩ := r s c image inj a ha (R s x) (mem_image_of_mem _ hx)
    (by rw [decode x hx]; exact hd)
  obtain ⟨O,oo,mo,near⟩ := face_near P.finite hx
    ((ch.fst.comp P.h.continuous).continuousAt.eventually ((op a ha).eventually_mem hd))
  obtain ⟨U,mu,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp eg
  obtain ⟨W,sub,ow,mw⟩ := mem_nhds_iff.mp (inter_mem (inter_mem mu cg) (oo.mem_nhds mo))
  refine ⟨W,ow,mw,g,fun y hy => (show ContDiffAt ℝ ∞ g y from (sub hy).1.2).contDiffWithinAt,ig,?_⟩
  intro y hy my
  have e := hu (show R s y ∈ U ∩ coords s '' faceSet s from
    ⟨(sub my).1.1,mem_image_of_mem _ hy⟩)
  change (a.coord ((q ∘ c) (R s y)).1,((q ∘ c) (R s y)).2) = g _ at e
  rw [decode y hy] at e
  exact ⟨near y hy (sub my).2,e.symm⟩

lemma tiled_refine [CompactSpace Y] (H : Simplices Y)
    {q : (selfPiece H).frame.E → X × ℝ} {h : Y → X × I} (ch : Continuous h)
    (eq : ∀ y, q ((selfPiece H).code y) = ((h y).1,(h y).2.val))
    (t : Tiled A (range (selfPiece H).code) q) (op : ∀ a ∈ A, IsOpen a.dom) :
    ∃ P : Simplices Y, P.Fits H id ∧ RegularFaces (productPatch '' A) P.K (h ∘ P.h) := by
  let B := selfPiece H
  have full : B.frame.D = univ := range_id
  have ci : Function.Injective B.code := injOn_univ.mp (full ▸ B.frame.inj)
  obtain ⟨D,fin,cover,cell⟩ := t
  let W := B.marks ∪ (fun U => B.code ⁻¹' U) '' D
  have sub (U) (hu : U ∈ D) : U ⊆ range B.code :=
    fun _ hx => cover.subset (mem_sUnion_of_mem hx hu)
  have poly : ∀ U ∈ W, Refinement.Poly (B.code '' U) := by
    rintro _ (hm|⟨U,hu,rfl⟩)
    · rcases hm with rfl|⟨s,hs,rfl⟩
      · exact B.code_poly
      exact B.face_poly hs
    rw [image_preimage_eq_of_subset (sub U hu)]
    exact (cell U hu).1
  obtain ⟨P,marks,b,read⟩ := frame_mesh B.frame full W (B.marks_fin.union (fin.image _)) poly
  refine ⟨P,B.fits_of_marks (fun _ m => marks _ (Or.inl m) (B.closed_mark m))
    (B.read.comp b) (fun y => (congrArg B.read (read (B.j y))).trans (B.read_code y)),
    tiled_regular ci b read ch eq ?_ op⟩
  intro y
  obtain ⟨U,hu,m⟩ := cover.symm.subset (mem_range_self (f := B.code) y)
  have cont : Continuous B.code := continuousOn_univ.mp (full ▸ B.frame.cont)
  exact ⟨U,m,(cell U hu).2,marks _ (Or.inr ⟨U,hu,rfl⟩)
    ((cell U hu).1.compact.isClosed.preimage cont)⟩

open Comparison
lemma piecewise_read (P : Piece Y) (j : P.frame.E → E)
    (aff : ∀ s ∈ P.H.K.faces, ∃ a : (P.H.V → ℝ) →ᵃ[ℝ] E, ∀ y,
      (P.H.h.symm y).val ∈ faceSet s → j (P.code (P.j y)) = a (P.H.h.symm y).val) :
    Piecewise (P.code '' range P.j) j := by
  have aux (D : Set (Finset P.H.V)) (sub : D ⊆ P.H.K.faces) :
      Piecewise (P.code '' (⋃ s ∈ D, P.face s)) j := by
    have fin := P.H.finite.subset sub
    induction D,fin using Set.Finite.induction_on with
    | empty => exact ⟨∅,finite_empty,by simp,by simp⟩
    | @insert s D _ _ ih =>
      rw [biUnion_insert,image_union]
      apply union_pl _ (ih (fun _ h => sub (Or.inr h)))
      obtain ⟨a,ha⟩ := aff s (sub (Or.inl rfl))
      obtain ⟨T,ft,et⟩ := P.face_poly (sub (Or.inl rfl))
      refine ⟨T,ft,et,fun t ht => ⟨a.comp P.read.toAffineMap,?_⟩⟩
      intro z hz
      obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := et.subset (mem_iUnion₂.mpr ⟨t,ht,hz⟩)
      change j _ = a (P.read (P.code (P.j y)))
      rw [P.read_code]
      exact ha y hy
  have cover : range P.j = ⋃ s ∈ P.H.K.faces, P.face s := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun _ _ => image_subset_range _ _)
    rintro _ ⟨y,rfl⟩
    obtain ⟨s,hs,hy⟩ := mem_iUnion₂.mp (P.H.h.symm y).property
    exact mem_iUnion₂.mpr ⟨s,hs,y,hy,rfl⟩
  rw [cover]
  exact aux _ Subset.rfl

variable {B : Simplices Y} {S : Finset B.V}

def packing (B : Simplices Y) (S : Finset B.V) (z : Y × I) :=
  (R S (B.h.symm z.1),z.2.val)

lemma packing_pl (C : CylinderMesh B) (S : Finset B.V) :
    ∃ j : (selfPiece C.toSimplices).frame.E → (↥S → ℝ) × ℝ,
      Piecewise (range (selfPiece C.toSimplices).code) j ∧
      ∀ z, j ((selfPiece C.toSimplices).code z) = packing B S z := by
  let P := selfPiece C.toSimplices
  have ci : Function.Injective P.code := injOn_univ.mp
    (show InjOn P.code univ by rw [← range_id (α := Y × I)]; exact P.code_inj)
  let j := Function.extend P.code (packing B S) (fun _ => 0)
  have eq (z) : j (P.code z) = packing B S z := ci.extend_apply _ _ _
  refine ⟨j,?_,eq⟩
  have e : P.code '' range P.j = range P.code := by change _ '' range id = _; rw [range_id,image_univ]
  rw [← e]
  apply piecewise_read
  intro s hs
  obtain ⟨t,ht,a,ha⟩ := C.affine s hs
  let p := ((restrictLin S).comp (LinearMap.fst ℝ (B.V → ℝ) ℝ)).prod (LinearMap.snd ℝ _ _)
  refine ⟨p.toAffineMap.comp a,fun z hz => ?_⟩
  have m := (ha (C.h.symm z) hz).2
  erw [C.h.apply_symm_apply] at m
  change j (P.code z) = p (a (C.h.symm z).val)
  erw [eq,m]
  rfl

lemma cylinder_refine [T2Space X] [CompactSpace Y] (C : CylinderMesh B)
    (emb : IsEmbedding (R (K := B.K) S))
    {q : ((↥S → ℝ) × ℝ) → X × ℝ} {h : Y × I → X × I} (ch : Continuous h)
    (eq : ∀ y, q (packing B S y) = ((h y).1,(h y).2.val))
    (t : Tiled A (range (R (K := B.K) S) ×ˢ Icc (0:ℝ) 1) q)
    (op : ∀ a ∈ A, IsOpen a.dom) :
    ∃ P : Simplices (Y × I), P.Fits C.toSimplices id ∧
      RegularFaces (productPatch '' A) P.K (h ∘ P.h) := by
  obtain ⟨j,pl,ej⟩ := packing_pl C S
  apply tiled_refine C.toSimplices (q := q ∘ j) ch (fun y => by
    erw [Function.comp_apply,ej,eq]) _ op
  apply t.pull pl _ _ (AffineMap.id ℝ ℝ) Function.injective_id (fun _ _ => rfl)
  · rintro _ ⟨y,rfl⟩
    rw [ej]
    exact ⟨mem_range_self _,y.2.property⟩
  rintro _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ e
  rw [ej,ej] at e
  obtain ⟨l,r⟩ := Prod.mk.inj e
  exact congrArg _ (Prod.ext (B.h.symm.injective (emb.injective l)) (Subtype.ext r))

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Structures Refinement Admissibility Classical Comparison
open JointTopology HandleData
open scoped ContDiff unitInterval
set_option maxHeartbeats 1800000
variable {X : Type} [TopologicalSpace X] [T2Space X]
  {d : ℕ} {A : Atlas X (d+1)} {S Y : Set X} {V : ProductRegion X}

lemma top_compare (B : Simplices ↥V.base) (C : Simplices ↥Y)
    {s : Finset B.V} {t : Finset C.V} {k : (↥s → ℝ) → (↥t → ℝ)}
    (pl : Piecewise (range (R (K := B.K) s)) k)
    (sub : ∀ u ∈ C.K.faces, u ⊆ t)
    (endEq : ∀ x : ↥V.base, ∃ z : ↥Y, z.val = V.map (x,1) ∧
      k (R s (B.h.symm x)) = R t (C.h.symm z)) :
    (slicePiece V B 1).frame.MatchOn (levelPiece C).frame V.top := by
  let P := slicePiece V B 1
  let Q := levelPiece C
  let i := (restrictLin s).comp P.read
  let j := ((gather Q.labels).comp (pad t)).prod (0 : (↥t → ℝ) →ₗ[ℝ] ℝ)
  have ei (x) : i (P.code (V.map (x,1))) = R s (B.h.symm x) :=
    congrArg (restrictLin s) (P.read_code x)
  have pi := piecewise_read P i (fun _ _ => ⟨(restrictLin s).toAffineMap,fun x _ => ei x⟩)
  have pk := compose_pl pi pl (by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(ei x).symm⟩)
  obtain ⟨T,fin,eq,aff⟩ := pk
  refine ⟨j ∘ k ∘ i,⟨T,fin,eq,fun u hu => ?_⟩,?_⟩
  · obtain ⟨a,ha⟩ := aff u hu
    exact ⟨j.toAffineMap.comp a,fun _ hx => congrArg j (ha hx)⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,hz,ez⟩ := endEq x
  obtain ⟨u,hu,h⟩ := mem_iUnion₂.mp (C.h.symm z).property
  change j (k (i (P.code (V.map (x,1))))) = Q.code (V.map (x,1))
  rw [ei,ez,← hz,show Q.code z.val = _ from Q.code_at z]
  change (gather Q.labels (pad t (R t (C.h.symm z))), (0:ℝ)) = _
  rw [show pad t (R t (C.h.symm z)) = _ from pad_coords (face_mono (sub u hu) h)]
  rfl

lemma interpolated_strip {W : ProductRegion X} (B : Simplices ↥W.base)
    (C : Simplices ↥W.top) (mark : B.carries {x | x.val ∈ S})
    (H : CylinderMesh B) (P : Simplices (↥W.base × I)) (fit : P.Fits H.toSimplices id)
    (j : ↥W.base × I → X) (emb : IsEmbedding j) (zero : ∀ x, j (x,0) = x.val)
    (top : range (fun x => j (x,1)) = W.top)
    (image : range j = range W.map)
    (side : ∀ z, j z ∈ S ↔ z.1.val ∈ S)
    (reg : RegularFaces A P.K (j ∘ P.h))
    (cmp : (slicePiece (⟨W.base,j,emb,zero⟩ : ProductRegion X) B 1).frame.MatchOn
      (levelPiece C).frame (range (fun x => j (x,1)))) :
    ∃ Q, StripMesh A S W Q ∧ Q.frame.MatchOn (levelPiece B).frame W.base ∧
      Q.frame.MatchOn (levelPiece C).frame W.top := by
  let V : ProductRegion X := ⟨W.base,j,emb,zero⟩
  let Q : Piece X := ⟨_,P,j,emb⟩
  have vertical : V.vertical S = S ∩ range W.map := (vertical_eq (R := V) side).trans
    (congrArg (S ∩ ·) image)
  refine ⟨Q,⟨image,reg,V,rfl,top,image,vertical,B,H,id,mark,rfl,fit⟩,?_,?_⟩
  · have h := match_of_fit Q (levelPiece B) (f := fun x => (x,0))
      (funext zero) (fits_comp fit (slice_fit H 0 (Or.inl rfl)))
    change Q.frame.MatchOn _ (range (Subtype.val : ↥W.base → X)) at h
    rwa [Subtype.range_val] at h
  have h := match_of_fit Q (slicePiece V B 1) (f := fun x => (x,1))
    rfl (fits_comp fit (slice_fit H 1 (Or.inr rfl)))
  exact (congrArg (Q.frame.MatchOn (levelPiece C).frame) top).mp (h.trans cmp Subset.rfl)

open Geometry Panels

theorem run_product (M : Space) [CompactSpace M] [Nonempty M]
    (e : M ≃ₜ ↥V.base)
    (B : Simplices ↥V.base) (C : Simplices ↥V.top)
    (sm : SmoothTriangulation (patches M.presentation.smoothStructure.val) B.K (B.h.trans e.symm))
    (sn : SmoothTriangulation (patches M.presentation.smoothStructure.val) C.K
      (C.h.trans (V.up.symm.trans e.symm))) :
    ∃ (p : ↥V.base × I → M × I) (H : CylinderMesh B) (P : Simplices (↥V.base × I)),
      IsEmbedding p ∧ Function.Surjective p ∧
      (∀ x, p (x,0) = (e.symm x,0)) ∧ (∀ z, (p z).2 = z.2) ∧
      (∀ z, (p z).1 ∈ M.model.boundary M ↔ e.symm z.1 ∈ M.model.boundary M) ∧
      P.Fits H.toSimplices id ∧
      RegularFaces (productPatch '' Comparison.charts M) P.K (p ∘ P.h) ∧
      ∃ (s : Finset B.V) (t : Finset C.V) (k : (↥s → ℝ) → (↥t → ℝ)),
        Piecewise (range (R (K := B.K) s)) k ∧ (∀ u ∈ C.K.faces, u ⊆ t) ∧
        ∀ x, k (R s (B.h.symm x)) = R t (C.h.symm (V.up (e (p (x,1)).1))) := by
  letI : CompactSpace ↥V.base := e.compactSpace
  obtain ⟨s,L,u,a⟩ := encode (M := M) B.finite sm
  obtain ⟨t,N,v,b⟩ := encode (M := M) C.finite sn
  obtain ⟨k,Z,pl,bj,run⟩ := comparison_run a b
  let i := fun x => R s (B.h.symm x)
  have ci : Continuous i := (contR s).comp B.h.symm.continuous
  have mi (x) : i x ∈ space L := a.mem _
  have fi (x) : u (i x) = e.symm x :=
    (a.eq _).trans (congrArg e.symm (B.h.apply_symm_apply x))
  let p := fun z : ↥V.base × I => (Z z.2.val (i z.1),z.2)
  have cp : Continuous p := (run.cont.comp_continuous
    ((ci.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    (fun z => ⟨mi z.1,z.2.property⟩)).prodMk continuous_snd
  have bij : Function.Bijective p := by
    constructor
    · rintro ⟨x,r⟩ ⟨y,w⟩ h
      have eq : r = w := congrArg Prod.snd h
      subst w
      exact Prod.ext (B.h.symm.injective (a.emb.injective
        ((run.bij r r.property).injOn (mi x) (mi y) (congrArg Prod.fst h)))) rfl
    rintro ⟨y,r⟩
    obtain ⟨x,hx,m⟩ := (run.bij r r.property).surjOn (mem_univ y)
    obtain ⟨z,rfl⟩ := a.carrier.subset hx
    refine ⟨(B.h z,r),Prod.ext ?_ rfl⟩
    change Z r.val (R s (B.h.symm (B.h z))) = y
    rwa [B.h.symm_apply_apply]
  obtain ⟨H⟩ := cylinderMesh_exists B
  have tiled := run.tiles
  rw [a.carrier] at tiled pl
  obtain ⟨P,fit,reg⟩ := cylinder_refine H a.emb cp (fun _ => rfl) tiled
    (fun _ ha => ha.1)
  refine ⟨p,H,P,(cp.isClosedEmbedding bij.1).isEmbedding,bij.2,fun x => Prod.ext
    ((run.start (mi x)).trans (fi x)) rfl,fun _ => rfl,?_,fit,reg,s,t,k,pl,b.labels,?_⟩
  · intro z
    exact (run.side _ z.2.property _ (mi z.1)).trans (by rw [fi])
  intro x
  obtain ⟨y,hy⟩ := b.carrier.subset (bj.mapsTo (mi x))
  have h : (p (x,1)).1 = e.symm (V.up.symm (C.h y)) := by
    exact (run.finish (mi x)).trans ((congrArg v hy.symm).trans (b.eq y))
  rw [h,e.apply_symm_apply,V.up.apply_symm_apply,C.h.symm_apply_apply]
  exact hy.symm

lemma inverse_matches {Z W : Type} {P : Plots Z} {Q : Plots W}
    [TopologicalSpace Z] [TopologicalSpace W] {e : Z ≃ₜ W}
    (m : ∀ x, matchesAt P Q e x) (y) : matchesAt Q P e.symm y := by
  intro n s f x _
  have h := m _ n s (e.symm ∘ f) x rfl
  rw [show e ∘ e.symm ∘ f = f from funext (fun y => e.apply_symm_apply _)] at h
  exact h.symm

lemma up_matches (reg : V.regular A) (x) :
    matchesAt (restricted A V.base) (restricted A V.top) V.up x := by
  intro n s f y _
  have c : ambient Subtype.val s (fun _ => (1:I)) y :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 1,contDiffOn_const,Filter.EventuallyEq.rfl⟩
  exact (and_iff_left c).symm.trans (reg _ n s (fun z => (f z,1)) y rfl)

lemma body_product_regular (da : Describes (tests A) A) (reg : V.regular A)
    (N : Body.{0} d) (e : N.X ≃ₜ ↥V.base)
    (em : ∀ x, matchesAt (HandleData.charts N.smooth) (restricted A V.base) e x)
    {p : ↥V.base × I → N.X × I} (cp : Continuous p)
    {P : Simplices (↥V.base × I)}
    (r : RegularFaces (productPatch '' Comparison.charts (Models.present N)) P.K (p ∘ P.h)) :
    RegularFaces A P.K ((V.map ∘ Prod.map e id ∘ p) ∘ P.h) := by
  have sm : RegularFaces (productPatch '' patches N.smooth.smoothStructure.val)
      P.K (p ∘ P.h) := by
    rintro s hs _ ⟨_,⟨c,hc,rfl⟩,rfl⟩
    exact r s hs _ ⟨_,⟨c.open_source,c,hc,Subset.rfl,rfl⟩,rfl⟩
  have test : ∀ z, matchesAt (pair (HandleData.charts N.smooth) (ambient Subtype.val))
      (tests A) (V.map ∘ Prod.map e (id : I → I)) z := by
    intro z n s f x _
    exact (and_congr_left' (em _ n s (Prod.fst ∘ f) x rfl)).trans
      (reg _ n s (Prod.map e id ∘ f) x rfl)
  exact RegularFaces.map (describes_body N).product da
    (V.emb.comp (e.isEmbedding.prodMap IsEmbedding.id)) test P.finite
    (cp.comp P.h.continuous) sm

theorem interpolate_body (da : Describes (tests A) A) (reg : V.regular A)
    (side : ∀ z, V.map z ∈ S ↔ z.1.val ∈ S)
    (N : Body.{0} d) [CompactSpace N.X] [Nonempty N.X] (e : N.X ≃ₜ ↥V.base)
    (em : ∀ x, matchesAt (HandleData.charts N.smooth) (restricted A V.base) e x)
    (edge : ∀ x, (e x).val ∈ S ↔ x ∈ boundary N.smooth) :
    InterpolateEnds A S V := by
  intro B C sm mark sn _
  let M := Models.present N
  have tm : ∀ y, matchesAt (restricted A V.top) (HandleData.charts N.smooth)
      (V.up.symm.trans e.symm) y := by
    intro y n s f x _
    exact (inverse_matches (up_matches reg) _ n s f x rfl).trans
      (inverse_matches em _ n s (V.up.symm ∘ f) x rfl)
  have smoothB := RegularFaces.map (describes_set da V.base) (describes_body N)
    e.symm.isEmbedding (inverse_matches em) B.finite B.h.continuous sm
  have smoothC := RegularFaces.map (describes_set da V.top) (describes_body N)
    (V.up.symm.trans e.symm).isEmbedding tm C.finite C.h.continuous sn
  letI : CompactSpace M := (inferInstance : CompactSpace N.X)
  letI : Nonempty M := (inferInstance : Nonempty N.X)
  obtain ⟨p,H,P,emb,sur,zero,time,bd,fit,r,s,t,k,pl,sub,endEq⟩ :=
    run_product M e B C smoothB smoothC
  let w : ↥V.base × I → ↥V.base × I := Prod.map e id ∘ p
  let j := V.map ∘ w
  have ew : IsEmbedding w := (e.isEmbedding.prodMap IsEmbedding.id).comp emb
  have sw : Function.Surjective w := by
    rintro ⟨x,t⟩
    obtain ⟨z,hz⟩ := sur (e.symm x,t)
    exact ⟨z,(congrArg (Prod.map e (id : I → I)) hz).trans (Prod.ext (e.apply_symm_apply x) rfl)⟩
  have z0 (x) : j (x,0) = x.val := by
    have eq : w (x,0) = (x,0) := (congrArg (Prod.map e (id : I → I)) (zero x)).trans
      (Prod.ext (e.apply_symm_apply x) rfl)
    exact (congrArg V.map eq).trans (V.zero x)
  have top : range (fun x => j (x,1)) = V.top := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨e (p (y,1)).1,congrArg V.map (Prod.ext rfl (time (y,1)).symm)⟩
    rintro ⟨y,rfl⟩
    obtain ⟨⟨x,u⟩,h⟩ := sw (y,1)
    have hu : u = 1 := (time (x,u)).symm.trans (congrArg Prod.snd h)
    subst u
    exact ⟨x,congrArg V.map h⟩
  have img : range j = range V.map := by rw [show j = V.map ∘ w from rfl,range_comp,sw.range_eq,image_univ]
  have edge' (x : M) : (e x).val ∈ S ↔ x ∈ M.model.boundary M := by
    rw [Assembly.boundary_eq]
    exact edge x
  have sj (z) : j z ∈ S ↔ z.1.val ∈ S := by
    refine (side (w z)).trans ((edge' (p z).1).trans ((bd z).trans ?_))
    exact (edge' (e.symm z.1)).symm.trans (iff_of_eq (congrArg (fun x : ↥V.base => x.val ∈ S)
      (e.apply_symm_apply z.1)))
  have ej : IsEmbedding j := V.emb.comp ew
  refine interpolated_strip B C mark H P fit j ej z0 top img sj
    (body_product_regular da reg N e em emb.continuous r) ?_
  let W : ProductRegion X := ⟨V.base,j,ej,z0⟩
  apply top_compare (V := W) B C pl sub
  intro x
  refine ⟨V.up (e (p (x,1)).1),?_,endEq x⟩
  exact congrArg V.map (Prod.ext rfl (time (x,1)).symm)

theorem interpolate_ends (da : Describes (tests A) A) (reg : V.regular A)
    (side : ∀ z, V.map z ∈ S ↔ z.1.val ∈ S)
    (level : Trace.smoothLevel (A := A) (S := S) V.base) :
    InterpolateEnds A S V := by
  obtain ⟨N,j,cw,emb,img,m,bd⟩ := level
  let e := emb.toHomeomorph.trans (Homeomorph.setCongr img)
  cases isEmpty_or_nonempty N.X with
  | inl h =>
    have : IsEmpty ↥V.top := Function.isEmpty (e.trans V.up).symm
    exact finite_ends da reg side (Set.finite_coe_iff.mp (by infer_instance))
  | inr h =>
    apply interpolate_body da reg side N e
    · exact m
    · exact fun x => Set.ext_iff.mp bd x

theorem relativeSlabs : relativeSlabsSpec := by
  intro X _ _ _ d A L U S c da D _ T ht
  apply schedule_of_interpolation da D T ht
  intro i
  obtain ⟨reg,_,side⟩ := D.regular _ (Or.inr ⟨i.castSucc,rfl⟩)
  apply interpolate_ends da reg side
  rw [D.face]
  exact D.cuts _

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
