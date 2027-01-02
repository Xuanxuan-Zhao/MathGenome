import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.Products
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleSchedule
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleCollarProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleOrder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleBatchData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleSingleLevel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleBatchJoin
import Batteries.Tactic.OpenPrivate

/-!
# Normalization of marked handle levels

For the index filtration of TOP-08, §3, each step consists of one simultaneous
trace and its following regular interval. The state records the region already
covered and the last interval. The two outside intervals come from the given
collars. All motions of the other pieces take place in the embedded middle.
-/

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData HandleOrder
variable {d k q : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {xs : List (ℕ × ℕ)}

def multiplicity (xs : List (ℕ × ℕ)) (k : ℕ) :=
  (xs.filter (fun x => decide (x.1 = k))).length

theorem batch_dimension {n f} (b : HandleOrder.Batch k q C n f) : k + q = d+1 := by
  induction b with
  | @single _ _ _ a _ => exact a.dim
  | join _ _ _ _ ih _ => exact ih

theorem ordered_data (p : Ordered C xs) :
    xs.Pairwise (fun x y => x.1 ≤ y.1) ∧ ∀ x ∈ xs, x.1 + x.2 = d+1 := by
  induction p with
  | product => simp
  | group b =>
    refine ⟨by simp, fun x hx => ?_⟩
    rw [List.eq_of_mem_replicate hx]
    exact batch_dimension b
  | join _ _ _ lt il ir =>
    refine ⟨List.pairwise_append.mpr ⟨il.1,ir.1,fun x hx y hy => (lt x hx y hy).1.le⟩,?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (il.2 x) (ir.2 x)

private theorem split_filter (p : xs.Pairwise (fun x y => x.1 ≤ y.1)) (n : ℕ) :
    xs.filter (fun x => decide (x.1 < n+1)) =
      xs.filter (fun x => decide (x.1 < n)) ++ xs.filter (fun x => decide (x.1 = n)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lower,rest⟩ := List.pairwise_cons.mp p
    rw [List.filter_cons,List.filter_cons,List.filter_cons,ih rest]
    rcases lt_trichotomy x.1 n with h|h|h
    · simp [h,h.ne,show x.1 < n+1 by omega]
    · have he : xs.filter (fun y => decide (y.1 < n)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        exact not_lt.mpr (h ▸ lower y hy)
      simp [h,he]
    · simp [h.ne',not_lt.mpr h.le,show ¬x.1 < n+1 by omega]

theorem order_counts {J : Collared C} (p : Relative J xs) :
    orderedList d (multiplicity xs) = xs ∧
      ∀ n, d+1 < n → multiplicity xs n = 0 := by
  obtain ⟨ordered,dim⟩ := ordered_data p.layers
  have aux (n : ℕ) :
      (List.range n).flatMap (fun k => List.replicate (multiplicity xs k) (k,d+1-k)) =
        xs.filter (fun x => decide (x.1 < n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.flatMap_append,ih,split_filter ordered n]
      simp only [List.flatMap_singleton]
      congr 1
      symm
      apply List.eq_replicate_of_mem
      rintro ⟨a,b⟩ h
      obtain ⟨hm,he⟩ := List.mem_filter.mp h
      have eq := dim _ hm
      simp only [decide_eq_true_eq] at he
      exact Prod.ext he (by dsimp at *; omega)
  constructor
  · exact (aux _).trans (List.filter_eq_self.mpr fun x hx =>
      decide_eq_true (by have := dim x hx; omega))
  · intro n hn
    unfold multiplicity
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    intro x hx
    have := dim x hx
    simp only [decide_eq_true_eq]
    omega
end IndexGeometry.TOP08.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData HandleOrder Set Structures Topology
open scoped unitInterval
open Classical

namespace Stages
variable {X : Type} [TopologicalSpace X] {d : ℕ} {A : Atlas X (d+1)}
  {c : ℕ → ℕ} {i j k : ℕ}

abbrev Rule (A : Atlas X (d+1)) := ∀ {i q n : ℕ}, Trace A ∅ i q n → Prop
variable {ρ : Rule A}

abbrev State (X : Type) [TopologicalSpace X] := Set X × ProductRegion X

/-- Each state ends with the last regular interval traversed. -/
def Move (A : Atlas X (d+1)) (ρ : Rule A) (c : ℕ → ℕ) (i : ℕ) (s t : State X) : Prop :=
  ∃ T : Trace A ∅ i (d+1-i) (c i),
    t.2.base = T.high ∧ Trace.smoothLevel (A := A) (S := ∅) T.high ∧
    T.low = s.2.top ∧ t.2.regular A ∧ IsCompact t.2.base ∧
    s.1 ∩ T.region = T.low ∧ (s.1 ∪ T.region) ∩ range t.2.map = T.high ∧
    t.1 = s.1 ∪ T.region ∪ range t.2.map ∧ (i ≤ d+1 → Rounded T) ∧ (0 < c i → ρ T)

def Walk (A : Atlas X (d+1)) (ρ : Rule A) (c : ℕ → ℕ) (i j : ℕ) (s t : State X) : Prop :=
  ∃ f : ℕ → State X, f i = s ∧ f j = t ∧
    ∀ n, i ≤ n → n < j → Move A ρ c n (f n) (f (n+1))

variable {s t u : State X}

theorem Move.walk (h : Move A ρ c i s t) : Walk A ρ c i (i+1) s t := by
  refine ⟨fun n => if n = i then s else t, by simp, by simp, ?_⟩
  intro n a b
  obtain rfl : n = i := by omega
  simpa using h

theorem Walk.append (h : Walk A ρ c i j s t) (l : Walk A ρ c j k t u)
    (ij : i ≤ j) (jk : j ≤ k) : Walk A ρ c i k s u := by
  obtain ⟨f,hf,ef,p⟩ := h
  obtain ⟨g,hg,eg,q⟩ := l
  let r := fun n => if n ≤ j then f n else g n
  have left (n) (hn : n ≤ j) : r n = f n := ite_eq_left hn
  have right (n) (hn : j ≤ n) : r n = g n := by
    rcases hn.eq_or_lt with e|e
    · subst n; rw [left j le_rfl,ef,hg]
    exact ite_eq_right e.not_ge
  refine ⟨r,(left _ ij).trans hf,(right _ jk).trans eg,?_⟩
  intro n a b
  rcases lt_or_ge n j with e|e
  · rw [left n e.le,left _ e]; exact p n a e
  rw [right n e,right _ (by omega)]
  exact q n e b

theorem Walk.congr (h : Walk A ρ c i j s t) {c' : ℕ → ℕ}
    (he : ∀ n, i ≤ n → n < j → c n = c' n) : Walk A ρ c' i j s t := by
  obtain ⟨f,hf,ef,p⟩ := h
  refine ⟨f,hf,ef,fun n a b => ?_⟩
  unfold Move
  rw [← he n a b]
  exact p n a b

theorem Walk.strengthen {τRule : Rule A} (h : Walk A ρ c i j s t)
    (e : ∀ n, i ≤ n → n < j → 0 < c n → ∀ T : Trace A ∅ n (d+1-n) (c n), ρ T → τRule T) :
    Walk A τRule c i j s t := by
  obtain ⟨f,b,l,p⟩ := h
  refine ⟨f,b,l,fun n a z => ?_⟩
  obtain ⟨T,u,v,w,x,y,r,g,m,d,hT⟩ := p n a z
  exact ⟨T,u,v,w,x,y,r,g,m,d,fun pos => e n a z pos T (hT pos)⟩

/-- Read a complete schedule from the successive states. The past stays equal
to the whole cobordism after the last index. -/
theorem Walk.schedule {L U : Set X} {P R : ProductRegion X}
    (h : Walk A ρ c 0 (d+2) (range P.map,P) (univ,R))
    (bd : ∀ n, d+1 < n → c n = 0)
    (base : P.base = L) (last : R.top = U)
    (reg : P.regular A) (cp : IsCompact P.base) :
    ∃ D : Schedule A L U ∅ c, D.initial = P ∧ D.after (Fin.last (d+1)) = R ∧
      (∀ n, Rounded (D.trace n)) ∧ ∀ n : Fin (d+2), 0 < c n.val → ρ (D.trace n) := by
  obtain ⟨f,hf,ef,p⟩ := h
  have moves (n : Fin (d+2)) := p n.val (Nat.zero_le _) n.isLt
  unfold Move at moves
  choose T ht using moves
  let past (n : ℕ) := (f (min n (d+2))).1
  have peq (n) (hn : n ≤ d+2) : past n = (f n).1 := by
    unfold past; rw [min_eq_left hn]
  have endR : (f ((Fin.last (d+1)).val+1)).2 = R := congrArg Prod.snd ef
  refine ⟨{
    bound := bd
    initial := P
    start := base
    trace := T
    after := fun n => (f (n.val+1)).2
    face := fun n => (ht n).1
    cuts := fun n => (ht n).2.1
    first := (ht 0).2.2.1.trans (by change (f 0).2.top = _; rw [hf])
    next := fun n => (ht n.succ).2.2.1
    last := (congrArg ProductRegion.top endR).trans last
    regular := ?_
    past := past
    begin_eq := (peq 0 (by omega)).trans (congrArg Prod.fst hf)
    meet := ?_
    join := ?_
    step := ?_
    full := ?_ },rfl,endR,fun n => (ht n).2.2.2.2.2.2.2.2.1 (by omega),fun n => (ht n).2.2.2.2.2.2.2.2.2⟩
  · rintro Q (rfl|⟨n,rfl⟩)
    · exact ⟨reg,cp,fun _ => Iff.rfl⟩
    exact ⟨(ht n).2.2.2.1,(ht n).2.2.2.2.1,fun _ => Iff.rfl⟩
  · intro n; rw [peq _ n.isLt.le]; exact (ht n).2.2.2.2.2.1
  · intro n; rw [peq _ n.isLt.le]; exact (ht n).2.2.2.2.2.2.1
  · intro n; rw [peq _ n.isLt,peq _ n.isLt.le]; exact (ht n).2.2.2.2.2.2.2.1
  · intro n hn; unfold past; rw [min_eq_right hn,ef]

/-- An interval with smooth coordinates on a closed level, before transporting
the base to its actual image in the ambient manifold. -/
structure Tube (A : Atlas X (d+1)) where
  M : Closed.{0} d
  j : M.X × I → X
  emb : IsEmbedding j
  plots : ∀ z, matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (tests A) j z

namespace Tube
variable (B : Tube A)
def slice (t : I) := range (fun x => B.j (x,t))

theorem level (t : I) : Trace.smoothLevel (A := A) (S := ∅) (B.slice t) := by
  refine ⟨B.M.toBody,fun y => B.j (y,t),B.M.closed.1,
    B.emb.comp (isEmbedding_graph continuous_const),rfl,?_,?_⟩
  · intro y n s f x _
    have h : ambient Subtype.val s (fun _ => t) x :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => t.val,contDiffOn_const,Filter.EventuallyEq.rfl⟩
    exact (and_iff_left h).symm.trans (B.plots _ n s (fun z => (f z,t)) x rfl)
  exact B.M.closed.2.symm

theorem slab :
    ∃ P : ProductRegion X, P.base = B.slice 0 ∧ P.top = B.slice 1 ∧
      range P.map = range B.j ∧ P.regular A ∧ IsCompact P.base := by
  let := B.M.closed.1
  have e : IsEmbedding (fun x => B.j (x,0)) := B.emb.comp (isEmbedding_graph continuous_const)
  let u : B.M.X ≃ₜ ↥(B.slice 0) := e.toHomeomorph
  let P : ProductRegion X := {
    base := B.slice 0
    map z := B.j (u.symm z.1,z.2)
    emb := B.emb.comp (u.symm.isEmbedding.prodMap IsEmbedding.id)
    zero x := congrArg Subtype.val (u.apply_symm_apply x) }
  refine ⟨P,rfl,?_,?_,?_,isCompact_range e.continuous⟩
  · change range ((fun y => B.j (y,1)) ∘ u.symm) = _
    rw [range_comp,u.symm.surjective.range_eq,image_univ]; rfl
  · change range (B.j ∘ Prod.map u.symm id) = _
    rw [range_comp,(u.symm.surjective.prodMap Function.surjective_id).range_eq,image_univ]
  intro z n s f x _
  let g := u.symm ∘ Prod.fst ∘ f
  have eq : B.j ∘ (fun y => (g y,0)) = Subtype.val ∘ Prod.fst ∘ f :=
    funext fun y => congrArg Subtype.val (u.apply_symm_apply (f y).1)
  have h := B.plots _ n s (fun y => (g y,0)) x rfl
  rw [eq] at h
  have ht : ambient Subtype.val s (fun _ => (0:I)) x :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,Filter.EventuallyEq.rfl⟩
  exact (and_congr (h.symm.trans (and_iff_left ht)) Iff.rfl).trans
    (B.plots _ n s (fun y => (g y,(f y).2)) x rfl)

def vacant (k q : ℕ) : Trace A ∅ k q 0 where
  N := B.M.toBody
  compact := B.M.closed.1
  cyl := B.j
  cylinder := B.emb
  foot := fun i => Fin.elim0 i
  framed := fun i => Fin.elim0 i
  apart := fun i => Fin.elim0 i
  interiorFeet := fun i => Fin.elim0 i
  disk := fun i => Fin.elim0 i
  disks := fun i => Fin.elim0 i
  separate := fun i => Fin.elim0 i
  glue := fun i => Fin.elim0 i
  fixed := by intro p; rw [B.M.closed.2]; exact Iff.rfl
  away := fun i => Fin.elim0 i
  product := fun z _ => B.plots z
  bottom := by
    intro y n s f x _
    have h : ambient Subtype.val s (fun _ => (0:I)) x :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,Filter.EventuallyEq.rfl⟩
    exact (and_iff_left h).symm.trans (B.plots _ n s (fun z => (f z,0)) x rfl)

theorem high (k q : ℕ) : (B.vacant k q).high = B.slice 1 := by
  ext x
  simp only [Trace.high,iUnion_of_empty,union_empty,notMem_empty,not_false_eq_true,and_true,mem_image,
    slice,mem_range]
  constructor
  · rintro ⟨⟨y,t⟩,ht,h⟩
    change t = 1 at ht
    subst t
    exact ⟨y,h⟩
  rintro ⟨y,h⟩
  exact ⟨(y,1),rfl,h⟩

theorem region (k q : ℕ) : (B.vacant k q).region = range B.j := by
  simp only [Trace.region,iUnion_of_empty,union_empty]; rfl

open Single.EndPiece (quarter quarterEmb quarterNear quarterPlots)

theorem shortEnd :
    ∃ P, IsEnd A ∅ (B.slice 0) (range B.j) P ∧
    ∀ x t, ∃ y : ↥P.base, y.val = B.j (x,0) ∧ P.map (y,t) = B.j (x,quarter t) := by
  have valid : Single.EndPiece.valid A (range B.j) (B.j ∘ Prod.map id quarter) :=
    Single.EndPiece.restrict (P := charts B.M.smooth) B.emb Subset.rfl
      .id quarterEmb quarterNear quarterPlots (fun _ => self_mem_nhdsWithin)
      (fun _ _ => B.plots _)
  have q0 : quarter 0 = 0 := Subtype.ext (zero_div _)
  obtain ⟨P,hP,coord⟩ := Single.EndPiece.realize valid (Y := B.slice 0) (by
    change range (fun x => B.j (x,quarter 0)) = B.slice 0
    rw [q0]
    rfl)
  refine ⟨P,hP,fun x t => ?_⟩
  obtain ⟨y,hy,e⟩ := coord x t
  exact ⟨y,hy.trans (congrArg (fun u => B.j (x,u)) q0),e⟩

def turnTube : Tube A where
  M := B.M
  j p := B.j (p.1,unitInterval.symm p.2)
  emb := B.emb.comp (IsEmbedding.id.prodMap unitInterval.symmHomeomorph.isEmbedding)
  plots := by
    intro z n s f x _
    have h : ambient Subtype.val s (Prod.snd ∘ f) x ↔
        ambient Subtype.val s (unitInterval.symm ∘ Prod.snd ∘ f) x :=
      ⟨ProductRegion.symm_plot,fun v => by
        simpa [Function.comp_def] using ProductRegion.symm_plot v⟩
    exact (and_congr Iff.rfl h).trans
      (B.plots _ n s (fun y => ((f y).1,unitInterval.symm (f y).2)) x rfl)

def unchanged (k q : ℕ) : (B.vacant k q).Replacement where
  M := B.M.toBody
  compact := B.M.closed.1
  upper x := B.j (x,1)
  emb := B.emb.comp (isEmbedding_graph continuous_const)
  image := (B.high k q).symm
  smooth := by
    intro y n s f x _
    have h : ambient Subtype.val s (fun _ => (1:I)) x :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 1,contDiffOn_const,Filter.EventuallyEq.rfl⟩
    exact (and_iff_left h).symm.trans (B.plots _ n s (fun z => (f z,1)) x rfl)
  side := B.M.closed.2.symm
  keep := Subtype.val
  insert i := Fin.elim0 i
  kept := IsEmbedding.subtypeVal
  inserted i := Fin.elim0 i
  apart i := Fin.elim0 i
  keepSmooth _ _ _ _ _ _ := Iff.rfl
  insertSmooth i := Fin.elim0 i
  meet _ i := Fin.elim0 i
  quotientMap := by
    let f : B.M.X → ↥(B.vacant k q).keptSet := fun y =>
      ⟨y,by simp only [Trace.keptSet,iUnion_of_empty,compl_empty]; exact mem_univ _⟩
    apply IsQuotientMap.of_inverse (f := Sum.inl ∘ f)
    · exact continuous_inl.comp (continuous_id.subtype_mk _)
    · exact continuous_sum_dom.mpr ⟨continuous_subtype_val,continuous_iff_continuousAt.mpr fun p => Fin.elim0 p.1⟩
    exact fun _ => rfl
  oldEnd _ := rfl
  newEnd i := Fin.elim0 i
  width := 1
  pos := zero_lt_one
  seam i := Fin.elim0 i
  product i := Fin.elim0 i
  center i := Fin.elim0 i
  sides i := Fin.elim0 i

theorem rounded {k q : ℕ} (dim : k+q = d+1) : Rounded (B.vacant k q) := by
  obtain ⟨P,hP,atP⟩ := B.shortEnd
  obtain ⟨Q,hQ,atQ⟩ := B.turnTube.shortEnd
  have im : range B.turnTube.j = range B.j := by
    change range (B.j ∘ Prod.map id unitInterval.symm) = _
    rw [range_comp,(Function.surjective_id.prodMap unitInterval.symm_bijective.2).range_eq,image_univ]
  have hi : B.turnTube.slice 0 = B.slice 1 := by
    change range (fun x => B.j (x,unitInterval.symm 0)) = _
    rw [unitInterval.symm_zero]; rfl
  refine ⟨{
    dim := dim
    H := B.unchanged k q
    rimChart := fun i => Fin.elim0 i
    original := fun z _ _ => B.plots z
    added := fun i => Fin.elim0 i
    glue := fun i => Fin.elim0 i
    tube := fun i => Fin.elim0 i
    room := fun i => Fin.elim0 i
    collared := fun i => Fin.elim0 i
    apart := fun i => Fin.elim0 i
    inside := fun i => Fin.elim0 i
    localize := fun i => Fin.elim0 i
    separate := fun i => Fin.elim0 i
    start := P
    finish := Q
    bottom := by rw [B.region]; exact hP
    top := by rw [B.region,B.high,← hi,← im]; exact hQ
    exterior := ?_ }⟩
  refine ⟨1/4,by norm_num,by norm_num,fun x _ t => ?_⟩
  obtain ⟨y,hy,ey⟩ := atP x t
  obtain ⟨z,hz,ez⟩ := atQ x t
  change z.val = B.j (x,unitInterval.symm 0) at hz
  rw [unitInterval.symm_zero] at hz
  refine ⟨⟨y,hy,fun u hu => ?_⟩,⟨z,hz,fun u hu => ?_⟩⟩
  · rw [ey,show quarter t = u from Subtype.ext (show t.val/4 = u.val by linarith)]
    rfl
  rw [ez]
  change B.j (x,unitInterval.symm (quarter t)) = B.j (x,u)
  rw [show unitInterval.symm (quarter t) = u from
    Subtype.ext (show 1-t.val/4 = u.val by linarith)]

theorem move (zero : c i = 0) (lo : B.slice 0 = s.2.top) (hi : t.2.base = B.slice 1)
    (reg : t.2.regular A) (cp : IsCompact t.2.base)
    (meet : s.1 ∩ range B.j = B.slice 0)
    (join : (s.1 ∪ range B.j) ∩ range t.2.map = B.slice 1)
    (step : t.1 = s.1 ∪ range B.j ∪ range t.2.map) : Move A ρ c i s t := by
  unfold Move
  rw [zero]
  refine ⟨B.vacant _ _,?_⟩
  rw [B.high,B.region]
  exact ⟨hi,B.level 1,lo,reg,cp,meet,join,step,fun h => B.rounded (by omega),fun h => by omega⟩
end Tube

open C3_1 JointTopology.Surgery.TraceCharts.Prepared
open private collarPush from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleOrder
open Reorder.Sort
variable {M N : Closed.{0} d} {C : Cobordism M N}

namespace Place
variable (E : Place A C)

theorem high_level : Trace.smoothLevel (A := A) (S := ∅) E.high := by
  have h := faceEmb C.outgoing
  refine ⟨N.toBody,_,N.closed.1,E.emb.comp h,rfl,?_,N.closed.2.symm⟩
  intro z n s f x _
  exact (paramPlots (faceParam C.outgoing) h f x).trans
    (E.plots _ n s (C.outgoing.map ∘ f) x rfl)

def tube (p : SurgeryData.Cylinder C) : Tube A :=
  ⟨M,E.e ∘ p.j,E.emb.comp p.product.1.1.toIsEmbedding,
    fun z n s f x hx => (p.product.1.2 z n s f x hx).trans
      (E.plots _ n s (p.j ∘ f) x rfl)⟩

theorem cylinder (p : SurgeryData.Cylinder C) :
    ∃ B : Tube A, B.slice 0 = E.low ∧ B.slice 1 = E.high ∧ range B.j = range E.e := by
  refine ⟨E.tube p,?_,?_,?_⟩
  · exact congrArg range (funext fun y => congrArg E.e (p.base y))
  · change range (E.e ∘ fun x => p.j (x,1)) = _
    rw [range_comp,p.top,high,range_comp]
  change range (E.e ∘ p.j) = _
  rw [range_comp,p.product.2.range_eq,image_univ]

open Ends in
theorem peelMotion (J : Collar M.smooth C.W C.incoming.map)
    {g : C.W.X → C.W.X} (hg : IsSmoothEmbedding C.W.smooth C.W.smooth g)
    {a : ℝ} (ha : a ∈ Ioo 0 J.width)
    (im : range g = (strip J a)ᶜ)
    (base : ∀ x, g (C.incoming.map x) = J.j (x,⟨a,ha.1.le,ha.2⟩))
    (fix : ∀ y, g (C.outgoing.map y) = C.outgoing.map y) :
    ∃ F : Place A C, Labels.moves (range E.e) E.e F.e ∧
      F.low = (E.restrict (D := C) hg).low ∧ F.high = (E.restrict (D := C) hg).high ∧
      range F.e = range (E.e ∘ g) := by
  let := C.compact
  let j : M.X × I → C.W.X := fun p => J.j (p.1,time J ha (unitInterval.symm p.2))
  have endj (x) : j (x,1) = C.incoming.map x := by
    unfold j; simp only [unitInterval.symm_one]
    rw [show time J ha 0 = ⟨0,le_rfl,J.pos⟩ from Subtype.ext (mul_zero _),J.base]
  let S : HandleData.Layer C.W C.W M := {
    old := g
    foot := C.incoming.incl
    clopen := C.incoming.components
    footEmb := ⟨(faceParam C.incoming).sm,(faceParam C.incoming).inj,(faceParam C.incoming).imm,
        (faceEmb C.incoming).toHomeomorph,fun _ => rfl⟩
    oldEmb := hg
    strip := j
    stripEmb := J.product.1.isEmbedding.comp (IsEmbedding.id.prodMap
      ((time_emb J ha).comp unitInterval.symmHomeomorph.isEmbedding))
    product := by
      intro z n s f x _
      have e : ambient Subtype.val s (Prod.snd ∘ f) x ↔
          ambient Subtype.val s (unitInterval.symm ∘ Prod.snd ∘ f) x :=
        ⟨ProductRegion.symm_plot,fun h => by simpa [Function.comp_def] using ProductRegion.symm_plot h⟩
      exact (and_congr Iff.rfl (e.trans (time_smooth J ha _ n s _ x rfl))).trans
        (J.product.2 _ n s (fun w => ((f w).1,time J ha (unitInterval.symm (f w).2))) x rfl)
    bottom := by
      intro x
      change J.j (x,time J ha (unitInterval.symm 0)) = g (C.incoming.map x)
      rw [unitInterval.symm_zero,base,show time J ha 1 = ⟨a,ha.1.le,ha.2⟩ from Subtype.ext (mul_one _)]
    meet := by
      intro z
      rw [im]
      have iff : j z ∈ strip J a ↔ a * (1-z.2.val) < a := by
        constructor
        · rintro ⟨p,hp,ep⟩
          rw [J.product.1.injective ep] at hp; exact hp
        exact fun h => ⟨_,h,rfl⟩
      rw [mem_compl_iff,iff]
      constructor
      · intro h
        apply Subtype.ext
        change z.2.val = 0
        nlinarith [ha.1,z.2.property.1]
      intro e; rw [e]; norm_num
    cover := by
      rw [im]
      apply eq_univ_of_forall
      intro y
      by_cases h : y ∈ strip J a
      · obtain ⟨⟨x,t⟩,ht,rfl⟩ := h
        let v : I := ⟨t.val/a,div_nonneg t.property.1 ha.1.le,
          (div_le_one ha.1).mpr (show t.val < a from ht).le⟩
        refine .inl ⟨(x,unitInterval.symm v),?_⟩
        change J.j (x,time J ha (unitInterval.symm (unitInterval.symm v))) = _
        rw [unitInterval.symm_symm,show time J ha v = t from Subtype.ext (mul_div_cancel₀ _ ha.1.ne')]
      exact .inr h
    top := by
      intro z
      change J.j _ ∈ boundary C.W.smooth ↔ _
      rw [J.inward]
      change a*(1-z.2.val) = 0 ↔ z.2 = 1
      rw [mul_eq_zero,or_iff_right ha.1.ne',sub_eq_zero,eq_comm,Subtype.ext_iff]; rfl }
  obtain ⟨e,he,mo,lo,hi⟩ := Labels.layerMotion S
  have lower (x) : e.symm (C.incoming.map x) = C.incoming.map x :=
    e.symm_apply_eq.mpr ((lo x).trans (endj x)).symm
  have upper (x) : e.symm (C.outgoing.map x) = C.outgoing.map x := by
    apply e.symm_apply_eq.mpr
    have h : S.old (C.outgoing.map x) ∈ boundary C.W.smooth :=
      by change g _ ∈ _; rw [fix]; exact (C.outgoing.incl x).property
    exact ((hi _ h).trans (fix x)).symm
  let G := E.restrict (D := C) hg
  let F : Place A C := {
    e := G.e ∘ e.symm
    emb := G.emb.comp e.symm.isEmbedding
    plots := by
      intro z n s f x _
      have h := DGlue.diffeoPlots he (e.symm ∘ f) x
      rw [show (e : C.W.X → _) ∘ e.symm ∘ f = f from funext fun _ => e.apply_symm_apply _] at h
      exact h.symm.trans (G.plots _ n s _ x rfl) }
  refine ⟨F,?_,congrArg range (funext fun x => congrArg G.e (lower x)),
    congrArg range (funext fun x => congrArg G.e (upper x)),?_⟩
  · have h := (mo.symm.pre e.symm.isEmbedding).post E.emb
    rwa [show E.e ∘ e ∘ e.symm = E.e from funext fun _ => congrArg E.e (e.apply_symm_apply _)] at h
  change range (G.e ∘ e.symm) = range G.e
  rw [range_comp,e.symm.surjective.range_eq,image_univ]

open Ends in
theorem peel :
    ∃ (B : Tube A) (F : Place A C), B.slice 0 = E.low ∧ B.slice 1 = F.low ∧
      F.high = E.high ∧ range B.j ∩ range F.e = F.low ∧
      range B.j ∪ range F.e = range E.e ∧ Labels.moves (range E.e) E.e F.e := by
  let := M.closed.1
  let := N.closed.1
  obtain ⟨D⟩ := (fromCob C).collars
  change Collared C at D
  obtain ⟨δ,hδ,hsep⟩ := DCollar.disjointStrips (X := M.toBody) (Y := N.toBody)
    D.left D.right (sepMaps C)
  obtain ⟨g,a,ha,_,hg,im,base,fix⟩ := collarPush (A := M) C.compact D.left δ hδ
  let F := E.restrict (D := C) hg
  let j : M.X × I → C.W.X := fun z => D.left.j (z.1,time D.left ha z.2)
  let B : Tube A := {
    M := M
    j := E.e ∘ j
    emb := E.emb.comp (D.left.product.1.isEmbedding.comp
      (IsEmbedding.id.prodMap (time_emb D.left ha)))
    plots := by
      intro z n s f x _
      exact (and_congr Iff.rfl (time_smooth D.left ha _ n s (Prod.snd ∘ f) x rfl)).trans
        ((D.left.product.2 _ n s (fun y => ((f y).1,time D.left ha (f y).2)) x rfl).trans
          (E.plots _ n s (j ∘ f) x rfl)) }
  have top : range (g ∘ C.incoming.map) = (slab D.left ha).top :=
    (congrArg range (funext base)).trans (slab_top D.left ha).symm
  have imj : range j = strip D.left a ∪ range (g ∘ C.incoming.map) := by
    rw [top,← slab_range]
    let u := Prod.map (coord D.left) (id : I → I)
    have e : j = (slab D.left ha).map ∘ u := funext fun z => (slab_at D.left ha z.1 z.2).symm
    rw [e]; erw [range_comp,((coord D.left).surjective.prodMap Function.surjective_id).range_eq,image_univ]
  obtain ⟨P,mo,lowP,highP,imP⟩ := E.peelMotion D.left hg ha im base (fun y =>
    fix _ (disjoint_right.mp hsep ⟨_,hδ,D.right.base y⟩))
  refine ⟨B,P,?_,?_,?_,?_,?_,mo⟩ <;> try rw [lowP]
  all_goals try rw [imP]
  all_goals try rw [highP]
  · apply congrArg range
    funext x
    change E.e (D.left.j (x,time D.left ha 0)) = E.e (C.incoming.map x)
    rw [show time D.left ha 0 = ⟨0,le_rfl,D.left.pos⟩ from Subtype.ext (mul_zero _),D.left.base]
  · apply congrArg range
    funext x
    change E.e (D.left.j (x,time D.left ha 1)) = E.e (g (C.incoming.map x))
    rw [base,show time D.left ha 1 = ⟨a,ha.1.le,ha.2⟩ from Subtype.ext (mul_one _)]
  · apply congrArg range
    funext x
    have hx : C.outgoing.map x ∈ strip D.right δ := ⟨_,hδ,D.right.base x⟩
    exact congrArg E.e (fix _ (disjoint_right.mp hsep hx))
  · change range (E.e ∘ j) ∩ range (E.e ∘ g) = range (E.e ∘ g ∘ C.incoming.map)
    rw [range_comp,range_comp E.e g,range_comp E.e (g ∘ _),← image_inter E.emb.injective]
    apply congrArg (image E.e)
    rw [imj,union_inter_distrib_right,inter_eq_self_of_subset_left (range_comp_subset_range _ _),
      im,inter_compl_self,empty_union]
  change range (E.e ∘ j) ∪ range (E.e ∘ g) = _
  rw [range_comp,range_comp E.e g,← image_union,imj,union_assoc,
    union_eq_self_of_subset_left (range_comp_subset_range _ _),im,union_compl_self,image_univ]

structure Fits (s t : State X) : Prop where
  start : E.low = s.2.top
  finish : t.2.base = E.high
  reg : t.2.regular A
  cp : IsCompact t.2.base
  meet : s.1 ∩ range E.e = E.low
  join : (s.1 ∪ range E.e) ∩ range t.2.map = E.high
  step : t.1 = s.1 ∪ range E.e ∪ range t.2.map

variable {E}

theorem Fits.product (h : E.Fits s t) (p : SurgeryData.Cylinder C) (hi : c i = 0) :
    Move A ρ c i s t := by
  obtain ⟨B,l,r,e⟩ := E.cylinder p
  apply B.move hi (l.trans h.start) (h.finish.trans r.symm) h.reg h.cp
  · rw [e,l,h.meet]
  · rw [e,r,h.join]
  rw [e,h.step]

omit [TopologicalSpace X] in
theorem advance {P V W Z L H : Set X} (lo : L ⊆ V)
    (meet : P ∩ Z = L) (cut : V ∩ W = H) (cover : V ∪ W = Z) :
    P ∩ V = L ∧ (P ∪ V) ∩ W = H ∧ P ∪ V ∪ W = P ∪ Z := by
  subst Z H
  refine ⟨subset_antisymm ((inter_subset_inter_right _ subset_union_left).trans meet.subset)
    (subset_inter (meet.symm.subset.trans inter_subset_left) lo),?_,union_assoc _ _ _⟩
  exact subset_antisymm (fun x hx => ⟨hx.1.elim
    (fun hp => lo (meet.subset ⟨hp,Or.inr hx.2⟩)) id,hx.2⟩)
    (inter_subset_inter_left _ subset_union_right)

theorem Fits.prepend (h : E.Fits s t) (zero : c i = 0) :
    ∃ (F : Place A C) (v : State X), Labels.moves (range E.e) E.e F.e ∧ Move A ρ c i s v ∧ F.Fits v t := by
  obtain ⟨B,G,b0,b1,gh,bm,bc,mo⟩ := E.peel
  obtain ⟨D,F,d0,d1,fh,dm,dc,mp⟩ := G.peel
  obtain ⟨P,p0,p1,pr,r,cp⟩ := D.slab
  have sub (T : Tube A) : T.slice 0 ⊆ range T.j := fun _ ⟨x,hx⟩ => ⟨(x,0),hx⟩
  obtain ⟨m1,m2,e1⟩ := advance (b0 ▸ sub B : E.low ⊆ range B.j) h.meet bm bc
  obtain ⟨m3,m4,e2⟩ := advance (d0 ▸ sub D : G.low ⊆ range D.j) m2 dm dc
  let v : State X := (s.1 ∪ range B.j ∪ range D.j,P)
  have eq : v.1 ∪ range F.e = s.1 ∪ range E.e := e2.trans e1
  refine ⟨F,v,mo.chain mp,B.move zero (b0.trans h.start) (p0.trans (d0.trans b1.symm)) r cp
    (m1.trans b0.symm) ?_ ?_,d1.symm.trans p1.symm,?_,h.reg,h.cp,m4,?_,?_⟩
  · change _ ∩ range P.map = _
    rw [pr,m3,b1]
  · change _ = _ ∪ range P.map
    rw [pr]
  · rw [fh,gh,h.finish]
  · rw [eq,fh,gh,h.join]
  rw [eq,h.step]

theorem Fits.products (h : E.Fits s t) (p : SurgeryData.Cylinder C) (lt : i < j)
    (zero : ∀ n, i ≤ n → n < j → c n = 0) : Walk A ρ c i j s t := by
  generalize he : j-i = n
  induction n using Nat.strong_induction_on generalizing i s E with
  | h n ih =>
    by_cases hij : i+1 = j
    · subst j; exact (h.product p (zero _ le_rfl lt)).walk
    obtain ⟨F,v,mo,m,r⟩ := h.prepend (ρ := ρ) (zero i le_rfl lt)
    apply m.walk.append _ (by omega) (show i+1 ≤ j by omega)
    exact ih (j-(i+1)) (by omega) r (by omega) (fun n hn => zero n (by omega)) rfl

variable {K : Closed.{0} d} {L : Cobordism M K} {R : Cobordism K N}

theorem cut (E : Place A C) (b : Cut L R C) :
    ∃ (G : Place A L) (F : Place A R),
      G.e = E.e ∘ b.i ∧ F.e = E.e ∘ b.j ∧ G.low = E.low ∧ F.high = E.high ∧ F.low = G.high ∧
      range G.e ∩ range F.e = G.high ∧ range G.e ∪ range F.e = range E.e := by
  let G := E.restrict (D := L) b.left
  let F := E.restrict (D := R) b.right
  refine ⟨G,F,rfl,rfl,congrArg range (congrArg (E.e ∘ ·) b.base),
    congrArg range (congrArg (E.e ∘ ·) b.top),
    congrArg range (congrArg (E.e ∘ ·) (funext b.link).symm),?_,?_⟩
  · ext x
    constructor
    · rintro ⟨⟨y,rfl⟩,z,h⟩
      obtain ⟨w,rfl,_⟩ := (b.meet y z).mp (E.emb.injective h.symm)
      exact ⟨w,rfl⟩
    rintro ⟨w,rfl⟩
    exact ⟨⟨_,rfl⟩,⟨R.incoming.map w,congrArg E.e (b.link w).symm⟩⟩
  change range (E.e ∘ b.i) ∪ range (E.e ∘ b.j) = _
  rw [range_comp,range_comp,← image_union,b.cover,image_univ]

theorem Fits.split (h : E.Fits s t) (b : Cut L R C) :
    ∃ (G : Place A L) (F : Place A R) (v : State X),
      G.e = E.e ∘ b.i ∧ Labels.moves (range E.e) (E.e ∘ b.j) F.e ∧ G.Fits s v ∧ F.Fits v t := by
  obtain ⟨G,Y,gi,yj,gl,yh,yl,gm,gc⟩ := E.cut b
  obtain ⟨B,F,bl,bh,fh,bm,bc,mp⟩ := Y.peel
  rw [yj] at mp
  obtain ⟨P,p0,p1,pr,r,cp⟩ := B.slab
  obtain ⟨m1,m2,e1⟩ := advance (gl ▸ G.low_sub : E.low ⊆ range G.e) h.meet gm gc
  have sub : G.high ⊆ range B.j := by
    rw [← yl,← bl]; exact fun _ ⟨x,hx⟩ => ⟨(x,0),hx⟩
  obtain ⟨m3,m4,e2⟩ := advance sub m2 bm bc
  let v : State X := (s.1 ∪ range G.e ∪ range B.j,P)
  have eq : v.1 ∪ range F.e = s.1 ∪ range E.e := e2.trans e1
  refine ⟨G,F,v,gi,mp.mono (range_comp_subset_range _ _),⟨gl.trans h.start,p0.trans (bl.trans yl),r,cp,m1.trans gl.symm,?_,?_⟩,
    bh.symm.trans p1.symm,?_,h.reg,h.cp,m4,?_,?_⟩
  · change _ ∩ range P.map = _
    rw [pr,m3]
  · change _ = _ ∪ range P.map
    rw [pr]
  · rw [fh,yh,h.finish]
  · rw [eq,fh,yh,h.join]
  rw [eq,h.step]

open DualData
def flip (E : Place A C) : Place A (turn C) := ⟨E.e,E.emb,E.plots⟩

theorem peelTop (E : Place A C) :
    ∃ (F : Place A C) (B : Tube A), Labels.moves (range E.e) E.e F.e ∧ B.slice 1 = E.high ∧ B.slice 0 = F.high ∧
      F.low = E.low ∧ range F.e ∩ range B.j = F.high ∧
      range F.e ∪ range B.j = range E.e := by
  obtain ⟨D,G,d0,d1,gl,gm,gc,mo⟩ := E.flip.peel
  let u := Prod.map (id : D.M.X → D.M.X) unitInterval.symm
  let B := D.turnTube
  have im : range B.j = range D.j := by
    change range (D.j ∘ u) = _
    have surj : Function.Surjective u := Function.surjective_id.prodMap unitInterval.symmHomeomorph.surjective
    rw [range_comp,surj.range_eq,image_univ]
  refine ⟨G.flip,B,mo,?_,?_,gl,?_,?_⟩
  · change range (fun x => D.j (x,unitInterval.symm 1)) = _
    rw [unitInterval.symm_one]; exact d0
  · change range (fun x => D.j (x,unitInterval.symm 0)) = _
    rw [unitInterval.symm_zero]; exact d1
  · rw [im,inter_comm]; exact gm
  rw [im,union_comm]; exact gc

theorem Fits.postpend (h : E.Fits s t) (zero : c i = 0) :
    ∃ (F : Place A C) (v : State X), Labels.moves (range E.e) E.e F.e ∧ F.Fits s v ∧ Move A ρ c i v t := by
  obtain ⟨G,B,mo,b1,b0,gl,bm,bc⟩ := E.peelTop
  obtain ⟨F,D,mp,d1,d0,fl,dm,dc⟩ := G.peelTop
  obtain ⟨P,p0,p1,pr,r,cp⟩ := D.slab
  obtain ⟨m1,m2,e1⟩ := advance (gl ▸ G.low_sub : E.low ⊆ range G.e) h.meet bm bc
  obtain ⟨m3,m4,e2⟩ := advance (fl ▸ F.low_sub : G.low ⊆ range F.e) (m1.trans gl.symm) dm dc
  let v : State X := (s.1 ∪ range F.e ∪ range D.j,P)
  have eq : v.1 ∪ range B.j = s.1 ∪ range E.e := (congrArg (· ∪ range B.j) e2).trans e1
  refine ⟨F,v,mo.chain mp,⟨fl.trans (gl.trans h.start),p0.trans d0,r,cp,m3.trans fl.symm,?_,?_⟩,
    B.move zero (b0.trans (p1.trans d1).symm) (h.finish.trans b1.symm) h.reg h.cp ?_ ?_ ?_⟩
  · change _ ∩ range P.map = _
    rw [pr,m4]
  · change _ = _ ∪ range P.map
    rw [pr]
  · change (s.1 ∪ range F.e ∪ range D.j) ∩ _ = _
    rw [e2,m2,b0]
  · rw [eq,b1,h.join]
  rw [eq,h.step]

/-- A single simultaneous level on the whole placed cobordism. -/
def Realizes (E : Place A C) (ρ : Rule A) (k q n : ℕ) : Prop :=
  ∃ T : Trace A ∅ k q n, T.low = E.low ∧ T.high = E.high ∧ T.region = range E.e ∧ Rounded T ∧ ρ T

theorem Fits.pad (h : E.Fits s t) (lo : i ≤ k) (hi : k < j)
    (zero : ∀ n, i ≤ n → n < j → n ≠ k → c n = 0)
    {V : Set X} {orig : C.W.X → X} (motion : Labels.moves V orig E.e)
    (core : ∀ F : Place A C, Labels.moves V orig F.e → F.Realizes ρ k (d+1-k) (c k)) : Walk A ρ c i j s t := by
  revert motion
  generalize he : j-i = n
  induction n using Nat.strong_induction_on generalizing i j s t E with
  | h n ih =>
    intro motion
    by_cases a : i < k
    · obtain ⟨F,v,mo,m,r⟩ := h.prepend (ρ := ρ) (zero i le_rfl (by omega) a.ne)
      apply m.walk.append _ (by omega) (show i+1 ≤ j by omega)
      exact ih (j-(i+1)) (by omega) r a hi (fun n hn => zero n (by omega)) rfl (motion.chain mo)
    by_cases b : k+1 < j
    · obtain ⟨F,v,mo,r,m⟩ := h.postpend (ρ := ρ) (zero (j-1) (by omega) (by omega) (by omega))
      have last : Walk A ρ c (j-1) j v t := by
        simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using m.walk
      apply Walk.append _ last (by omega) (by omega)
      exact ih (j-1-i) (by omega) r lo (by omega) (fun n hn hn' => zero n hn (by omega)) rfl (motion.chain mo)
    obtain rfl : i = k := by omega
    obtain rfl : j = i+1 := by omega
    apply Move.walk
    obtain ⟨T,l,u,r,rd,label⟩ := core E motion
    refine ⟨T,?_⟩
    rw [l,u,r]
    exact ⟨h.finish,E.high_level,h.start,h.reg,h.cp,h.meet,h.join,h.step,fun _ => rd,fun _ => label⟩

open private cylinderOfBottom from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleOrder
open SurgeryData

theorem reverseProduct (p : Cylinder R) :
    initialProduct K R.W (fun z => p.j (z.1,unitInterval.symm z.2)) := by
  let u := (Homeomorph.refl K.X).prodCongr unitInterval.symmHomeomorph
  refine ⟨⟨p.product.1.1.comp u.isOpenEmbedding,?_⟩,p.product.2.comp u.surjective⟩
  intro z n s f x _
  refine Iff.trans ?_ (p.product.1.2 _ n s (u ∘ f) x rfl)
  refine and_congr Iff.rfl ⟨fun h => ProductRegion.symm_plot h,fun h => ?_⟩
  have e := ProductRegion.symm_plot (f := unitInterval.symm ∘ Prod.snd ∘ f) h
  rwa [show unitInterval.symm ∘ unitInterval.symm ∘ Prod.snd ∘ f = Prod.snd ∘ f from
    funext fun _ => unitInterval.symm_symm _] at e

open private endsRange from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderInterchange

theorem compress (b : Cut L R C) (p : Cylinder R) :
    ∃ e : L.W.X ≃ₜ C.W.X, IsDiffeomorphism L.W.smooth C.W.smooth e ∧
      range (e ∘ L.outgoing.map) = range C.outgoing.map ∧
      range (e ∘ L.incoming.map) = range C.incoming.map ∧ Labels.moves univ b.i e := by
  let := L.compact
  have eR := JointTopology.Surgery.Strip.embeddingPlots (A := R.W) (B := C.W) b.right
  have link (x) : b.j (p.j (x,0)) = b.i (L.outgoing.map x) := by
    rw [p.base,b.link]
  have upper : range (fun x => b.j (p.j (x,1))) = range C.outgoing.map := by
    change range (b.j ∘ fun x => p.j (x,1)) = _
    rw [range_comp,p.top,← range_comp,b.top]
  have inj := (eR.1.comp p.product.1.1.isEmbedding).injective
  let S : HandleData.Layer L.W C.W K := {
    old := b.i
    oldEmb := b.left
    foot := L.outgoing.incl
    clopen := L.outgoing.components
    footEmb := ⟨(faceParam L.outgoing).sm,(faceParam L.outgoing).inj,(faceParam L.outgoing).imm,
      (faceEmb L.outgoing).toHomeomorph,fun _ => rfl⟩
    strip := b.j ∘ p.j
    stripEmb := eR.1.comp p.product.1.1.isEmbedding
    product := fun z n s g x h =>
      (p.product.1.2 z n s g x h).trans (eR.2 _ n s (p.j ∘ g) x rfl)
    bottom := link
    meet := by
      intro z
      constructor
      · rintro ⟨y,hy⟩
        obtain ⟨x,_,hx⟩ := (b.meet _ _).mp hy
        exact congrArg Prod.snd (p.product.1.1.injective ((p.base x).trans hx).symm)
      intro h
      exact ⟨L.outgoing.map z.1,(link z.1).symm.trans (congrArg (b.j ∘ p.j) (Prod.ext rfl h.symm))⟩
    cover := by rw [range_comp,p.product.2.range_eq,image_univ,union_comm,b.cover]
    top := by
      intro z
      rw [endsRange,← upper]
      constructor
      · rintro (⟨x,hx⟩|⟨x,hx⟩)
        · obtain ⟨y,hy,_⟩ := (b.meet _ _).mp ((congrFun b.base x).trans hx)
          exact (disjoint_left.mp (sepMaps L) (mem_range_self x) ⟨_,hy⟩).elim
        exact congrArg Prod.snd (inj hx.symm)
      intro h
      exact Or.inr ⟨z.1,congrArg (b.j ∘ p.j) (Prod.ext rfl h.symm)⟩ }
  obtain ⟨e,he,mv,out,fix⟩ := Labels.layerMotion S
  have low : e ∘ L.incoming.map = C.incoming.map := by
    funext x
    have h : S.old (L.incoming.map x) = C.incoming.map x := congrFun b.base x
    exact (fix _ (by rw [h]; exact (C.incoming.incl x).property)).trans h
  exact ⟨e,he,(congrArg range (funext out)).trans upper,congrArg range low,mv⟩

theorem Fits.absorb (h : E.Fits s t) {M' N' : Closed.{0} d} {D : Cobordism M' N'}
    {e : D.W.X ≃ₜ C.W.X} (he : IsDiffeomorphism D.W.smooth C.W.smooth e)
    (out : range (e ∘ D.outgoing.map) = range C.outgoing.map)
    (inc : range (e ∘ D.incoming.map) = range C.incoming.map) :
    ∃ F : Place A D, F.e = E.e ∘ e ∧ F.Fits s t := by
  let F : Place A D := ⟨E.e ∘ e,E.emb.comp e.isEmbedding,fun _ n s f x _ =>
    (DGlue.diffeoPlots he f x).trans (E.plots _ n s (e ∘ f) x rfl)⟩
  have l : F.low = E.low := by
    change range (E.e ∘ e ∘ D.incoming.map) = _
    rw [range_comp,inc,low,range_comp]
  have r : F.high = E.high := by
    change range (E.e ∘ e ∘ D.outgoing.map) = _
    rw [range_comp,out,high,range_comp]
  have im : range F.e = range E.e := by
    change range (E.e ∘ e) = _
    rw [range_comp,e.surjective.range_eq,image_univ]
  exact ⟨F,rfl,l.trans h.start,h.finish.trans r.symm,h.reg,h.cp,by rw [im,l,h.meet],
    by rw [im,r,h.join],by rw [im,h.step]⟩

theorem emptyCylinder {xs} (p : Ordered C xs) (hx : xs = []) : Nonempty (Cylinder C) := by
  induction p with
  | product p _ => exact ⟨p⟩
  | group b =>
    have := b.positive
    simp at hx
    omega
  | @join M K N L R C xs ys b l r lt il ir =>
    obtain ⟨hl,hr⟩ := List.append_eq_nil_iff.mp hx
    obtain ⟨p⟩ := il hl
    obtain ⟨q⟩ := ir hr
    obtain ⟨e,he,out,inc,mm⟩ := compress b q
    apply cylinderOfBottom (X := M) (w := e ∘ p.j)
    · refine ⟨⟨e.isOpenEmbedding.comp p.product.1.1,?_⟩,e.surjective.comp p.product.2⟩
      intro z n s f x hx
      exact (p.product.1.2 z n s f x hx).trans (DGlue.diffeoPlots he (p.j ∘ f) x)
    · exact (congrArg range (funext fun x => congrArg e (p.base x))).trans inc
    change range (e ∘ fun x => p.j (x,1)) = _
    rw [range_comp,p.top,← range_comp,out]

theorem outsideCount {xs : List (ℕ × ℕ)} {n : ℕ}
    (h : ∀ x ∈ xs, x.1 ≠ n) : multiplicity xs n = 0 := by
  unfold multiplicity
  rw [List.filter_eq_nil_iff.mpr (by simpa using h)]
  rfl

def demand (V : Set X) {M N : Closed.{0} d} {C : Cobordism M N} {xs} (p : Ordered C xs) (orig : C.W.X → X)
    {i q n : ℕ} (T : Trace A ∅ i q n) : Prop :=
  match p with
  | .product _ _ => True
  | .group (k := k) (q := r) (n := m) b =>
    i = k → ∃ U : Trace A ∅ k r m, HEq T U ∧ Labels.batch b orig V U
  | .join cut l r _ =>
    demand V l (orig ∘ cut.i) T ∧ demand V r (orig ∘ cut.j) T

theorem vacantDemand (V : Set X) {xs} (p : Ordered C xs) (orig : C.W.X → X)
    {i q n : ℕ} (T : Trace A ∅ i q n) (h : ∀ x ∈ xs, x.1 ≠ i) :
    demand V p orig T := by
  induction p with
  | product => exact True.intro
  | @group M N C k r m f b =>
    intro e
    exact False.elim (h (k,r) (List.mem_replicate.mpr ⟨b.positive.ne',rfl⟩) e.symm)
  | join cut l r _ il ir =>
    simp only [List.forall_mem_append] at h
    exact ⟨il _ h.1,ir _ h.2⟩

theorem fulfill {L U : Set X} (D : Schedule A L U ∅ c) (V : Set X)
    {xs} (p : Ordered C xs) (orig : C.W.X → X)
    (pos : ∀ x ∈ xs, 0 < c x.1)
    (hd : ∀ i : Fin (d+2), 0 < c i.val → demand V p orig (D.trace i)) :
    Labels.ordered D V p orig := by
  induction p with
  | product => exact True.intro
  | @group M N C k r m f b =>
    let i : Fin (d+2) := ⟨k,by have := batch_dimension b; omega⟩
    have hi : 0 < c i.val := pos (k,r) (List.mem_replicate.mpr ⟨b.positive.ne',rfl⟩)
    obtain ⟨T,e,hT⟩ := hd i hi rfl
    exact ⟨i,T,rfl,e,hT⟩
  | join cut l r _ il ir =>
    simp only [List.forall_mem_append] at pos
    exact ⟨il _ pos.1 (fun i hi => (hd i hi).1),ir _ pos.2 (fun i hi => (hd i hi).2)⟩

def BatchLevels (A : Atlas X (d+1)) : Prop :=
  ∀ {M N : Closed.{0} d} {C : Cobordism M N} {k q n f},
    ∀ (b : HandleOrder.Batch k q C n f) (E : Place A C) (V : Set X) (orig : C.W.X → X),
      Labels.moves V orig E.e → ∃ T : Trace A ∅ k q n,
        T.low = E.low ∧ T.high = E.high ∧ T.region = range E.e ∧ Rounded T ∧ Labels.batch b orig V T

/-- Realize the indices in `[i,j)`. At a join of nonempty lists, split just
after the largest left index and take a collar from the right piece for the
intervening strip. A factor with no handles can be absorbed into its neighbor.
In either case the paths of placements compare the labels to `orig`. -/
theorem Fits.ordered {xs} (levels : BatchLevels A) (h : E.Fits s t)
    (p : Ordered C xs) (lt : i < j) (bounds : ∀ x ∈ xs, i ≤ x.1 ∧ x.1 < j) :
    ∀ {V : Set X} {orig : C.W.X → X}, Labels.moves V orig E.e →
      Walk A (demand V p orig) (multiplicity xs) i j s t := by
  intro V orig motion
  induction p generalizing i j s t with
  | product p _ => exact h.products p lt (by simp [multiplicity])
  | @group M N C k q n f b =>
    have mem : (k,q) ∈ List.replicate n (k,q) := List.mem_replicate.mpr ⟨b.positive.ne',rfl⟩
    obtain ⟨lo,hi⟩ := bounds _ mem
    refine h.pad lo hi ?_ motion ?_
    · intro m _ _ hm
      apply outsideCount
      intro x hx
      rw [List.eq_of_mem_replicate hx]
      exact Ne.symm hm
    intro F path
    have dim := batch_dimension b
    rw [show d+1-k = q by omega,show multiplicity (List.replicate n (k,q)) k = n by
      simp [multiplicity]]
    obtain ⟨T,l,u,g,rd,lab⟩ := levels b F V orig path
    exact ⟨T,l,u,g,rd,fun _ => ⟨T,HEq.rfl,lab⟩⟩
  | @join M K N L R C xs ys b l r sep il ir =>
    have ml := motion.pre (JointTopology.Surgery.Strip.embeddingPlots (A := L.W) (B := C.W) b.left).1
    have mr := motion.pre (JointTopology.Surgery.Strip.embeddingPlots (A := R.W) (B := C.W) b.right).1
    by_cases hy : ys = []
    · obtain ⟨q⟩ := emptyCylinder r hy
      obtain ⟨e,he,out,inc,mm⟩ := compress b q
      obtain ⟨F,fe,hF⟩ := h.absorb (D := L) he out inc
      have path : Labels.moves V (orig ∘ b.i) F.e := by
        rw [fe]
        exact ml.trans ((mm.post E.emb).mono motion.target)
      rw [hy,List.append_nil] at bounds
      rw [show multiplicity (xs ++ ys) = multiplicity xs by rw [hy,List.append_nil]]
      apply (il hF lt bounds path).strengthen
      intro a _ _ _ T ht
      have vac := vacantDemand V r (orig ∘ b.j) T (by simp [hy])
      exact ⟨ht,vac⟩
    by_cases hx : xs = []
    · obtain ⟨u⟩ := l.reverse
      obtain ⟨q⟩ := emptyCylinder u (by simp [hx])
      obtain ⟨e,he,out,inc,mm⟩ := compress b.reverse q
      obtain ⟨F,fe,hF⟩ := h.absorb (D := R) (e := e) he inc out
      have path : Labels.moves V (orig ∘ b.j) F.e := by
        rw [fe]
        exact mr.trans ((mm.post E.emb).mono motion.target)
      rw [hx,List.nil_append] at bounds
      rw [show multiplicity (xs ++ ys) = multiplicity ys by rw [hx,List.nil_append]]
      apply (ir hF lt bounds path).strengthen
      intro a _ _ _ T ht
      have vac := vacantDemand V l (orig ∘ b.i) T (by simp [hx])
      exact ⟨vac,ht⟩
    obtain ⟨x,hx'⟩ := List.exists_mem_of_ne_nil xs hx
    obtain ⟨y,hy'⟩ := List.exists_mem_of_ne_nil ys hy
    let m := (xs.map Prod.fst).toFinset.sup id + 1
    have left (z) (hz : z ∈ xs) : z.1 < m :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem hz)))
    have right (z) (hz : z ∈ ys) : m ≤ z.1 := by
      have pos := (sep x hx' z hz).1
      apply Nat.succ_le_of_lt
      apply (Finset.sup_lt_iff (by exact (Nat.zero_le _).trans_lt pos)).mpr
      intro a ha
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact (sep w hw z hz).1
    simp only [List.forall_mem_append] at bounds
    have im := (bounds.1 x hx').1.trans_lt (left x hx')
    have mj := (right y hy').trans_lt (bounds.2 y hy').2
    obtain ⟨G,F,v,gi,mf,g,f⟩ := h.split b
    rw [← gi] at ml
    have path := mr.trans (mf.mono motion.target)
    apply Walk.append (t := v) _ _ im.le mj.le
    · apply (il g im (fun z hz => ⟨(bounds.1 z hz).1,left z hz⟩) ml).strengthen
        (τRule := demand V (.join b l r sep) orig) (fun a _ ha _ T ht =>
          ⟨ht,vacantDemand V r _ T (fun z hz => (ha.trans_le (right z hz)).ne')⟩) |>.congr
      intro a _ ha
      have zero : multiplicity ys a = 0 := outsideCount fun z hz => (ha.trans_le (right z hz)).ne'
      simp only [multiplicity,List.filter_append,List.length_append] at zero ⊢
      omega
    apply (ir f mj (fun z hz => ⟨right z hz,(bounds.2 z hz).2⟩) path).strengthen
      (τRule := demand V (.join b l r sep) orig) (fun a ha _ _ T ht =>
        ⟨vacantDemand V l _ T (fun z hz => ((left z hz).trans_le ha).ne),ht⟩) |>.congr
    intro a ha _
    have zero : multiplicity xs a = 0 := outsideCount fun z hz => (left z hz).trans_le ha |>.ne
    simp only [multiplicity,List.filter_append,List.length_append] at zero ⊢
    omega

open Borders
variable {J : Collared C} {xs : List (ℕ × ℕ)}

def middlePlace (p : Relative J xs) :
    Place (patches C.W.smooth.smoothStructure.val) p.middle := by
  let e : Place (patches C.W.smooth.smoothStructure.val) C :=
    ⟨id,IsEmbedding.id,by rw [body_tests C.W]; intro z n s f x _; rfl⟩
  exact e.restrict p.smooth

theorem middleFits (p : Relative J xs) :
    (middlePlace p).Fits (range (start p).map,start p) (univ,finish p) := by
  let := N.closed.1
  refine ⟨(start_top p).symm,finish_base p,finish_regular p,?_,
    (meet_start p).trans (start_top p),(meet_finish p).trans (finish_base p),(cover p).symm⟩
  change IsCompact (finish p).base
  rw [finish_base]
  exact isCompact_range ((middlePlace p).emb.continuous.comp (faceEmb p.middle.outgoing).continuous)

theorem relativeWalk (p : Relative J xs)
    (levels : BatchLevels (patches C.W.smooth.smoothStructure.val)) :
    Walk (patches C.W.smooth.smoothStructure.val) (demand (range p.embed) p.layers p.embed) (multiplicity xs) 0 (d+2)
      (range (start p).map,start p) (univ,finish p) := by
  refine (middleFits p).ordered levels p.layers (by omega) ?_
    (Labels.moves.const (middlePlace p).emb (Subset.rfl))
  intro x hx
  have := (ordered_data p.layers).2 x hx
  omega

theorem relativeSchedule (p : Relative J xs)
    (levels : BatchLevels (patches C.W.smooth.smoothStructure.val)) :
    ∃ D : Schedule (patches C.W.smooth.smoothStructure.val)
        (range C.incoming.map) (range C.outgoing.map) ∅ (multiplicity xs),
      (∀ n, Rounded (D.trace n)) ∧ orderedList d (multiplicity xs) = xs ∧
      strip J.left p.a ⊆ range D.initial.map ∧
      strip J.right p.b ⊆ range (D.after (Fin.last (d+1))).map ∧
      Labels.ordered D (range p.embed) p.layers p.embed := by
  let := M.closed.1
  obtain ⟨ord,bd⟩ := order_counts p
  obtain ⟨D,l,r,rd,lab⟩ := (relativeWalk p levels).schedule bd (start_base p) (finish_top p)
    (start_regular p) (isCompact_range (faceEmb C.incoming).continuous)
  refine ⟨D,rd,ord,?_,?_,fulfill _ _ _ _ ?_ lab⟩
  · rw [l,start_range]; exact subset_union_left
  · rw [r,finish_range]; exact subset_union_left
  intro x hx
  apply List.length_pos_of_mem
  exact List.mem_filter.mpr ⟨hx,by simp⟩

end Place
end Stages

namespace Stages.Place
variable {X : Type} [TopologicalSpace X] {d : ℕ} {A : Atlas X (d+1)}

/-- Keep control over the support for the entire induction. At a join each
child can then be realized away from the other child's attaching region. -/
theorem batchModel {M N : Closed.{0} d} {C : Cobordism M N} {k q n f}
    (b : HandleOrder.Batch k q C n f) : BatchModel b := by
  induction b with
  | single S => exact BatchModel.single S
  | join cut l r apart il ir => exact BatchModel.join cut l r apart il ir

def LocalBatches (A : Atlas X (d+1)) : Prop :=
  ∀ {M N : Closed.{0} d} {C : Cobordism M N} {k q n f}
    (b : HandleOrder.Batch k q C n f) (E : Place A C),
    ∃ T : Trace A ∅ k q n, T.low = E.low ∧ T.high = E.high ∧ T.region = range E.e ∧
      Rounded T ∧ Labels.batch b E.e (range E.e) T

/-- Once all equal-index handles have been joined, take the whole incoming
level as the allowed support and retain both marked boundary maps. -/
theorem localBatches (W : Body.{0} (d+1)) :
    LocalBatches (patches W.smooth.smoothStructure.val) := by
  intro M N C k q n f b E
  exact BatchModel.realize (batchModel b) E

theorem LocalBatches.levels (h : LocalBatches A) : BatchLevels A := by
  intro M N C k q n f b E V orig path
  obtain ⟨T,l,u,r,rd,lab⟩ := h b E
  exact ⟨T,l,u,r,rd,lab.relocate path⟩
end Stages.Place

namespace Stages.Place
open Borders
variable {X : Type} [TopologicalSpace X] {d : ℕ} {M N : Closed.{0} d}
  {C : Cobordism M N} {J : Collared C}

theorem noLabels {A : Atlas X (d+1)} {L U c} (D : Schedule A L U ∅ c)
    (V : Set X) {xs} (p : Ordered C xs) (e : C.W.X → X) (hx : xs = []) :
    Labels.ordered D V p e := by
  induction p with
  | product => exact True.intro
  | group b =>
    have := b.positive
    simp at hx
    omega
  | join cut _ _ _ il ir =>
    obtain ⟨l,r⟩ := List.append_eq_nil_iff.mp hx
    rw [Labels.ordered]
    exact ⟨il _ l,ir _ r⟩

theorem productSchedule (p : Relative J []) :
    ∃ D : Schedule (patches C.W.smooth.smoothStructure.val)
        (range C.incoming.map) (range C.outgoing.map) ∅ (multiplicity []),
      (∀ n, Rounded (D.trace n)) ∧ orderedList d (multiplicity []) = [] ∧
      strip J.left p.a ⊆ range D.initial.map ∧
      strip J.right p.b ⊆ range (D.after (Fin.last (d+1))).map ∧
      Labels.ordered D (range p.embed) p.layers p.embed := by
  let := M.closed.1
  obtain ⟨ord,bd⟩ := order_counts p
  obtain ⟨cyl⟩ := emptyCylinder p.layers rfl
  have w := (middleFits p).products (ρ := fun _ => True) (c := multiplicity []) cyl
    (show 0 < d+2 by omega) (by simp [multiplicity])
  obtain ⟨D,l,r,rd,_⟩ := w.schedule bd (start_base p) (finish_top p)
    (start_regular p) (isCompact_range (Ends.base_emb J.left).continuous)
  refine ⟨D,rd,ord,?_,?_,noLabels _ _ _ _ rfl⟩
  · rw [l,start_range]; exact subset_union_left
  rw [r,finish_range]; exact subset_union_left
end Stages.Place

namespace Ordinary
open SmoothManifolds.CornerData SmoothManifolds.CornerProductData SmoothManifolds.CornerProducts
  SmoothManifolds.ModelData Filter
variable {X : Type} [TopologicalSpace X] {d n r : ℕ}

theorem linearPlot {Y : Type} (v : Y → Euclidean d)
    (e : Euclidean d ≃L[ℝ] Euclidean d) {s : Set (Euclidean n)} {f : s → Y} {x : s}
    (h : ambient v s f x) : ambient (e ∘ v) s f x := by
  obtain ⟨U,op,hx,g,hg,eq⟩ := h
  exact ⟨U,op,hx,e ∘ g,e.contDiff.comp_contDiffOn hg,
    eq.mono fun _ ht => congrArg e ht⟩

theorem changeChart (R : CornerManifold d X) {a b : CornerChart d X}
    (ha : a ∈ R.atlas) (hb : b ∈ R.atlas) {s : Set (Euclidean n)}
    {f : s → X} {x : s} (hf : ContinuousAt f x) (xa : f x ∈ a.2.source)
    (xb : f x ∈ b.2.source) (h : ambient (fun y => (a.2 y).val) s f x) :
    ambient (fun y => (b.2 y).val) s f x := by
  let t := a.2.symm.trans b.2
  have ht (y : X) (ya : y ∈ a.2.source) (yb : y ∈ b.2.source) :
      a.2 y ∈ t.source :=
    ⟨a.2.map_source ya,by change a.2.symm (a.2 y) ∈ b.2.source; rwa [a.2.left_inv ya]⟩
  obtain ⟨V,ov,hv,G,hG,eqG⟩ := (R.maximal.1.2 a ha b hb).1 ⟨_,ht _ xa xb⟩
  obtain ⟨U,ou,hx,g,hg,eq⟩ := h
  have xV : g x.val ∈ V := by rw [eq.eq_of_nhds]; exact hv
  have op := hg.continuousOn.isOpen_inter_preimage ou ov
  refine ⟨U ∩ g ⁻¹' V,op,⟨hx,xV⟩,G ∘ g,hG.comp (hg.mono inter_subset_left)
    (fun _ h => h.2),?_⟩
  filter_upwards [eq,hf (a.2.open_source.mem_nhds xa),hf (b.2.open_source.mem_nhds xb),
    continuous_subtype_val.continuousAt (op.mem_nhds ⟨hx,xV⟩)] with y ey ya yb yg
  change g y.val = (a.2 (f y)).val at ey
  have gy : g y.val ∈ V := yg.2
  rw [ey] at gy
  have e := eqG ⟨_,ht _ ya yb⟩ gy
  change G (a.2 (f y)).val = (b.2 (a.2.symm (a.2 (f y)))).val at e
  change G (g y.val) = (b.2 (f y)).val
  rw [ey,e,a.2.left_inv ya]

theorem corners (W : Body.{0} d) :
    ∃ R : CornerManifold d W.X,
      (∀ n (s : Set (Euclidean n)) f x, charts W.smooth s f x ↔ tests (cornerAtlas R) s f x) ∧
      ∀ a ∈ R.atlas, ∀ x ∈ a.2.source, modelDepth (a.2 x) =
        if x ∈ boundary W.smooth then 1 else 0 := by
  let E := ordinaryCoordinates d W.kind
  obtain ⟨R,_,hR⟩ := ordinary_corner_bridge W.smooth E
  have inc (c) (hc : c ∈ W.smooth.smoothStructure.val) :
      ordinaryCornerChart E c ∈ R.atlas := hR ⟨_,hc,rfl⟩
  refine ⟨R,?_,?_⟩
  · intro n s f x
    constructor
    · rintro ⟨h,hf⟩
      refine ⟨h,?_⟩
      rintro _ ⟨a,ha,rfl⟩ xa
      obtain ⟨c,hc,xc⟩ := W.smooth.smoothStructure.property.1.1 (f x)
      exact changeChart R (inc c hc) ha h (by simpa using xc) xa
        (linearPlot _ E.linearEquiv (hf c hc xc))
    rintro ⟨h,hf⟩
    refine ⟨h,fun c hc xc => ?_⟩
    have hp := hf _ ⟨_,inc c hc,rfl⟩ (by change f x ∈ (ordinaryCornerChart E c).2.source; simpa)
    have hh := linearPlot _ E.linearEquiv.symm hp
    change ambient (E.linearEquiv.symm ∘ E.linearEquiv ∘ fun y => (c y).val) s f x at hh
    simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using hh
  intro a ha x xa
  have depth (c) (hc : c ∈ W.smooth.smoothStructure.val) (xc : x ∈ c.source) :
      modelDepth (a.2 x) = if (c x).val ∈ SmoothManifolds.BoundaryData.modelFace d W.kind
        then 1 else 0 := by
    rw [SmoothManifolds.Corners.chart_depth R _ _ ha (inc c hc) x xa (by simpa using xc)]
    exact ordinaryCoordinates_depth _ _ _
  split
  · rename_i h
    obtain ⟨c,hc,xc,h⟩ := h
    exact (depth c hc xc).trans (ite_eq_left h)
  rename_i h
  obtain ⟨c,hc,xc⟩ := W.smooth.smoothStructure.property.1.1 x
  exact (depth c hc xc).trans (ite_eq_right fun e => h ⟨_,hc,xc,e⟩)

open Ends C3_1 JointTopology.Surgery.TraceCharts.Prepared Reorder.Sort

theorem endData {M : Closed.{0} d} {W : Body.{0} (d+1)} {i : M.X → W.X}
    (J : Collar M.smooth W i) :
    Trace.smoothLevel (A := patches W.smooth.smoothStructure.val) (S := ∅) (range i) ∧
    ∃ R, IsEnd (patches W.smooth.smoothStructure.val) ∅ (range i) univ R := by
  obtain ⟨r,hr⟩ : ∃ r, r ∈ Ioo 0 J.width := exists_between J.pos
  refine ⟨⟨M.toBody,i,M.closed.1,base_emb J,rfl,?_,M.closed.2.symm⟩,
    slab J hr,rfl,regular J hr,subset_univ _,?_,fun _ => Iff.rfl⟩
  · rw [body_tests]
    intro z n s f x _
    let t : Ico (0:ℝ) J.width := ⟨0,le_rfl,J.pos⟩
    have h : ambient Subtype.val s (fun _ => t) x :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,Filter.EventuallyEq.rfl⟩
    have e : J.j ∘ (fun y => (f y,t)) = i ∘ f := funext fun _ => J.base _
    rw [← e]
    exact (and_iff_left h).symm.trans (J.product.2 _ n s (fun y => (f y,t)) x rfl)
  rintro _ ⟨x,rfl⟩
  rw [nhdsWithin_univ,slab_range]
  have op : IsOpen (strip J r) :=
    J.product.1.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  exact Filter.mem_of_superset (op.mem_nhds ⟨_,hr.1,J.base x⟩) subset_union_left

def emptyRegion (X : Type) [TopologicalSpace X] : ProductRegion X where
  base := ∅
  map p := p.1.val
  emb := (IsOpenEmbedding.of_isEmpty _).isEmbedding
  zero _ := rfl

open private endsRange from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderInterchange

theorem collared {M N : Closed.{0} d} {C : Cobordism M N} (J : Collared C) :
    CollaredAtlas (patches C.W.smooth.smoothStructure.val)
      (range C.incoming.map) (range C.outgoing.map) ∅ := by
  obtain ⟨R,tests_eq,depth⟩ := corners C.W
  refine ⟨C.compact,sepMaps C,⟨R,?_,?_⟩,?_,emptyRegion _,rfl,?_,subset_univ _,?_,?_⟩
  · rw [body_tests]
    exact tests_eq
  · intro a ha x hx
    rw [depth a ha x hx,endsRange]
    simp
  · rintro Y (rfl|rfl)
    · exact endData J.left
    exact endData J.right
  · intro p; exact False.elim p.1.property
  · intro y hy; exact False.elim hy
  intro p; exact False.elim p.1.property

end Ordinary

namespace Seam
open Filter SmoothManifolds.ModelData JointTopology.Surgery JointTopology.Surgery.Radial
  JointTopology.Surgery.Strip JointTopology.Surgery.Strip.Readout
open scoped ContDiff
variable {d : ℕ} {W : Body.{0} (d+1)} {M : Closed.{0} d}
variable {j : M.X × I → W.X}

structure Coordinates (W : Body.{0} (d+1)) (M : Closed.{0} d) (j : M.X × I → W.X) where
  read : W.X → M.X × ℝ
  exactOn : ∀ p, read (j p) = (p.1,p.2.val)
  smooth : ∀ x, ∀ᶠ y in 𝓝 (j (x,0)), ∀ n (s : Set (Euclidean n)) f z, f z = y →
    charts W.smooth s f z → P M s (read ∘ f) z

theorem coordinates [Nonempty M.X] (ej : IsEmbedding j)
    (hj : ∀ z, matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (charts W.smooth) j z) :
    Nonempty (Coordinates W M j) := by
  let := M.closed.1
  obtain ⟨v,hv,plots⟩ := ambientModel W
  obtain ⟨Q⟩ := presentation M
  let b := fun p : M.X × I => (Q.j p.1,p.2.val)
  have test : ∀ n (s : Set (Euclidean n)) (g : s → M.X × I) x,
      ambient (v ∘ j) s g x → ambient b s g x := by
    intro n s g x h
    have hp := (hj _ n s g x rfl).mpr ((plots n s (j ∘ g) x).mpr h)
    obtain ⟨U,o,u,F,a,e⟩ := Q.push hp.1
    obtain ⟨V,p,w,G,c,t⟩ := hp.2
    refine ⟨U ∩ V,o.inter p,⟨u,w⟩,fun y => (F y,G y),
      (a.mono inter_subset_left).prodMk (c.mono inter_subset_right),?_⟩
    filter_upwards [e,t] with y l r
    exact Prod.ext l r
  obtain ⟨g,hg,agree⟩ := extendPlot (v ∘ j) (hv.continuous.comp ej.continuous)
    (hv.injective.comp ej.injective) b test
  let f := g ∘ v
  have eq (p) : f (j p) = (Q.j p.1,p.2.val) := agree p
  let k := fun y => (f y).1
  have mem (p) : k (j p) ∈ Q.W := by unfold k; rw [eq]; exact Q.mem _
  let q : W.X → Q.W := fun y => if h : k y ∈ Q.W then ⟨_,h⟩ else ⟨_,Q.mem (Classical.arbitrary _)⟩
  have val (y) (hy : k y ∈ Q.W) : (q y).val = k y := by simp [q,hy]
  have o : IsOpen (k ⁻¹' Q.W) := Q.ho.preimage (hg.continuous.comp hv.continuous).fst
  refine ⟨⟨fun y => (Q.r (q y),(f y).2),?_,?_⟩⟩
  · intro p
    have h : q (j p) = ⟨_,Q.mem p.1⟩ := Subtype.ext
      ((val _ (mem p)).trans (congrArg Prod.fst (eq p)))
    exact Prod.ext ((congrArg Q.r h).trans (Q.ret _)) (by change (f (j p)).2 = _; rw [eq])
  intro x
  filter_upwards [o.mem_nhds (mem (x,0))] with y hy
  rintro n s w z rfl hw
  obtain ⟨U,op,hz,G,hG,e⟩ := ambient_comp ((plots _ _ _ _).mp hw)
    isOpen_univ (mem_univ _) hg.contDiffOn
  refine ⟨Q.pull (f := q ∘ w) ⟨U,op,hz,_,hG.fst,?_⟩,U,op,hz,_,hG.snd,?_⟩
  · filter_upwards [e,hw.1 (o.mem_nhds hy)] with a ea ha
    exact (congrArg Prod.fst ea).trans (val _ ha).symm
  exact e.mono fun a ea => congrArg Prod.snd ea

open SmoothManifolds.InteriorInverse
variable (R : Coordinates W M j)

theorem inversePlot {r n} {Y : Body.{0} r} {a : ModelChart r Y.kind Y.X}
    (ha : a ∈ Y.smooth.smoothStructure.val) {s : Set (Euclidean n)}
    {g : s → Euclidean r} {x : s} (hg : ambient id s g x)
    (hx : g x ∈ (ambientChart a).target) :
    charts Y.smooth s ((ambientChart a).symm ∘ g) x := by
  have cg : ContinuousAt g x := by
    obtain ⟨U,o,m,F,d,e⟩ := hg
    exact (((d.continuousOn.continuousAt (o.mem_nhds m)).comp
      continuousAt_subtype_val)).congr e
  apply (DGlue.testChart Y.smooth ha s ((ambientChart a).symm ∘ g) x ((ambientChart a).map_target hx).1).mpr
  refine ⟨((ambientChart a).symm.continuousAt hx).comp cg,?_⟩
  obtain ⟨U,o,m,F,d,e⟩ := hg
  refine ⟨U,o,m,F,d,e.trans ?_⟩
  filter_upwards [cg ((ambientChart a).open_target.mem_nhds hx)] with y hy
  exact ((ambientChart a).right_inv hy).symm

theorem oneSided (x : M.X) {c : ModelChart d M.kind M.X}
    (hc : c ∈ M.smooth.smoothStructure.val) (xc : x ∈ (ambientChart c).source)
    (hj : ∀ z, matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (charts W.smooth) j z)
    {a : ModelChart (d+1) W.kind W.X} (ha : a ∈ W.smooth.smoothStructure.val)
    (xa : j (x,0) ∈ a.source)
    {F : Euclidean (d+1) → Euclidean (d+1)}
    (diff : DifferentiableAt ℝ F (ambientChart a (j (x,0))))
    (eq : ∀ᶠ y in 𝓝 (j (x,0)), F (ambientChart a y) = coords (L := M) c (R.read y)) :
    Function.Injective (fderiv ℝ F (ambientChart a (j (x,0)))) := by
  let e := ambientChart c
  let H := pack d
  let D := H.symm ⁻¹' ((univ : Set (Euclidean d)) ×ˢ Icc (0:ℝ) 1)
  let z : D := ⟨H (e x,0),by simp [D]⟩
  let u : D → Euclidean d := fun t => (H.symm t.val).1
  let v : D → I := fun t => ⟨(H.symm t.val).2,t.property.2⟩
  let p := fun t => (e.symm (u t),v t)
  have ux : u z = e x := by simp [u,z]
  have px : p z = (x,0) := Prod.ext (by change e.symm (u z) = x; rw [ux,e.left_inv xc])
    (Subtype.ext (by change (H.symm (H (e x,0))).2 = 0; rw [H.symm_apply_apply]))
  have hu : u z ∈ e.target := ux.symm ▸ e.map_source xc
  have cu : Continuous u := (H.symm.continuous.comp continuous_subtype_val).fst
  have hp : charts W.smooth D (j ∘ p) z :=
    (hj _ _ _ _ _ rfl).mp ⟨inversePlot (Y := M.toBody) hc (g := u)
      ⟨univ,isOpen_univ,mem_univ _,_,H.symm.contDiff.fst.contDiffOn,.rfl⟩ hu,
      univ,isOpen_univ,mem_univ _,_,H.symm.contDiff.snd.contDiffOn,.rfl⟩
  have atz : (j ∘ p) z = j (x,0) := congrArg j px
  obtain ⟨V,o,m,G,dG,eg⟩ := hp.2 a ha (atz.symm ▸ xa)
  have gz : G z.val = ambientChart a (j (x,0)) :=
    eg.eq_of_nhds.trans (congrArg (ambientChart a) atz)
  have ud : UniqueDiffOn ℝ D := H.symm.uniqueDiffOn_preimage_iff.mpr
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one))
  rw [← gz] at diff ⊢
  apply rightDerivative ud z ((dG.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)) diff
  rw [← atz] at eq
  filter_upwards [eg,hp.1.eventually eq,cu.continuousAt (e.open_target.mem_nhds hu)] with t ht he h
  change G t.val = ambientChart a ((j ∘ p) t) at ht
  rw [ht,he,Function.comp_apply,R.exactOn]
  change H (e (e.symm (u t)),(H.symm t.val).2) = _
  rw [e.right_inv h]
  exact H.apply_symm_apply _

def RegularAt (y : W.X) : Prop :=
  map R.read (𝓝 y) = 𝓝 (R.read y) ∧ (∃ U ∈ 𝓝 y, InjOn R.read U) ∧
  ∀ n (s : Set (Euclidean n)) f z, f z = y → ContinuousAt f z →
    (charts W.smooth s f z ↔ P M s (R.read ∘ f) z)

theorem interiorChart {r} {Y : Body.{0} r} {y : Y.X} (hy : y ∉ boundary Y.smooth) :
    ∃ a ∈ Y.smooth.smoothStructure.val, y ∈ (ambientChart a).source := by
  obtain ⟨a,ha,h⟩ := Y.smooth.smoothStructure.property.1.1 y
  exact ⟨a,ha,h,by
    by_contra h'
    exact hy ⟨_,ha,h,(SmoothManifolds.mem_modelFace_iff_not_mem_interior (a y)).mpr h'⟩⟩

theorem regularNear (hj : ∀ z, matchesAt (pair (charts M.smooth) (ambient Subtype.val))
    (charts W.smooth) j z) (x : M.X) (hx : j (x,0) ∉ boundary W.smooth) :
    ∀ᶠ y in 𝓝 (j (x,0)), RegularAt R y := by
  obtain ⟨a,ha,ay⟩ := interiorChart (Y := W) hx
  obtain ⟨c,hc,cx⟩ := interiorChart (Y := M.toBody) (y := x) (by
    rw [M.closed.2]; simp)
  let y := j (x,0)
  let e := ambientChart a
  let b := coords (L := M) c
  have by₀ : R.read y ∈ b.source := by
    unfold y; rw [R.exactOn]; exact ⟨⟨cx,mem_univ _⟩,mem_univ _⟩
  have pl : charts W.smooth univ (e.symm ∘ Subtype.val) ⟨e y,mem_univ _⟩ :=
    inversePlot (Y := W) ha ⟨univ,isOpen_univ,mem_univ _,id,contDiffOn_id,.rfl⟩ (e.map_source ay)
  have ey : (e.symm ∘ Subtype.val) (⟨e y,mem_univ _⟩ : ↥(univ : Set (Euclidean (d+1)))) = y :=
    e.left_inv ay
  obtain ⟨ct,U,o,m,F,hF,eq⟩ := encode (L := M) hc
    (by rw [Function.comp_apply,ey]; exact by₀.1.1.1) ((R.smooth x).self_of_nhds _ _ _ _ ey pl)
  let f : W.X → ↥(univ : Set (Euclidean (d+1))) := fun w => ⟨e w,mem_univ _⟩
  have cf : ContinuousAt f y := IsInducing.subtypeVal.continuousAt_iff.mpr (e.continuousAt ay)
  have ee : R.read ∘ (e.symm ∘ Subtype.val) ∘ f =ᶠ[𝓝 y] R.read :=
    (e.open_source.eventually_mem ay).mono fun _ hw => congrArg R.read (e.left_inv hw)
  have cr : ContinuousAt R.read y := (ct.comp cf).congr ee
  have he : ∀ᶠ w in 𝓝 y, F (e w) = b (R.read w) := by
    filter_upwards [cf.eventually eq,ee] with w hw ew
    exact hw.trans (congrArg b ew)
  obtain ⟨u,hu,eu,inv⟩ := smoothInverse o hF m
    (oneSided R x hc cx hj ha ay.1 ((hF.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)) he)
  let k := (e.trans u).trans b.symm
  have good : ∀ᶠ w in 𝓝 y, w ∈ k.source ∧ k w = R.read w ∧ R.read w ∈ b.source ∧
      u (e w) = b (R.read w) := by
    filter_upwards [he,e.open_source.mem_nhds ay,(e.continuousAt ay) (u.open_source.mem_nhds hu),
      cr (b.open_source.mem_nhds by₀)] with w hw e₁ e₂ e₃
    have v : u (e w) = b (R.read w) := by rw [eu]; exact hw
    exact ⟨⟨⟨e₁,e₂⟩,show u (e w) ∈ b.target by rw [v]; exact b.map_source e₃⟩,
      (congrArg b.symm v).trans (b.left_inv e₃),e₃,v⟩
  filter_upwards [eventually_eventually_nhds.mpr good,R.smooth x] with w gw sw
  obtain ⟨wk,kw,wb,v⟩ := gw.self_of_nhds
  have eg : R.read =ᶠ[𝓝 w] k := gw.mono fun _ h => h.2.1.symm
  refine ⟨(map_congr eg).trans ((k.map_nhds_eq wk).trans (by rw [kw])),
    ⟨_,gw,fun p hp q hq h => k.injOn hp.1 hq.1 (hp.2.1.trans (h.trans hq.2.1.symm))⟩,?_⟩
  rintro n s g z rfl cg
  refine ⟨sw _ _ _ _ rfl,fun h => ?_⟩
  have ht : b ((R.read ∘ g) z) ∈ u.target := by rw [Function.comp_apply,← v]; exact u.map_source wk.1.2
  have hg := (encode (L := M) (f := R.read ∘ g) (z := z) hc wb.1.1.1 h).2
  obtain ⟨V,op,l,G,dG,eqG⟩ := ambient_comp hg u.open_target ht inv
  refine (DGlue.testChart W.smooth ha s g z wk.1.1.1).mpr ⟨cg,V,op,l,G,dG,eqG.trans ?_⟩
  filter_upwards [cg.eventually gw] with t h
  exact (congrArg u.symm h.2.2.2.symm).trans (u.left_inv h.1.1.2)

abbrev base (j : M.X × I → W.X) := fun x => j (x,0)

theorem neighborhood (ej : IsEmbedding j)
    (hj : ∀ z, matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (charts W.smooth) j z)
    (inside : ∀ x, j (x,0) ∉ boundary W.smooth)
    {A : Set W.X} (ha : ∀ x, A ∈ 𝓝 (j (x,0))) :
    ∃ V : Set W.X, IsOpen V ∧ range (base (W := W) (M := M) j) ⊆ V ∧ V ⊆ A ∧
      IsOpenEmbedding (R.read ∘ (Subtype.val : V → _)) ∧ ∀ y ∈ V, RegularAt R y := by
  let := M.closed.1
  let := M.smooth.topologicalManifold.hausdorff
  let B := range (base (W := W) (M := M) j)
  have localReg (x) := regularNear R hj x (inside x)
  have inj : InjOn R.read B := by
    rintro _ ⟨x,rfl⟩ _ ⟨z,rfl⟩ eq
    change R.read (j (x,0)) = R.read (j (z,0)) at eq
    rw [R.exactOn,R.exactOn] at eq
    exact congrArg _ (Prod.mk.inj eq).1
  have cp : IsCompact B := isCompact_range (ej.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨U,o,bu,iu⟩ := inj.exists_isOpen_superset cp
    (by rintro _ ⟨x,rfl⟩; exact (localReg x).self_of_nhds.1.le)
    (by rintro _ ⟨x,rfl⟩; exact (localReg x).self_of_nhds.2.1)
  let V := U ∩ interior (A ∩ {y | RegularAt R y})
  have op : IsOpen V := o.inter isOpen_interior
  have reg (y) (hy : y ∈ V) : RegularAt R y := (interior_subset hy.2).2
  have nh (p : V) : map (R.read ∘ (Subtype.val : V → _)) (𝓝 p) = 𝓝 (R.read p.val) := by
    rw [← map_map,op.isOpenEmbedding_subtypeVal.map_nhds_eq,(reg _ p.property).1]
  refine ⟨V,op,?_,fun _ hy => (interior_subset hy.2).1,
    .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.mpr fun p => (nh p).le)
    (fun p q h => Subtype.ext (iu p.property.1 q.property.1 h))
    (IsOpenMap.of_nhds_le fun p => (nh p).ge),reg⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨bu (mem_range_self x),mem_interior_iff_mem_nhds.mpr (inter_mem (ha x) (localReg x))⟩

theorem bandWidth {V : Set W.X} (op : IsOpen V)
    (sub : range (base (W := W) (M := M) j) ⊆ V)
    (oe : IsOpenEmbedding (R.read ∘ (Subtype.val : V → _))) (ej : IsEmbedding j) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ x t, t ∈ Ioo (-r) r → (x,t) ∈ R.read '' V) ∧
      (∀ p : M.X × I, p.2.val < r → j p ∈ V) := by
  let := M.closed.1
  have oi : IsOpen (R.read '' V) := by
    rw [← (show range (R.read ∘ (Subtype.val : V → _)) = R.read '' V by
      rw [range_comp,Subtype.range_coe])]
    exact oe.isOpen_range
  let G : Set (M.X × ℝ) := (Prod.map id (Set.projIcc (0:ℝ) 1 zero_le_one)) ⁻¹' (j ⁻¹' V)
  have og : IsOpen G := (op.preimage ej.continuous).preimage (by fun_prop)
  have incl : (univ : Set M.X) ×ˢ {(0:ℝ)} ⊆ (R.read '' V) ∩ G := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    obtain rfl : t = 0 := ht
    have h : j (x,0) ∈ V := sub (mem_range_self x)
    refine ⟨⟨_,h,R.exactOn (x,0)⟩,?_⟩
    simpa [G,Set.projIcc] using h
  obtain ⟨U,T,_,ot,us,ts,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (oi.inter og) incl
  obtain ⟨a,ap,at₀⟩ := Metric.mem_nhds_iff.mp (ot.mem_nhds (ts (mem_singleton _)))
  obtain ⟨r,rp,ra⟩ := exists_between (lt_min ap zero_lt_one)
  have both (x : M.X) (t) (ht : t ∈ Ioo (-r) r) : (x,t) ∈ (R.read '' V) ∩ G := by
    refine h ⟨us (mem_univ x),at₀ ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_lt.mpr ht).trans (lt_min_iff.mp ra).1
  refine ⟨r,rp,(lt_min_iff.mp ra).2,fun x t h => (both x t h).1,?_⟩
  rintro ⟨x,t⟩ ht
  have h' := (both x t.val ⟨(neg_neg_of_pos rp).trans_le t.property.1,ht⟩).2
  change j (x,Set.projIcc 0 1 zero_le_one t.val) ∈ V at h'
  simpa using h'

abbrev Time := Ioo (-1:ℝ) 1

theorem scale (r : ℝ) (hr : r ≠ 0) :
    IsOpenEmbedding (fun t : ↥Time => r*t.val) ∧
    ∀ t, matchesAt (ambient Subtype.val) (ambient id) (fun t : ↥Time => r*t.val) t := by
  refine ⟨(Homeomorph.mulLeft₀ r hr).isOpenEmbedding.comp
    isOpen_Ioo.isOpenEmbedding_subtypeVal,?_⟩
  intro t n s f x _
  constructor
  · rintro ⟨U,op,h,g,hg,e⟩
    exact ⟨U,op,h,fun w => r*g w,contDiffOn_const.mul hg,
      e.mono fun _ hw => congrArg (fun a => r*a) hw⟩
  rintro ⟨U,op,h,g,hg,e⟩
  refine ⟨U,op,h,fun w => g w/r,hg.div_const _,e.mono fun w hw => ?_⟩
  change g w.val = r*(f w).val at hw
  change g w.val/r = (f w).val
  rw [hw,mul_div_cancel_left₀ _ hr]

/-- Extend the germ of a regular strip across its initial slice inside the
prescribed neighborhood. The original strip occupies the nonnegative half. -/
theorem signedBand (ej : IsEmbedding j)
    (hj : ∀ z, matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (charts W.smooth) j z)
    (inside : ∀ x, j (x,0) ∉ boundary W.smooth)
    {A : Set W.X} (ha : ∀ x, A ∈ 𝓝 (j (x,0))) :
    ∃ b : M.X × ↥Time → W.X,
      openProduct (pair (charts M.smooth) (ambient Subtype.val)) (charts W.smooth) b ∧
      (∀ z, z.2.val = 0 → b z = j (z.1,0)) ∧
      ∀ z, b z ∈ A ∧ (b z ∈ range j ↔ 0 ≤ z.2.val) ∧
        (b z ∈ range (base (W := W) (M := M) j) ↔ z.2.val = 0) := by
  obtain h|h := isEmpty_or_nonempty M.X
  · exact ⟨fun p => isEmptyElim p.1,⟨.of_isEmpty _,fun p => isEmptyElim p.1⟩,
      fun p => isEmptyElim p.1,fun p => isEmptyElim p.1⟩
  obtain ⟨R⟩ := coordinates (W := W) (M := M) ej hj
  obtain ⟨V,o,sub,va,oe,reg⟩ := neighborhood R ej hj inside ha
  obtain ⟨r,rp,ru,incl,station⟩ := bandWidth R o sub oe ej
  have all (z : M.X × ↥Time) : r*z.2.val ∈ Ioo (-r) r := by
    obtain ⟨l,u⟩ := z.2.property
    exact ⟨by simpa using mul_lt_mul_of_pos_left l rp,by simpa using mul_lt_mul_of_pos_left u rp⟩
  choose b hb eq using fun z : M.X × ↥Time => incl z.1 _ (all z)
  let k : M.X × ↥Time → V := fun z => ⟨b z,hb z⟩
  have ok : IsOpenEmbedding k := by
    apply IsOpenEmbedding.of_comp k oe
    rw [show (R.read ∘ (Subtype.val : V → _)) ∘ k =
      Prod.map id (fun t : ↥Time => r*t.val) from funext eq]
    exact IsOpenEmbedding.id.prodMap (scale r rp.ne').1
  have ob : IsOpenEmbedding b := o.isOpenEmbedding_subtypeVal.comp ok
  have pos (z : M.X × ↥Time) (h : 0 ≤ z.2.val) :
      b z = j (z.1,⟨r*z.2.val,mul_nonneg rp.le h,(all z).2.le.trans ru.le⟩) := by
    apply congrArg Subtype.val (oe.injective (a₁ := k z)
      (a₂ := ⟨_,station (z.1,⟨r*z.2.val,mul_nonneg rp.le h,
        (all z).2.le.trans ru.le⟩) (all z).2⟩) ?_)
    exact (eq z).trans (R.exactOn (z.1,⟨r*z.2.val,mul_nonneg rp.le h,(all z).2.le.trans ru.le⟩)).symm
  have zero (z : M.X × ↥Time) (hz : z.2.val = 0) : b z = j (z.1,0) := by
    rw [pos z hz.ge]
    exact congrArg (fun t => j (z.1,t)) (Subtype.ext (by simp [hz]))
  refine ⟨b,⟨ob,?_⟩,zero,fun z => ⟨va (hb z),?_,?_⟩⟩
  · intro z n s f x _
    have hh := (reg _ (hb (f x))).2.2 n s (b ∘ f) x rfl
    refine ⟨fun h => (hh ?_).mpr ?_,fun h => ?_⟩
    · have ct : ContinuousAt (Prod.snd ∘ f) x := by
        obtain ⟨U,op,m,g,d,e⟩ := h.2
        exact IsInducing.subtypeVal.continuousAt_iff.mpr
          (((d.continuousOn.continuousAt (op.mem_nhds m)).comp continuousAt_subtype_val).congr e)
      exact ob.continuous.continuousAt.comp (h.1.1.prodMk ct)
    · rw [← Function.comp_assoc,show R.read ∘ b = _ from funext eq]
      exact ⟨h.1,((scale r rp.ne').2 _ n s (Prod.snd ∘ f) x rfl).mp h.2⟩
    have t := (hh h.1).mp h
    rw [← Function.comp_assoc,show R.read ∘ b = _ from funext eq] at t
    exact ⟨t.1,((scale r rp.ne').2 _ n s (Prod.snd ∘ f) x rfl).mpr t.2⟩
  · constructor
    · rintro ⟨w,hw⟩
      have e := (R.exactOn w).symm.trans ((congrArg R.read hw).trans (eq z))
      exact nonneg_of_mul_nonneg_right ((Prod.mk.inj e).2 ▸ w.2.property.1) rp
    exact fun h => ⟨_,(pos z h).symm⟩
  constructor
  · rintro ⟨w,hw⟩
    have e := (R.exactOn (w,0)).symm.trans ((congrArg R.read hw).trans (eq z))
    exact (mul_eq_zero.mp (Prod.mk.inj e).2.symm).resolve_left rp.ne'
  exact fun h => ⟨_,(zero z h).symm⟩

theorem joint {B : ProductRegion W.X} {A : Set W.X}
    (level : Trace.smoothLevel (A := patches W.smooth.smoothStructure.val) (S := ∅) B.base)
    (reg : B.regular (patches W.smooth.smoothStructure.val))
    (meet : A ∩ range B.map = B.base)
    (near : ∀ x ∈ B.base, x ∉ boundary W.smooth ∧ A ∪ range B.map ∈ 𝓝 x) :
    JointCut (patches W.smooth.smoothStructure.val) ∅ B.base A (range B.map) := by
  obtain ⟨N,i,cp,ei,hi,sm,bd⟩ := level
  let M : Closed d := ⟨N,cp,bd.symm⟩
  let u : M.X ≃ₜ ↥B.base := ei.toHomeomorph.trans (Homeomorph.setCongr hi)
  let j : M.X × I → W.X := B.map ∘ Prod.map u id
  have ej : IsEmbedding j := B.emb.comp (u.isEmbedding.prodMap IsEmbedding.id)
  have hj : ∀ z, matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (charts W.smooth) j z := by
    rw [← body_tests W]
    intro z n s f x _
    exact (and_congr (sm _ n s (Prod.fst ∘ f) x rfl) Iff.rfl).trans
      (reg _ n s (Prod.map u id ∘ f) x rfl)
  have lo (x : M.X) : j (x,0) = i x := B.zero (u x)
  have im : range j = range B.map := by
    unfold j
    rw [range_comp,(u.surjective.prodMap Function.surjective_id).range_eq,image_univ]
  have bot : range (base (W := W) (M := M) j) = B.base :=
    (congrArg range (funext lo)).trans hi
  have h (x : M.X) := near (j (x,0)) (bot.subset (mem_range_self x))
  obtain ⟨b,hb,hz,he⟩ := signedBand (W := W) (M := M) ej hj (fun x => (h x).1) (fun x => (h x).2)
  let v := Prod.map u.symm (id : ↥Time → ↥Time)
  refine ⟨b ∘ v,⟨hb.1.comp (u.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id),?_⟩,?_,?_⟩
  · intro z n s f x _
    have e : i ∘ u.symm ∘ Prod.fst ∘ f = Subtype.val ∘ Prod.fst ∘ f :=
      funext fun y => congrArg Subtype.val (u.apply_symm_apply (f y).1)
    have hl := sm _ n s (u.symm ∘ Prod.fst ∘ f) x rfl
    rw [e] at hl
    rw [← body_tests W] at hb
    exact (and_congr hl.symm Iff.rfl).trans (hb.2 _ n s (v ∘ f) x rfl)
  · intro z e
    exact (hz (v z) e).trans ((lo _).trans (congrArg Subtype.val (u.apply_symm_apply z.1)))
  intro z
  obtain ⟨cov,right,center⟩ := he (v z)
  rw [im] at right
  rw [bot,← meet] at center
  refine ⟨?_,right,Iff.rfl⟩
  change b (v z) ∈ A ↔ (v z).2.val ≤ 0
  constructor
  · intro hy
    exact le_of_not_gt fun ht => ht.ne' (center.mp ⟨hy,right.mpr ht.le⟩)
  intro ht
  exact cov.elim id (fun h => (center.mpr (le_antisymm ht (right.mp h))).1)

theorem reverseJoint {X : Type} [TopologicalSpace X] {A : Atlas X (d+1)}
    {Y V Z : Set X} (h : JointCut A ∅ Y V Z) : JointCut A ∅ Y Z V := by
  obtain ⟨b,hb,hz,he⟩ := h
  let f : ↥Time → ↥Time := fun t => ⟨-t.val,by
    constructor <;> linarith [t.property.1,t.property.2]⟩
  have op : IsOpenEmbedding f := by
    apply IsOpenEmbedding.of_comp f isOpen_Ioo.isOpenEmbedding_subtypeVal
    simpa only [Function.comp_def,f,neg_one_mul] using (scale (-1) (by norm_num)).1
  let v := Prod.map (id : ↥Y → ↥Y) f
  refine ⟨b ∘ v,⟨hb.1.comp (IsOpenEmbedding.id.prodMap op),?_⟩,?_,?_⟩
  · intro z n s g x _
    have e : ambient Subtype.val s (Prod.snd ∘ g) x ↔
        ambient Subtype.val s (Prod.snd ∘ v ∘ g) x := by
      have w := (scale (-1) (by norm_num)).2 _ n s (Prod.snd ∘ g) x rfl
      simp only [neg_one_mul] at w
      exact w
    exact (and_congr Iff.rfl e).trans (hb.2 _ n s (v ∘ g) x rfl)
  · intro z e
    exact hz (v z) (by change -z.2.val = 0; simp [e])
  intro z
  exact ⟨(he (v z)).2.1.trans neg_nonneg,(he (v z)).1.trans neg_nonpos,Iff.rfl⟩

section Filtration
variable {X : Type} [TopologicalSpace X] {A : Atlas X (d+1)} {L U : Set X}
  {c : ℕ → ℕ} {k q m : ℕ} (D : Schedule A L U ∅ c)

theorem compactTrace (T : Trace A ∅ k q m) : IsCompact T.region := by
  let := T.compact
  have ball (n) : CompactSpace (HandleData.Disk n) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V n) 1
  let := ball k
  let := ball q
  exact (isCompact_range T.cylinder.continuous).union
    (isCompact_iUnion fun i => isCompact_range (T.disks i).continuous)

theorem separateEnds (T : Trace A ∅ k q m) : Disjoint T.low T.high := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ (⟨p,⟨h,_⟩,e⟩|h)
  · exact one_ne_zero (h.symm.trans (congrArg Prod.snd (T.cylinder.injective e)))
  obtain ⟨i,z,_,e⟩ := mem_iUnion.mp h
  obtain ⟨w,hp,_⟩ := (T.glue i (x,0) z).mp e.symm
  exact zero_ne_one (Prod.mk.inj hp).2

theorem compactProduct (B : ProductRegion X) (h : IsCompact B.base) :
    IsCompact (range B.map) := by
  let := isCompact_iff_compactSpace.mp h
  exact isCompact_range B.emb.continuous

theorem compactAfter (n) : IsCompact (range (D.after n).map) :=
  compactProduct _ (D.regular _ (.inr (mem_range_self n))).2.1

theorem beforeData (n : Fin (d+2)) :
    (Before D.initial D.after n).top = (D.trace n).low ∧
    (Before D.initial D.after n).regular A ∧
    range (Before D.initial D.after n).map ⊆ D.past n.val := by
  cases n using Fin.cases with
  | zero => exact ⟨D.first.symm,(D.regular _ (.inl rfl)).1,D.begin_eq.symm.subset⟩
  | succ n =>
    simp only [Before,Fin.cases_succ]
    refine ⟨(D.next n).symm,(D.regular _ (.inr (mem_range_self n.castSucc))).1,?_⟩
    rw [show n.succ.val = n.castSucc.val+1 from rfl,D.step n.castSucc]
    exact subset_union_right

theorem compactPast (n : Fin (d+2)) : IsCompact (D.past n.val) := by
  induction n using Fin.induction with
  | zero =>
    rw [Fin.val_zero,D.begin_eq]
    exact compactProduct _ (D.regular _ (.inl rfl)).2.1
  | succ n ih =>
    rw [show n.succ.val = n.castSucc.val+1 from rfl,D.step n.castSucc]
    exact (ih.union (compactTrace _)).union (compactAfter _ _)

theorem safe (n : Fin (d+2)) {x} (p : x ∈ D.past n.val) (h : x ∉ (D.trace n).low) :
    x ∉ (D.trace n).region ∧ x ∉ range (D.after n).map := by
  have e : x ∉ (D.trace n).region := fun g => h ((D.meet n).subset ⟨p,g⟩)
  refine ⟨e,fun g => e ?_⟩
  have hi := (D.join n).subset ⟨Or.inl p,g⟩
  rcases hi with ⟨z,_,rfl⟩|hi
  · exact .inl (mem_range_self z)
  obtain ⟨i,z,_,rfl⟩ := mem_iUnion.mp hi
  exact .inr (mem_iUnion.mpr ⟨i,mem_range_self z⟩)

theorem lower (n : Fin (d+2)) {x} (h : x ∈ L) :
    x ∈ D.past n.val ∧ x ∉ (D.trace n).low := by
  induction n using Fin.induction with
  | zero =>
    rw [D.first,Fin.val_zero,D.begin_eq]
    rw [← D.start] at h
    exact ⟨⟨(⟨x,h⟩,0),D.initial.zero _⟩,disjoint_left.mp D.initial.top_disjoint h⟩
  | succ n ih =>
    rw [D.next,show n.succ.val = n.castSucc.val+1 from rfl,D.step n.castSucc]
    exact ⟨.inl (.inl ih.1),fun g => (safe D _ ih.1 ih.2).2 ((D.after _).top_subset g)⟩

variable [T2Space X]

theorem future (n : Fin (d+2)) {x} (p : x ∈ D.past (n.val+1))
    (h : x ∉ (D.after n).top) : x ∉ U ∧ D.past (n.val+1) ∈ 𝓝 x := by
  generalize he : d+1-n.val = r
  induction r generalizing n with
  | zero =>
    obtain rfl : n = Fin.last (d+1) := Fin.ext (by simp; omega)
    rw [D.last] at h
    rw [D.full _ (by simp)]
    exact ⟨h,Filter.univ_mem⟩
  | succ r ih =>
    let i : Fin (d+1) := ⟨n.val,by omega⟩
    have eq : n = i.castSucc := Fin.ext rfl
    have ps : x ∈ D.past i.succ.val := p
    have hs : x ∉ (D.trace i.succ).low := by rw [D.next,← eq]; exact h
    obtain ⟨a,b⟩ := safe D _ ps hs
    have ne : x ∉ (D.after i.succ).top := fun g => b ((D.after _).top_subset g)
    obtain ⟨out,m⟩ := ih i.succ (by rw [D.step]; exact .inl (.inl ps)) ne (by
      simp only [Fin.val_succ,i]; omega)
    rw [D.step] at m
    refine ⟨out,?_⟩
    filter_upwards [m,(compactTrace _).isClosed.isOpen_compl.mem_nhds a,
      (compactAfter D _).isClosed.isOpen_compl.mem_nhds b] with y hy ya yb
    exact (hy.resolve_right yb).resolve_right ya

theorem prior (n : Fin (d+2)) {x} (h : x ∈ (D.trace n).low) :
    ∀ᶠ y in 𝓝 x, y ∈ D.past n.val → y ∈ range (Before D.initial D.after n).map := by
  cases n using Fin.cases with
  | zero =>
    rw [Fin.val_zero,D.begin_eq]
    exact Eventually.of_forall fun _ hy => hy
  | succ i =>
    rw [D.next] at h
    rw [show i.succ.val = i.castSucc.val+1 from rfl,D.step i.castSucc]
    simp only [Before,Fin.cases_succ]
    have a : x ∉ D.past i.castSucc.val ∪ (D.trace i.castSucc).region := by
      intro g
      have m := (D.join i.castSucc).subset ⟨g,(D.after _).top_subset h⟩
      rw [← D.face] at m
      exact disjoint_left.mp (D.after _).top_disjoint m h
    filter_upwards [((compactPast D _).union (compactTrace _)).isClosed.isOpen_compl.mem_nhds a]
      with y hy
    exact fun g => g.resolve_left hy

theorem lowSeam (n : Fin (d+2)) {x} (h : x ∈ (D.trace n).low) :
    x ∉ L ∪ U ∧ (D.trace n).region ∪ range (Before D.initial D.after n).map ∈ 𝓝 x := by
  have hx := (D.meet n).symm.subset h
  have ex : x ∉ range (D.after n).map := fun p =>
    disjoint_left.mp (separateEnds _) h ((D.join n).subset ⟨.inl hx.1,p⟩)
  obtain ⟨out,near⟩ := future D n (by rw [D.step]; exact .inl (.inl hx.1))
    (fun p => ex ((D.after _).top_subset p))
  refine ⟨fun g => g.elim (fun a => (lower D n a).2 h) out,?_⟩
  rw [D.step] at near
  filter_upwards [near,prior D n h,(compactAfter D _).isClosed.isOpen_compl.mem_nhds ex]
    with y hy yp ey
  exact (hy.resolve_right ey).elim (fun p => .inr (yp p)) Or.inl

theorem highSeam (n : Fin (d+2)) {x} (h : x ∈ (D.trace n).high) :
    x ∉ L ∪ U ∧ (D.trace n).region ∪ range (D.after n).map ∈ 𝓝 x := by
  have hx := (D.join n).symm.subset h
  have ex : x ∉ D.past n.val := by
    intro p
    have d := disjoint_right.mp (separateEnds _) h
    exact (safe D n p d).2 hx.2
  have ne : x ∉ (D.after n).top :=
    disjoint_left.mp (D.after n).top_disjoint ((D.face n).symm.subset h)
  obtain ⟨out,near⟩ := future D n (by rw [D.step]; exact .inr hx.2) ne
  refine ⟨fun g => g.elim (fun a => ex (lower D n a).1) out,?_⟩
  rw [D.step] at near
  filter_upwards [near,(compactPast D _).isClosed.isOpen_compl.mem_nhds ex] with y hy ey
  exact hy.elim (fun p => .inl (p.resolve_left ey)) Or.inr

omit [T2Space X] in
theorem lowIntersection (n : Fin (d+2)) :
    (D.trace n).region ∩ range (Before D.initial D.after n).map = (D.trace n).low := by
  obtain ⟨eq,_,sub⟩ := beforeData D n
  exact subset_antisymm (fun _ h => (D.meet n).subset ⟨sub h.2,h.1⟩)
    (fun _ h => ⟨((D.meet n).symm.subset h).2,
      (Before D.initial D.after n).top_subset (eq.symm.subset h)⟩)

omit [T2Space X] in
theorem highIntersection (n : Fin (d+2)) :
    (D.trace n).region ∩ range (D.after n).map = (D.trace n).high := by
  refine subset_antisymm (fun _ h => (D.join n).subset ⟨.inr h.1,h.2⟩) ?_
  intro x hx
  refine ⟨?_,((D.join n).symm.subset hx).2⟩
  rcases hx with ⟨z,_,rfl⟩|hi
  · exact .inl (mem_range_self z)
  obtain ⟨i,z,_,rfl⟩ := mem_iUnion.mp hi
  exact .inr (mem_iUnion.mpr ⟨i,mem_range_self z⟩)

end Filtration

open private endsRange from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderInterchange

theorem smooth {M N : Closed.{0} d} {C : Cobordism M N} (J : Collared C)
    {c : ℕ → ℕ} (D : Schedule (patches C.W.smooth.smoothStructure.val)
      (range C.incoming.map) (range C.outgoing.map) ∅ c)
    (hd : ∀ n, Rounded (D.trace n)) : SmoothSchedule D := by
  let := C.W.smooth.topologicalManifold.hausdorff
  refine ⟨Ordinary.collared J,hd,D.regular,fun n => ⟨?_,?_⟩⟩
  · obtain ⟨eq,r,_⟩ := beforeData D n
    let B := Before D.initial D.after n
    have low : B.reverse.base = (D.trace n).low := eq
    have level : Trace.smoothLevel (A := patches C.W.smooth.smoothStructure.val)
        (S := ∅) (D.trace n).low := by
      let T := D.trace n
      exact ⟨T.N,fun x => T.cyl (x,0),T.compact,T.cylinder.comp
        (isEmbedding_graph continuous_const),rfl,T.bottom,Set.ext fun x => T.fixed (x,0)⟩
    have h := joint (W := C.W) (B := B.reverse) (A := (D.trace n).region)
      (low.symm ▸ level) (B.reverse_regular r)
      (by rw [B.reverse_range,low]; exact lowIntersection D n)
      (by rw [B.reverse_range,low,endsRange]; exact fun x hx => lowSeam D n hx)
    rw [B.reverse_range,low] at h
    exact reverseJoint h
  have h := joint (W := C.W) (B := D.after n) (A := (D.trace n).region)
    (by rw [D.face]; exact D.cuts n) (D.regular _ (.inr (mem_range_self n))).1
    ((highIntersection D n).trans (D.face n).symm)
    (by intro x hx; rw [endsRange]; exact highSeam D n ((D.face n).subset hx))
  exact Eq.mp (congrArg (fun Y => JointCut (patches C.W.smooth.smoothStructure.val) ∅ Y (D.trace n).region (range (D.after n).map)) (D.face n)) h

end Seam

theorem normalizeOfBatches
    (levels : ∀ {d} (W : Body.{0} (d+1)),
      Stages.Place.LocalBatches (patches W.smooth.smoothStructure.val)) : normalizeSpec := by
  intro d M N C J xs p
  obtain ⟨D,rd,rest⟩ := Stages.Place.relativeSchedule p (Stages.Place.LocalBatches.levels (levels C.W))
  exact ⟨_,D,Seam.smooth J D rd,rest⟩

theorem normalizeEmpty {d : ℕ} {M N : Closed.{0} d} {C : Cobordism M N}
    {J : Collared C} (p : Relative J []) :
    ∃ (c : ℕ → ℕ) (D : Schedule (patches C.W.smooth.smoothStructure.val)
      (range C.incoming.map) (range C.outgoing.map) ∅ c),
      SmoothSchedule D ∧ orderedList d c = [] ∧
      strip J.left p.a ⊆ range D.initial.map ∧
      strip J.right p.b ⊆ range (D.after (Fin.last (d+1))).map ∧
      Labels.ordered D (range p.embed) p.layers p.embed := by
  obtain ⟨D,rd,rest⟩ := Stages.Place.productSchedule p
  exact ⟨_,D,Seam.smooth J D rd,rest⟩

/-- Normalize the given marked presentation on the same cobordism, keeping
its two prescribed end strips and the original order of its handles. -/
theorem normalize : normalizeSpec :=
  normalizeOfBatches Stages.Place.localBatches

end IndexGeometry.TOP08.HandleBlockGeometry
