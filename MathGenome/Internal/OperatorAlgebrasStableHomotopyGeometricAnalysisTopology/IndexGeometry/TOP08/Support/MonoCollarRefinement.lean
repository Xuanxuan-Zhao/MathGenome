import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonoCollarRefinement
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonoRadialOpening
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Set Topology P202.Cellular Relation
open scoped unitInterval
namespace IndexGeometry.TOP08.MonoCells.Collar
variable {L X : Type} {D : Pattern L X} {c : L} {k : ℕ} {P : Set X}

/-- The outer cells survive. Each proper face has a copy on the new rim and a product with the radial interval. -/
inductive Tile (D : Pattern L X) (c : L)
  | old (a : {x // x ≠ c})
  | base (a : D.ProperFace c)
  | wall (a : D.ProperFace c)
  | cap

open Tile
instance [Finite L] : Finite (Tile D c) := by
  apply Finite.of_surjective (fun x : Option ({x // x ≠ c} ⊕ (Bool × D.ProperFace c)) =>
    match x with
    | none => cap
    | some (.inl a) => old a
    | some (.inr (true,a)) => base a
    | some (.inr (false,a)) => wall a)
  rintro (a|a|a|_)
  · exact ⟨some (.inl a),rfl⟩
  · exact ⟨some (.inr (true,a)),rfl⟩
  · exact ⟨some (.inr (false,a)),rfl⟩
  · exact ⟨none,rfl⟩

def rank (k : ℕ) : Tile D c → ℕ
  | old a => D.dim a.val
  | base a => D.dim a.val
  | wall a => D.dim a.val + 1
  | cap => k+1

def below : Tile D c → Tile D c → Prop
  | old a, old b => D.face a.val b.val
  | old a, wall b => D.face a.val b.val
  | base a, base b => D.face a.val b.val
  | base a, wall b => D.face a.val b.val
  | wall a, wall b => D.face a.val b.val
  | base _, cap | cap, cap => True
  | _, _ => False

structure Data (D : Pattern L X) (k : ℕ) (c : L) (P : Set X) : Prop where
  rules : D.Rules k ∅ P
  top : D.dim c = k+1
  link : D.LinkRules k c
  refl : ∀ a, D.face a a
  trans : ∀ {a b d}, D.face a b → D.face b d → D.face a d
  norim : ∀ d, ¬ D.rim d
  facet : Nonempty (D.Facet k c)

namespace Data
variable (H : Data D k c P)
include H
theorem small (a : D.ProperFace c) : D.dim a.val ≤ k := by
  have h := (H.rules.lower _ _ a.property.2).resolve_left a.property.1
  rw [H.top] at h
  exact Nat.le_of_lt_succ h

theorem bound (a : Tile D c) : rank k a ≤ k+1 := by
  cases a with
  | old a => exact H.rules.dim _
  | base a => exact Nat.le_succ_of_le (H.small a)
  | wall a => exact Nat.succ_le_succ (H.small a)
  | cap => exact le_rfl

theorem lower (a b : Tile D c) (h : below a b) : a = b ∨ rank k a < rank k b := by
  cases a <;> cases b <;> simp only [below,rank] at h ⊢ <;> try contradiction
  · exact (H.rules.lower _ _ h).imp (fun e => congrArg old (Subtype.ext e)) id
  · rcases H.rules.lower _ _ h with e|e
    · right; rw [e]; omega
    · right; omega
  · exact (H.rules.lower _ _ h).imp (fun e => congrArg base (Subtype.ext e)) id
  · rcases H.rules.lower _ _ h with e|e
    · right; rw [e]; omega
    · right; omega
  · right; exact Nat.lt_succ_of_le (H.small _)
  · exact (H.rules.lower _ _ h).imp (fun e => congrArg wall (Subtype.ext e)) Nat.succ_lt_succ
  · exact Or.inl trivial

def pf (H : Data D k c P) (a : D.Facet k c) : D.ProperFace c :=
  ⟨a.val,fun e => by have h := a.property.1; rw [e,H.top] at h; omega,a.property.2⟩

theorem pure (S : Set L)
    (hp : ∀ a ∉ S, ∃ b ∉ S, D.dim b = k+1 ∧ D.face a b)
    (a : Tile D c) (ha : a ∉ insert cap (old '' {a | a.val ∈ S})) :
    ∃ b ∉ insert cap (old '' {a | a.val ∈ S}), rank k b = k+1 ∧ below a b := by
  have up (d : D.ProperFace c) : ∃ e : D.ProperFace c, D.dim e.val = k ∧ D.face d.val e.val := by
    obtain ⟨e,he⟩ := H.link.pure d
    exact ⟨H.pf e,e.property.1,he⟩
  cases a with
  | cap => exact (ha (mem_insert _ _)).elim
  | old a =>
    obtain ⟨b,hb,ht,hf⟩ := hp a.val (fun h => ha (.inr ⟨a,h,rfl⟩))
    by_cases e : b = c
    · subst b
      obtain ⟨d,hd,h⟩ := up ⟨a.val,a.property,hf⟩
      exact ⟨wall d,by simp,congrArg Nat.succ hd,h⟩
    exact ⟨old ⟨b,e⟩,by simp [hb],ht,hf⟩
  | base d | wall d =>
    obtain ⟨e,he,h⟩ := up d
    exact ⟨wall e,by simp,congrArg Nat.succ he,h⟩

theorem two (hk : 3 ≤ k) (d : Tile D c) (hd : rank k d = k) :
    ∃ a b : Tile D c, rank k a = k+1 ∧ rank k b = k+1 ∧ a ≠ b ∧
      ∀ e, rank k e = k+1 → (below d e ↔ e = a ∨ e = b) := by
  cases d with
  | cap => simp [rank] at hd
  | base d =>
    change D.dim d.val = k at hd
    refine ⟨wall d,cap,congrArg Nat.succ hd,rfl,by simp,?_⟩
    rintro (e|e|e|_) h
    · simp [below]
    · have := H.small e; simp only [rank] at h; omega
    · have he : D.dim e.val = k := Nat.succ.inj h
      simp only [below,wall.injEq,reduceCtorEq,or_false]
      exact ⟨fun f => Subtype.ext ((H.rules.lower _ _ f).resolve_right (by omega)).symm,
        fun f => f.symm ▸ H.refl _⟩
    · simp [below]
  | wall d =>
    change D.dim d.val + 1 = k at hd
    obtain ⟨a,b,hab,h⟩ := H.link.two d (by omega)
    refine ⟨wall (H.pf a),wall (H.pf b),congrArg Nat.succ a.property.1,
      congrArg Nat.succ b.property.1,fun e => hab (Subtype.ext (congrArg (fun z : D.ProperFace c => z.val) (wall.inj e))),?_⟩
    rintro (e|e|e|_) he <;> try simp [below]
    let z : D.Facet k c := ⟨e.val,Nat.succ.inj he,e.property.2⟩
    simpa only [Subtype.ext_iff,pf,z] using h z
  | old d =>
    change D.dim d.val = k at hd
    obtain ⟨a,b,ha,hb,hab,h⟩ := H.rules.two _ hd (H.norim _)
    classical
    let lift (x : L) (hx : D.face d.val x) : Tile D c :=
      if e : x = c then wall ⟨d.val,d.property,e ▸ hx⟩ else old ⟨x,e⟩
    have ht (x) (hx : D.face d.val x) (h' : D.dim x = k+1) :
        rank k (lift x hx) = k+1 ∧ below (old d) (lift x hx) := by
      unfold lift; split
      · exact ⟨congrArg Nat.succ hd,H.refl _⟩
      · exact ⟨h',hx⟩
    have fa := (h a ha).mpr (.inl rfl)
    have fb := (h b hb).mpr (.inr rfl)
    refine ⟨lift a fa,lift b fb,(ht a fa ha).1,(ht b fb hb).1,?_,?_⟩
    · unfold lift; split <;> split <;> grind
    intro e he
    refine ⟨fun f => ?_,by rintro (rfl|rfl); exact (ht _ fa ha).2; exact (ht _ fb hb).2⟩
    cases e with
    | base | cap => contradiction
    | old e =>
      rcases h e.val he |>.mp f with ea|eb
      · left; subst a; simp [lift,e.property]
      · right; subst b; simp [lift,e.property]
    | wall e =>
      have eq := (H.rules.lower d.val e.val f).resolve_right (by have := H.small e; omega)
      have fc := H.trans f e.property.2
      rcases (h c H.top).mp fc with ea|eb
      · left; subst a; simp [lift,eq]
      · right; subst b; simp [lift,eq]

def reserved (D : Pattern L X) (c : L) (S : Set L) : Set (Tile D c) :=
  insert cap (old '' {a | a.val ∈ S})

/-- Propagate from one wall through the link and then along the old retained dual graph. When a path leaves the removed cell, its shared facet selects the outgoing wall. -/
theorem spread (hk : 3 ≤ k) (S : Set L) (hc : c ∉ S)
    (path : ∀ b, ReflTransGen ((D.carve univ S).Neighbors k) ⟨⟨c,hc⟩,H.top⟩ b)
    (G : Tile D c → Prop) (u : D.Facet k c) (start : G (wall (H.pf u)))
    (step : ∀ a b d, G a → b ∉ reserved D c S → rank k b = k+1 →
      rank k d = k → (∀ z ∈ reserved D c S, ¬ below d z) → below d a → below d b → G b)
    (b : Tile D c) (hb : b ∉ reserved D c S) (ht : rank k b = k+1) : G b := by
  have allW (v : D.Facet k c) : G (wall (H.pf v)) := by
    induction H.link.dual u v with
    | refl => exact start
    | @tail x y _ e ih =>
      obtain ⟨d,hd,fc,fx,fy⟩ := e
      have ne : d ≠ c := by intro eq; rw [eq,H.top] at hd; omega
      refine step _ _ (wall ⟨d,ne,fc⟩) ih (by simp [reserved]) (congrArg Nat.succ y.property.1)
        (show D.dim d + 1 = k by omega) ?_ fx fy
      rintro z (rfl|⟨a,_,rfl⟩) <;> simp [below]
  have reach (v : (D.carve univ S).Level (k+1)) :
      ∀ e : v.val.val ≠ c, G (old ⟨v.val.val,e⟩) := by
    induction path v with
    | refl => exact fun e => (e rfl).elim
    | @tail x y _ edge ih =>
      intro ey
      obtain ⟨d,hd,hr,fx,fy⟩ := edge
      change D.dim d.val = k at hd
      have ne : d.val ≠ c := by intro eq; rw [eq,H.top] at hd; omega
      let t : Tile D c := old ⟨d.val,ne⟩
      have clear : ∀ z ∈ reserved D c S, ¬ below t z := by
        rintro z (rfl|⟨a,ha,rfl⟩) f
        · contradiction
        exact hr ⟨a.val,ha,f⟩
      have free : old (D := D) (c := c) ⟨y.val.val,ey⟩ ∉ reserved D c S := by
        simp [reserved,show y.val.val ∉ S from y.val.property]
      by_cases ex : x.val.val = c
      · change D.face d.val x.val.val at fx
        rw [ex] at fx
        exact step _ _ t (allW ⟨d.val,hd,fx⟩) free y.property hd clear (H.refl _) fy
      exact step _ _ t (ih ex) free y.property hd clear fx fy
  cases b with
  | cap => exact (hb (mem_insert _ _)).elim
  | base b => have := H.small b; simp only [rank] at ht; omega
  | wall b => exact allW ⟨b.val,Nat.succ.inj ht,b.property.2⟩
  | old b => exact reach ⟨⟨b.val,fun h => hb (.inr ⟨b,h,rfl⟩)⟩,ht⟩ b.property

omit H in
theorem via {Y : Type} {r : Y → Y → Prop} (sym : ∀ a b, r a b → r b a)
    (z : Y) (hz : ∀ a, ReflTransGen r z a) (a b : Y) : ReflTransGen r a b := by
  suffices ReflTransGen r a z from this.trans (hz b)
  induction hz a with
  | refl => exact .refl
  | tail _ e ih => exact .head (sym _ _ e) ih

variable (E : Pattern (Tile D c) X) (ed : E.dim = rank k) (ef : E.face = below)
include ed ef

theorem retainedDual (hk : 3 ≤ k) (S : Set L) (hc : c ∉ S) (hs : D.Retained k P S) :
    ∀ a b, ReflTransGen ((E.carve univ (reserved D c S)).Neighbors k) a b := by
  let F := E.carve univ (reserved D c S)
  obtain ⟨u⟩ := H.facet
  let z : F.Level (k+1) := ⟨⟨wall (H.pf u),by simp [reserved]⟩,
    show E.dim _ = _ by rw [ed]; exact congrArg Nat.succ u.property.1⟩
  apply via (r := F.Neighbors k) (by
    rintro a b ⟨d,h,n,f,g⟩; exact ⟨d,h,n,g,f⟩) z
  let G := fun t => ∃ a : F.Level (k+1), a.val.val = t ∧ ReflTransGen (F.Neighbors k) z a
  intro b
  obtain ⟨a,h,ha⟩ := H.spread hk S hc (hs.dual _) G u ⟨z,rfl,.refl⟩ (by
    intro a t d ga ht rt rd clear fa ft
    obtain ⟨x,rfl,hx⟩ := ga
    let y : F.Level (k+1) := ⟨⟨t,ht⟩,show E.dim t = _ by rw [ed,rt]⟩
    have nd : d ∉ reserved D c S := by
      rintro (rfl|⟨w,hw,rfl⟩)
      · simp [rank] at rd
      · exact clear _ (.inr ⟨w,hw,rfl⟩) (H.refl _)
    refine ⟨y,rfl,.tail hx ⟨⟨d,nd⟩,show E.dim d = _ by rw [ed,rd],?_,?_,?_⟩⟩
    · rintro ⟨w,hw,f⟩; exact clear w hw (ef ▸ (show E.face d w from f))
    · change E.face d x.val.val; rw [ef]; exact fa
    · change E.face d t; rw [ef]; exact ft
    ) b.val.val b.val.property
    (ed ▸ (show E.dim b.val.val = _ from b.property))
  · have e : a = b := Subtype.ext (Subtype.ext h)
    exact e ▸ ha

omit ed ef in
theorem emptyRetained : D.Retained k P ∅ := by
  refine ⟨by simp,by simp,?_,?_⟩
  · intro a _
    obtain ⟨b,h,f⟩ := H.rules.pure a
    exact ⟨b,by simp,h,f⟩
  let F := D.carve univ ∅
  let i : D.Level (k+1) → F.Level (k+1) := fun a => ⟨⟨a.val,by simp⟩,a.property⟩
  intro a b
  exact ReflTransGen.lift (r := D.Neighbors k) (p := F.Neighbors k) i (by
    rintro x y ⟨d,h,_,f,g⟩
    exact ⟨⟨d,by simp⟩,h,by simp [F,Pattern.carve],f,g⟩) _ _
    (H.rules.dual ⟨a.val.val,a.property⟩ ⟨b.val.val,b.property⟩)

theorem fullDual (hk : 3 ≤ k) (nr : ∀ a, ¬ E.rim a) :
    ∀ a b, ReflTransGen (E.Neighbors k) a b := by
  let z : E.Level (k+1) := ⟨cap,by rw [ed]; rfl⟩
  apply via (r := E.Neighbors k) (by
    rintro a b ⟨d,h,n,f,g⟩; exact ⟨d,h,n,g,f⟩) z
  intro b
  by_cases e : b.val = cap
  · have eq : b = z := Subtype.ext e
    rw [eq]
  obtain ⟨u⟩ := H.facet
  let F := E.carve univ (reserved D c ∅)
  let i : F.Level (k+1) → E.Level (k+1) := fun a => ⟨a.val.val,a.property⟩
  let w : F.Level (k+1) := ⟨⟨wall (H.pf u),by simp [reserved]⟩,
    show E.dim _ = _ by rw [ed]; exact congrArg Nat.succ u.property.1⟩
  refine .head (b := i w) ⟨base (H.pf u),by rw [ed]; exact u.property.1,nr _,?_,?_⟩ ?_
  · rw [ef]; trivial
  · rw [ef]; exact H.refl _
  exact ReflTransGen.lift (r := F.Neighbors k) (p := E.Neighbors k) i (by
    rintro x y ⟨d,h,_,f,g⟩
    exact ⟨d.val,h,nr _,f,g⟩) _ _
    (H.retainedDual E ed ef hk ∅ (by simp) H.emptyRetained w
      ⟨⟨b.val,by simp [reserved,e]⟩,b.property⟩)
end Data

open Metric
/-- Identify the product with a disk, carrying its open stratum to the open disk by convex rescaling in linear coordinates. -/
theorem productChart (n : ℕ) :
    ∃ u : C(↥(Disk (n+1)),I × ↥(Disk n)), IsEmbedding u ∧ Function.Surjective u ∧
      ∀ t : I, ∀ v : ↥(Disk n), (t,v) ∈ range (u ∘ interiorInclusion _) ↔
        0 < t ∧ t < 1 ∧ ‖v.val‖ < 1 := by
  let A : (ℝ × Eucl n) ≃L[ℝ] Eucl (n+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Eucl,Module.finrank_prod,add_comm])
  let s := Icc (0 : ℝ) 1 ×ˢ Disk n
  have hi : interior s = Ioo 0 1 ×ˢ OpenDisk n := by
    unfold s; rw [interior_prod_eq,interior_Icc,Disk,interior_closedBall _ one_ne_zero]
  have hc : Convex ℝ s := (convex_Icc _ _).prod (convex_closedBall _ _)
  have hs : IsCompact (A '' s) := (isCompact_Icc.prod (isCompact_closedBall _ _)).image A.continuous
  have ha : A '' interior s = interior (A '' s) := A.toHomeomorph.image_interior _
  obtain ⟨e,ei,eb,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (hc.linear_image A.toLinearEquiv.toLinearMap) (by
      change (interior (A '' s)).Nonempty
      rw [← ha,hi]; exact ((nonempty_Ioo.mpr zero_lt_one).prod
        ⟨0,mem_ball_self zero_lt_one⟩).image _) hs.isBounded
  change e '' interior (A '' s) = OpenDisk (n+1) at ei
  change e '' closure (A '' s) = Disk (n+1) at eb
  rw [hs.isClosed.closure_eq] at eb
  let g := A.toHomeomorph.trans e
  have hg : g '' s = Disk (n+1) := by rw [← eb,image_image]; rfl
  have gi : g '' (Ioo 0 1 ×ˢ OpenDisk n) = OpenDisk (n+1) := by
    rw [← hi,← ei,← ha,image_image]; rfl
  have hm (v : ↥(Disk (n+1))) : g.symm v.val ∈ s := by
    rw [← g.preimage_symm,Set.ext_iff] at hg
    exact (hg _).mpr v.property
  let u : C(↥(Disk (n+1)),I × ↥(Disk n)) :=
    ⟨fun v => (⟨_,(hm v).1⟩,⟨_,(hm v).2⟩),
      ((g.symm.continuous.comp continuous_subtype_val).fst.subtype_mk _).prodMk
        ((g.symm.continuous.comp continuous_subtype_val).snd.subtype_mk _)⟩
  let j := fun v : I × ↥(Disk n) => (v.1.val,v.2.val)
  have inj : Function.Injective j := fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hu (v) : j (u v) = g.symm v.val := rfl
  refine ⟨u,(u.continuous.isClosedEmbedding (fun a b h => Subtype.ext
    (g.symm.injective ((hu a).symm.trans ((congrArg j h).trans (hu b)))))).isEmbedding,?_,?_⟩
  · intro x
    refine ⟨⟨g (j x),hg ▸ mem_image_of_mem g (show j x ∈ s from ⟨x.1.property,x.2.property⟩)⟩,
      inj (g.symm_apply_apply _)⟩
  intro t v
  have iff : (t,v) ∈ range (u ∘ interiorInclusion _) ↔ g (j (t,v)) ∈ OpenDisk (n+1) := by
    constructor
    · rintro ⟨x,h⟩
      rw [← h,Function.comp_apply,hu,g.apply_symm_apply]
      exact x.property
    · intro h
      exact ⟨⟨_,h⟩,inj (g.symm_apply_apply _)⟩
  rw [iff,← gi,g.injective.mem_set_image]
  change ((0 < t ∧ t < 1) ∧ v.val ∈ OpenDisk n) ↔ _
  simp [OpenDisk,mem_ball,and_assoc]

abbrev W (k : ℕ) := ↥(Sphere (k+2))

theorem openRange {Y : Type} {n : ℕ} (f : ↥(Disk n) → Y) :
    range (f ∘ interiorInclusion n) = f '' {v | ‖v.val‖ < 1} := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨interiorInclusion _ v,by simpa only [interiorInclusion,OpenDisk,mem_ball,dist_zero_right,mem_ofPred_eq] using v.property,rfl⟩
  · rintro ⟨v,h,rfl⟩
    exact ⟨⟨v.val,by simpa [OpenDisk,mem_ball] using (show ‖v.val‖ < 1 from h)⟩,rfl⟩

structure Chart (D : Pattern L (W k)) (c : L) (P : Set (W k)) (p : W k) (r R : ℝ) where
  H : Data D k c P
  M : ∀ a, Fits Subtype.val P (D.core a) (D.body a) (D.dim a)
  marked : p ∈ P
  pc : p ∈ D.core c
  far : Disjoint (closedBall p R) (P \ {p})
  f : C(↥(Disk (k+1)),W k)
  emb : IsEmbedding f
  center : f ⟨0,mem_closedBall_self zero_le_one⟩ = p
  body : range f = D.body c
  core : f '' {v | ‖v.val‖ < 1} = D.core c
  O : Opening f p r R

namespace Chart
variable {D : Pattern L (W k)} {P : Set (W k)} {p : W k} {r R : ℝ}
  (A : Chart D c P p r R)

def edge (s : ↥(Sphere (k+1))) := A.f (boundaryInclusion _ s)

def cells : Pattern (Tile D c) (W k) where
  dim := rank k
  face := below
  rim _ := False
  core
    | old a => A.O.J '' D.core a.val
    | base a => {x | ∃ s, A.edge s ∈ D.core a.val ∧ A.O.collar (0,s) = x}
    | wall a => {x | ∃ t s, 0 < t ∧ t < 1 ∧ A.edge s ∈ D.core a.val ∧ A.O.collar (t,s) = x}
    | cap => {x | dist x p < r}
  body
    | old a => A.O.J '' D.body a.val
    | base a => {x | ∃ s, A.edge s ∈ D.body a.val ∧ A.O.collar (0,s) = x}
    | wall a => {x | ∃ t s, A.edge s ∈ D.body a.val ∧ A.O.collar (t,s) = x}
    | cap => {x | dist x p ≤ r}

include A
theorem sub (a : L) : D.core a ⊆ D.body a := by
  obtain ⟨f,_,h,g,_⟩ := A.M a
  rw [← h,← g]; exact range_comp_subset_range _ _

theorem miss {a : L} (ha : a ≠ c) {x} (hx : x ∈ D.body a) : x ∈ ({p} : Set (W k))ᶜ := by
  rintro (rfl : x = p)
  have f := A.H.rules.meet _ _ _ A.pc hx
  exact ha ((A.H.rules.lower _ _ f).resolve_right (by
    rw [A.H.top]; exact not_lt.mpr (A.H.rules.dim _))).symm

theorem edgeBody (s) : A.edge s ∈ D.body c := A.body ▸ mem_range_self _

theorem edgeOut (s) : A.edge s ∉ D.core c := by
  rw [← A.core]
  rintro ⟨v,h,e⟩
  have eq : v = boundaryInclusion _ s := A.emb.injective e
  subst v
  have hs : ‖s.val‖ = 1 := by simp [Sphere]
  exact hs.not_lt h

theorem onEdge (a : D.ProperFace c) : D.body a.val ⊆ range A.edge := by
  intro x hx
  obtain ⟨v,rfl⟩ := show
    x ∈ range A.f from A.body.symm ▸ A.H.rules.nested _ _ a.property.2 hx
  have le : ‖v.val‖ ≤ 1 := by simpa only [Disk,mem_closedBall,dist_zero_right] using v.property
  have ge : 1 ≤ ‖v.val‖ := by
    by_contra! lt
    have hc : A.f v ∈ D.core c := A.core ▸ ⟨v,lt,rfl⟩
    exact a.property.1 ((A.H.rules.lower _ _ (A.H.rules.meet _ _ _ hc hx)).resolve_right
      (by rw [A.H.top]; exact not_lt.mpr (A.H.rules.dim _))).symm
  exact ⟨⟨v.val,by simpa [Sphere,mem_sphere] using le.antisymm ge⟩,rfl⟩

theorem atOne (s) : A.O.collar (1,s) = A.O.J (A.edge s) := by
  rw [A.O.positive _ _ zero_lt_one]
  have e : rayDisk 1 s = boundaryInclusion _ s := Subtype.ext (by simp [rayDisk,boundaryInclusion])
  rw [e]; rfl

theorem atZero (s) : dist (A.O.collar (0,s)) p = r :=
  show A.O.collar (0,s) ∈ {x | dist x p = r} from A.O.rim ▸ mem_range_self s

omit A in
theorem radial (t : I) (s : ↥(Sphere (k+1))) : ‖(rayDisk t s).val‖ = t.val := by
  have h : ‖s.val‖ = 1 := by simp [Sphere]
  simp [rayDisk,norm_smul,h,abs_of_nonneg t.property.1]

theorem pos (t : I) (s) (ht : 0 < t) : A.f (rayDisk t s) ∈ ({p} : Set (W k))ᶜ := by
  intro h
  have e := A.emb.injective ((show A.f (rayDisk t s) = p from h).trans A.center.symm)
  have q := radial t s
  rw [e] at q
  exact (ne_of_gt (show 0 < t.val from ht)) (q.symm.trans norm_zero)

theorem outside (t : I) (s) (ht : 0 < t) : r < dist (A.O.collar (t,s)) p := by
  rw [A.O.positive t s ht]
  exact A.O.bij.mapsTo (A.pos t s ht)

/-- The collar meets the transported surviving bodies only at its outer end. -/
theorem seam {a : L} (ha : a ≠ c) {x} (hx : x ∈ D.body a)
    {t : I} {s} (h : A.O.collar (t,s) = A.O.J x) : t = 1 ∧ A.edge s = x := by
  have ht : 0 < t := by
    rcases (show (0 : I) ≤ t from t.property.1).eq_or_lt with e|e
    · subst t
      have gt : r < dist (A.O.J x) p := A.O.bij.mapsTo (A.miss ha hx)
      rw [← h,A.atZero] at gt; exact (lt_irrefl _ gt).elim
    exact e
  have eq := A.O.bij.injOn (A.pos t s ht) (A.miss ha hx) ((A.O.positive t s ht).symm.trans h)
  have e : t = 1 := by
    by_contra ne
    have lt := lt_of_le_of_ne (show t ≤ (1 : I) from t.property.2) ne
    have hc : x ∈ D.core c := by
      rw [← A.core]; exact ⟨_,show ‖(rayDisk t s).val‖ < 1 by rw [radial]; exact lt,eq⟩
    exact ha ((A.H.rules.lower _ _ (A.H.rules.meet _ _ _ hc hx)).resolve_right
      (by rw [A.H.top]; exact not_lt.mpr (A.H.rules.dim _))).symm
  subst t
  rw [A.atOne] at h
  exact ⟨rfl,A.O.bij.injOn (fun e => A.edgeOut s ((show A.edge s = p from e).symm ▸ A.pc))
    (A.miss ha hx) h⟩

theorem edgeFace (s) : ∃ a : D.ProperFace c, A.edge s ∈ D.core a.val := by
  obtain ⟨a,h⟩ := A.H.rules.cover (A.edge s)
  exact ⟨⟨a,fun e => A.edgeOut s (e ▸ h),A.H.rules.meet _ _ _ h (A.edgeBody s)⟩,h⟩

theorem cover (x) : ∃ a, x ∈ A.cells.core a := by
  rcases lt_trichotomy (dist x p) r with h|h|h
  · exact ⟨cap,h⟩
  · obtain ⟨s,rfl⟩ := show x ∈ range (fun s => A.O.collar (0,s)) by rw [A.O.rim]; exact h
    obtain ⟨a,ha⟩ := A.edgeFace s
    exact ⟨base a,s,ha,rfl⟩
  obtain ⟨y,hy,rfl⟩ := A.O.bij.surjOn (show x ∈ {x | r < dist x p} from h)
  obtain ⟨a,ha⟩ := A.H.rules.cover y
  by_cases e : a = c
  · subst a
    rw [← A.core] at ha
    obtain ⟨v,hv,rfl⟩ := ha
    have nz : v.val ≠ 0 := fun h => hy ((congrArg A.f (show v = ⟨0,mem_closedBall_self zero_le_one⟩
      from Subtype.ext h)).trans A.center)
    let t : I := ⟨‖v.val‖,norm_nonneg _,le_of_lt hv⟩
    let s : ↥(Sphere (k+1)) := ⟨‖v.val‖⁻¹ • v.val,by
      simp [Sphere,norm_smul,norm_ne_zero_iff.mpr nz]⟩
    have ht : 0 < t := norm_pos_iff.mpr nz
    have eq : rayDisk t s = v := Subtype.ext (smul_inv_smul₀ (norm_ne_zero_iff.mpr nz) _)
    obtain ⟨d,hd⟩ := A.edgeFace s
    exact ⟨wall d,t,s,ht,hv,hd,by rw [A.O.positive t s ht,eq]⟩
  exact ⟨old ⟨a,e⟩,y,ha,rfl⟩

theorem meet (a b) (x) (ha : x ∈ A.cells.core a) (hb : x ∈ A.cells.body b) :
    below a b := by
  cases a with
  | old a =>
    obtain ⟨y,hy,rfl⟩ := ha
    have hm := A.miss a.property (A.sub _ hy)
    cases b with
    | old b =>
      obtain ⟨z,hz,e⟩ := hb
      obtain rfl := A.O.bij.injOn (A.miss b.property hz) hm e
      exact A.H.rules.meet _ _ _ hy hz
    | base b =>
      obtain ⟨s,_,e⟩ := hb
      exact (zero_ne_one (A.seam a.property (A.sub _ hy) e).1).elim
    | wall b =>
      obtain ⟨t,s,hs,e⟩ := hb
      rw [(A.seam a.property (A.sub _ hy) e).2] at hs
      exact A.H.rules.meet _ _ _ hy hs
    | cap => exact (not_lt.mpr (show dist (A.O.J y) p ≤ r from hb) (A.O.bij.mapsTo hm)).elim
  | base a =>
    obtain ⟨s,hs,rfl⟩ := ha
    cases b with
    | old b =>
      obtain ⟨z,hz,e⟩ := hb
      exact (zero_ne_one (A.seam b.property hz e.symm).1).elim
    | base b =>
      obtain ⟨u,hu,e⟩ := hb
      obtain rfl := (Prod.mk.inj (A.O.collar_emb.injective e)).2
      exact A.H.rules.meet _ _ _ hs hu
    | wall b =>
      obtain ⟨t,u,hu,e⟩ := hb
      obtain rfl := (Prod.mk.inj (A.O.collar_emb.injective e)).2
      exact A.H.rules.meet _ _ _ hs hu
    | cap => trivial
  | wall a =>
    obtain ⟨t,s,ht,lt,hs,rfl⟩ := ha
    cases b with
    | old b =>
      obtain ⟨z,hz,e⟩ := hb
      exact (lt.ne (A.seam b.property hz e.symm).1).elim
    | base b =>
      obtain ⟨u,hu,e⟩ := hb
      exact (ht.ne (Prod.mk.inj (A.O.collar_emb.injective e)).1).elim
    | wall b =>
      obtain ⟨v,u,hu,e⟩ := hb
      obtain rfl := (Prod.mk.inj (A.O.collar_emb.injective e)).2
      exact A.H.rules.meet _ _ _ hs hu
    | cap => exact ((A.outside t s ht).not_ge hb).elim
  | cap =>
    change dist x p < r at ha
    cases b with
    | old b =>
      obtain ⟨z,hz,rfl⟩ := hb
      exact (ha.asymm (A.O.bij.mapsTo (A.miss b.property hz))).elim
    | base b =>
      obtain ⟨s,_,rfl⟩ := hb
      exact (ha.ne (A.atZero s)).elim
    | wall b =>
      obtain ⟨t,s,_,rfl⟩ := hb
      rcases (show (0 : I) ≤ t from t.property.1).eq_or_lt with e|e
      · subst t; exact (ha.ne (A.atZero s)).elim
      exact (ha.asymm (A.outside t s e)).elim
    | cap => trivial

theorem nested (a b) (h : below a b) : A.cells.body a ⊆ A.cells.body b := by
  intro x hx
  cases a <;> cases b <;> simp only [below] at h <;> try contradiction
  · exact image_mono (A.H.rules.nested _ _ h) hx
  · obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨s,rfl⟩ := A.onEdge _ (A.H.rules.nested _ _ h hy)
    exact ⟨1,s,A.H.rules.nested _ _ h hy,A.atOne s⟩
  · obtain ⟨s,hs,rfl⟩ := hx
    exact ⟨s,A.H.rules.nested _ _ h hs,rfl⟩
  · obtain ⟨s,hs,rfl⟩ := hx
    exact ⟨0,s,A.H.rules.nested _ _ h hs,rfl⟩
  · obtain ⟨s,_,rfl⟩ := hx
    exact (A.atZero s).le
  · obtain ⟨t,s,hs,rfl⟩ := hx
    exact ⟨t,s,A.H.rules.nested _ _ h hs,rfl⟩
  · exact hx

theorem fixed {x} (hx : x ∈ P \ {p}) : A.O.J x = x :=
  A.O.fixed x (le_of_not_ge fun h => disjoint_left.mp A.far (mem_closedBall.mpr h) hx)

theorem marks {x} (hx : x ∈ P \ {p}) :
    ∃ a : {a // a ≠ c}, D.dim a.val = k+1 ∧ x ∈ A.cells.core (old a) := by
  obtain ⟨a,ht,ha⟩ := A.H.rules.marks _ hx.1
  have ne : a ≠ c := by
    rintro rfl
    obtain ⟨f,_,_,_,m⟩ := A.M a
    exact hx.2 ((m _ hx.1 ha).1.symm.trans (m _ A.marked A.pc).1)
  exact ⟨⟨a,ne⟩,ht,x,ha,A.fixed hx⟩

theorem inside (a) : A.cells.core a ⊆ A.cells.body a := by
  intro x hx
  cases a with
  | old a => exact image_mono (A.sub _) hx
  | base a =>
    obtain ⟨s,h,e⟩ := hx
    exact ⟨s,A.sub _ h,e⟩
  | wall a =>
    obtain ⟨t,s,_,_,h,e⟩ := hx
    exact ⟨t,s,A.sub _ h,e⟩
  | cap => exact (show dist x p < r from hx).le

theorem unique (a b x) (ha : x ∈ A.cells.core a) (hb : x ∈ A.cells.core b) : a = b := by
  rcases A.H.lower a b (A.meet _ _ _ ha (A.inside _ hb)) with h|h
  · exact h
  exact ((A.H.lower b a (A.meet _ _ _ hb (A.inside _ ha))).resolve_right h.asymm).symm

/-- The ambient smooth germ still represents the chart because a neighborhood of each remaining mark lies beyond the buffer. -/
theorem oldFits (a : {a // a ≠ c}) :
    Fits Subtype.val (P \ {p}) (A.cells.core (old a)) (A.cells.body (old a)) (D.dim a.val) := by
  obtain ⟨u,hu,hi,hb,m⟩ := A.M a.val
  have hm (v) := A.miss a.property (show u v ∈ D.body a.val from hb ▸ mem_range_self _)
  let f : C(↥(Disk (D.dim a.val)),W k) :=
    ⟨A.O.J ∘ u,A.O.cont.comp_continuous u.continuous hm⟩
  refine ⟨f,(f.continuous.isClosedEmbedding (fun v w h => hu.injective
    (A.O.bij.injOn (hm v) (hm w) h))).isEmbedding,?_,?_,?_⟩
  · change range (A.O.J ∘ (u ∘ interiorInclusion _)) = A.O.J '' D.core a.val
    rw [range_comp,hi]
  · change range (A.O.J ∘ u) = A.O.J '' D.body a.val
    rw [range_comp,hb]
  intro x hx h
  obtain ⟨y,hy,e⟩ := h
  have eq := A.O.bij.injOn (A.miss a.property (A.sub _ hy)) (show x ∈ ({p} : Set (W k))ᶜ from hx.2)
    (e.trans (A.fixed hx).symm)
  subst y
  obtain ⟨h0,g,hg,hj,he⟩ := m x hx.1 hy
  refine ⟨(congrArg A.O.J h0).trans (A.fixed hx),g,hg,hj,?_⟩
  have gz : g 0 = x.val := (he.self_of_nhds (mem_closedBall_self zero_le_one)).trans
    (congrArg Subtype.val h0)
  have gt : R < dist (g 0) p.val := by
    rw [gz]
    exact lt_of_not_ge fun h => disjoint_left.mp A.far (mem_closedBall.mpr h) hx
  have ev := (hg.continuousAt.dist continuousAt_const).eventually (lt_mem_nhds gt)
  filter_upwards [he,ev] with v hv hd
  intro h
  change R < dist (g v) p.val at hd
  rw [hv h] at hd ⊢
  exact congrArg Subtype.val (A.O.fixed (u ⟨v,h⟩) hd.le).symm

theorem edgeChart (a : D.ProperFace c) :
    ∃ u : C(↥(Disk (D.dim a.val)),↥(Sphere (k+1))), IsEmbedding u ∧
      range u = A.edge ⁻¹' D.body a.val ∧
      u '' {v | ‖v.val‖ < 1} = A.edge ⁻¹' D.core a.val := by
  obtain ⟨f,hf,hi,hb,_⟩ := A.M a.val
  have he : IsEmbedding A.edge := by
    have cont : Continuous A.edge := A.f.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact (cont.isClosedEmbedding (fun x y h => Subtype.ext
      (congrArg (fun v : ↥(Disk (k+1)) => v.val) (A.emb.injective h)))).isEmbedding
  choose u hu using fun v => A.onEdge a (show f v ∈ D.body a.val from hb ▸ mem_range_self v)
  have e : A.edge ∘ u = f := funext hu
  have cont : Continuous u := he.isInducing.continuous_iff.mpr (e.symm ▸ f.continuous)
  refine ⟨⟨u,cont⟩,(cont.isClosedEmbedding (fun x y h => hf.injective
    ((hu x).symm.trans ((congrArg A.edge h).trans (hu y))))).isEmbedding,?_,?_⟩
  · change range u = _
    rw [← hb,← e,range_comp,preimage_image_eq _ he.injective]
  · change u '' _ = _
    rw [← hi,openRange,← e,image_comp,preimage_image_eq _ he.injective]

theorem noMark (a : Tile D c) (ne : ∀ b, a ≠ old b) (x) (hx : x ∈ P \ {p})
    (h : x ∈ A.cells.core a) : False := by
  obtain ⟨b,_,hb⟩ := A.marks hx
  exact ne b (A.unique _ _ _ h hb)

theorem fits (a) : Fits Subtype.val (P \ {p}) (A.cells.core a) (A.cells.body a) (A.cells.dim a) := by
  cases a with
  | old a => exact A.oldFits a
  | cap =>
    refine ⟨A.O.cap,A.O.cap_emb,?_,A.O.body,fun x hx h =>
      (A.noMark cap (by simp) x hx h).elim⟩
    rw [openRange]; exact A.O.core
  | base a =>
    obtain ⟨u,hu,hb,hi⟩ := A.edgeChart a
    let f : C(↥(Disk (D.dim a.val)),W k) :=
      ⟨fun v => A.O.collar (0,u v),A.O.collar.continuous.comp (continuous_const.prodMk u.continuous)⟩
    refine ⟨f,(f.continuous.isClosedEmbedding (fun x y h => hu.injective
      (Prod.mk.inj (A.O.collar_emb.injective h)).2)).isEmbedding,?_,?_,
      fun x hx h => (A.noMark (base a) (by simp) x hx h).elim⟩
    · rw [openRange]
      ext x
      constructor
      · rintro ⟨v,h,rfl⟩
        exact ⟨u v,show u v ∈ A.edge ⁻¹' D.core a.val by rw [← hi]; exact ⟨v,h,rfl⟩,rfl⟩
      · rintro ⟨s,hs,rfl⟩
        obtain ⟨v,h,rfl⟩ := show s ∈ u '' {v | ‖v.val‖ < 1} by rw [hi]; exact hs
        exact ⟨v,h,rfl⟩
    · ext x
      constructor
      · rintro ⟨v,rfl⟩
        exact ⟨u v,show u v ∈ A.edge ⁻¹' D.body a.val by rw [← hb]; exact mem_range_self _,rfl⟩
      · rintro ⟨s,hs,rfl⟩
        obtain ⟨v,rfl⟩ := show s ∈ range u by rw [hb]; exact hs
        exact ⟨v,rfl⟩
  | wall a =>
    obtain ⟨u,hu,hb,hi⟩ := A.edgeChart a
    obtain ⟨g,hg,sur,op⟩ := productChart (D.dim a.val)
    let f : C(↥(Disk (D.dim a.val+1)),W k) :=
      ⟨fun v => A.O.collar ((g v).1,u (g v).2),A.O.collar.continuous.comp
        (g.continuous.fst.prodMk (u.continuous.comp g.continuous.snd))⟩
    refine ⟨f,(f.continuous.isClosedEmbedding ?_).isEmbedding,?_,?_,
      fun x hx h => (A.noMark (wall a) (by simp) x hx h).elim⟩
    · intro v w h
      obtain ⟨e,j⟩ := Prod.mk.inj (A.O.collar_emb.injective h)
      exact hg.injective (Prod.ext e (hu.injective j))
    · ext x
      constructor
      · rintro ⟨z,rfl⟩
        let y := g (interiorInclusion _ z)
        obtain ⟨l,h,n⟩ := (op y.1 y.2).mp ⟨z,rfl⟩
        exact ⟨y.1,u y.2,l,h,show u y.2 ∈ A.edge ⁻¹' D.core a.val by
          rw [← hi]; exact ⟨_,n,rfl⟩,rfl⟩
      · rintro ⟨t,s,l,h,hs,rfl⟩
        obtain ⟨v,n,rfl⟩ := show s ∈ u '' {v | ‖v.val‖ < 1} by rw [hi]; exact hs
        obtain ⟨z,hz⟩ := (op t v).mpr ⟨l,h,n⟩
        exact ⟨z,congrArg (fun y : I × ↥(Disk (D.dim a.val)) => A.O.collar (y.1,u y.2)) hz⟩
    · ext x
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨(g z).1,u (g z).2,show u (g z).2 ∈ A.edge ⁻¹' D.body a.val by
          rw [← hb]; exact mem_range_self _,rfl⟩
      · rintro ⟨t,s,hs,rfl⟩
        obtain ⟨v,rfl⟩ := show s ∈ range u by rw [hb]; exact hs
        obtain ⟨z,hz⟩ := sur (t,v)
        exact ⟨z,congrArg (fun y : I × ↥(Disk (D.dim a.val)) => A.O.collar (y.1,u y.2)) hz⟩

theorem rules (hk : 3 ≤ k) : A.cells.Rules k ∅ (P \ {p}) := by
  refine ⟨A.cover,A.unique,A.meet,A.nested,A.H.lower,fun _ _ _ => Iff.rfl,
    fun _ _ => id,A.H.bound,?_,fun d h _ => A.H.two hk d h,
    A.H.fullDual A.cells rfl rfl hk (fun _ => id),?_⟩
  · intro a
    by_cases h : a = cap
    · subst a; exact ⟨cap,rfl,trivial⟩
    obtain ⟨b,_,ht,hf⟩ := A.H.pure ∅ A.H.emptyRetained.pure a (by simp [h])
    exact ⟨b,ht,hf⟩
  · intro x hx
    obtain ⟨a,ha,h⟩ := A.marks hx
    exact ⟨old a,ha,h⟩

variable {S : Set L}
theorem unchanged (clear : ∀ a ∈ S, Disjoint (closedBall p R) (D.body a))
    (a : {a // a ≠ c}) (ha : a.val ∈ S) :
    A.cells.core (old a) = D.core a.val ∧ A.cells.body (old a) = D.body a.val := by
  have eq (U : Set (W k)) (h : U ⊆ D.body a.val) : A.O.J '' U = U := by
    have fix (x) (hx : x ∈ U) : A.O.J x = x := A.O.fixed x (le_of_not_ge fun he =>
      disjoint_left.mp (clear _ ha) (mem_closedBall.mpr he) (h hx))
    exact Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; rw [fix _ hx]; exact hx)
      (fun x hx => ⟨x,hx,fix x hx⟩)
  exact ⟨eq _ (A.sub _),eq _ Subset.rfl⟩

theorem retained (hk : 3 ≤ k) (hs : D.Retained k P S) (hc : c ∉ S)
    (clear : ∀ a ∈ S, Disjoint (closedBall p R) (D.body a)) (hr : r < R) :
    A.cells.Retained k (P \ {p}) (Data.reserved D c S) := by
  refine ⟨?_,?_,A.H.pure S hs.pure,A.H.retainedDual A.cells rfl rfl hk S hc hs⟩
  · rintro a (rfl|⟨b,hb,rfl⟩)
    · rfl
    · exact hs.top _ hb
  · rintro a (rfl|⟨b,hb,rfl⟩)
    · exact A.far.mono_left (fun x hx => mem_closedBall.mpr
        ((show dist x p ≤ r from hx).trans hr.le))
    · rw [(A.unchanged clear b hb).2]
      exact (hs.clear _ hb).mono_right sdiff_subset
end Chart

theorem build {D : Pattern L (W k)} {P : Set (W k)} {p : W k} {r R : ℝ}
    (hk : 3 ≤ k) (odd : Odd k) (H : D.Rules k ∅ P)
    (M : ∀ a, Fits Subtype.val P (D.core a) (D.body a) (D.dim a))
    (ht : D.dim c = k+1) (link : D.LinkRules k c) (hp : p ∈ P) (pc : p ∈ D.core c)
    (hr : 0 < r) (hR : r < R) (h1 : R < 1)
    (far : Disjoint (closedBall p R) (P \ {p})) :
    Nonempty (Chart D c P p r R) := by
  have sub (a : L) : D.core a ⊆ D.body a ∧ (D.core a).Nonempty := by
    obtain ⟨f,_,hi,hb,_⟩ := M a
    rw [← hi,← hb]
    exact ⟨range_comp_subset_range _ _,⟨_,⟨0,mem_ball_self zero_lt_one⟩,rfl⟩⟩
  have mc := M c
  rw [ht] at mc
  obtain ⟨f,hf,hi,hb,m⟩ := mc
  obtain ⟨e,g⟩ := m p hp pc
  obtain ⟨O⟩ := openPoint k hk odd f p hf e g r R hr hR h1
  rw [openRange] at hi
  refine ⟨⟨⟨H,ht,link,?_,?_,?_,?_⟩,M,hp,pc,far,f,hf,e,hb,hi,O⟩⟩
  · intro a
    obtain ⟨x,hx⟩ := (sub a).2
    exact H.meet _ _ _ hx ((sub a).1 hx)
  · intro a b d ab bd
    obtain ⟨x,hx⟩ := (sub a).2
    exact H.meet _ _ _ hx (H.nested _ _ bd (H.nested _ _ ab ((sub a).1 hx)))
  · intro a h
    obtain ⟨x,hx⟩ := (sub a).2
    exact (H.bd a x hx).mpr h
  · let s : ↥(Sphere (k+1)) := ⟨EuclideanSpace.single (Fin.last k) 1,by simp [Sphere]⟩
    obtain ⟨a,ha⟩ := H.cover (f (boundaryInclusion _ s))
    have ne : a ≠ c := by
      rintro rfl
      rw [← hi] at ha
      obtain ⟨v,hv,eq⟩ := ha
      have ev := hf.injective eq
      subst v
      exact (show ‖s.val‖ = 1 by simp [s]).not_lt hv
    obtain ⟨b,_⟩ := link.pure ⟨a,ne,H.meet _ _ _ ha (hb ▸ mem_range_self _)⟩
    exact ⟨b⟩
end Collar

open Collar
theorem refineCollar : refinementStatement := by
  intro k hk odd L fin P _ D H M S hs c hc ht link p hp pc r R hr hR h1 far clear
  obtain ⟨A⟩ := build hk odd H M ht link hp pc hr hR h1 far
  let i : {a // a ≠ c} ↪ Tile D c := ⟨Tile.old,fun _ _ => Tile.old.inj⟩
  refine ⟨Tile D c,inferInstance,A.cells,Tile.cap,i,A.rules hk,A.fits,rfl,rfl,rfl,
    fun _ => by simp [i],fun _ => rfl,fun _ _ => Iff.rfl,?_,A.unchanged clear,
    fun a x hx h => ⟨x,h,A.fixed hx⟩,A.retained hk hs hc clear hR⟩
  intro a b h
  cases b with
  | old b => exact ⟨b,rfl⟩
  | base | wall | cap => contradiction

end IndexGeometry.TOP08.MonoCells
