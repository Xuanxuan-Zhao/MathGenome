import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GIncidenceDrawing
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSeparateStrands
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLines
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Finset.Powerset

noncomputable section
open scoped Classical
open Set Specs.FiniteCombinatorics.Graph.Plane.Foundations
namespace A056.Inc

lemma span {l : PlanarLine} {a b : E 2} (ha : a ∈ l.val) (hb : b ∈ l.val)
    (hne : a ≠ b) : line[ℝ,a,b] = l.val := by
  have h : Collinear ℝ (l.val : Set (E 2)) := by
    apply collinear_iff_finrank_le_one.mpr
    rw [← direction_affineSpan, AffineSubspace.affineSpan_coe, l.property]
  exact (h.affineSpan_eq_of_ne ha hb hne).trans l.val.affineSpan_coe

lemma unique {l k : PlanarLine} {a b : E 2} (ha : a ∈ l.val) (hb : b ∈ l.val)
    (h : a ∈ k.val) (g : b ∈ k.val) (hne : a ≠ b) : l = k :=
  Subtype.ext ((span ha hb hne).symm.trans (span h g hne))

lemma axis (l : PlanarLine) : ∃ f : E 2 →ᵃ[ℝ] ℝ, InjOn f l.val := by
  by_cases hs : (l.val : Set (E 2)).Subsingleton
  · exact ⟨0, fun _ hx _ hy _ => hs hx hy⟩
  obtain ⟨x,hx,y,hy,ne⟩ := Set.not_subsingleton_iff.mp hs
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact ne (by ext i; exact h i)
  let f : E 2 →ᵃ[ℝ] ℝ := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).toLinearMap.toAffineMap
  refine ⟨f, ?_⟩
  intro a ha b hb he
  by_contra hn
  have const (z : E 2) (hz : z ∈ l.val) : f z = f b := by
    rw [← span ha hb hn] at hz
    obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    rw [AffineMap.apply_lineMap, he, AffineMap.lineMap_same_apply]
  exact hi ((const x hx).trans (const y hy).symm)

def coord (l : PlanarLine) := (axis l).choose

lemma between {l : PlanarLine} {a b z : E 2} (ha : a ∈ l.val) (hb : b ∈ l.val)
    (hz : z ∈ l.val) (lt : coord l a < coord l b) :
    z ∈ openSegment ℝ a b ↔ coord l a < coord l z ∧ coord l z < coord l b := by
  change _ ↔ coord l z ∈ Ioo (coord l a) (coord l b)
  rw [← openSegment_eq_Ioo lt, ← image_openSegment]
  exact ⟨fun h => mem_image_of_mem _ h, fun ⟨w,hw,e⟩ =>
    (show w = z from (axis l).choose_spec
      (l.val.convex.segment_subset ha hb (openSegment_subset_segment _ _ _ hw)) hz e) ▸ hw⟩

variable {P : Finset (E 2)} {L : Finset PlanarLine}

def graph (P : Finset (E 2)) (L : Finset PlanarLine) : SimpleGraph ↥P where
  Adj a b := a ≠ b ∧ (∃ l ∈ L, a.val ∈ l.val ∧ b.val ∈ l.val) ∧
    ∀ v : ↥P, v.val ∉ openSegment ℝ a.val b.val
  symm := by
    constructor
    rintro a b ⟨hne,⟨l,h,ha,hb⟩,g⟩
    exact ⟨hne.symm,⟨l,h,hb,ha⟩,by rw [openSegment_symm]; exact g⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev Hits (P : Finset (E 2)) (L : Finset PlanarLine) :=
  (P ×ˢ L).filter fun q => q.1 ∈ q.2.val

def charge (q : ↥(Hits P L)) : (graph P L).edgeSet ⊕ ↥L → Prop
  | .inl e => ∃ a b : ↥P, e.val = s(a,b) ∧ a.val = q.val.1 ∧
      b.val ∈ q.val.2.val ∧ coord q.val.2 a.val < coord q.val.2 b.val
  | .inr l => l.val = q.val.2 ∧ ∀ x ∈ P, x ∈ l.val.val → coord l.val x ≤ coord l.val q.val.1

lemma charged (q : ↥(Hits P L)) : ∃ t, charge q t := by
  rcases q with ⟨⟨x,l⟩,hq⟩
  have ⟨h,hx⟩ := Finset.mem_filter.mp hq
  obtain ⟨xp,hl⟩ := Finset.mem_product.mp h
  let S := P.filter fun y => y ∈ l.val ∧ coord l x < coord l y
  by_cases hs : S.Nonempty
  · obtain ⟨y,hy,miny⟩ := S.exists_min_image (coord l) hs
    obtain ⟨yp,hy,lt⟩ := Finset.mem_filter.mp hy
    let a : ↥P := ⟨x,xp⟩
    let b : ↥P := ⟨y,yp⟩
    have adj : (graph P L).Adj a b := by
      refine ⟨fun e => lt.ne (congrArg (fun v : ↥P => coord l v.val) e), ⟨l,hl,hx,hy⟩, ?_⟩
      intro v hv
      have hlv := l.val.convex.segment_subset hx hy (openSegment_subset_segment _ _ _ hv)
      have hh := (between hx hy hlv lt).mp hv
      exact hh.2.not_ge (miny _ (Finset.mem_filter.mpr ⟨v.property,hlv,hh.1⟩))
    exact ⟨.inl ⟨s(a,b),adj⟩,a,b,rfl,rfl,hy,lt⟩
  · exact ⟨.inr ⟨l,hl⟩,rfl,fun y yp hy => le_of_not_gt fun lt =>
      hs ⟨y,Finset.mem_filter.mpr ⟨yp,hy,lt⟩⟩⟩

lemma uncharge (q r : ↥(Hits P L)) (t) (hq : charge q t) (hr : charge r t) : q = r := by
  rcases q with ⟨⟨x,l⟩,qx⟩
  rcases r with ⟨⟨y,k⟩,ry⟩
  obtain ⟨xp,hx⟩ := Finset.mem_filter.mp qx
  obtain ⟨yp,hy⟩ := Finset.mem_filter.mp ry
  change x ∈ l.val at hx
  change y ∈ k.val at hy
  cases t with
  | inr z =>
    obtain ⟨e,h⟩ := hq
    obtain ⟨d,g⟩ := hr
    change z.val = l at e
    change z.val = k at d
    subst l k
    have eq := (axis z.val).choose_spec hx hy
      (le_antisymm (g x (Finset.mem_product.mp xp).1 hx) (h y (Finset.mem_product.mp yp).1 hy))
    subst y
    rfl
  | inl z =>
    obtain ⟨a,b,e,ex,hb,lt⟩ := hq
    obtain ⟨c,d,f,ey,hd,lt'⟩ := hr
    change a.val = x at ex
    change c.val = y at ey
    subst x y
    change b.val ∈ l.val at hb
    change d.val ∈ k.val at hd
    change coord l a.val < coord l b.val at lt
    change coord k c.val < coord k d.val at lt'
    have ne : a.val ≠ b.val := fun he => lt.ne (congrArg _ he)
    rcases Sym2.eq_iff.mp (e.symm.trans f) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have eq := unique hx hb hy hd ne
      subst k
      rfl
    · have eq := unique hx hb hd hy ne
      subst k
      exact (lt.asymm lt').elim

lemma count (P : Finset (E 2)) (L : Finset PlanarLine) :
    incidenceCount P L ≤ (graph P L).edgeSet.ncard + L.card := by
  choose f hf using (charged (P := P) (L := L))
  have hi : Function.Injective f := fun q r e => uncharge q r _ (hf q) (e.symm ▸ hf r)
  have h := Finite.card_le_of_embedding (Function.Embedding.mk f hi)
  rw [Nat.card_sum, Nat.card_coe_set_eq] at h
  rw [Nat.card_eq_fintype_card (α := ↥(Hits P L)), Fintype.card_coe, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h

abbrev pt (v : ↥P) := planeCoordinates v.val

def straight (P : Finset (E 2)) (L : Finset PlanarLine) : PlaneDrawing (graph P L) where
  point := pt
  point_injective := planeCoordinates.injective.comp Subtype.val_injective
  edge e := Sym2.lift ⟨fun a b : ↥P => segment ℝ (pt a) (pt b),
    fun _ _ => segment_symm _ _ _⟩ e.val
  edge_arc a b h := by
    let R : Strands.Rod := ⟨pt a,pt b,fun e => h.ne (Subtype.ext (planeCoordinates.injective e))⟩
    change IsSimplePolygonalArc R.a R.b (segment ℝ R.a R.b)
    rw [R.seg]
    simpa only [Strands.Rod.trace, Strands.Rod.old] using
      R.arc (r := 1/10) (by norm_num) (by norm_num) 0

abbrev Edge (P : Finset (E 2)) (L : Finset PlanarLine) := (graph P L).edgeSet

def On (e : Edge P L) (l : PlanarLine) := ∀ v ∈ e.val, v.val ∈ l.val

lemma ends (e : Edge P L) : ∃ a b : ↥P, e.val = s(a,b) := by
  exact Sym2.ind (fun a b => ⟨a,b,rfl⟩) e.val

lemma support (e : Edge P L) : ∃ l : ↥L, On e l.val := by
  obtain ⟨a,b,he⟩ := ends e
  have h := e.property
  rw [he] at h
  change (graph P L).Adj a b at h
  obtain ⟨l,hl,ha,hb⟩ := h.2.1
  refine ⟨⟨l,hl⟩,fun v hv => ?_⟩
  rw [he,Sym2.mem_iff] at hv
  rcases hv with rfl|rfl
  · exact ha
  · exact hb

lemma seg (e : Edge P L) {a b} (he : e.val = s(a,b)) :
    (straight P L).edge e = segment ℝ (pt a) (pt b) := by
  unfold straight
  dsimp
  rw [he]
  rfl

lemma interior {e : Edge P L} {a b} (he : e.val = s(a,b)) {x : Point}
    (hx : x ∈ (straight P L).edgeInterior e) :
    planeCoordinates.symm x ∈ openSegment ℝ a.val b.val ∧
      x ∈ openSegment ℝ (pt a) (pt b) := by
  have hm := hx.1
  rw [seg e he] at hm
  have ho := mem_openSegment_of_ne_left_right
    (fun eq => hx.2 ⟨a,by simp [he],eq⟩) (fun eq => hx.2 ⟨b,by simp [he],eq⟩) hm
  let f := planeCoordinates.symm.toLinearEquiv.toLinearMap.toAffineMap
  have h := mem_image_of_mem f ho
  rw [image_openSegment] at h
  exact ⟨by simpa [f,pt,straight] using h,ho⟩

lemma clean (e : Edge P L) (v : ↥P) : pt v ∉ (straight P L).edgeInterior e := by
  intro hx
  obtain ⟨a,b,he⟩ := ends e
  have h := e.property
  rw [he] at h
  change (graph P L).Adj a b at h
  exact h.2.2 v (by simpa [pt] using (interior he hx).1)

lemma ordered {e : Edge P L} {l} (h : On e l) :
    ∃ a b : ↥P, e.val = s(a,b) ∧ coord l a.val < coord l b.val := by
  obtain ⟨a,b,he⟩ := ends e
  have g := e.property
  rw [he] at g
  change (graph P L).Adj a b at g
  have ne : coord l a.val ≠ coord l b.val := fun eq => g.ne (Subtype.ext
    ((axis l).choose_spec (h a (by simp [he])) (h b (by simp [he])) eq))
  rcases ne.lt_or_gt with lt|lt
  · exact ⟨a,b,he,lt⟩
  · exact ⟨b,a,he.trans (Sym2.eq_swap),lt⟩

structure Gap (e : Edge P L) (l : PlanarLine) (x : E 2) where
  a : ↥P
  b : ↥P
  endsEq : e.val = s(a,b)
  left : a.val ∈ l.val
  right : b.val ∈ l.val
  mem : x ∈ l.val
  lo : coord l a.val < coord l x
  hi : coord l x < coord l b.val
  skip : ∀ v : ↥P, v.val ∈ l.val → coord l a.val < coord l v.val → coord l v.val < coord l b.val → False

def gap {e : Edge P L} {l} (h : On e l) {x} (hx : x ∈ (straight P L).edgeInterior e) :
    Gap e l (planeCoordinates.symm x) := by
  let a := (ordered h).choose
  let b := (ordered h).choose_spec.choose
  have he : e.val = s(a,b) := (ordered h).choose_spec.choose_spec.1
  have lt : coord l a.val < coord l b.val := (ordered h).choose_spec.choose_spec.2
  have ha := h a (by simp [he])
  have hb := h b (by simp [he])
  have ho := (interior he hx).1
  have hm := l.val.convex.segment_subset ha hb (openSegment_subset_segment _ _ _ ho)
  have hh := (between ha hb hm lt).mp ho
  have g := e.property
  rw [he] at g
  change (graph P L).Adj a b at g
  exact ⟨a,b,he,ha,hb,hm,hh.1,hh.2,fun v hv u w => g.2.2 v ((between ha hb hv lt).mpr ⟨u,w⟩)⟩

lemma same {e f : Edge P L} {l x} (p : Gap e l x) (q : Gap f l x) : e = f := by
  have ha : p.a = q.a := Subtype.ext ((axis l).choose_spec p.left q.left
    (le_antisymm (le_of_not_gt fun h => q.skip _ p.left h (p.lo.trans q.hi))
      (le_of_not_gt fun h => p.skip _ q.left h (q.lo.trans p.hi))))
  have hb : p.b = q.b := Subtype.ext ((axis l).choose_spec p.right q.right
    (le_antisymm (le_of_not_gt fun h => p.skip _ q.right (p.lo.trans q.hi) h)
      (le_of_not_gt fun h => q.skip _ p.right (q.lo.trans p.hi) h)))
  exact Subtype.ext (by rw [p.endsEq,q.endsEq,ha,hb])

lemma parallel {u v : Point} (h : u ≠ 0) (eq : u.1 * v.2 = u.2 * v.1) :
    ∃ t : ℝ, t ≠ 0 ∧ ∃ s : ℝ, t • v = s • u := by
  by_cases hz : u.1 = 0
  · have hn : u.2 ≠ 0 := fun e => h (Prod.ext hz e)
    exact ⟨_,hn,v.2,Prod.ext (by change u.2 * v.1 = v.2 * u.1; rw [← eq,mul_comm])
      (mul_comm _ _)⟩
  exact ⟨_,hz,v.1,Prod.ext (mul_comm _ _) (by change u.1 * v.2 = v.1 * u.2; rw [eq,mul_comm])⟩

lemma det {e f : Edge P L} {l k x} (p : Gap e l x) (q : Gap f k x) (ne : l ≠ k) :
    ((pt p.b).1 - (pt p.a).1) * ((pt q.b).2 - (pt q.a).2) ≠
    ((pt p.b).2 - (pt p.a).2) * ((pt q.b).1 - (pt q.a).1) := by
  intro eq
  have hp : pt p.b - pt p.a ≠ 0 := sub_ne_zero.mpr fun h =>
    (p.lo.trans p.hi).ne (congrArg (coord l) (planeCoordinates.injective h.symm))
  have hq : q.b.val - q.a.val ≠ 0 := sub_ne_zero.mpr fun h =>
    (q.lo.trans q.hi).ne (congrArg (coord k) h.symm)
  obtain ⟨t,ht,s,hs⟩ := parallel (v := pt q.b - pt q.a) hp eq
  have he : t • (q.b.val - q.a.val) = s • (p.b.val - p.a.val) :=
    planeCoordinates.injective (by rw [map_smul,map_smul,map_sub,map_sub]; exact hs)
  have hmem : t • (q.b.val - q.a.val) ∈ l.val.direction := by
    rw [he]
    exact l.val.direction.smul_mem _ (AffineSubspace.vsub_mem_direction p.right p.left)
  have hmem' : t • (q.b.val - q.a.val) ∈ k.val.direction :=
    k.val.direction.smul_mem _ (AffineSubspace.vsub_mem_direction q.right q.left)
  apply ne
  exact unique (AffineSubspace.vadd_mem_of_mem_direction hmem p.mem) p.mem
    (AffineSubspace.vadd_mem_of_mem_direction hmem' q.mem) q.mem
    (by simpa [vadd_eq_add] using smul_ne_zero ht hq)

lemma meet (e f : Edge P L) (hn : e ≠ f) (x : Point)
    (hx : x ∈ (straight P L).edgeInterior e ∩ (straight P L).edgeInterior f) :
    (∀ v : ↥P, v ∈ e.val → v ∉ f.val) ∧ (straight P L).TransverseAt e f x := by
  obtain ⟨l,hl⟩ := support e
  obtain ⟨k,hk⟩ := support f
  let p := gap hl hx.1
  let q := gap hk hx.2
  have ne : l.val ≠ k.val := fun h => hn (same p (gap (show On f l.val by rw [h]; exact hk) hx.2))
  constructor
  · intro v hv hw
    have nv : v.val ≠ planeCoordinates.symm x := fun h =>
      clean e v (by rw [show pt v = x from planeCoordinates.eq_symm_apply.mp h]; exact hx.1)
    exact ne (unique (hl v hv) p.mem (hk v hw) q.mem nv)
  · exact ⟨pt p.a,pt p.b,pt q.a,pt q.b,(seg e p.endsEq).symm.subset,
      (seg f q.endsEq).symm.subset,(interior p.endsEq hx.1).2,(interior q.endsEq hx.2).2,
      det p q ne⟩

variable {D : PlaneDrawing (graph P L)}

def Separated (D : PlaneDrawing (graph P L)) : Prop :=
  ∀ e f : Edge P L, e ≠ f →
    (D.edgeInterior e ∩ D.edgeInterior f).Subsingleton ∧
    ((D.edgeInterior e ∩ D.edgeInterior f).Nonempty →
      ((straight P L).edgeInterior e ∩ (straight P L).edgeInterior f).Nonempty)

structure Witness (D : PlaneDrawing (graph P L)) (x : Point) (l k : PlanarLine) where
  e : Edge P L
  f : Edge P L
  ne : e ≠ f
  h : On e l
  g : On f k
  hit : x ∈ D.edgeInterior e ∩ D.edgeInterior f
  old : Point
  orig : old ∈ (straight P L).edgeInterior e ∩ (straight P L).edgeInterior f

namespace Witness
variable {x y : Point} {l k : PlanarLine}

def flip (w : Witness D x l k) : Witness D x k l :=
  ⟨w.f,w.e,w.ne.symm,w.g,w.h,⟨w.hit.2,w.hit.1⟩,w.old,⟨w.orig.2,w.orig.1⟩⟩

lemma distinct (w : Witness D x l k) : l ≠ k := by
  rintro rfl
  exact w.ne (same (gap w.h w.orig.1) (gap w.g w.orig.2))

lemma one (hs : Separated D) (w : Witness D x l k) (v : Witness D y l k) : x = y := by
  have ho : w.old = v.old := by
    apply planeCoordinates.symm.injective
    by_contra hn
    exact w.distinct (unique (gap w.h w.orig.1).mem (gap v.h v.orig.1).mem
      (gap w.g w.orig.2).mem (gap v.g v.orig.2).mem hn)
  have hv := v.orig
  rw [← ho] at hv
  have he := same (gap w.h w.orig.1) (gap v.h hv.1)
  have hf := same (gap w.g w.orig.2) (gap v.g hv.2)
  exact (hs _ _ w.ne).1 w.hit (by rw [he,hf]; exact v.hit)

end Witness

lemma assign (hs : Separated D) (x : ↥D.crossings) :
    ∃ t : ↥(L.powersetCard 2), ∃ l k : PlanarLine, (t.val : Set PlanarLine) = {l,k} ∧
      Nonempty (Witness D x.val l k) := by
  obtain ⟨e,f,ne,hx⟩ := x.property
  obtain ⟨z,hz⟩ := (hs e f ne).2 ⟨x.val,hx⟩
  obtain ⟨l,hl⟩ := support e
  obtain ⟨k,hk⟩ := support f
  let w : Witness D x.val l.val k.val := ⟨e,f,ne,hl,hk,hx,z,hz⟩
  have hm : ({l.val,k.val} : Finset PlanarLine) ∈ L.powersetCard 2 := by
    rw [Finset.mem_powersetCard]
    exact ⟨by simp [Finset.insert_subset_iff,l.property,k.property],Finset.card_pair w.distinct⟩
  exact ⟨⟨_,hm⟩,l.val,k.val,by simp,⟨w⟩⟩

lemma bound (hs : Separated D) : D.crossings.Finite ∧ D.crossingCount ≤ L.card.choose 2 := by
  choose F hF using assign hs
  have hi : Function.Injective F := by
    intro x y eq
    obtain ⟨l,k,h,⟨w⟩⟩ := hF x
    obtain ⟨a,b,g,⟨v⟩⟩ := hF y
    rw [eq,g] at h
    apply Subtype.ext
    rcases Set.pair_eq_pair_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Witness.one hs w v
    · exact Witness.one hs w v.flip
  have h := Finite.card_le_of_embedding (Function.Embedding.mk F hi)
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard] at h
  exact ⟨Finite.of_injective F hi,h⟩

end A056.Inc

namespace A056
open Inc

theorem incidenceDrawing : GIncidenceDrawingSpec.incidenceDrawing := by
  intro P L
  obtain ⟨D,hd,hg,hs⟩ := separateStrands (straight P L) (fun _ _ _ => rfl) clean meet
  exact ⟨graph P L,fun _ _ => Iff.rfl,count P L,D,fun a => congrFun hd a,hg,bound hs⟩

end A056
