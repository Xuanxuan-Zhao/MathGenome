import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCertificateChecks
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CountableLevels

universe u
namespace PC2D1.FND06.InternalCertificateChecks
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible LevelCertificates LevelCertificates.Internal
open LevelCertificates.Birth LevelCertificates.Certificate LevelCertificates.TruthBits

private theorem freeStandard (a : ℕ) (v : Env) (i : ℕ) :
    standard.free a v i = (a :: v).getD i a := by
  cases i with
  | zero => simp [Language.free,standard,natOps,List.getD]
  | succ i => simp [Language.free,standard,natOps,List.getD]

private theorem lookupStandard (a : ℕ) (v h : Env) (x b : ℕ) :
    standard.lookup a v h x b ↔ lookup a v h x b := by
  simp only [Language.lookup,freeStandard]
  rfl

private theorem containsStandard (v : Env) (b : ℕ) :
    standard.contains v b ↔ b ∈ v := by
  exact List.mem_iff_getElem?.symm

private theorem diffStandard (R : LevelCertificates.Rel) (v w : Env) :
    standard.diff R v w ↔ FirstDifference R v w := by
  change (∃ i, i < v.length ∧ i < w.length ∧
    (∀ j, j < i → v[j]? = w[j]?) ∧
    ∃ a b, v[i]? = some a ∧ w[i]? = some b ∧ R a b) ↔ _
  constructor
  · rintro ⟨i,hi,hj,h,a,b,ha,hb,r⟩
    rw [List.getElem?_eq_getElem hi,Option.some.injEq] at ha
    rw [List.getElem?_eq_getElem hj,Option.some.injEq] at hb
    refine ⟨i,hi,hj,?_,by rw [ha,hb]; exact r⟩
    intro j hj'
    simpa only [List.getElem?_eq_getElem (hj'.trans hi),
      List.getElem?_eq_getElem (hj'.trans hj),Option.some.injEq] using h j hj'
  · rintro ⟨i,hi,hj,h,r⟩
    refine ⟨i,hi,hj,?_,_,_,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,r⟩
    intro j hj'
    rw [List.getElem?_eq_getElem (hj'.trans hi),List.getElem?_eq_getElem (hj'.trans hj),h j hj']

private theorem priorStandard (R : LevelCertificates.Rel) (k : ℕ) (v : Env) (l : ℕ) (w : Env) :
    standard.prior R k v l w ↔ precedes R k v l w := by
  simp only [Language.prior,diffStandard]
  rfl

theorem agreement : Expected.agreement := by
  intro r z
  unfold Diagram.tests Certificate.tests
  simp only [Diagram.recursion,Diagram.legal,containsStandard,Diagram.birth,Diagram.advance,
    Diagram.compareNew,Diagram.minimal,priorStandard,Diagram.honest,Diagram.clause,
    lookupStandard,Diagram.sections]
  rfl

open Codes.Grid
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private later from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o m i r f : M}
  {D : Machine E o} {P : Programs} {c : Form (Fin 3)}
local notation "I" => Num E o
variable {B : Diagram (Num E o) (Num E o)}

theorem foundedOfCopy (H : modelsZF E) (oi : isOrdSet E i)
    (copy : Copy (E := E) (o := o) P c r i m B) : Founded E o B := by
  obtain ⟨f,hf,dom,info⟩ := copy
  intro s so sub ne
  let p : Form (Option (Fin 2)) :=
    Core.bex (some 0) (Core.eval (some (some 1)) (some none) none)
  obtain ⟨t,ht,_⟩ := exactSubset E H p ![s,f] i
  have spec (x) : E x t ↔ E x i ∧ ∃ a, E a s ∧ graphValue E f x a := by
    have hx := ht x
    simp only [p,sat_bex,sat_eval,Option.elim] at hx
    exact hx
  have get (a : I) (ha : E a.val s) : ∃ x, E x t ∧ graphValue E f x a.val := by
    obtain ⟨da,ia⟩ := sub a ha
    obtain ⟨x,hx⟩ := (dom a).mp da
    exact ⟨x,(spec x).mpr ⟨(info a x hx).1.mp ia,_,ha,hx⟩,hx⟩
  obtain ⟨b,hb⟩ := ne
  obtain ⟨y,hy,_⟩ := get b hb
  obtain ⟨x,hx,minimal⟩ := oi.2.1 t (fun z hz => ((spec z).mp hz).1) ⟨y,hy⟩
  obtain ⟨_,a,ha,g⟩ := (spec x).mp hx
  refine ⟨⟨a,so a ha⟩,ha,?_⟩
  intro b hb ab
  obtain ⟨z,hz,k⟩ := get b hb
  exact minimal z hz (((info b z k).2.2 ⟨a,so a ha⟩ x g).1.mp ab.2.2)

omit [Nonempty M] in
private theorem nameOf (hf : Injection E m o f) {x : M} (hx : E x m) :
    ∃ a : I, graphValue E f x a.val := by
  obtain ⟨a,ha⟩ := (hf.1.1.1 x).mp hx
  exact ⟨⟨a,hf.2.1 x a ha⟩,ha⟩

omit [Nonempty M] in
private theorem uniqueName (hf : Injection E m o f) {x : M} {a b : I}
    (ha : graphValue E f x a.val) (hb : graphValue E f x b.val) : a = b :=
  Subtype.ext ((hf.1.1.2 x ((hf.1.1.1 x).mpr ⟨_,ha⟩)).unique ha hb)

theorem shapeOfCopy (C : Context D P) (hm : level E P false true r i m)
    (lim : OrdinalRec.limitAt E i) (copy : Copy (E := E) (o := o) P c r i m B) : B.shape := by
  obtain ⟨f,hf,dom,info⟩ := copy
  have L := hierarchyLaws C false true r
  obtain ⟨oi,tr,_,incl,un,ht⟩ := L.2.1 i m hm
  have mem {x a} (h : graphValue E f x a) := (hf.1.1.1 x).mpr ⟨a,h⟩
  have idx {a : I} {x} (h : graphValue E f x a.val) : B.index a ↔ E x i :=
    (and_iff_right ((dom a).mpr ⟨x,h⟩)).trans (info a x h).1
  have edge {a b : I} {x y} (h : graphValue E f x a.val) (k : graphValue E f y b.val) :=
    ((info a x h).2.2 b y k).1
  have st {a b : I} {x y} (h : graphValue E f x a.val) (k : graphValue E f y b.val)
      (ha : B.index a) : B.stage a b ↔ level E P false true r x y :=
    (and_iff_right ha).trans ((and_iff_right ((dom b).mpr ⟨y,k⟩)).trans
      (((info a x h).2.2 b y k).2.1 ha.2))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b ha hb eq
    obtain ⟨x,h⟩ := (dom a).mp ha
    obtain ⟨y,k⟩ := (dom b).mp hb
    have xy : x = y := by
      apply extSet C.H
      intro z
      by_cases hz : E z m
      · obtain ⟨d,g⟩ := nameOf hf hz
        have hd := (dom d).mpr ⟨z,g⟩
        exact (edge g h).symm.trans ((and_iff_right hd).symm.trans
          ((eq d).trans ((and_iff_right hd).trans (edge g k))))
      exact iff_of_false (fun p => hz (tr _ (mem h) _ p)) (fun p => hz (tr _ (mem k) _ p))
    subst y
    exact uniqueName hf h k
  · intro a b ha hb
    obtain ⟨x,h⟩ := (dom a).mp ha.1
    obtain ⟨y,k⟩ := (dom b).mp hb.1
    exact (idx k).mpr (oi.1 x ((idx h).mp ha) y ((edge k h).mp hb.2))
  · intro a b ha hb
    obtain ⟨x,h⟩ := (dom a).mp ha.1
    obtain ⟨y,k⟩ := (dom b).mp hb.1
    rw [edge h k,edge k h]
    exact (oi.2.2.2.1 x ((idx h).mp ha) y ((idx k).mp hb)).imp_left
      (fun (xy : x = y) => uniqueName hf (xy ▸ h : graphValue E f y a.val) k)
  · intro a b d ab bd
    obtain ⟨x,h⟩ := (dom a).mp ab.1.1
    obtain ⟨y,k⟩ := (dom b).mp bd.1.1
    obtain ⟨z,g⟩ := (dom d).mp bd.2.1.1
    exact ⟨ab.1,bd.2.1,(edge h g).mpr (oi.2.2.2.2 _ ((idx h).mp ab.1) _
      ((idx k).mp bd.1) _ ((idx g).mp bd.2.1) ⟨(edge h k).mp ab.2.2,(edge k g).mp bd.2.2⟩)⟩
  · intro a ha
    obtain ⟨x,h⟩ := (dom a).mp ha.1
    obtain ⟨y,hy,xy⟩ := later C.H oi lim ((idx h).mp ha)
    obtain ⟨b,k⟩ := nameOf hf (((ht rfl y).mp hy).1)
    exact ⟨b,ha,(idx k).mpr hy,(edge h k).mpr xy⟩
  · intro a ha
    obtain ⟨x,h⟩ := (dom a).mp ha.1
    have hx := (idx h).mp ha
    obtain ⟨y,hy,_⟩ := L.1 x (ordMember oi hx)
    obtain ⟨b,k⟩ := nameOf hf (incl x y hx hy).2.1
    exact ⟨b,(st h k ha).mpr hy⟩
  · intro a b d ab ad
    obtain ⟨x,h⟩ := (dom a).mp ab.1.1
    obtain ⟨y,k⟩ := (dom b).mp ab.2.1
    obtain ⟨z,g⟩ := (dom d).mp ad.2.1
    have yz := (L.1 x (ordMember oi ((idx h).mp ab.1))).unique
      ((st h k ab.1).mp ab) ((st h g ad.1).mp ad)
    subst z
    exact uniqueName hf k g
  · intro a ha
    obtain ⟨x,h⟩ := (dom a).mp ha
    obtain ⟨j,hj,n,hn,hx⟩ := (un lim x).mp (mem h)
    obtain ⟨b,k⟩ := nameOf hf (((ht rfl j).mp hj).1)
    obtain ⟨d,g⟩ := nameOf hf (incl j n hj hn).2.1
    exact ⟨b,d,(st k g ((idx k).mpr hj)).mpr hn,(edge h g).mpr hx⟩

/-- The numerical recursion does not require a standard numeral for a
coordinate. For the reverse direction its two clauses give extensional
equality with the internal ordinal k. -/
theorem numericOfNames (C : Context D P) (S : Strings D) (tr : Core.transSet E m)
    (hr : setIncl E r o) (hf : Injection E m o f)
    (dom : ∀ a : I, B.dom a ↔ ∃ x, graphValue E f x a.val)
    (edge : ∀ (a b : I) x y, graphValue E f x a.val → graphValue E f y b.val →
      (B.edge a b ↔ E x y))
    (pred : ∀ (a : I) x, graphValue E f x a.val → (B.pred a ↔ E x r))
    (num : ∀ a k : I, B.numeral a k ↔ graphValue E f k.val a.val) :
    B.numeric (language D S) (fun x => E x.val r) := by
  have trans := (omegaOrder E C.H o C.ho).1
  constructor
  · intro a k
    rw [num]
    constructor
    · intro h
      have km := (hf.1.1.1 _).mpr ⟨_,h⟩
      refine ⟨(dom a).mpr ⟨_,h⟩,?_,?_⟩
      · intro b
        constructor
        · rintro ⟨db,ba⟩
          obtain ⟨x,g⟩ := (dom b).mp db
          have xk := (edge b a _ _ g h).mp ba
          exact ⟨⟨x,trans _ k.property _ xk⟩,xk,(num b _).mpr g⟩
        · rintro ⟨j,jk,n⟩
          have g := (num b j).mp n
          exact ⟨(dom b).mpr ⟨_,g⟩,(edge b a _ _ g h).mpr jk⟩
      · intro j jk
        obtain ⟨b,g⟩ := nameOf hf (tr _ km j.val jk)
        exact ⟨b,⟨(dom b).mpr ⟨_,g⟩,(edge b a _ _ g h).mpr jk⟩,(num b j).mpr g⟩
    · rintro ⟨da,read,full⟩
      obtain ⟨x,h⟩ := (dom a).mp da
      have xm := (hf.1.1.1 _).mpr ⟨_,h⟩
      have eq : x = k.val := by
        apply extSet C.H
        intro y
        constructor
        · intro yx
          obtain ⟨b,g⟩ := nameOf hf (tr _ xm _ yx)
          obtain ⟨j,jk,n⟩ := (read b).mp ⟨(dom b).mpr ⟨_,g⟩,(edge b a _ _ g h).mpr yx⟩
          rw [hf.2.2 _ _ _ g ((num b j).mp n)]
          exact jk
        · intro yk
          let j : I := ⟨y,trans _ k.property _ yk⟩
          obtain ⟨b,ba,n⟩ := full j yk
          exact (edge b a _ _ ((num b j).mp n) h).mp ba.2
      exact eq ▸ h
  · intro a da
    obtain ⟨x,h⟩ := (dom a).mp da
    rw [pred a x h]
    constructor
    · intro xr
      exact ⟨⟨x,hr x xr⟩,(num a _).mpr h,xr⟩
    · rintro ⟨k,n,kr⟩
      rw [hf.2.2 _ _ _ h ((num a k).mp n)]
      exact kr

def BaseRows (_D : Machine E o) (P : Programs) (c : Form (Fin 3))
    (r i m f : M) (B : Diagram (Num E o) (Num E o)) :=
  Injection E m o f ∧
  (∀ a : Num E o, B.dom a ↔ ∃ x, graphValue E f x a.val) ∧
  (∀ a k : Num E o, B.numeral a k ↔ graphValue E f k.val a.val) ∧
  ∀ (a : Num E o) x, graphValue E f x a.val →
    (B.idx a ↔ E x i) ∧ (B.pred a ↔ E x r) ∧
    ∀ (b : Num E o) y, graphValue E f y b.val →
      (B.edge a b ↔ E x y) ∧ (B.stageBit a b ↔ level E P false true r x y) ∧
      (B.before a b ↔ At E true r c x y)

theorem BaseRows.correct (C : Context D P) (hr : setIncl E r o)
    (hm : level E P false true r i m) (lim : OrdinalRec.limitAt E i)
    (h : BaseRows D P c r i m f B) :
    Copy P c r i m B ∧ B.shape ∧ Founded E o B ∧
      ∀ S : Strings D, B.numeric (language D S) (fun x => E x.val r) := by
  obtain ⟨hf,dom,num,info⟩ := h
  have copy : Copy P c r i m B := by
    refine ⟨f,hf,dom,?_⟩
    intro a x hx
    obtain ⟨idx,pred,row⟩ := info a x hx
    refine ⟨idx,pred,?_⟩
    intro b y hy
    obtain ⟨mem,stage,lt⟩ := row b y hy
    exact ⟨mem,fun _ => stage,lt⟩
  have facts := (hierarchyLaws C false true r).2.1 i m hm
  exact ⟨copy,shapeOfCopy C hm lim copy,foundedOfCopy C.H facts.1 copy,
    fun S => numericOfNames C S facts.2.1 hr hf dom
      (fun a b x y h k => ((info a x h).2.2 b y k).1)
      (fun a x h => (info a x h).2.1) num⟩

/-- A stage containing a member of the given subset cannot be first
if that member has a predecessor in the subset. -/
theorem descent {N T : Type u} {A : Diagram N T} {L : Language N T}
    (sh : A.shape) (rec : A.recursion L) (sec : A.sections L)
    {j n x y : N} (jn : A.stage j n) (xn : A.member x n) (yx : A.member y x) :
    ∃ k d, A.time k j ∧ A.stage k d ∧ (A.member x d ∨ A.member y d) := by
  by_cases prev : ∃ k, A.index k ∧ A.next k j
  · obtain ⟨k,hk,kj⟩ := prev
    -- The predecessor also has a level.
    obtain ⟨d,kd⟩ := sh.2.2.2.2.2.1 k hk
    obtain ⟨c,v,h⟩ := ((rec.2 k j d n kd jn kj).1 x xn.1).mp xn.2
    have g := (sec d x c v kd.2.1 xn.1).mp h
    exact ⟨k,d,⟨hk,jn.1,(kj k hk.1).mpr (.inr rfl)⟩,kd,
      .inr ⟨yx.1,((g.2.2.2 y yx.1).mp yx.2).1⟩⟩
  obtain ⟨k,d,kj,kd,xd⟩ := (rec.1 j n jn prev x).mp xn
  exact ⟨k,d,kj,kd,.inl xd⟩

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "u5" x:max => some (some (some (some (some x))))

private theorem testPair (C : Context D P) (x y : I) (z : M) :
    Core.satisfies E (P .pair) ![o,x.val,y.val,x.val,z] ↔
      z = (D.ops.pair x y).val := C.R .pair x y x z

private theorem pairedIff {α : Type} (v : α → M) (a x y z : α) :
    Core.satisfies E (paired P a x y z) v ↔
      Core.satisfies E (P .pair) ![v a,v x,v y,v x,v z] :=
  call_clause v .pair a x y x z

private theorem rowGraph (C : Context D P) (w : M) (j : ℕ) :
    ∃ g, ∀ a b : I, graphValue E g a.val b.val ↔
      E (address D (D.ops.num j) a b D.ops.zero D.ops.zero D.ops.zero).val w := by
  let z := D.ops.zero
  let d := D.ops.pair z (D.ops.pair z z)
  let t := D.ops.num j
  let p : Form (Option (Fin 4)) :=
    Core.bex (some 0) (Core.bex (u2 0) (Core.pair v1 v0 v2 ⊓
      Core.exist (Core.exist (Core.bex (u5 1)
        (paired P (some (u5 0)) v3 (some (u5 2)) v2 ⊓
         paired P (some (u5 0)) v4 v2 v1 ⊓
         paired P (some (u5 0)) (some (u5 3)) v1 v0)))))
  obtain ⟨prod,hp,_⟩ := existsProduct E C.H o o
  obtain ⟨g,hg,_⟩ := exactSubset E C.H p ![o,w,d.val,t.val] prod
  have test (l : M) : E l g ↔ E l prod ∧ ∃ x, E x o ∧ ∃ y, E y o ∧ kuratowski E x y l ∧
      ∃ u v q, E q w ∧ (Core.satisfies E (P .pair) ![o,y,d.val,y,u] ∧
        Core.satisfies E (P .pair) ![o,x,u,x,v]) ∧ Core.satisfies E (P .pair) ![o,t.val,v,t.val,q] := by
    have h := hg l
    simp only [p,sat_bex,sat_inf,sat_pair,sat_ex,pairedIff,Option.elim] at h
    exact h
  refine ⟨g,?_⟩
  intro a b
  constructor
  · rintro ⟨l,hl,pair⟩
    obtain ⟨_,x,_,y,_,p',u,v,q,hq,⟨hu,hv⟩,he⟩ := (test l).mp hl
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ p' pair).mp rfl
    obtain rfl := (testPair C b d u).mp hu
    obtain rfl := (testPair C a (D.ops.pair b d) v).mp hv
    obtain rfl := (testPair C t (D.ops.pair a (D.ops.pair b d)) q).mp he
    exact hq
  · intro h
    obtain ⟨l,hl,_⟩ := pairExists E C.H a.val b.val
    refine ⟨l,(test l).mpr ⟨(hp l).mpr ⟨_,a.property,_,b.property,hl⟩,
      _,a.property,_,b.property,hl,_,_,_,h,⟨(testPair C b d _).mpr rfl,
      (testPair C a (D.ops.pair b d) _).mpr rfl⟩,
      (testPair C t (D.ops.pair a (D.ops.pair b d)) _).mpr rfl⟩,hl⟩

structure Relations (E : M → M → Prop) (o : M) (B : Diagram (Num E o) (Num E o)) where
  domain : M
  indices : M
  membership : M
  stages : M
  dom : ∀ x, E x domain ↔ ∃ hx : E x o, B.dom ⟨x,hx⟩
  idx : ∀ x, E x indices ↔ ∃ hx : E x o, B.index ⟨x,hx⟩
  edge : ∀ a b : Num E o, graphValue E membership a.val b.val ↔ B.edge a b
  stage : ∀ a b : Num E o, graphValue E stages a.val b.val ↔ B.stageBit a b

theorem relations (C : Context D P) (w : M) : Nonempty (Relations E o (decode D w)) := by
  obtain ⟨d,hd⟩ := rowGraph C w 0
  obtain ⟨i,hi⟩ := rowGraph C w 2
  obtain ⟨e,he⟩ := rowGraph C w 1
  obtain ⟨l,hl⟩ := rowGraph C w 5
  let z := D.ops.zero
  obtain ⟨a,ha,_⟩ := exactSubset E C.H (Core.eval (some 0) none (some 1)) ![d,z.val] o
  obtain ⟨b,hb,_⟩ := exactSubset E C.H (Core.eval (some 0) none (some 1)) ![i,z.val] a
  have da (x) : E x a ↔ E x o ∧ graphValue E d x z.val := by
    have h := ha x
    simp only [sat_eval,Option.elim] at h
    exact h
  have ib (x) : E x b ↔ E x a ∧ graphValue E i x z.val := by
    have h := hb x
    simp only [sat_eval,Option.elim] at h
    exact h
  refine ⟨⟨a,b,e,l,?_,?_,he,hl⟩⟩
  · intro x
    rw [da]
    exact ⟨fun ⟨h,g⟩ => ⟨h,(hd ⟨x,h⟩ z).mp g⟩,
      fun ⟨h,g⟩ => ⟨h,(hd ⟨x,h⟩ z).mpr g⟩⟩
  · intro x
    rw [ib,da]
    exact ⟨fun ⟨⟨h,g⟩,k⟩ => ⟨h,(hd ⟨x,h⟩ z).mp g,(hi ⟨x,h⟩ z).mp k⟩,
      fun ⟨h,g,k⟩ => ⟨⟨h,(hd ⟨x,h⟩ z).mpr g⟩,(hi ⟨x,h⟩ z).mpr k⟩⟩

/-- Use separation on the stage set to carry out the minimal-stage
argument. The arbitrary subset s belongs to the model. -/
theorem membershipMinimal (H : modelsZF E) (R : Relations E o B)
    {L : Language (Num E o) (Num E o)} {r' : Num E o → Prop}
    (tests : B.tests L r') (wf : Founded E o B) :
    Core.Recursion.minimalProperty E R.domain R.membership := by
  intro s sub ne
  let p : Form (Option (Fin 4)) := Core.bex (some 0) (Core.bex (u2 1)
    (Core.eval (u3 2) v2 v1 ⊓ Core.eval (u3 3) v0 v1))
  obtain ⟨u,hu,_⟩ := exactSubset E H p ![R.domain,s,R.stages,R.membership] R.indices
  have spec (j) : E j u ↔ E j R.indices ∧ ∃ n, E n R.domain ∧ ∃ x, E x s ∧
      graphValue E R.stages j n ∧ graphValue E R.membership x n := by
    have h := hu j
    simp only [p,sat_bex,sat_inf,sat_eval,Option.elim] at h
    exact h
  have inU {j n x : I} (jn : B.stage j n) (xs : E x.val s) (xn : B.edge x n) :
      E j.val u :=
    (spec _).mpr ⟨(R.idx _).mpr ⟨_,jn.1⟩,_,(R.dom _).mpr ⟨_,jn.2.1⟩,
      _,xs,(R.stage j n).mpr jn.2.2,(R.edge x n).mpr xn⟩
  obtain ⟨a,ha⟩ := ne
  obtain ⟨ao,da⟩ := (R.dom _).mp (sub a ha)
  obtain ⟨j,n,jn,an⟩ := tests.1.2.2.2.2.2.2.2 ⟨a,ao⟩ da
  have idx (z) (hz : E z u) := (R.idx z).mp ((spec z).mp hz).1
  obtain ⟨k,hk,minK⟩ := wf u (fun z hz => (idx z hz).choose)
    (fun z hz => (idx _ hz).choose_spec) ⟨j,inU jn ha an⟩
  obtain ⟨ki,d,dd,x,xs,kd,xd⟩ := (spec _).mp hk
  obtain ⟨do',hd⟩ := (R.dom _).mp dd
  obtain ⟨xo,hx⟩ := (R.dom _).mp (sub x xs)
  let d' : I := ⟨d,do'⟩
  let x' : I := ⟨x,xo⟩
  have stage : B.stage k d' := ⟨((R.idx _).mp ki).choose_spec,hd,(R.stage k d').mp kd⟩
  refine ⟨x,xs,?_⟩
  intro y ys yx
  obtain ⟨yo,hy⟩ := (R.dom _).mp (sub y ys)
  let y' : I := ⟨y,yo⟩
  obtain ⟨l,b,lk,lb,h⟩ := descent tests.1 tests.2.1 tests.2.2.2.2.2 stage
    (x := x') (y := y') ⟨hx,(R.edge x' d').mp xd⟩ ⟨hy,(R.edge y' x').mp yx⟩
  exact minK l (h.elim (fun h => inU lb xs h.2) (fun h => inU lb ys h.2)) lk

theorem collapse (H : modelsZF E) (R : Relations E o B)
    {L : Language (Num E o) (Num E o)} {r' : Num E o → Prop}
    (tests : B.tests L r') (wf : Founded E o B) :
    ∃ m f, Collapse.setIso E R.domain R.membership m f ∧
      Collapse.equation E (fun x => E x R.domain) (graphValue E R.membership) (graphValue E f) := by
  have ext : Collapse.extensional (fun x => E x R.domain) (graphValue E R.membership) := by
    intro x hx y hy same
    obtain ⟨xo,dx⟩ := (R.dom _).mp hx
    obtain ⟨yo,dy⟩ := (R.dom _).mp hy
    apply congrArg Subtype.val (a₁ := (⟨x,xo⟩ : I)) (a₂ := (⟨y,yo⟩ : I))
    apply tests.1.1 _ _ dx dy
    intro z
    unfold Diagram.member
    by_cases hz : B.dom z
    · rw [← R.edge,← R.edge]
      exact and_congr_right fun _ => same _ ((R.dom _).mpr ⟨_,hz⟩)
    simp [hz]
  obtain ⟨m,f,iso,eqn,_⟩ := mostowski E H _ _ (membershipMinimal H R tests wf) ext
  exact ⟨m,f,iso,eqn⟩

/-- The inverse collapse gives internal names. -/
structure Names (E : M → M → Prop) (o m f : M) (B : Diagram (Num E o) (Num E o)) : Prop where
  trans : Core.transSet E m
  inj : Injection E m o f
  dom : ∀ a : Num E o, B.dom a ↔ ∃ x, graphValue E f x a.val
  edge : ∀ (a b : Num E o) x y, graphValue E f x a.val → graphValue E f y b.val →
    (B.edge a b ↔ E x y)

theorem inverseCollapse (H : modelsZF E) (R : Relations E o B)
    {g : M} (iso : Collapse.setIso E R.domain R.membership m g) :
    ∃ f, Names E o m f B := by
  let p : Form (Option (Option (Fin 1))) := Core.eval (u2 0) v0 v1
  have spec (x y) : instanceRel E p ![g] x y ↔ graphValue E g y x := by
    unfold instanceRel p
    rw [sat_eval]
    rfl
  obtain ⟨hg,tr,src,tot,ran,inj,edge⟩ := iso
  have total (x) (hx : E x m) : ∃! y, instanceRel E p ![g] x y := by
    obtain ⟨a,ha⟩ := (ran x).mp hx
    exact ⟨a,(spec _ _).mpr ha,fun b hb => inj b a x ((spec _ _).mp hb) ha⟩
  obtain ⟨f,⟨hf,eq⟩,_⟩ := exactGraph E H p ![g] m total
  have inv (x a) : graphValue E f x a ↔ graphValue E g a x := by
    rw [eq,spec]
    exact and_iff_right_of_imp (fun h => (ran x).mpr ⟨a,h⟩)
  refine ⟨f,tr,⟨hf,?_,?_⟩,?_,?_⟩
  · intro x a h
    exact ((R.dom _).mp (src a x ((inv _ _).mp h))).choose
  · intro x y a h k
    rw [inv] at h k
    exact (tot a (src a x h)).unique h k
  · intro a
    simp only [inv,← hg.1.1,R.dom]
    exact ⟨fun h => ⟨a.property,h⟩,fun h => h.choose_spec⟩
  · intro a b x y h k
    exact (R.edge a b).symm.trans (edge _ _ _ _ ((inv _ _).mp h) ((inv _ _).mp k))

theorem ordinalOfNames (H : modelsZF E) (R : Relations E o B) (h : Names E o m f B) (sh : B.shape) :
    ∃ i, isOrdSet E i ∧ setIncl E i m ∧ injectsInto E i o ∧
      (voidSet E i ∨ OrdinalRec.limitAt E i) ∧
      ∀ (a : I) x, graphValue E f x a.val → (B.index a ↔ E x i) := by
  let p : Form (Option (Fin 2)) := Core.bex (some 0) (Core.eval (u2 1) v1 v0)
  obtain ⟨i,hi,_⟩ := exactSubset E H p ![R.indices,f] m
  have spec (x) : E x i ↔ E x m ∧ ∃ a, E a R.indices ∧ graphValue E f x a := by
    have hx := hi x
    simp only [p,sat_bex,sat_eval,Option.elim] at hx
    exact hx
  have sub : setIncl E i m := fun x hx => ((spec x).mp hx).1
  have idx (a : I) (x) (g : graphValue E f x a.val) : B.index a ↔ E x i := by
    constructor
    · exact fun ha => (spec _).mpr ⟨(h.inj.1.1.1 _).mpr ⟨_,g⟩,_,(R.idx _).mpr ⟨_,ha⟩,g⟩
    · intro hx
      obtain ⟨_,b,hb,k⟩ := (spec _).mp hx
      obtain ⟨bo,ib⟩ := (R.idx _).mp hb
      rw [uniqueName h.inj g (b := ⟨b,bo⟩) k]
      exact ib
  have tr : Core.transSet E i := by
    intro x hx y hy
    obtain ⟨a,g⟩ := nameOf h.inj (sub x hx)
    obtain ⟨b,k⟩ := nameOf h.inj (h.trans _ (sub x hx) _ hy)
    exact (idx b y k).mp (sh.2.1 a b ((idx a x g).mpr hx)
      ⟨(h.dom b).mpr ⟨y,k⟩,(h.edge b a y x k g).mpr hy⟩)
  have oi : isOrdSet E i := by
    apply ordOfTransitiveMembers H tr
    intro x hx y hy z hz
    have yi := tr x hx y hy
    have zi := tr y yi z hz
    obtain ⟨a,g⟩ := nameOf h.inj (sub x hx)
    obtain ⟨b,k⟩ := nameOf h.inj (sub y yi)
    obtain ⟨d,l⟩ := nameOf h.inj (sub z zi)
    have ib := (idx b y k).mpr yi
    exact (h.edge d a z x l g).mp (sh.2.2.2.1 d b a
      ⟨(idx d z l).mpr zi,ib,(h.edge d b z y l k).mpr hz⟩
      ⟨ib,(idx a x g).mpr hx,(h.edge b a y x k g).mpr hy⟩).2.2
  refine ⟨i,oi,sub,injectionTrans H (inclusionInjection H sub) ⟨f,h.inj⟩,?_,idx⟩
  apply or_iff_not_imp_left.mpr
  intro ne
  refine ⟨ne,?_⟩
  rintro ⟨x,next⟩
  have hx := (next x).mpr (.inr rfl)
  obtain ⟨a,g⟩ := nameOf h.inj (sub x hx)
  obtain ⟨b,_,ib,ab⟩ := sh.2.2.2.2.1 a ((idx a x g).mpr hx)
  obtain ⟨y,k⟩ := (h.dom b).mp ib.1
  have hy := (idx b y k).mp ib
  have xy := (h.edge a b x y g k).mp ab
  rcases (next y).mp hy with yx | rfl
  · exact oi.2.2.1 x hx (oi.2.2.2.2 x hx y hy x hx ⟨xy,yx⟩)
  · exact oi.2.2.1 _ hx xy

def Collapsed (E : M → M → Prop) (o : M) (B : Diagram (Num E o) (Num E o)) :=
  ∃ i m f, Names E o m f B ∧ isOrdSet E i ∧ setIncl E i m ∧ injectsInto E i o ∧
    (voidSet E i ∨ OrdinalRec.limitAt E i) ∧
    ∀ (a : Num E o) x, graphValue E f x a.val → (B.index a ↔ E x i)

theorem verifiedCollapse (C : Context D P) {S : Strings D} {w : M}
    (hw : Verified D S r w) : Collapsed E o (decode D w) := by
  obtain ⟨R⟩ := relations C w
  obtain ⟨m,g,iso,_⟩ := collapse C.H R hw.2.1 hw.2.2
  obtain ⟨f,h⟩ := inverseCollapse C.H R iso
  obtain ⟨i,oi,sub,small,lim,idx⟩ := ordinalOfNames C.H R h hw.2.1.1
  exact ⟨i,m,f,h,oi,sub,small,lim,idx⟩

open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
omit [Nonempty M] in
private theorem unaryRow (hf : Injection E m o f) {x a : M} (h : graphValue E f x a)
    (R : M → Prop) : (∃ z, graphValue E f z a ∧ R z) ↔ R x := by
  constructor
  · rintro ⟨z,k,p⟩
    exact hf.2.2 _ _ _ k h ▸ p
  exact fun p => ⟨x,h,p⟩


private theorem memIff {α : Type} (v : α → M) (x y : α) :
    Core.satisfies E (Core.mem x y) v ↔ E (v x) (v y) := Iff.rfl

/-- Separate the internal counterexamples, so that induction on the
number coordinate applies also to nonstandard numbers. -/
private theorem numeralInduction (C : Context D P) (w f : M)
    (step : ∀ k : I, (∀ j : I, E j.val k.val → ∀ a : I,
      (decode D w).numeral a j ↔ graphValue E f j.val a.val) →
      ∀ a : I, (decode D w).numeral a k ↔ graphValue E f k.val a.val) :
    ∀ k a : I, (decode D w).numeral a k ↔ graphValue E f k.val a.val := by
  let z := D.ops.zero
  let d := D.ops.pair z z
  let t := D.ops.num 4
  let p : Form (Option (Fin 6)) :=
    Core.bex (some 0) (Core.exist (Core.exist (Core.exist (Core.exist
      (paired P (some (u5 0)) (u5 none) (some (u5 2)) v3 ⊓
       paired P (some (u5 0)) (some (u5 3)) v3 v2 ⊓
       paired P (some (u5 0)) v4 v2 v1 ⊓
       paired P (some (u5 0)) (some (u5 4)) v1 v0 ⊓
       ((Core.mem v0 (some (u5 1))).iff (Core.eval (some (u5 5)) (u5 none) v4)).not)))))
  obtain ⟨b,hb,_⟩ := exactSubset E C.H p ![o,w,d.val,z.val,t.val,f] o
  have bad (k) : E k b ↔ E k o ∧ ∃ a, E a o ∧ ∃ u v l q,
      (((Core.satisfies E (P .pair) ![o,k,d.val,k,u] ∧
         Core.satisfies E (P .pair) ![o,z.val,u,z.val,v]) ∧
         Core.satisfies E (P .pair) ![o,a,v,a,l]) ∧
         Core.satisfies E (P .pair) ![o,t.val,l,t.val,q]) ∧
         ¬ (E q w ↔ graphValue E f k a) := by
    have h := hb k
    simp only [p,sat_bex,sat_ex,sat_inf,pairedIff,sat_not,sat_iff,memIff,sat_eval,Option.elim] at h
    exact h
  have fail (k a : I) (h : ¬ ((decode D w).numeral a k ↔ graphValue E f k.val a.val)) :
      E k.val b := by
    let u := D.ops.pair k d
    let v := D.ops.pair z u
    let l := D.ops.pair a v
    exact (bad _).mpr ⟨k.property,_,a.property,u.val,v.val,l.val,(D.ops.pair t l).val,
      ⟨⟨⟨(testPair C k d _).mpr rfl,(testPair C z u _).mpr rfl⟩,
        (testPair C a v _).mpr rfl⟩,(testPair C t l _).mpr rfl⟩,h⟩
  intro k a
  by_contra h
  obtain ⟨x,hx,minX⟩ := minimalMember C.H b ⟨_,fail k a h⟩
  obtain ⟨xo,y,yo,u,v,l,q,⟨⟨⟨hu,hv⟩,hl⟩,hq⟩,no⟩ := (bad x).mp hx
  let X : I := ⟨x,xo⟩
  let Y : I := ⟨y,yo⟩
  obtain rfl := (testPair C X d u).mp hu
  obtain rfl := (testPair C z (D.ops.pair X d) v).mp hv
  obtain rfl := (testPair C Y (D.ops.pair z (D.ops.pair X d)) l).mp hl
  obtain rfl := (testPair C t (D.ops.pair Y (D.ops.pair z (D.ops.pair X d))) q).mp hq
  apply no
  apply step X _ Y
  intro j hj e
  exact Classical.byContradiction (fun g => minX _ (fail j e g) hj)

theorem numeralSound (C : Context D P) (hr : setIncl E r o)
    {w : M} {S : Strings D} (hw : Verified D S r w) (h : Names E o m f (decode D w)) :
    (∀ k a : I, (decode D w).numeral a k ↔ graphValue E f k.val a.val) ∧
    ∀ (a : I) x, graphValue E f x a.val → ((decode D w).pred a ↔ E x r) := by
  let A : Diagram I I := { decode D w with
    numeral := fun a k => graphValue E f k.val a.val
    pred := fun a => ∃ x, graphValue E f x a.val ∧ E x r }
  have ref := numericOfNames (B := A) C S h.trans hr h.inj h.dom h.edge
    (fun a x g => unaryRow h.inj g (fun y => E y r)) (fun _ _ => Iff.rfl)
  have num := hw.2.1.2.2.1
  have matchNum : ∀ k a : I, (decode D w).numeral a k ↔ graphValue E f k.val a.val := by
    apply numeralInduction C
    intro k ih a
    refine (num.1 a k).trans (Iff.trans ?_ (ref.1 a k).symm)
    apply and_congr Iff.rfl
    constructor
    · rintro ⟨left,right⟩
      constructor
      · intro y
        exact (left y).trans (exists_congr fun j =>
          and_congr_right fun jk => ih j jk y)
      · intro j jk
        obtain ⟨b,hb,g⟩ := right j jk
        exact ⟨b,hb,(ih j jk b).mp g⟩
    · rintro ⟨left,right⟩
      constructor
      · intro y
        exact (left y).trans (exists_congr fun j =>
          and_congr_right fun jk => (ih j jk y).symm)
      · intro j jk
        obtain ⟨b,hb,g⟩ := right j jk
        exact ⟨b,hb,(ih j jk b).mpr g⟩
  refine ⟨matchNum,?_⟩
  intro a x g
  have da := (h.dom a).mpr ⟨x,g⟩
  rw [num.2 a da]
  exact (exists_congr (fun k => and_congr (matchNum k a) Iff.rfl)).trans
    ((ref.2 a da).symm.trans (unaryRow h.inj g (fun y => E y r)))

def Display (E : M → M → Prop) (o f : M) (B : Diagram (Num E o) (Num E o)) (j n : M) :=
  ∃ a b : Num E o, graphValue E f j a.val ∧ graphValue E f n b.val ∧ B.stage a b

structure SegmentNames (E : M → M → Prop) (o i m f : M) (B : Diagram (Num E o) (Num E o))
    : Prop extends Names E o m f B where
  ordinal : isOrdSet E i
  sub : setIncl E i m
  idx : ∀ (a : Num E o) x, graphValue E f x a.val → (B.index a ↔ E x i)
  shape : B.shape

namespace SegmentNames
variable (A : SegmentNames E o i m f B)
include A

omit [Nonempty M] in
theorem total {j : M} (hj : E j i) : ∃ n, Display E o f B j n := by
  obtain ⟨a,g⟩ := nameOf A.inj (A.sub _ hj)
  obtain ⟨b,ab⟩ := A.shape.2.2.2.2.2.1 a ((A.idx a j g).mpr hj)
  obtain ⟨n,h⟩ := (A.dom b).mp ab.2.1
  exact ⟨n,a,b,g,h,ab⟩

omit [Nonempty M] in
theorem nextIff {a b : Num E o} {j k : M} (g : graphValue E f j a.val)
    (h : graphValue E f k b.val) : B.next a b ↔ nextSet E j k := by
  have jm := (A.inj.1.1.1 j).mpr ⟨_,g⟩
  have km := (A.inj.1.1.1 k).mpr ⟨_,h⟩
  have cmp (d : Num E o) (x : M) (p : graphValue E f x d.val) :
      (B.edge d b ↔ B.edge d a ∨ d = a) ↔ (E x k ↔ E x j ∨ x = j) := by
    rw [A.edge d b x k p h,A.edge d a x j p g]
    have eq : d = a ↔ x = j := by
      constructor
      · rintro rfl
        exact A.inj.2.2 _ _ _ p g
      · rintro rfl
        exact uniqueName A.inj p g
    rw [eq]
  constructor
  · intro nx x
    by_cases hx : E x m
    · obtain ⟨d,p⟩ := nameOf A.inj hx
      exact (cmp d x p).mp (nx d ((A.dom _).mpr ⟨_,p⟩))
    exact iff_of_false (fun l => hx (A.trans _ km _ l))
      (fun l => hx (l.elim (fun v => A.trans _ jm _ v) (fun e => e.symm ▸ jm)))
  · intro nx d dd
    obtain ⟨x,p⟩ := (A.dom _).mp dd
    exact (cmp d x p).mpr (nx x)

theorem induction (C : Context D P) (R : Relations E o B) (r : M)
    (step : ∀ j n, E j i → Display E o f B j n →
      (∀ k s, E k j → Display E o f B k s → level E P false true r k s) →
      level E P false true r j n) :
    ∀ j n, Display E o f B j n → level E P false true r j n := by
  let p : Form (Option (Fin 6)) :=
    Core.bex (some 0) (Core.bex (u2 1) (Core.bex (u3 2)
      (Core.eval (some (u3 3)) v3 v2 ⊓ Core.eval (some (u3 3)) v0 v1 ⊓
       Core.eval (some (u3 4)) v2 v1 ⊓
       (levelForm P true (some (u3 5)) v3 v0).not)))
  obtain ⟨s,hs,_⟩ := exactSubset E C.H p ![R.indices,R.domain,m,f,R.stages,r] i
  have spec (j) : E j s ↔ E j i ∧ ∃ a, E a R.indices ∧ ∃ b, E b R.domain ∧ ∃ n, E n m ∧
      ((graphValue E f j a ∧ graphValue E f n b) ∧ graphValue E R.stages a b) ∧
      ¬ level E P false true r j n := by
    have h := hs j
    simp only [p,sat_bex,sat_inf,sat_eval,sat_not,levelFormSpec C,Option.elim] at h
    exact h
  have bad (j n) (d : Display E o f B j n) (no : ¬ level E P false true r j n) : E j s := by
    obtain ⟨a,b,g,h,ab⟩ := d
    exact (spec j).mpr ⟨(A.idx a j g).mp ab.1,_,(R.idx _).mpr ⟨_,ab.1⟩,
      _,(R.dom _).mpr ⟨_,ab.2.1⟩,n,(A.inj.1.1.1 _).mpr ⟨_,h⟩,
      ⟨⟨g,h⟩,(R.stage a b).mpr ab.2.2⟩,no⟩
  intro j n d
  by_contra no
  obtain ⟨k,hk,least⟩ := minimalMember C.H s ⟨_,bad j n d no⟩
  obtain ⟨ki,a,ia,b,db,l,_,⟨⟨g,h⟩,ab⟩,fail⟩ := (spec k).mp hk
  obtain ⟨ao,ha⟩ := (R.idx _).mp ia
  obtain ⟨bo,hb⟩ := (R.dom _).mp db
  apply fail
  refine step k l ki ⟨⟨a,ao⟩,⟨b,bo⟩,g,h,ha,hb,(R.stage _ _).mp ab⟩ ?_
  intro t u tk tu
  exact Classical.byContradiction (fun v => least t (bad t u tu v) tk)

omit [Nonempty M] in
theorem displayUnique {j n d} (hn : Display E o f B j n) (hd : Display E o f B j d) : n = d := by
  obtain ⟨a,b,g,h,ab⟩ := hn
  obtain ⟨x,y,k,l,xy⟩ := hd
  obtain rfl := uniqueName A.inj g k
  obtain rfl := A.shape.2.2.2.2.2.2.1 _ _ _ ab xy
  exact A.inj.2.2 _ _ _ h l

omit [Nonempty M] in
theorem unionLevel {L : Language (Num E o) (Num E o)} (rec : B.recursion L)
    {j n} (hn : Display E o f B j n) (none : ¬ ∃ t, nextSet E t j) (x : M) :
    E x n ↔ ∃ k s, E k j ∧ Display E o f B k s ∧ E x s := by
  obtain ⟨a,b,g,h,ab⟩ := hn
  have prev : ¬ ∃ d, B.index d ∧ B.next d a := by
    rintro ⟨d,id',da⟩
    obtain ⟨t,k⟩ := (A.dom _).mp id'.1
    exact none ⟨t,(A.nextIff k g).mp da⟩
  constructor
  · intro xn
    obtain ⟨e,p⟩ := nameOf A.inj (A.trans _ ((A.inj.1.1.1 _).mpr ⟨_,h⟩) _ xn)
    obtain ⟨u,v,ua,uv,ev⟩ := (rec.1 a b ab prev e).mp
      ⟨(A.dom _).mpr ⟨_,p⟩,(A.edge _ _ _ _ p h).mpr xn⟩
    obtain ⟨k,l⟩ := (A.dom _).mp ua.1.1
    obtain ⟨s,w⟩ := (A.dom _).mp uv.2.1
    exact ⟨k,s,(A.edge _ _ _ _ l g).mp ua.2.2,⟨u,v,l,w,uv⟩,(A.edge _ _ _ _ p w).mp ev.2⟩
  · rintro ⟨k,s,kj,⟨u,v,l,w,uv⟩,xs⟩
    obtain ⟨e,p⟩ := nameOf A.inj (A.trans _ ((A.inj.1.1.1 _).mpr ⟨_,w⟩) _ xs)
    have eb := (rec.1 a b ab prev e).mpr ⟨u,v,
      ⟨uv.1,ab.1,(A.edge _ _ _ _ l g).mpr kj⟩,uv,
      (A.dom _).mpr ⟨_,p⟩,(A.edge _ _ _ _ p w).mpr xs⟩
    exact (A.edge _ _ _ _ p h).mp eb.2

private theorem fromUnion (C : Context D P) {j n} (oj : isOrdSet E j)
    (sub : setIncl E j i) (no : ¬ ∃ t, nextSet E t j)
    (un : ∀ x, E x n ↔ ∃ k s, E k j ∧ Display E o f B k s ∧ E x s)
    (ih : ∀ k s, E k j → Display E o f B k s → level E P false true r k s) :
    level E P false true r j n := by
  have L := hierarchyLaws C false true r
  obtain ⟨d,hd,_⟩ := L.1 j oj
  have laws := L.2.1 _ _ hd
  have eq : n = d := by
    apply extSet C.H
    intro x
    rw [un]
    constructor
    · rintro ⟨k,s,kj,ks,xs⟩
      exact (laws.2.2.2.1 _ _ kj (ih k s kj ks)).1 x xs
    · intro xd
      have ne : ¬ voidSet E j := fun z => (show voidSet E d from laws.2.2.1 z) x xd
      obtain ⟨k,kj,s,hs,xs⟩ := (laws.2.2.2.2.1 ⟨ne,no⟩ x).mp xd
      obtain ⟨t,kt⟩ := A.total (sub k kj)
      have st := (L.1 _ (ordMember oj kj)).unique hs (ih k t kj kt)
      exact ⟨k,t,kj,kt,st ▸ xs⟩
  exact eq.symm ▸ hd

theorem identify (C : Context D P) (R : Relations E o B)
    {L : Language (Num E o) (Num E o)} (rec : B.recursion L)
    (lim : voidSet E i ∨ OrdinalRec.limitAt E i)
    (succ : ∀ k j s n, Display E o f B k s → Display E o f B j n →
      nextSet E k j → level E P false true r k s → Core.Constructible.operation E P true r s n) :
    level E P false true r i m ∧
      ∀ j n, Display E o f B j n ↔ E j i ∧ level E P false true r j n := by
  have H := hierarchyLaws C false true r
  have good : ∀ j n, Display E o f B j n → level E P false true r j n := by
    apply A.induction C R r
    intro j n ji jn ih
    have oj := ordMember A.ordinal ji
    by_cases prev : ∃ k, nextSet E k j
    · obtain ⟨k,kj⟩ := prev
      have mem := (kj k).mpr (.inr rfl)
      obtain ⟨s,ks⟩ := A.total (A.ordinal.1 _ ji _ mem)
      have hs := ih k s mem ks
      obtain ⟨d,hd,_⟩ := H.1 j oj
      have op := ((H.2.1 _ _ hd).2.2.2.1 k s mem hs).2.2 kj
      have dn := ((operationLaws C true r s).1).unique op (succ k j s n ks jn kj hs)
      exact dn ▸ hd
    exact A.fromUnion C oj (A.ordinal.1 j ji) prev (A.unionLevel rec jn prev) ih
  constructor
  · have no : ¬ ∃ t, nextSet E t i := by
      rcases lim with z|l
      · rintro ⟨t,h⟩
        exact z t ((h t).mpr (.inr rfl))
      exact l.2
    apply A.fromUnion C A.ordinal (fun _ => id) no _ (fun k s _ => good k s)
    intro x
    constructor
    · intro xm
      obtain ⟨a,g⟩ := nameOf A.inj xm
      obtain ⟨b,d,bd,ad⟩ := A.shape.2.2.2.2.2.2.2 a ((A.dom _).mpr ⟨_,g⟩)
      obtain ⟨j,h⟩ := (A.dom _).mp bd.1.1
      obtain ⟨s,l⟩ := (A.dom _).mp bd.2.1
      exact ⟨j,s,(A.idx _ _ h).mp bd.1,⟨b,d,h,l,bd⟩,(A.edge _ _ _ _ g l).mp ad⟩
    · rintro ⟨_,s,_,⟨_,_,_,l,_⟩,xs⟩
      exact A.trans s ((A.inj.1.1.1 _).mpr ⟨_,l⟩) x xs
  · intro j n
    constructor
    · intro d
      refine ⟨?_,good _ _ d⟩
      obtain ⟨a,_,g,_,st⟩ := d
      exact (A.idx _ _ g).mp st.1
    · rintro ⟨ji,jn⟩
      obtain ⟨s,js⟩ := A.total ji
      have eq := (H.1 _ (ordMember A.ordinal ji)).unique (good _ _ js) jn
      exact eq ▸ js
end SegmentNames

def LegalTuple (D : Machine E o) (n : M) (k c : Num E o) (t : M) :=
  D.accepts true D.ops.zero c ∧ ¬ E (D.ops.succ k).val (width D c).val ∧ finiteSeq E n k.val t

/-- At a successor only the truth entries with an empty bound assignment
are used to extract the new subsets. -/
def Matches (D : Machine E o) (P : Programs) (r f n : M) (B : Diagram (Num E o) (Num E o))
    (a c v k : Num E o) (t : M) :=
  ∀ (x : M) (b : Num E o), graphValue E f x b.val → E x n →
    (B.answer a b v c D.ops.zero ↔ Hit E P o D.ops.zero.val r n x c.val k.val t)

def TruthLink (D : Machine E o) (S : Strings D) (P : Programs) (r f n : M)
    (B : Diagram (Num E o) (Num E o)) (a : Num E o) :=
  (∀ c v, B.legal (language D S) a c v → ∃ k t, LegalTuple D n k c t ∧
    Matches D P r f n B a c v k t) ∧
  (∀ k c t, LegalTuple D n k c t → ∃ v, B.legal (language D S) a c v ∧
    Matches D P r f n B a c v k t)

variable {S : Strings D}

omit [Nonempty M] in
private theorem sectionLegal {a b c v : Num E o}
    (sec : B.sections (language D S)) (ha : B.dom a) (hb : B.dom b)
    (h : B.sectionBit a b c v) : B.legal (language D S) a c v := by
  obtain ⟨u,w,p,_⟩ := (sec a b c v ha hb).mp h
  exact ⟨u,w,p⟩

theorem matchSection (h : Names E o m f B)
    (sec : B.sections (language D S)) {n y t : M} {a b c v k : Num E o}
    (g : graphValue E f n a.val) (l : graphValue E f y b.val)
    (ok : B.legal (language D S) a c v) (link : Matches D P r f n B a c v k t) :
    B.sectionBit a b c v ↔ ∀ x, E x y ↔ E x n ∧ Hit E P o D.ops.zero.val r n x c.val k.val t := by
  rw [sec a b c v ((h.dom _).mpr ⟨_,g⟩) ((h.dom _).mpr ⟨_,l⟩)]
  rw [and_iff_right ok.1,and_iff_right ok.2.1]
  refine (and_iff_right ok.2.2).trans ?_
  have localEq (x) (d : Num E o) (p : graphValue E f x d.val) :
      (B.edge d b ↔ B.edge d a ∧ B.answer a d v c D.ops.zero) ↔
      (E x y ↔ E x n ∧ Hit E P o D.ops.zero.val r n x c.val k.val t) := by
    rw [h.edge d b x y p l,h.edge d a x n p g]
    exact iff_congr Iff.rfl (and_congr_right (link x d p))
  constructor
  · intro out x
    by_cases hx : E x m
    · obtain ⟨d,p⟩ := nameOf h.inj hx
      exact (localEq x d p).mp (out d ((h.dom d).mpr ⟨_,p⟩))
    exact iff_of_false (fun xy => hx (h.trans _ ((h.inj.1.1.1 _).mpr ⟨_,l⟩) _ xy))
      (fun xn => hx (h.trans _ ((h.inj.1.1.1 _).mpr ⟨_,g⟩) _ xn.1))
  · intro out d hd
    obtain ⟨x,p⟩ := (h.dom _).mp hd
    exact (localEq x d p).mpr (out x)

theorem successorOperation (rows : Internal.Expected.rows.{u}) (C : Context D P)
    (A : SegmentNames E o i m f B) (rec : B.recursion (language D S))
    (sec : B.sections (language D S)) {j l n d : M}
    (hn : Display E o f B j n) (hd : Display E o f B l d) (jl : nextSet E j l)
    (link : ∀ a : Num E o, graphValue E f n a.val → TruthLink D S P r f n B a) :
    Core.Constructible.operation E P true r n d := by
  obtain ⟨u,a,gu,ga,ua⟩ := hn
  obtain ⟨v,b,gv,gb,vb⟩ := hd
  obtain ⟨out,complete⟩ := rec.2 u v a b ua vb ((A.nextIff gu gv).mpr jl)
  obtain ⟨s,op,_⟩ := (operationLaws C true r n).1
  have allY := (rows C.H C.ho C.Lw C.R r n s op).2.2.1
  have eq : d = s := by
    apply extSet C.H
    intro y
    rw [allY]
    constructor
    · intro yd
      obtain ⟨z,gz⟩ := nameOf A.inj (A.trans _ ((A.inj.1.1.1 _).mpr ⟨_,gb⟩) _ yd)
      have dz := (A.dom _).mpr ⟨_,gz⟩
      obtain ⟨c,t,h⟩ := (out z dz).mp ((A.edge _ _ _ _ gz gb).mpr yd)
      have ok := sectionLegal sec ua.2.1 dz h
      obtain ⟨k,p,legal,truth⟩ := (link a ga).1 c t ok
      exact ⟨k,c,p,legal,(matchSection A.toNames sec ga gz ok truth).mp h⟩
    · rintro ⟨k,c,p,legal,h⟩
      obtain ⟨t,ok,truth⟩ := (link a ga).2 k c p legal
      obtain ⟨z,zb,hz⟩ := complete c t ok
      obtain ⟨x,gx⟩ := (A.dom z).mp zb.1
      have hx := (matchSection A.toNames sec ga gx ok truth).mp hz
      have xy := extSet C.H fun e => (hx e).trans (h e).symm
      exact xy ▸ (A.edge _ _ _ _ gx gb).mp zb.2
  exact eq.symm ▸ op

theorem levelSound (rows : Internal.Expected.rows.{u}) (C : Context D P)
    {w : M} (hw : Verified D S r w) (A : SegmentNames E o i m f (decode D w))
    (lim : voidSet E i ∨ OrdinalRec.limitAt E i)
    (link : ∀ j n, Display E o f (decode D w) j n → level E P false true r j n →
      ∀ a : Num E o, graphValue E f n a.val → TruthLink D S P r f n (decode D w) a) :
    level E P false true r i m ∧
    ∀ (a b : Num E o) x y, graphValue E f x a.val → graphValue E f y b.val →
      (decode D w).idx a → ((decode D w).stageBit a b ↔ level E P false true r x y) := by
  obtain ⟨R⟩ := relations C w
  have recur := hw.2.1.2.1
  have sec := hw.2.1.2.2.2.2.2
  obtain ⟨hm,st⟩ := A.identify (r := r) C R recur lim (fun j l n d hn hd jl good =>
    successorOperation rows C A recur sec hn hd jl (link j n hn good))
  refine ⟨hm,?_⟩
  intro a b x y g h ia
  have idx : (decode D w).index a := ⟨(A.dom a).mpr ⟨_,g⟩,ia⟩
  constructor
  · exact fun ab => ((st x y).mp ⟨a,b,g,h,idx,(A.dom _).mpr ⟨_,h⟩,ab⟩).2
  intro xy
  obtain ⟨u,v,p,q,uv⟩ := (st x y).mpr ⟨(A.idx a x g).mp idx,xy⟩
  obtain rfl := uniqueName A.inj g p
  obtain rfl := uniqueName A.inj h q
  exact uv.2.2

omit [Nonempty M] in
private theorem binaryRow (hf : Injection E m o f) {x y a b : M} (h : graphValue E f x a)
    (g : graphValue E f y b) (R : M → M → Prop) :
    (∃ z t, graphValue E f z a ∧ graphValue E f t b ∧ R z t) ↔ R x y := by
  constructor
  · rintro ⟨z,t,k,l,p⟩
    rw [← hf.2.2 _ _ _ k h,← hf.2.2 _ _ _ l g]
    exact p
  exact fun p => ⟨x,y,h,g,p⟩

set_option maxHeartbeats 1500000 in
theorem unpackBase (law : D.Laws) {q : Form (Fin 3)} (pack : Packed D P q c r i m) :
    ∃ f w, setIncl E w o ∧ BaseRows D P c r i m f (decode D w) := by
  obtain ⟨s,f,g,w,_,hf,_,hw,bits⟩ := pack
  refine ⟨f,w,hw,hf,?_,?_,?_⟩
  · intro a
    simp [decode,bits,Entry,Subtype.val_inj,law.inject.eq_iff]
  · intro a k
    simp [decode,bits,Entry,Subtype.val_inj,law.inject.eq_iff]
  intro a x h
  refine ⟨?_,?_,?_⟩
  · simpa [decode,bits,Entry,Subtype.val_inj,law.inject.eq_iff] using
      unaryRow hf h (fun z => E z i)
  · simpa [decode,bits,Entry,Subtype.val_inj,law.inject.eq_iff] using
      unaryRow hf h (fun z => E z r)
  intro b y k
  refine ⟨?_,?_,?_⟩
  · simpa [decode,bits,Entry,Subtype.val_inj,law.inject.eq_iff] using binaryRow hf h k E
  · simpa [decode,bits,Entry,Subtype.val_inj,law.inject.eq_iff] using
      binaryRow hf h k (level E P false true r)
  · simpa [decode,bits,Entry,Subtype.val_inj,law.inject.eq_iff] using
      binaryRow hf h k (At E true r c)

/-- A first pass through the packed real. The two pages for sections and
answers are still free to be changed without disturbing these conclusions. -/
theorem packedBase (C : Context D P) (hr : setIncl E r o) {q : Form (Fin 3)}
    (hm : level E P false true r i m) (lim : OrdinalRec.limitAt E i)
    (pack : Packed D P q c r i m) :
    ∃ w, setIncl E w o ∧ Copy P c r i m (decode D w) ∧ (decode D w).shape ∧
      Founded E o (decode D w) ∧
      ∀ S : Strings D, (decode D w).numeric (language D S) (fun x => E x.val r) := by
  obtain ⟨f,w,hw,h⟩ := unpackBase C.Lw pack
  exact ⟨w,hw,h.correct C hr hm lim⟩

namespace StringCoding
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

local notation "Z" => D.ops.zero
local notation "sn" => D.ops.succ
local notation "pr" => D.ops.pair
local notation "v5" => some (some (some (some (some none))))
local notation "up" x:max => some (some (some (some (some (some (some x))))))
variable (C : Context D P)

private def rule (P : Programs) : Codes.Step 1 :=
  Core.bex (some (some 0)) (lastForm v2 v0 ⊓
    Core.bex (some (some (some 0))) (Core.bex (some (some (some (some 0))))
      (Core.bex (some (some (some (some (some 0))))) (Core.exist
        (paired P (up 0) v3 v2 v4 ⊓ Core.eval (some v5) v3 v0 ⊓
          seqForm (up 0) v1 v0 ⊓ Truth.appendForm v0 v1 v2 v5)))))

private theorem appIff {α : Type} (v : α → M) (t n b s : α) :
    Core.satisfies E (Truth.appendForm t n b s) v ↔ appended E (v t) (v n) (v b) (v s) := by
  simp only [Truth.appendForm,sat_all,sat_iff,memClause,sat_or,sat_pair,Option.elim,appended]

include C in
private theorem ruleIff (a b : I) {g : M} (hg : graphOn E g (sn (pr a b)).val) (s : M) :
    instanceRel E (rule P) ![o] g s ↔
    ∃ k : I, ∃ t, graphValue E g a.val t ∧ finiteSeq E o k.val t ∧ appended E t k.val b.val s := by
  let v : Option (Option (Fin 1)) → M := fun i => i.elim s (fun j => j.elim g ![o])
  have last (n : M) (hn : E n o) :
      Core.satisfies E (lastForm v2 v0) (fun i => i.elim n v) ↔ n = (pr a b).val :=
    last_spec (base C) _ v2 v0 (pr a b) hg hn
  change Core.satisfies E (rule P) v ↔ _
  simp only [rule,sat_bex,sat_inf,sat_ex,paired,show @Truth.operation = @call from rfl,
    call_clause,sat_eval,seqSpec,appIff,Option.elim]
  constructor
  · rintro ⟨n,hn,l,x,hx,y,hy,k,hk,t,⟨⟨hp,e⟩,q⟩,r⟩
    have eq : pr a b = pr ⟨x,hx⟩ ⟨y,hy⟩ :=
      Subtype.ext ((last n hn |>.mp l).symm.trans ((C.R .pair ⟨x,hx⟩ ⟨y,hy⟩ ⟨x,hx⟩ n).mp hp))
    have ex := congrArg D.ops.left eq
    have ey := congrArg D.ops.right eq
    rw [C.Lw.fst,C.Lw.fst] at ex
    rw [C.Lw.snd,C.Lw.snd] at ey
    rw [ex,ey]
    exact ⟨⟨k,hk⟩,t,e,q,r⟩
  · rintro ⟨k,t,e,q,h⟩
    exact ⟨_,(pr a b).property,(last _ (pr a b).property).mpr rfl,_,a.property,_,b.property,
      _,k.property,t,⟨⟨(C.R .pair a b a _).mpr rfl,e⟩,q⟩,h⟩

private def Hist (D : Machine E o) (P : Programs) (f : M) :=
  historyRec E (Codes.total (rule P)) (Fin.cons D.ops.zero.val ![o]) D.ops.zero.val o f

include C

theorem zeroSeq (a : M) : finiteSeq E a D.ops.zero.val D.ops.zero.val := by
  have z := C.Lw.empty
  exact ⟨⟨⟨fun x => iff_of_false (z x) (fun ⟨_,p,hp,_⟩ => z p hp),
    fun i h => (z i h).elim⟩,fun i h => (z i h).elim⟩,fun _ _ ⟨p,hp,_⟩ => (z p hp).elim⟩

theorem seqLength {t k l a b : M} (h : finiteSeq E a k t) (g : finiteSeq E b l t) :
    k = l := extSet C.H fun x => (h.1.1.1 x).trans (g.1.1.1 x).symm

theorem appUnique {t k b s u : M} (h : appended E t k b s) (g : appended E t k b u) :
    s = u := extSet C.H fun x => (h x).trans (g x).symm

private theorem emptyRead (hf : Hist D P f) : graphValue E f D.ops.zero.val D.ops.zero.val := by
  obtain ⟨x,hx,_,_,g⟩ := hf.2 _ D.ops.zero.property
  rw [(g.resolve_right (fun h => h.1 C.Lw.empty)).2] at hx
  exact hx

private theorem stepRead (hf : Hist D P f) (a b : I) {t : M} {k : I}
    (h : graphValue E f a.val t) (q : finiteSeq E o k.val t) :
    ∃ s, graphValue E f (sn (pr a b)).val s ∧ appended E t k.val b.val s ∧
      finiteSeq E o (sn k).val s := by
  obtain ⟨y,hy,g,hg,step⟩ := hf.2 _ (sn (pr a b)).property
  have u := (step.resolve_left (fun h => h.1 _ ((base C).self (pr a b)))).2
  have gg := restrOn C.H hf.1 ((omegaOrder E C.H o C.ho).1 _ (sn (pr a b)).property) hg
  have al : E a.val (sn (pr a b)).val :=
    ((base C).ltS a (pr a b)).mpr (leCases C (C.Lw.bounds a b).1)
  have val : graphValue E g a.val t := by
    obtain ⟨p,hp,l⟩ := h
    exact ⟨p,(hg _).mpr ⟨hp,_,al,_,l⟩,l⟩
  obtain ⟨s,⟨app,seq⟩,_⟩ := ((finiteSequences E C.H o C.ho o).2 _ k.property).2 t q
    |>.2.2 b.val b.property _ (C.Lw.next k)
  have uniq : ∀ v, instanceRel E (rule P) ![o] g v → v = s := by
    intro v hv
    obtain ⟨l,w,p,hw,e⟩ := (ruleIff C a b gg v).mp hv
    obtain rfl := (gg.1.2 _ al).unique val p
    rw [seqLength C hw q] at e
    exact appUnique C e app
  have ys := (total_unique (E := E) (rule P) D.ops.zero.val ![o] g).unique u
    ((total_spec ..).mpr (.inl ⟨(ruleIff C a b gg s).mpr ⟨k,t,val,q,app⟩,uniq⟩))
  exact ⟨s,ys ▸ hy,app,seq⟩

private theorem decodeFinite (hf : Hist D P f) (i : I) :
    ∃ t, graphValue E f i.val t ∧ ∃ k : I, finiteSeq E o k.val t := by
  rcases (show i = Z ∨ ∃ a, i = sn a from (base C).casesN i) with rfl|⟨a,rfl⟩
  · exact ⟨_,emptyRead C hf,Z,zeroSeq C _⟩
  obtain ⟨y,hy,g,hg,step⟩ := hf.2 _ (sn a).property
  have u := (step.resolve_left (fun h => h.1 _ ((base C).self a))).2
  have gg := restrOn C.H hf.1 ((omegaOrder E C.H o C.ho).1 _ (sn a).property) hg
  refine ⟨y,hy,?_⟩
  rcases (total_spec ..).mp u with ⟨v,_⟩ | ⟨rfl,_⟩
  · rw [← C.Lw.rebuild a] at gg
    obtain ⟨k,t,_,q,app⟩ := (ruleIff C _ _ gg y).mp v
    obtain ⟨s,⟨e,seq⟩,_⟩ := ((finiteSequences E C.H o C.ho o).2 _ k.property).2 t q
      |>.2.2 _ (D.ops.right a).property _ (C.Lw.next k)
    exact ⟨sn k,appUnique C e app ▸ seq⟩
  · exact ⟨Z,zeroSeq C _⟩

private theorem pairCase (i : I) : i = Z ∨ ∃ a b, i = sn (pr a b) := by
  rcases (show i = Z ∨ ∃ a, i = sn a from (base C).casesN i) with h | ⟨a,rfl⟩
  · exact .inl h
  exact .inr ⟨_,_,congrArg sn (C.Lw.rebuild a).symm⟩

theorem appValue {t n y s : M} (h : appended E t n y s) (j b : M) :
    graphValue E s j b ↔ graphValue E t j b ∨ (j = n ∧ b = y) := by
  constructor
  · rintro ⟨p,hp,k⟩
    exact ((h p).mp hp).imp (fun g => ⟨p,g,k⟩)
      (fun g => (pairEquality E C.H _ _ _ _ _ _ k g).mp rfl)
  · rintro (⟨p,hp,k⟩ | ⟨rfl,rfl⟩)
    · exact ⟨_,(h p).mpr (.inl hp),k⟩
    obtain ⟨p,hp,_⟩ := pairExists E C.H j b
    exact ⟨p,(h p).mpr (.inr hp),hp⟩

open private restrOfSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

private theorem splitSeq {n : I} {t : M} (q : finiteSeq E o (sn n).val t) :
    ∃ s, finiteSeq E o n.val s ∧ ∃ b : I, appended E s n.val b.val t := by
  have last := (base C).self n
  obtain ⟨b,hb,_⟩ := q.1.1.2 _ last
  obtain ⟨s,⟨hs,qs⟩,_⟩ := ((finiteSequences E C.H o C.ho o).2 _ (sn n).property).2 _ q
    |>.2.1 _ (fun x hx => (C.Lw.next n x).mpr (.inl hx)) n.property
  refine ⟨s,qs,⟨b,q.2 _ _ hb⟩,?_⟩
  intro p
  constructor
  · intro hp
    obtain ⟨x,hx,y,xy⟩ := q.1.2 p hp
    rcases (C.Lw.next n x).mp hx with e|e
    · exact .inl ((hs p).mpr ⟨hp,x,e,y,xy⟩)
    subst x
    have yb := (q.1.1.2 _ last).unique (y₁ := y) ⟨p,hp,xy⟩ hb
    subst y
    exact .inr xy
  · rintro (h|h)
    · exact ((hs p).mp h).1
    obtain ⟨z,hz,g⟩ := hb
    rwa [(pairExists E C.H _ _).unique h g]

private theorem invert (hf : Hist D P f) (a b : I) {s : M}
    (g : graphValue E f (sn (pr a b)).val s) :
    ∃ t k, graphValue E f a.val t ∧ finiteSeq E o (k : I).val t ∧
      appended E t k.val b.val s ∧ finiteSeq E o (sn k).val s := by
  obtain ⟨t,h,k,q⟩ := decodeFinite C hf a
  obtain ⟨v,p,app,e⟩ := stepRead C hf a b h q
  obtain rfl := (hf.1.1.2 _ (sn (pr a b)).property).unique g p
  exact ⟨t,k,h,q,app,e⟩

private theorem uniqueCode (hf : Hist D P f) (n : I) :
    ∀ t, finiteSeq E o n.val t → ∃! i, graphValue E f i t := by
  let p : Form (Option (Fin 2)) := Core.univ
    ((seqForm (some (some 0)) v1 v0).imp
      (Core.exist (Core.eval (some (some (some 1))) v0 v1 ⊓
        Core.univ ((Core.eval (some (some (some (some 1)))) v0 v2).imp (Core.eq v0 v1)))))
  refine indN (base C) (fun j => ∀ t, finiteSeq E o j.val t → ∃! i, graphValue E f i t)
    p ![o,f] ?_ ?_ ?_ n
  · intro j
    simp only [p,sat_all,sat_imp,seqSpec,sat_ex,sat_inf,sat_eval,sat_eq,Option.elim]
    rfl
  · intro t qt
    have te : t = D.ops.zero.val := extSet C.H fun x =>
      iff_of_false (fun h => let ⟨_,u,_⟩ := qt.1.2 x h; C.Lw.empty _ u) (C.Lw.empty x)
    subst t
    refine ⟨_,emptyRead C hf,?_⟩
    intro i hi
    have io := (hf.1.1.1 _).mpr ⟨_,hi⟩
    rcases pairCase C ⟨i,io⟩ with e | ⟨a,b,e⟩
    · exact congrArg Subtype.val e
    have g : graphValue E f (sn (pr a b)).val D.ops.zero.val := e ▸ (show graphValue E f (⟨i,io⟩ : I).val D.ops.zero.val from hi)
    obtain ⟨_,k,_,_,_,q⟩ := invert C hf a b g
    exact ((base C).nz k (Subtype.ext (seqLength C q (zeroSeq C o)))).elim
  · intro j ih t qt
    obtain ⟨s,qs,b,ap⟩ := splitSeq C (n := j) qt
    obtain ⟨i,hi,uniq⟩ := ih s qs
    let a : I := ⟨i,(hf.1.1.1 i).mpr ⟨_,hi⟩⟩
    obtain ⟨v,g,h,_⟩ := stepRead C hf a b hi qs
    obtain rfl := appUnique C ap h
    refine ⟨_,g,?_⟩
    intro l hl
    let d : I := ⟨l,(hf.1.1.1 l).mpr ⟨_,hl⟩⟩
    have hd : graphValue E f d.val t := hl
    change d.val = _
    rcases pairCase C d with e | ⟨x,y,e⟩
    · rw [e] at hd
      have tz := (hf.1.1.2 _ D.ops.zero.property).unique hd (emptyRead C hf)
      rw [tz] at qt
      exact ((base C).nz j (Subtype.ext (seqLength C qt (zeroSeq C o)))).elim
    rw [e] at hd ⊢
    obtain ⟨u,k,hx,qu,au,qk⟩ := invert C hf x y hd
    have kj : k = j := (base C).inj (Subtype.ext (seqLength C qk qt))
    subst k
    have us := (existsRestriction E C.H t j.val).unique
      (y₁ := u) (y₂ := s)
      (restrOfSub C.H qt.1 qu.1 (fun z hz => (au z).mpr (.inl hz)))
      (restrOfSub C.H qt.1 qs.1 (fun z hz => (ap z).mpr (.inl hz)))
    subst u
    have xa : x = a := Subtype.ext (uniq _ hx)
    have yb : y = b := Subtype.ext ((qt.1.1.2 _ ((base C).self j)).unique
      ((appValue C au _ _).mpr (.inr ⟨rfl,rfl⟩)) ((appValue C ap _ _).mpr (.inr ⟨rfl,rfl⟩)))
    rw [xa,yb]

/-- Build the internal bijection by decoding numbers first. The decoder
reads at a smaller index. Induction on string length proves bijectivity. -/
theorem existsStrings : Nonempty (Strings D) := by
  classical
  obtain ⟨f,hf',_⟩ := (omegaRecursion E C.H o C.ho (Codes.total (rule P))
    (Fin.cons D.ops.zero.val ![o]) D.ops.zero.val
    (fun _ _ _ r _ => total_unique (rule P) _ _ r)).2.1
  have hf : Hist D P f := hf'
  obtain ⟨d,hd,_⟩ := (finiteSequences E C.H o C.ho o).1
  let p : Codes.Step 1 := Core.eval (some (some 0)) v0 v1
  have spec (t i) : instanceRel E p ![f] t i ↔ graphValue E f i t := by
    unfold instanceRel p
    rw [sat_eval]
    rfl
  have totalCode (t) (h : E t d) : ∃! i, instanceRel E p ![f] t i := by
    obtain ⟨k,hk,q⟩ := (hd t).mp h
    simp only [spec]
    exact uniqueCode C hf ⟨k,hk⟩ t q
  obtain ⟨g,⟨hg,eq⟩,_⟩ := exactGraph E C.H p ![f] d totalCode
  have inv (t i) : graphValue E g t i ↔ graphValue E f i t := by
    rw [eq,spec]
    apply and_iff_right_of_imp
    intro h
    let a : I := ⟨i,(hf.1.1.1 i).mpr ⟨_,h⟩⟩
    obtain ⟨s,k,l,q⟩ := decodeFinite C hf a
    obtain rfl := (hf.1.1.2 _ a.property).unique h k
    exact (hd _).mpr ⟨_,l.property,q⟩
  have inj : Injection E d o g := by
    refine ⟨hg,fun t i h => (hf.1.1.1 i).mpr ⟨_,(inv t i).mp h⟩,?_⟩
    intro t u i h k
    rw [inv] at h k
    exact (hf.1.1.2 _ ((hf.1.1.1 _).mpr ⟨_,h⟩)).unique h k
  choose tuple get len seq using decodeFinite C hf
  have val (i : I) (t) (h : graphValue E g t i.val) : t = tuple i :=
    (hf.1.1.2 _ i.property).unique ((inv _ _).mp h) (get i)
  let read (i j : I) : Option I :=
    if h : E j.val (len i).val then
      let v := (seq i).1.1.2 _ h
      some ⟨v.choose,(seq i).2 _ _ v.choose_spec.1⟩
    else none
  refine ⟨⟨len,read,g,d,hd,inj,fun i => ⟨_,(inv _ _).mpr (get i)⟩,
    fun i t h => (val i t h).symm ▸ seq i,?_,(inv _ _).mpr (emptyRead C hf),?_⟩⟩
  · intro i j b t h
    rw [val i t h]
    unfold read
    split
    · rename_i hj
      let v := (seq i).1.1.2 _ hj
      rw [Option.some.injEq,← Subtype.val_inj]
      exact ⟨fun e => (show v.choose = b.val from e) ▸ v.choose_spec.1,
        fun e => v.unique v.choose_spec.1 e⟩
    · rename_i hj
      exact iff_of_false (by simp) (fun e => hj (((seq i).1.1.1 _).mpr ⟨_,e⟩))
  · intro i b t s h
    rw [val i t h,inv]
    obtain ⟨u,q,app,_⟩ := stepRead C hf i b (get i) (seq i)
    constructor
    · intro l
      exact (hf.1.1.2 _ (sn (pr i b)).property).unique q l ▸ app
    · intro l
      exact appUnique C app l ▸ q

end StringCoding

namespace Tuples
open StringCoding
variable {n t x y : M} {a b v k : Num E o}
local notation "N" => Num E o
local notation "Z" => D.ops.zero

/-- A string of numbers names the coordinates of an actual tuple. -/
structure Tracks (S : Strings D) (f n : M) (v : Num E o) (t : M) : Prop where
  seq : finiteSeq E n (S.len v).val t
  atPos : ∀ (j : Num E o) x, graphValue E t j.val x → ∃ b : Num E o,
    S.read v j = some b ∧ graphValue E f x b.val

omit [Nonempty M] in
theorem readDomain   (S : Strings D) (v j b : N)
    (h : S.read v j = some b) : E j.val (S.len v).val := by
  obtain ⟨u,hu⟩ := S.onto v
  exact ((S.length v u hu).1.1.1 _).mpr ⟨_,(S.lookup v j b u hu).mp h⟩

omit [Nonempty M] in
theorem Tracks.lookup (h : Tracks S f n v t) (inj : Injection E m o f)
    (j : N) (g : graphValue E f x b.val) :
    S.read v j = some b ↔ graphValue E t j.val x := by
  constructor
  · intro r
    obtain ⟨u,hu⟩ := S.onto v
    have hj := ((S.length v u hu).1.1.1 _).mpr ⟨_,(S.lookup v j b u hu).mp r⟩
    obtain ⟨y,p,_⟩ := h.seq.1.1.2 _ hj
    obtain ⟨d,rd,q⟩ := h.atPos j y p
    obtain rfl := Option.some.inj (rd.symm.trans r)
    exact inj.2.2 _ _ _ q g ▸ p
  · intro p
    obtain ⟨d,rd,q⟩ := h.atPos j x p
    exact uniqueName inj q g ▸ rd

omit [Nonempty M] in
theorem Tracks.inside (h : Tracks S f n v t) (A : Names E o m f B)
    (g : graphValue E f n a.val) :
    ∀ b, (language D S).contains v b → B.member b a := by
  rintro b ⟨j,hj⟩
  obtain ⟨u,hu⟩ := S.onto v
  have jl := ((S.length v u hu).1.1.1 _).mpr ⟨_,(S.lookup v j b u hu).mp hj⟩
  obtain ⟨x,p,_⟩ := h.seq.1.1.2 _ jl
  obtain ⟨d,rd,q⟩ := h.atPos j x p
  obtain rfl := Option.some.inj (rd.symm.trans hj)
  exact ⟨(A.dom d).mpr ⟨_,q⟩,(A.edge _ _ _ _ q g).mpr (h.seq.2 _ _ p)⟩

theorem fromNumbers (C : Context D P) (A : Names E o m f B)
    (g : graphValue E f n a.val)
    (hv : ∀ b, (language D S).contains v b → B.member b a) :
    ∃ t, Tracks S f n v t := by
  obtain ⟨u,hu⟩ := S.onto v
  let p : Codes.Step 2 := Core.exist
    (Core.eval (some (some (some 0))) (some (some none)) none ⊓
     Core.eval (some (some (some 1))) (some none) none)
  have spec (j x) : instanceRel E p ![u,f] j x ↔
      ∃ b, graphValue E u j b ∧ graphValue E f x b := by
    simp only [instanceRel,p,sat_ex,sat_inf,sat_eval,Option.elim]
    rfl
  have get (j x) (h : instanceRel E p ![u,f] j x) :
      ∃ b : N, graphValue E u j b.val ∧ graphValue E f x b.val := by
    obtain ⟨b,r,q⟩ := (spec j x).mp h
    exact ⟨⟨b,A.inj.2.1 _ _ q⟩,r,q⟩
  have total (j) (hj : E j (S.len v).val) : ∃! x, instanceRel E p ![u,f] j x := by
    obtain ⟨b,hb,uniq⟩ := (S.length v u hu).1.1.2 j hj
    let d : N := ⟨b,(S.length v u hu).2 _ _ hb⟩
    let i : N := ⟨j,(omegaOrder E C.H o C.ho).1 _ (S.len v).property _ hj⟩
    obtain ⟨x,r⟩ := (A.dom d).mp (hv d ⟨i,(S.lookup _ _ _ _ hu).mpr hb⟩).1
    refine ⟨x,(spec _ _).mpr ⟨b,hb,r⟩,?_⟩
    intro y h
    obtain ⟨c,q,l⟩ := (spec _ _).mp h
    obtain rfl := uniq _ q
    exact A.inj.2.2 _ _ _ l r
  obtain ⟨t,⟨ht,eq⟩,_⟩ := exactGraph E C.H p ![u,f] (S.len v).val total
  refine ⟨t,⟨ht,?_⟩,?_⟩
  · intro j x h
    obtain ⟨hj,l⟩ := (eq _ _).mp h
    obtain ⟨d,r,q⟩ := get _ _ l
    let i : N := ⟨j,(omegaOrder E C.H o C.ho).1 _ (S.len v).property _ hj⟩
    exact (A.edge _ _ _ _ q g).mp (hv d ⟨i,(S.lookup _ _ _ _ hu).mpr r⟩).2
  · intro j x h
    obtain ⟨d,r,q⟩ := get _ _ ((eq _ _).mp h).2
    exact ⟨d,(S.lookup _ _ _ _ hu).mpr r,q⟩

theorem toNumbers (C : Context D P) (A : Names E o m f B) (S : Strings D)
    (g : graphValue E f n a.val) (seq : finiteSeq E n k.val t) :
    ∃ v, S.len v = k ∧ Tracks S f n v t := by
  have nm := (A.inj.1.1.1 _).mpr ⟨_,g⟩
  let p : Codes.Step 2 := Core.exist
    (Core.eval (some (some (some 0))) (some (some none)) none ⊓
     Core.eval (some (some (some 1))) none (some none))
  have spec (j b) : instanceRel E p ![t,f] j b ↔
      ∃ x, graphValue E t j x ∧ graphValue E f x b := by
    simp only [instanceRel,p,sat_ex,sat_inf,sat_eval,Option.elim]
    rfl
  have total (j) (hj : E j k.val) : ∃! b, instanceRel E p ![t,f] j b := by
    obtain ⟨x,hx,ux⟩ := seq.1.1.2 j hj
    obtain ⟨b,hb,ub⟩ := A.inj.1.1.2 _ (A.trans _ nm _ (seq.2 _ _ hx))
    refine ⟨b,(spec _ _).mpr ⟨x,hx,hb⟩,?_⟩
    intro d h
    obtain ⟨y,q,l⟩ := (spec _ _).mp h
    obtain rfl := ux _ q
    exact ub d l
  obtain ⟨u,⟨hu,eq⟩,_⟩ := exactGraph E C.H p ![t,f] k.val total
  have q : finiteSeq E o k.val u := by
    refine ⟨hu,?_⟩
    intro j b h
    obtain ⟨x,_,l⟩ := (spec _ _).mp ((eq _ _).mp h).2
    exact A.inj.2.1 _ _ l
  obtain ⟨v,hv⟩ := nameOf S.inj ((S.strings _).mpr ⟨_,k.property,q⟩)
  have len : S.len v = k := Subtype.ext (seqLength C (S.length v u hv) q)
  refine ⟨v,len,⟨by rw [len]; exact seq,?_⟩⟩
  intro j x h
  obtain ⟨b,l⟩ := nameOf A.inj (A.trans _ nm _ (seq.2 _ _ h))
  exact ⟨b,(S.lookup v j b u hv).mpr ((eq _ _).mpr
    ⟨(seq.1.1.1 _).mpr ⟨_,h⟩,(spec _ _).mpr ⟨x,h,l⟩⟩),l⟩

theorem empty (C : Context D P) (S : Strings D) (f n : M) :
    S.len Z = Z ∧ Tracks S f n Z D.ops.zero.val := by
  have eq : S.len Z = Z := Subtype.ext (seqLength C (S.length _ _ S.zero) (zeroSeq C o))
  refine ⟨eq,⟨by rw [eq]; exact zeroSeq C n,?_⟩⟩
  exact fun _ _ ⟨p,hp,_⟩ => (C.Lw.empty p hp).elim

theorem snoc (C : Context D P) (h : Tracks S f n v t) (g : graphValue E f x b.val)
    (hx : E x n) :
    let w := D.ops.succ (D.ops.pair v b)
    S.len w = D.ops.succ (S.len v) ∧ ∃ u, appended E t (S.len v).val x u ∧ Tracks S f n w u := by
  let w := D.ops.succ (D.ops.pair v b)
  obtain ⟨s,hs⟩ := S.onto v
  obtain ⟨d,⟨ad,qd⟩,_⟩ := ((finiteSequences E C.H o C.ho o).2 _ (S.len v).property).2 _ (S.length _ _ hs)
    |>.2.2 _ b.property _ (C.Lw.next _)
  have hd := (S.append _ b _ _ hs).mpr ad
  have len : S.len w = D.ops.succ (S.len v) := Subtype.ext (seqLength C (S.length _ _ hd) qd)
  obtain ⟨u,⟨au,qu⟩,_⟩ := ((finiteSequences E C.H o C.ho n).2 _ (S.len v).property).2 _ h.seq
    |>.2.2 _ hx _ (C.Lw.next _)
  refine ⟨len,u,au,⟨?_,?_⟩⟩
  · change finiteSeq E n (S.len w).val u
    rw [len]
    exact qu
  intro j y p
  rcases (appValue C au _ _).mp p with q|⟨e,rfl⟩
  · obtain ⟨z,l,hz⟩ := h.atPos j y q
    exact ⟨z,(S.lookup _ j z _ hd).mpr ((appValue C ad _ _).mpr
      (.inl ((S.lookup _ _ _ _ hs).mp l))),hz⟩
  · exact ⟨b,(S.lookup _ j b _ hd).mpr ((appValue C ad _ _).mpr (.inr ⟨e,rfl⟩)),g⟩

open private Pad padSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
variable {s u : M} {h : Num E o}

theorem freeRead (C : Context D P) (A : Names E o m f B)
    (hx : graphValue E f x b.val) (ht : Tracks S f n v t)
    (pad : Pad E o D.ops.zero.val n (S.len v).val t x s)
    {d : N} (hy : graphValue E f y d.val) (j : N) :
    (language D S).free b v j = d ↔ graphValue E s j.val y := by
  have eq (i e : N) (w) (g : graphValue E f w e.val) (l : graphValue E s i.val w) :
      e = d ↔ graphValue E s i.val y := by
    constructor
    · rintro rfl
      exact A.inj.2.2 _ _ _ g hy ▸ l
    · intro p
      obtain rfl := (pad.1.1.1.1.2 _ i.property).unique l p
      exact uniqueName A.inj g hy
  rcases (show j = Z ∨ ∃ i, j = D.ops.succ i from (base C).casesN j) with rfl|⟨i,rfl⟩
  · simp only [Language.free,language,ite_true]
    exact eq Z b x hx pad.1.2
  have nz : D.ops.succ i ≠ Z := (base C).nz i
  simp only [Language.free,language,nz,↓reduceIte,C.Lw.predSucc]
  obtain ⟨l,lo,sl,p⟩ := pad.2 _ i.property
  have le : l = (D.ops.succ i).val := congrArg Subtype.val ((nextSpec C i ⟨l,lo⟩).mp sl)
  rw [le] at p
  rcases p with ⟨_,w,_,tw,sw⟩|⟨no,sx⟩
  · obtain ⟨e,he,g⟩ := ht.atPos i w tw
    rw [he]
    exact eq _ _ _ g sw
  · have none' : S.read v i = none := by
      cases l : S.read v i with
      | none => rfl
      | some e => exact (no (readDomain S _ _ _ l)).elim
    rw [none']
    exact eq _ _ _ hx sx

theorem lookupIff (C : Context D P) (A : Names E o m f B)
    (hx : graphValue E f x b.val) (ht : Tracks S f n v t)
    (pad : Pad E o D.ops.zero.val n (S.len v).val t x s) (hu : Tracks S f n h u)
    {d : N} (hy : graphValue E f y d.val) (i : N) :
    (language D S).lookup b v h i d ↔ readVar D s u i y := by
  unfold Language.lookup readVar
  exact exists_congr fun j => or_congr (and_congr Iff.rfl (freeRead C A hx ht pad hy j))
    (and_congr Iff.rfl (hu.lookup A.inj j hy))

private theorem normalize (C : Context D P) {e p g : M}
    (hg : Graph D true n e p g) (hs : finiteSeq E n o s) (hu : Tracks S f n h u) (c : N) :
    Holds E g c.val s u ↔ D.accepts true (S.len h) c ∧
      Core.Truth.Step D n e p g (S.len h) c s u := by
  constructor
  · intro hold
    obtain ⟨_,_,j,ok,hj,step⟩ := (readRows C (F := fun _ => True) hg c s u).mp hold
    obtain rfl : j = S.len h := Subtype.ext (seqLength C hj hu.seq)
    exact ⟨ok,step⟩
  · rintro ⟨ok,step⟩
    exact (holdsStep C hg ok hs hu.seq).mpr step

theorem children (C : Context D P) (tag l d : N) :
    E l.val (D.ops.mkNode tag l d).val ∧ E d.val (D.ops.mkNode tag l d).val := by
  have le (x y : N) (h : ¬ E y.val x.val) : E x.val (D.ops.succ y).val :=
    ((base C).ltS x y).mpr (leCases C h)
  have sub (x : N) (h : E x.val (D.ops.succ (D.ops.pair l d)).val) :
      E x.val (D.ops.mkNode tag l d).val := by
    rcases ((base C).ltS x (D.ops.pair l d)).mp h with e|e
    · exact transLT C (x := x) (y := D.ops.pair l d) (z := D.ops.mkNode tag l d) e
        (le _ _ (C.Lw.bounds tag _).2)
    · rw [e]
      exact le _ _ (C.Lw.bounds tag _).2
  exact ⟨sub _ (le _ _ (C.Lw.bounds _ _).1),sub _ (le _ _ (C.Lw.bounds _ _).2)⟩

def Good (D : Machine E o) (S : Strings D) (B : Diagram (Num E o) (Num E o))
    (n f g s : M) (a b v c : Num E o) :=
  ∀ h u, Tracks S f n h u → (Holds E g c.val s u ↔ B.answer a b v c h)

theorem transferStep (C : Context D P) (A : Names E o m f B)
    (pred : ∀ (d : N) y, graphValue E f y d.val → (B.pred d ↔ E y r))
    (hn : graphValue E f n a.val)
    {e p g : M}
    (he : ∀ z, E z e ↔ ∃ x, E x n ∧ ∃ y, E y n ∧ E x y ∧ kuratowski E x y z)
    (hp : ∀ z, E z p ↔ E z n ∧ E z r) (hg : Graph D true n e p g)
    (hx : graphValue E f x b.val) (ht : Tracks S f n v t)
    (pad : Pad E o D.ops.zero.val n (S.len v).val t x s)
    (hon : B.honest (language D S)) (c : N)
    (ih : ∀ l : N, E l.val c.val → Good D S B n f g s a b v l) :
    Good D S B n f g s a b v c := by
  intro h u hu
  rw [normalize C hg pad.1.1 hu,hon]
  unfold Core.Truth.Step
  refine and_congr_right fun _ => exists_congr fun tag => exists_congr fun l =>
    exists_congr fun d => and_congr_right fun eq => ?_
  change D.ops.mkNode tag l d = c at eq
  subst c
  have il := ih l (children C tag l d).1
  have id' := ih d (children C tag l d).2
  have typed {z : M} {i} (q : readVar D s u i z) : E z n := by
    obtain ⟨j,⟨_,q⟩|⟨_,q⟩⟩ := q
    · exact pad.1.1.2 _ _ q
    · exact hu.seq.2 _ _ q
  have lift {z} (q : E z n) := nameOf A.inj (A.trans _ ((A.inj.1.1.1 _).mpr ⟨_,hn⟩) _ q)
  have edge {z y} (hz : E z n) (hy : E y n) : graphValue E e z y ↔ E z y := by
    constructor
    · rintro ⟨k,hk,q⟩
      obtain ⟨z',_,y',_,l',q'⟩ := (he k).mp hk
      obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ q q').mp rfl
      exact l'
    · intro q
      obtain ⟨k,l',_⟩ := pairExists E C.H z y
      exact ⟨k,(he _).mpr ⟨_,hz,_,hy,q,l'⟩,l'⟩
  have same {j k : N} {z y} (w : graphValue E f z j.val) (q : graphValue E f y k.val) :
      j = k ↔ z = y := by
    constructor
    · rintro rfl
      exact A.inj.2.2 _ _ _ w q
    · rintro rfl
      exact uniqueName A.inj w q
  unfold Branch Diagram.clause
  refine or_congr ?_ (or_congr (and_congr Iff.rfl ?_)
    (or_congr (and_congr Iff.rfl (imp_congr (il _ _ hu) (id' _ _ hu))) (and_congr Iff.rfl ?_)))
  · constructor
    · rintro ⟨z,y,rz,ry,q⟩
      obtain ⟨j,w⟩ := lift (typed rz)
      obtain ⟨k,p'⟩ := lift (typed ry)
      refine ⟨j,k,(A.dom _).mpr ⟨_,w⟩,(A.dom _).mpr ⟨_,p'⟩,
        (lookupIff C A hx ht pad hu w l).mpr rz,(lookupIff C A hx ht pad hu p' d).mpr ry,?_⟩
      rw [same w p',A.edge _ _ _ _ w p',← edge (typed rz) (typed ry)]
      exact q
    · rintro ⟨j,k,dj,dk,rj,rk,q⟩
      obtain ⟨z,w⟩ := (A.dom _).mp dj
      obtain ⟨y,p'⟩ := (A.dom _).mp dk
      have rz := (lookupIff C A hx ht pad hu w l).mp rj
      have ry := (lookupIff C A hx ht pad hu p' d).mp rk
      rw [same w p',A.edge _ _ _ _ w p',← edge (typed rz) (typed ry)] at q
      exact ⟨z,y,rz,ry,q⟩
  · constructor
    · rintro ⟨z,hz,rz⟩
      obtain ⟨j,w⟩ := lift (typed rz)
      exact ⟨j,(A.dom _).mpr ⟨_,w⟩,(pred _ _ w).mpr ((hp _).mp hz).2,
        (lookupIff C A hx ht pad hu w l).mpr rz⟩
    · rintro ⟨j,dj,pj,rj⟩
      obtain ⟨z,w⟩ := (A.dom _).mp dj
      have rz := (lookupIff C A hx ht pad hu w l).mp rj
      exact ⟨z,(hp _).mpr ⟨typed rz,(pred _ _ w).mp pj⟩,rz⟩
  · constructor
    · intro allH j dj ja
      obtain ⟨z,w⟩ := (A.dom _).mp dj
      have hz := (A.edge _ _ _ _ w hn).mp ja
      obtain ⟨_,q,app,tr⟩ := snoc C hu w hz
      obtain ⟨q',ap,hq'⟩ := allH z hz
      exact (il _ _ tr).mp (appUnique C ap app ▸ hq')
    · intro allH z hz
      obtain ⟨j,w⟩ := lift hz
      obtain ⟨_,q,app,tr⟩ := snoc C hu w hz
      exact ⟨q,app,(il _ _ tr).mpr (allH j ((A.dom _).mpr ⟨_,w⟩) ((A.edge _ _ _ _ w hn).mpr hz))⟩

local notation "u1" x:max => some (x)
local notation "u4" x:max => some (some (some (some (x))))
local notation "u6" x:max => some (some (some (some (some (some (x))))))
variable {α : Type}

def bitForm (P : Programs) (o w tag a b c k t : α) : Form α :=
  Core.exist (paired P (u1 o) (u1 k) (u1 t) v0 ⊓
   Core.exist (paired P (u2 o) (u2 c) v1 v0 ⊓
    Core.exist (paired P (u3 o) (u3 b) v1 v0 ⊓
     Core.exist (paired P (u4 o) (u4 a) v1 v0 ⊓
      Core.bex (u4 w) (paired P (u5 o) (u5 tag) v1 v0)))))

theorem bitSpec (C : Context D P) (ρ : α → M) (ω w tag a b c k t : α)
    (l x y d i j : N) (ho : ρ ω = o) (hl : ρ tag = l.val) (hx : ρ a = x.val)
    (hy : ρ b = y.val) (hd : ρ c = d.val) (hi : ρ k = i.val) (hj : ρ t = j.val) :
    Core.satisfies E (bitForm P ω w tag a b c k t) ρ ↔
      E (address D l x y d i j).val (ρ w) := by
  have R := C.R
  unfold Machine.represents at R
  simp only [bitForm,sat_ex,sat_bex,sat_inf,paired,show @Truth.operation = @call from rfl,
    call_clause,Option.elim,ho,hl,hx,hy,hd,hi,hj,R,Machine.exec,exists_eq_left,
    exists_eq_right,address]

def trackedForm (ω graph f n h u : α) : Form α :=
  Core.exist (Core.bex (u1 ω)
    (Core.eval (u2 graph) v1 (u2 h) ⊓ seqForm (u2 ω) v0 v1 ⊓ seqForm (u2 n) v0 (u2 u) ⊓
      Core.ball (u2 ω) (Core.univ ((Core.eval (u4 u) v1 v0).imp
        (Core.exist (Core.eval (u3 v1) v2 v0 ⊓ Core.eval (u5 f) v1 v0))))))

theorem trackedSpec (C : Context D P) (S : Strings D) (ρ : α → M) (ω graph f n h u : α)
    (j : N) (ho : ρ ω = o) (hg : ρ graph = S.graph) (hj : ρ h = j.val) :
    Core.satisfies E (trackedForm ω graph f n h u) ρ ↔ Tracks S (ρ f) (ρ n) j (ρ u) := by
  simp only [trackedForm,sat_ex,sat_bex,sat_inf,sat_eval,seqSpec,Core.ball,sat_all,sat_imp,
    memClause,Option.elim,ho,hg,hj]
  constructor
  · rintro ⟨d,k,hk,⟨⟨g,q⟩,s'⟩,p⟩
    have len := seqLength C q (S.length _ _ g)
    rw [len] at s'
    refine ⟨s',?_⟩
    intro i y hy
    obtain ⟨b,vb,w⟩ := p _ i.property y hy
    exact ⟨⟨b,q.2 _ _ vb⟩,(S.lookup _ _ _ _ g).mpr vb,w⟩
  · intro tr
    obtain ⟨d,g⟩ := S.onto j
    refine ⟨d,_,(S.len j).property,⟨⟨g,S.length _ _ g⟩,tr.seq⟩,?_⟩
    intro i hi y hy
    obtain ⟨b,vb,w⟩ := tr.atPos ⟨i,hi⟩ y hy
    exact ⟨_,(S.lookup _ _ _ _ g).mp vb,w⟩


theorem codeInduction (C : Context D P) (S : Strings D) (w n f g s : M) (a b v : N)
    (step : ∀ c : N, (∀ d : N, E d.val c.val → Good D S (decode D w) n f g s a b v d) →
      Good D S (decode D w) n f g s a b v c) :
    ∀ c, Good D S (decode D w) n f g s a b v c := by
  let p : Form (Option (Fin 11)) := Core.bex (some 0) (Core.exist
    (trackedForm (u3 0) (u3 1) (u3 2) (u3 3) v1 v0 ⊓
      ((holds (u3 4) v2 (u3 5) v0).iff
        (bitForm P (u3 0) (u3 6) (u3 7) (u3 8) (u3 9) v2 v1 (u3 10))).not))
  let env := ![o,S.graph,f,n,g,s,w,(D.ops.num 12).val,a.val,b.val,v.val]
  obtain ⟨d,hd,_⟩ := exactSubset E C.H p env o
  have bad (c : N) : E c.val d ↔ ∃ h u, Tracks S f n h u ∧
      ¬ (Holds E g c.val s u ↔ (decode D w).answer a b v c h) := by
    rw [hd,and_iff_right c.property]
    simp only [p,sat_bex,sat_ex,sat_inf,sat_not,sat_iff,satHolds,Option.elim]
    rw [show env 0 = o from rfl,subEx]
    refine exists_congr fun h => exists_congr fun u => ?_
    let ρ : Option (Option (Option (Fin 11))) → M :=
      fun i => i.elim u (fun j => j.elim h.val (fun l => l.elim c.val env))
    exact and_congr (trackedSpec C S ρ (u3 0) (u3 1) (u3 2) (u3 3) v1 v0 h rfl rfl rfl)
      (not_congr (iff_congr Iff.rfl (bitSpec C ρ (u3 0) (u3 6) (u3 7) (u3 8) (u3 9) v2 v1
        (u3 10) (D.ops.num 12) a b c h v rfl rfl rfl rfl rfl rfl rfl)))
  intro c h u tr
  by_contra fail
  obtain ⟨j,hj,minJ⟩ := minimalMember C.H d ⟨_,(bad c).mpr ⟨h,u,tr,fail⟩⟩
  let k : N := ⟨j,((hd j).mp hj).1⟩
  obtain ⟨l,t,ht,no⟩ := (bad k).mp hj
  apply no
  refine step k ?_ l t ht
  intro i ik q r' hq
  exact Classical.byContradiction fun e => minJ _ ((bad i).mpr ⟨q,r',hq,e⟩) ik

theorem answerMatches (rows : Internal.Expected.rows.{u}) (C : Context D P)
    {w : M} (A : Names E o m f (decode D w))
    (pred : ∀ (d : N) y, graphValue E f y d.val → ((decode D w).pred d ↔ E y r))
    (hn : graphValue E f n a.val) (ht : Tracks S f n v t)
    (hon : (decode D w).honest (language D S)) (c : N) :
    Matches D P r f n (decode D w) a c v (S.len v) t := by
  intro x b hx xn
  obtain ⟨d,op,_⟩ := (operationLaws C true r n).1
  obtain ⟨e,p,g,he,hp,hg,_,hit⟩ :=
    (rows C.H C.ho C.Lw C.R r n d op).2.2.2 (fun h => h _ xn)
  have eq (s) (pad : Pad E o D.ops.zero.val n (S.len v).val t x s) :=
    codeInduction C S w n f g s a b v (transferStep C A pred hn he hp hg hx ht pad hon)
      c Z D.ops.zero.val (empty C S f n).2
  refine Iff.trans ?_ (hit (S.len v) c t x).symm
  constructor
  · intro h
    obtain ⟨s,pad⟩ := padExists C (S.len v) ht.seq xn
    refine ⟨s,?_,(eq s pad).mpr h⟩
    rw [padSpec C]
    exact pad
  · rintro ⟨s,pad,h⟩
    exact (eq s ((padSpec C ![o,D.ops.zero.val,n,(S.len v).val,t,x,s] 0 1 2 3 4 5 6).mp pad)).mp h

theorem truthLink (rows : Internal.Expected.rows.{u}) (C : Context D P)
    {w : M} (A : Names E o m f (decode D w))
    (pred : ∀ (d : N) y, graphValue E f y d.val → ((decode D w).pred d ↔ E y r))
    (hon : (decode D w).honest (language D S)) (hn : graphValue E f n a.val) :
    TruthLink D S P r f n (decode D w) a := by
  constructor
  · intro c v ok
    obtain ⟨t,h⟩ := fromNumbers (S := S) (v := v) C A hn ok.2.2
    exact ⟨S.len v,t,⟨ok.1,ok.2.1,h.seq⟩,answerMatches rows C A pred hn h hon c⟩
  · intro k c t ok
    obtain ⟨v,len,h⟩ := toNumbers C A S hn ok.2.2
    subst k
    exact ⟨v,⟨ok.1,ok.2.1,h.inside A hn⟩,answerMatches rows C A pred hn h hon c⟩

end Tuples

namespace Comparison
open Tuples
variable {n x y t s u : M} {a b d v h : Num E o}
local notation "N" => Num E o

theorem priorIff (C : Context D P) (A : Names E o m f B) (ht : Tracks S f n v t)
    (hu : Tracks S f n h u) (j k : N)
    (agree : ∀ (l z : N) x y, graphValue E f x l.val → graphValue E f y z.val →
      E x n → E y n → (B.below a l z ↔ graphValue E s x y)) :
    (language D S).prior (B.below a) j v k h ↔
      Earlier E s ⟨j.val,(S.len v).val,t⟩ ⟨k.val,(S.len h).val,u⟩ := by
  simp only [Language.prior,Earlier,Subtype.val_inj,language]
  refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl (and_congr_right ?_)))
  intro eq
  have trans := (omegaOrder E C.H o C.ho).1
  have lu (i : N) (hi : E i.val (S.len v).val) : E i.val (S.len h).val := eq ▸ hi
  constructor
  · rintro ⟨i,iv,ih,ear,l,z,il,iz,p⟩
    obtain ⟨x,g,_⟩ := ht.seq.1.1.2 _ iv
    obtain ⟨y,q,_⟩ := hu.seq.1.1.2 _ ih
    obtain ⟨w,iw,gx⟩ := ht.atPos i x g
    obtain ⟨w',iw',gy⟩ := hu.atPos i y q
    obtain rfl := Option.some.inj (il.symm.trans iw)
    obtain rfl := Option.some.inj (iz.symm.trans iw')
    refine ⟨i.val,iv,?_,x,y,g,q,(agree _ _ _ _ gx gy (ht.seq.2 _ _ g) (hu.seq.2 _ _ q)).mp p⟩
    intro l' li r
    let e : N := ⟨l',trans _ i.property _ li⟩
    constructor
    · intro tr
      obtain ⟨k',ek,rk⟩ := ht.atPos e _ tr
      exact (hu.lookup A.inj e rk).mp ((ear e li).symm.trans ek)
    · intro ur
      obtain ⟨k',ek,rk⟩ := hu.atPos e _ ur
      exact (ht.lookup A.inj e rk).mp ((ear e li).trans ek)
  · rintro ⟨l,lv,ear,x,y,g,q,p⟩
    let i : N := ⟨l,trans _ (S.len v).property _ lv⟩
    obtain ⟨w,iw,gx⟩ := ht.atPos i x g
    obtain ⟨w',iw',gy⟩ := hu.atPos i y q
    refine ⟨i,lv,lu i lv,?_,w,w',iw,iw',(agree _ _ _ _ gx gy (ht.seq.2 _ _ g) (hu.seq.2 _ _ q)).mpr p⟩
    intro e ei
    have ev := transLT C (x := e) (y := i) (z := S.len v) ei lv
    obtain ⟨r,tr,_⟩ := ht.seq.1.1.2 _ ev
    obtain ⟨k',ek,rk⟩ := ht.atPos e _ tr
    exact ek.trans ((hu.lookup A.inj e rk).mpr ((ear _ ei _).mp tr)).symm

def Coord (S : Strings D) (f n : M) (p : Presentation M) (k v : N) :=
  p.code = k.val ∧ p.arity = (S.len v).val ∧ Tracks S f n v p.tuple

structure Faithful (D : Machine E o) (S : Strings D) (P : Programs) (r m f : M)
    (B : Diagram (Num E o) (Num E o)) : Prop extends Names E o m f B where
  sections : B.sections (language D S)
  answers : ∀ {n a v t}, graphValue E f n (a : Num E o).val → Tracks S f n v t →
    ∀ c, Matches D P r f n B a c v (S.len v) t

variable (rows : Internal.Expected.rows.{u}) (C : Context D P)
    (F : Faithful D S P r m f B) (hn : graphValue E f n a.val)

theorem faithful {w : M} (A : Names E o m f (decode D w))
    (pred : ∀ (d : N) y, graphValue E f y d.val → ((decode D w).pred d ↔ E y r))
    (hon : (decode D w).honest (language D S)) (sec : (decode D w).sections (language D S))
    (H : Internal.Expected.rows.{u}) (ctx : Context D P) :
    Faithful D S P r m f (decode D w) :=
  ⟨A,sec,fun g h => answerMatches H ctx A pred g h hon⟩

include rows C F hn

theorem sectionIff (g : graphValue E f x b.val) (k v : N) :
    B.sectionBit a b k v ↔ ∃ p, Presents E P true r n x p ∧ Coord S f n p k v := by
  obtain ⟨d,op,_⟩ := (operationLaws C true r n).1
  have present := (rows C.H C.ho C.Lw C.R r n d op).1
  constructor
  · intro h
    have ok := sectionLegal F.sections ((F.dom _).mpr ⟨_,hn⟩) ((F.dom _).mpr ⟨_,g⟩) h
    obtain ⟨t,tr⟩ := fromNumbers (S := S) (v := v) C F.toNames hn ok.2.2
    exact ⟨_,(present (S.len v) k t x).mpr ⟨⟨ok.1,ok.2.1,tr.seq⟩,
      (matchSection F.toNames F.sections hn g ok (F.answers hn tr k)).mp h⟩,rfl,rfl,tr⟩
  · rintro ⟨⟨c,l,t⟩,hp,h⟩
    obtain ⟨rfl,rfl,tr⟩ : c = k.val ∧ l = (S.len v).val ∧ Tracks S f n v t := h
    obtain ⟨ok,out⟩ := (present (S.len v) k t x).mp hp
    exact (matchSection F.toNames F.sections hn g ⟨ok.1,ok.2.1,tr.inside F.toNames hn⟩
      (F.answers hn tr k)).mpr out

omit rows in
theorem cover {p : Presentation M} (hp : Presents E P true r n x p) :
    ∃ k v, Coord S f n p k v := by
  obtain ⟨hc,hk,ht⟩ := Canonical.bounds C hp
  obtain ⟨v,len,tr⟩ := toNumbers (k := ⟨_,hk⟩) C F.toNames S hn ht
  exact ⟨⟨_,hc⟩,v,rfl,congrArg Subtype.val len.symm,tr⟩

theorem compareNew
    (agree : ∀ (l z : N) x y, graphValue E f x l.val → graphValue E f y z.val →
      E x n → E y n → (B.below a l z ↔ graphValue E s x y))
    (gx : graphValue E f x b.val) (gy : graphValue E f y d.val) :
    B.compareNew (language D S) a b d ↔ ∃ p q, Least E P true r n s x p ∧
      Least E P true r n s y q ∧ Earlier E s p q := by
  have cmp {p q : Presentation M} {k l v u : N} (hp : Coord S f n p k v)
      (hq : Coord S f n q l u) :
      (language D S).prior (B.below a) k v l u ↔ Earlier E s p q := by
    obtain ⟨pc,pa,tr⟩ := hp
    obtain ⟨qc,qa,ur⟩ := hq
    rw [priorIff C F.toNames tr ur k l agree]
    simp only [Earlier,pc,pa,qc,qa]
  have best {z : N} {w} (g : graphValue E f w z.val) (k v) :
      B.minimal (language D S) a z k v ↔ ∃ p, Least E P true r n s w p ∧ Coord S f n p k v := by
    constructor
    · rintro ⟨h,least⟩
      obtain ⟨p,hp,cp⟩ := (sectionIff rows C F hn g k v).mp h
      refine ⟨p,⟨hp,?_⟩,cp⟩
      intro q hq e
      obtain ⟨l,u,cq⟩ := cover C F hn hq
      exact least l u ((sectionIff rows C F hn g l u).mpr ⟨q,hq,cq⟩) ((cmp cq cp).mpr e)
    · rintro ⟨p,⟨hp,least⟩,cp⟩
      refine ⟨(sectionIff rows C F hn g k v).mpr ⟨p,hp,cp⟩,?_⟩
      intro l u h e
      obtain ⟨q,hq,cq⟩ := (sectionIff rows C F hn g l u).mp h
      exact least q hq ((cmp cq cp).mp e)
  constructor
  · rintro ⟨k,v,l,u,km,lm,e⟩
    obtain ⟨p,hp,cp⟩ := (best gx k v).mp km
    obtain ⟨q,hq,cq⟩ := (best gy l u).mp lm
    exact ⟨p,q,hp,hq,(cmp cp cq).mp e⟩
  · rintro ⟨p,q,hp,hq,e⟩
    obtain ⟨k,v,cp⟩ := cover C F hn hp.1
    obtain ⟨l,u,cq⟩ := cover C F hn hq.1
    exact ⟨k,v,l,u,(best gx k v).mpr ⟨p,hp,cp⟩,(best gy l u).mpr ⟨q,hq,cq⟩,(cmp cp cq).mpr e⟩

def Correct (E : M → M → Prop) (o r f n : M) (c : Form (Fin 3)) (B : Diagram (Num E o) (Num E o)) :=
  ∀ (x y : M) (b d : Num E o), graphValue E f x b.val → graphValue E f y d.val →
    E x n → E y n → (B.before b d ↔ At E true r c x y)

theorem advance {j l z : M} {q : Form (Fin 3)} (W : Laws E P true r q c)
    (nj : level E P false true r j n) (zl : level E P false true r l z)
    (jl : nextSet E j l) (prev : Correct E o r f n c B)
    (gx : graphValue E f x b.val) (gy : graphValue E f y d.val)
    (hx : E x z) (hy : E y z) :
    B.advance (language D S) a b d ↔ At E true r c x y := by
  have L := hierarchyLaws C false true r
  obtain ⟨s,hs,_⟩ := W.1 j (L.2.1 _ _ nj).1
  obtain ⟨p,hp,_⟩ := W.1 l (L.2.1 _ _ zl).1
  have mem := (jl j).mpr (.inr rfl)
  obtain ⟨_,well,earlier,_⟩ := (W.2.1 l p hp).2 z zl
  obtain ⟨init,fresh⟩ := earlier j n s mem nj hs
  have now := W.2.2.2.1 l z p zl hp
  have old := W.2.2.2.1 j n s nj hs
  have agree (k u : N) w v (g : graphValue E f w k.val) (h : graphValue E f v u.val)
      (hw : E w n) (hv : E v n) : B.below a k u ↔ graphValue E s w v := by
    rw [Diagram.below,F.edge _ _ _ _ g hn,F.edge _ _ _ _ h hn,
      and_iff_right hw,and_iff_right hv,prev w v k u g h hw hv,old _ hv]
  rw [Diagram.advance,F.edge _ _ _ _ gx hn,F.edge _ _ _ _ gy hn,now _ hy]
  by_cases xn : E x n
  · by_cases yn : E y n
    · simp only [xn,yn,prev x y b d gx gy xn yn,now _ hy,not_true,false_and,true_and,false_or,or_false]
    exact iff_of_true (.inl ⟨xn,.inl yn⟩) (init.2.2 _ xn _ hy yn)
  by_cases yn : E y n
  · have yx := init.2.2 _ yn _ hx xn
    exact iff_of_false (fun h => h.elim (fun p => xn p.1) (fun p => p.2.1 yn))
      (fun xy => well.2.1 _ hx (well.2.2.2 _ hx _ hy _ hx xy yx))
  by_cases eq : x = y
  · subst y
    exact iff_of_false (fun h => h.elim (fun p => xn p.1)
      (fun p => p.2.2.1 (uniqueName F.inj gx gy))) (well.2.1 _ hx)
  have ne : ¬ voidSet E n := by
    intro emp
    have op := ((L.2.1 l z zl).2.2.2.1 j n mem nj).2.2 jl
    obtain ⟨_,single⟩ := ((opNormal C true r _ _).mp op).resolve_right (fun p => p.1 emp)
    exact eq (((single _).mp hx).trans ((single _).mp hy).symm)
  obtain ⟨get,cmp⟩ := fresh jl ne
  rw [compareNew rows C F hn agree gx gy]
  constructor
  · rintro (h|⟨_,_,_,u,v,hu,hv,h⟩)
    · exact (xn h.1).elim
    exact (cmp _ _ u v hx xn hy yn hu hv).mpr h
  · intro xy
    obtain ⟨u,hu,_⟩ := get _ hx xn
    obtain ⟨v,hv,_⟩ := get _ hy yn
    refine .inr ⟨xn,yn,?_,u,v,hu,hv,(cmp _ _ u v hx xn hy yn hu hv).mp xy⟩
    rintro rfl
    exact eq (F.inj.2.2 _ _ _ gx gy)

end Comparison

namespace Comparison
local notation "u6" x:max => some (some (some (some (some (some (x))))))
local notation "v5" => some (some (some (some (some none))))
variable {w : M} {q : Form (Fin 3)}

private theorem orderInduction (C : Context D P) (r f i w : M) (c : Form (Fin 3)) (oi : isOrdSet E i)
    (step : ∀ j n, E j i → level E P false true r j n →
      (∀ k s, E k j → level E P false true r k s → Correct E o r f s c (decode D w)) →
      Correct E o r f n c (decode D w)) :
    ∀ j n, E j i → level E P false true r j n → Correct E o r f n c (decode D w) := by
  obtain ⟨g,hg⟩ := rowGraph C w 6
  let p : Form (Option (Fin 4)) :=
    Core.exist (levelForm P true (u2 0) v1 v0 ⊓
      Core.bex v0 (Core.bex v1 (Core.bex (some (u3 1)) (Core.bex (u5 1)
        (Core.eval (u6 2) v3 v1 ⊓ Core.eval (u6 2) v2 v0 ⊓
          ((Core.eval (u6 3) v1 v0).iff (atForm true c (u6 0) v3 v2)).not)))))
  obtain ⟨s,hs,_⟩ := exactSubset E C.H p ![r,o,f,g] i
  have spec (j) : E j s ↔ E j i ∧ ∃ n, level E P false true r j n ∧ ∃ x, E x n ∧
      ∃ y, E y n ∧ ∃ a, E a o ∧ ∃ b, E b o ∧ (graphValue E f x a ∧ graphValue E f y b) ∧
      ¬ (graphValue E g a b ↔ At E true r c x y) := by
    have h := hs j
    simp only [p,sat_ex,sat_bex,sat_inf,sat_eval,sat_not,sat_iff,levelFormSpec C,Canonical.atSpec,Option.elim] at h
    exact h
  have good (j) (ji : E j i) (js : ¬ E j s) (n) (hn : level E P false true r j n) :
      Correct E o r f n c (decode D w) := by
    intro x y a b gx gy hx hy
    refine (hg a b).symm.trans ?_
    exact Classical.byContradiction (fun no => js ((spec j).mpr
      ⟨ji,n,hn,x,hx,y,hy,_,a.property,_,b.property,⟨gx,gy⟩,no⟩))
  intro j n ji hn
  by_cases js : E j s
  · obtain ⟨k,hk,least⟩ := minimalMember C.H s ⟨j,js⟩
    obtain ⟨ki,d,hd,x,hx,y,hy,a,ha,b,hb,⟨gx,gy⟩,fail⟩ := (spec k).mp hk
    have ok := step k d ki hd (fun l t lk ht => good l (oi.1 _ ki _ lk) (fun h => least l h lk) t ht)
    exact (fail ((hg ⟨a,ha⟩ ⟨b,hb⟩).trans (ok x y _ _ gx gy hx hy))).elim
  exact good j ji js n hn

def Levels (E : M → M → Prop) (o : M) (P : Programs) (r f : M) (B : Diagram (Num E o) (Num E o)) :=
  ∀ (a b : Num E o) j n, graphValue E f j a.val → graphValue E f n b.val →
    B.idx a → (B.stageBit a b ↔ level E P false true r j n)

theorem birthIff (rows : Internal.Expected.rows.{u}) (C : Context D P)
    (W : Laws E P true r q c) (A : SegmentNames E o i m f (decode D w))
    (F : Faithful D S P r m f (decode D w)) (hm : level E P false true r i m)
    (lim : voidSet E i ∨ OrdinalRec.limitAt E i) (st : Levels E o P r f (decode D w)) :
    (decode D w).birth (language D S) ↔ Correct E o r f m c (decode D w) := by
  have L := hierarchyLaws C false true r
  have sub := (L.2.1 i m hm).2.2.2.1
  have oi := A.ordinal
  have inside {x : M} {a : I} (h : graphValue E f x a.val) := (A.dom _).mpr ⟨_,h⟩
  constructor
  · intro check
    let good (j : M) := ∀ d, level E P false true r j d → Correct E o r f d c (decode D w)
    have step (j : M) (hj : E j i ∨ j = i) (ih : ∀ k, E k j → good k) : good j := by
      intro d hd x y a b gx gy hx hy
      obtain ⟨oj,_,zero,_,union,_⟩ := L.2.1 j d hd
      by_cases hz : voidSet E j
      · exact ((show voidSet E d from zero hz) _ hx).elim
      by_cases sn : ∃ k, nextSet E k j
      · have ji : E j i := hj.resolve_right (by
          rintro rfl
          exact lim.elim hz (fun p => p.2 sn))
        obtain ⟨k,hk⟩ := sn
        have kj := (hk k).mpr (.inr rfl)
        have ki := oi.1 j ji k kj
        obtain ⟨n,hn,_⟩ := L.1 k (ordMember oj kj)
        obtain ⟨l,gl⟩ := nameOf A.inj (A.sub k ki)
        obtain ⟨p,gp⟩ := nameOf A.inj (A.sub j ji)
        obtain ⟨u,gu⟩ := nameOf A.inj (sub k n ki hn).2.1
        obtain ⟨v,gv⟩ := nameOf A.inj (sub j d ji hd).2.1
        have il := ((A.idx _ _ gl).mpr ki).2
        have ip := ((A.idx _ _ gp).mpr ji).2
        have rule := check _ _ _ _ (inside gl) (inside gp) (inside gu) (inside gv) il ip
          ((A.nextIff gl gp).mpr hk) ((st _ _ _ _ gl gu il).mpr hn) ((st _ _ _ _ gp gv ip).mpr hd)
          _ _ (inside gx) (inside gy) ((A.edge _ _ _ _ gx gv).mpr hx) ((A.edge _ _ _ _ gy gv).mpr hy)
        exact rule.trans (advance rows C F gu W hn hd hk (ih k kj n hn) gx gy hx hy)
      obtain ⟨k,kj,s,hs,xs⟩ := (union ⟨hz,sn⟩ _).mp hx
      obtain ⟨l,lj,t,ht,yt⟩ := (union ⟨hz,sn⟩ _).mp hy
      rcases oj.2.2.2.1 k kj l lj with rfl | kl | lk
      · obtain rfl := (L.1 _ (ordMember oj kj)).unique hs ht
        exact ih _ kj _ hs x y a b gx gy xs yt
      · exact ih l lj t ht x y a b gx gy (((L.2.1 _ _ ht).2.2.2.1 k s kl hs).1 _ xs) yt
      · exact ih k kj s hs x y a b gx gy xs (((L.2.1 _ _ hs).2.2.2.1 l t lk ht).1 _ yt)
    have aux := orderInduction C r f i w c oi (fun j d ji hd ih =>
      step j (.inl ji) (fun k kj t ht => ih k t kj ht) d hd)
    exact step i (.inr rfl) (fun k ki t ht => aux k t ki ht) m hm
  · intro agree a b u v da db du dv ia ib ab au bv l p dl dp lv pv
    obtain ⟨j,gj⟩ := (A.dom _).mp da
    obtain ⟨k,gk⟩ := (A.dom _).mp db
    obtain ⟨n,gn⟩ := (A.dom _).mp du
    obtain ⟨d,gd⟩ := (A.dom _).mp dv
    obtain ⟨x,gx⟩ := (A.dom _).mp dl
    obtain ⟨y,gy⟩ := (A.dom _).mp dp
    have hn := (st _ _ _ _ gj gn ia).mp au
    have hd := (st _ _ _ _ gk gd ib).mp bv
    have sm := (sub j n ((A.idx _ _ gj).mp ⟨da,ia⟩) hn).1
    exact (agree x y l p gx gy ((A.inj.1.1.1 _).mpr ⟨_,gx⟩) ((A.inj.1.1.1 _).mpr ⟨_,gy⟩)).trans
      (advance rows C F gn W hn hd ((A.nextIff gj gk).mp ab)
        (fun x y a b g h hx hy => agree x y a b g h (sm _ hx) (sm _ hy)) gx gy
        ((A.edge _ _ _ _ gx gd).mp lv) ((A.edge _ _ _ _ gy gd).mp pv)).symm

theorem recursionOfLevel (rows : Internal.Expected.rows.{u}) (C : Context D P)
    (A : SegmentNames E o i m f B) (F : Faithful D S P r m f B)
    (hm : level E P false true r i m) (st : Levels E o P r f B) :
    B.recursion (language D S) := by
  have L := hierarchyLaws C false true r
  have sub := (L.2.1 i m hm).2.2.2.1
  have oi := A.ordinal
  have inside {x : M} {a : I} (h : graphValue E f x a.val) := (A.dom _).mpr ⟨_,h⟩
  constructor
  · intro a b ab no z
    obtain ⟨j,g⟩ := (A.dom _).mp ab.1.1
    obtain ⟨n,h⟩ := (A.dom _).mp ab.2.1
    have ji := (A.idx _ _ g).mp ab.1
    have hn := (st _ _ _ _ g h ab.1.2).mp ab.2.2
    have noPrev : ¬ ∃ k, nextSet E k j := by
      rintro ⟨k,kj⟩
      have ki := oi.1 _ ji k ((kj k).mpr (.inr rfl))
      obtain ⟨p,l⟩ := nameOf A.inj (A.sub _ ki)
      exact no ⟨p,(A.idx _ _ l).mpr ki,(A.nextIff l g).mpr kj⟩
    constructor
    · rintro ⟨dz,zb⟩
      obtain ⟨x,gx⟩ := (A.dom _).mp dz
      have xn := (A.edge _ _ _ _ gx h).mp zb
      have ne : ¬ voidSet E j := fun e =>
        (show voidSet E n from (L.2.1 _ _ hn).2.2.1 e) _ xn
      obtain ⟨k,kj,s,hs,xs⟩ := ((L.2.1 _ _ hn).2.2.2.2.1 ⟨ne,noPrev⟩ _).mp xn
      have ki := oi.1 _ ji _ kj
      obtain ⟨p,l⟩ := nameOf A.inj (A.sub _ ki)
      obtain ⟨u,t⟩ := nameOf A.inj (sub _ _ ki hs).2.1
      have ip := (A.idx _ _ l).mpr ki
      exact ⟨p,u,⟨ip,ab.1,(A.edge _ _ _ _ l g).mpr kj⟩,
        ⟨ip,inside t,(st _ _ _ _ l t ip.2).mpr hs⟩,dz,(A.edge _ _ _ _ gx t).mpr xs⟩
    · rintro ⟨p,u,pa,pu,dz,zu⟩
      obtain ⟨x,gx⟩ := (A.dom _).mp dz
      obtain ⟨k,l⟩ := (A.dom _).mp pu.1.1
      obtain ⟨s,t⟩ := (A.dom _).mp pu.2.1
      have kj := (A.edge _ _ _ _ l g).mp pa.2.2
      have hs := (st _ _ _ _ l t pu.1.2).mp pu.2.2
      exact ⟨dz,(A.edge _ _ _ _ gx h).mpr
        (((L.2.1 _ _ hn).2.2.2.1 _ _ kj hs).1 _ ((A.edge _ _ _ _ gx t).mp zu))⟩
  · intro a b u v au bv ab
    obtain ⟨j,gj⟩ := (A.dom _).mp au.1.1
    obtain ⟨l,gl⟩ := (A.dom _).mp bv.1.1
    obtain ⟨n,gn⟩ := (A.dom _).mp au.2.1
    obtain ⟨d,gd⟩ := (A.dom _).mp bv.2.1
    have hn := (st _ _ _ _ gj gn au.1.2).mp au.2.2
    have hd := (st _ _ _ _ gl gd bv.1.2).mp bv.2.2
    have jl := (A.nextIff gj gl).mp ab
    have op := ((L.2.1 _ _ hd).2.2.2.1 _ _ ((jl j).mpr (.inr rfl)) hn).2.2 jl
    obtain ⟨present,make,out,_⟩ := rows C.H C.ho C.Lw C.R r n d op
    constructor
    · intro y dy
      obtain ⟨x,gx⟩ := (A.dom _).mp dy
      rw [A.edge _ _ _ _ gx gd,out]
      constructor
      · rintro ⟨k,c,t,ok,q⟩
        obtain ⟨z,len,h⟩ := Tuples.toNumbers C A.toNames S gn ok.2.2
        subst k
        exact ⟨c,z,(sectionIff rows C F gn gx c z).mpr
          ⟨_,(present _ _ _ _).mpr ⟨ok,q⟩,rfl,rfl,h⟩⟩
      · rintro ⟨c,z,h⟩
        have ok := sectionLegal F.sections au.2.1 dy h
        obtain ⟨t,tr⟩ := Tuples.fromNumbers (S := S) (v := z) C A.toNames gn ok.2.2
        exact ⟨S.len z,c,t,⟨ok.1,ok.2.1,tr.seq⟩,
          (matchSection A.toNames F.sections gn gx ok (F.answers gn tr c)).mp h⟩
    · intro c z ok
      obtain ⟨t,tr⟩ := Tuples.fromNumbers (S := S) (v := z) C A.toNames gn ok.2.2
      obtain ⟨x,⟨xd,q⟩,_⟩ := make (S.len z) c t ⟨ok.1,ok.2.1,tr.seq⟩
      obtain ⟨y,gx⟩ := nameOf A.inj (A.trans _ ((A.inj.1.1.1 _).mpr ⟨_,gd⟩) _ xd)
      exact ⟨y,⟨inside gx,(A.edge _ _ _ _ gx gd).mpr xd⟩,
        (matchSection A.toNames F.sections gn gx ok (F.answers gn tr c)).mpr q⟩
end Comparison

open Comparison
variable {w : M} {q : Form (Fin 3)}

theorem sound (rows : Internal.Expected.rows.{u}) (C : Context D P)
    (hr : setIncl E r o) (W : Laws E P true r q c) (hw : Verified D S r w) :
    ∃ i m, level E P false true r i m ∧ (voidSet E i ∨ OrdinalRec.limitAt E i) ∧
      injectsInto E i o ∧ Copy P c r i m (decode D w) := by
  obtain ⟨i,m,f,h,oi,sub,small,lim,idx⟩ := verifiedCollapse C hw
  have A : SegmentNames E o i m f (decode D w) := ⟨h,oi,sub,idx,hw.2.1.1⟩
  obtain ⟨_,pred⟩ := numeralSound C hr hw h
  have hon := hw.2.1.2.2.2.2.1
  have F := faithful h pred hon hw.2.1.2.2.2.2.2 rows C
  obtain ⟨hm,st⟩ := levelSound rows C hw A lim (fun _ _ _ _ _ hn =>
    Tuples.truthLink rows C h pred hon hn)
  have order := (birthIff rows C W A F hm lim st).mp hw.2.1.2.2.2.1
  refine ⟨i,m,hm,lim,small,f,h.inj,h.dom,?_⟩
  intro a x gx
  have da := (h.dom _).mpr ⟨_,gx⟩
  refine ⟨(and_iff_right da).symm.trans (idx a x gx),pred a x gx,?_⟩
  intro b y gy
  exact ⟨h.edge _ _ _ _ gx gy,st _ _ _ _ gx gy,
    order x y a b gx gy ((h.inj.1.1.1 _).mpr ⟨_,gx⟩) ((h.inj.1.1.1 _).mpr ⟨_,gy⟩)⟩

def Enriched (D : Machine E o) (S : Strings D) :=
  ∀ w, setIncl E w o → ∃ z, setIncl E z o ∧
    (∀ (j : ℕ), j < 7 → ∀ a b k, E (address D (D.ops.num j) a b k D.ops.zero D.ops.zero).val z ↔
      E (address D (D.ops.num j) a b k D.ops.zero D.ops.zero).val w) ∧
    (decode D z).honest (language D S) ∧ (decode D z).sections (language D S)

theorem enrichBase (tables : Enriched D S) (hw : setIncl E w o)
    (h : BaseRows D P c r i m f (decode D w)) :
    ∃ z, setIncl E z o ∧ BaseRows D P c r i m f (decode D z) ∧
    (decode D z).honest (language D S) ∧ (decode D z).sections (language D S) := by
  obtain ⟨z,hz,old,rest⟩ := tables w hw
  refine ⟨z,hz,?_,rest⟩
  simp only [BaseRows,decode,old 0 (by decide),old 1 (by decide),old 2 (by decide),
    old 3 (by decide),old 4 (by decide),old 5 (by decide),old 6 (by decide)]
  exact h

theorem existence (rows : Internal.Expected.rows.{u}) (C : Context D P)
    (hr : setIncl E r o) (W : Laws E P true r q c) (tables : Enriched D S)
    (hm : level E P false true r i m) (lim : OrdinalRec.limitAt E i)
    (pack : Packed D P q c r i m) :
    ∃ z, Verified D S r z ∧ Copy P c r i m (decode D z) := by
  obtain ⟨f,w,hw,h⟩ := unpackBase C.Lw pack
  obtain ⟨z,hz,baseRows,hon,sec⟩ := enrichBase tables hw h
  obtain ⟨copy,sh,wf,num⟩ := baseRows.correct C hr hm lim
  obtain ⟨inj,dom,_,info⟩ := baseRows
  have facts := (hierarchyLaws C false true r).2.1 _ _ hm
  have A : SegmentNames E o i m f (decode D z) :=
    ⟨⟨facts.2.1,inj,dom,fun _ _ _ _ g k => ((info _ _ g).2.2 _ _ k).1⟩,
      facts.1,fun x hx => ((facts.2.2.2.2.2 rfl x).mp hx).1,
      fun a x g => (and_iff_right ((dom _).mpr ⟨_,g⟩)).trans (info _ _ g).1,sh⟩
  have F := faithful A.toNames (r := r) (fun _ _ g => (info _ _ g).2.1) hon sec rows C
  have st : Levels E o P r f (decode D z) := fun _ _ _ _ g k _ => ((info _ _ g).2.2 _ _ k).2.1
  refine ⟨z,⟨hz,⟨sh,recursionOfLevel rows C A F hm st,num S,?_,hon,sec⟩,wf⟩,copy⟩
  exact (birthIff rows C W A F hm (.inr lim) st).mpr
    (fun _ _ _ _ g k _ _ => ((info _ _ g).2.2 _ _ k).2.2)

theorem bridgeOf (tables : ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
    {D : Machine E o} {P : Programs}, Context D P → ∀ S : Strings D, Enriched D S) :
    Expected.bridge.{u} := by
  intro packed rows
  obtain ⟨P,q,c,build⟩ := packed
  refine ⟨P,q,c,?_⟩
  intro M _ E H o ho r hr
  obtain ⟨inner,inst,w,a,hw,ha,cl,D,law,rep,pack⟩ := build E H o ho r hr
  have Z : modelsZF (sub E (relativeL E P r)) :=
    fun σ h => inner.2.2 σ ((memZFC σ).mpr (.inr h))
  have C : Context D P := ⟨Z,cl.1,law,rep⟩
  obtain ⟨S⟩ := StringCoding.existsStrings C
  have W := cl.2.2.2.1
  exact ⟨inner,inst,w,a,hw,ha,cl,D,law,rep,S,
    fun i m hm lim hi => existence rows C cl.2.1 W (tables C S) hm lim (pack i m hm hi),
    fun _ hv => sound rows C cl.2.1 W hv⟩

namespace Enrichment
open private syntaxSpec SyntaxOK from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {α : Type}
local notation "Z" => D.ops.zero
local notation "u1" x:max => some (x)
local notation "u4" x:max => some (some (some (some (x))))
local notation "u6" x:max => some (some (some (some (some (some (x))))))

def readF (g v i b : α) : Form α :=
  Core.exist (Core.eval (u1 g) v0 (u1 v) ⊓ Core.eval v0 (u1 i) (u1 b))

omit [Nonempty M] in
theorem readIff (S : Strings D) (v i b : I) :
    (∃ t, graphValue E S.graph t v.val ∧ graphValue E t i.val b.val) ↔ S.read v i = some b := by
  obtain ⟨t,ht⟩ := S.onto v
  rw [S.lookup _ _ _ _ ht]
  exact ⟨fun ⟨s,hs,h⟩ => S.inj.2.2 _ _ _ hs ht ▸ h, fun h => ⟨_,ht,h⟩⟩

def freeF (ω z g a v j b : α) : Form α :=
  (Core.eq j z ⊓ Core.eq a b) ⊔ Core.bex ω (Core.successor v0 (u1 j) ⊓
    (readF (u1 g) (u1 v) v0 (u1 b) ⊔
    ((Core.bex (u1 ω) (readF (u2 g) (u2 v) v1 v0)).not ⊓ Core.eq (u1 a) (u1 b))))

theorem freeIff (C : Context D P) (S : Strings D) (a v j b : I) :
    (j = Z ∧ a = b ∨ ∃ i, j = D.ops.succ i ∧
      (S.read v i = some b ∨ (¬ ∃ d, S.read v i = some d) ∧ a = b)) ↔
    (language D S).free a v j = b := by
  rcases (show j = Z ∨ ∃ i, j = D.ops.succ i from (base C).casesN j) with rfl|⟨i,rfl⟩
  · simp only [Language.free,language,ite_true,true_and,eq_self]
    exact or_iff_left_of_imp fun ⟨i,e,_⟩ => ((base C).nz i e.symm).elim
  have nz : D.ops.succ i ≠ Z := (base C).nz i
  have inj : Function.Injective D.ops.succ := fun _ _ e => (base C).inj e
  simp only [Language.free,language,nz,↓reduceIte,C.Lw.predSucc,inj.eq_iff,false_and,false_or]
  rw [show (∃ j, i = j ∧ (S.read v j = some b ∨ (¬ ∃ d, S.read v j = some d) ∧ a = b)) ↔ (S.read v i = some b ∨ (¬ ∃ d, S.read v i = some d) ∧ a = b) from ⟨fun ⟨_,e,h⟩ => e.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩]
  cases e : S.read v i <;> simp

def lookupF (P : Programs) (ω z g a v h x b : α) : Form α :=
  Core.bex ω (
    (paired P (u1 ω) (u1 z) v0 (u1 x) ⊓ freeF (u1 ω) (u1 z) (u1 g) (u1 a) (u1 v) v0 (u1 b)) ⊔
    Core.bex (u1 ω) (Core.successor v1 v0 ⊓ paired P (u2 ω) v0 (u2 z) (u2 x) ⊓
      readF (u2 g) (u2 h) v1 (u2 b)))

theorem lookupIff (C : Context D P) (S : Strings D) (ρ : α → M) (ω z g a v h x b : α)
    (A V H X B : I) (ho : ρ ω = o) (hz : ρ z = D.ops.zero.val) (hg : ρ g = S.graph)
    (ha : ρ a = A.val) (hv : ρ v = V.val) (hh : ρ h = H.val) (hx : ρ x = X.val)
    (hb : ρ b = B.val) :
    Core.satisfies E (lookupF P ω z g a v h x b) ρ ↔ (language D S).lookup A V H X B := by
  have R := C.R
  unfold Machine.represents at R
  simp only [lookupF,freeF,readF,sat_bex,sat_or,sat_inf,sat_eq,sat_ex,sat_not,paired,
    show @Truth.operation = @call from rfl,call_clause,sat_eval,Compiler.sat_succ,Option.elim,
    ho,hz,hg,ha,hv,hh,hx,hb,subEx (E := E) (o := o),R,Machine.exec,
    nextSpec C,Subtype.val_inj,and_assoc,exists_eq_left,readIff S,freeIff C S,Language.lookup]
  simp only [language,eq_comm]

def ans (D : Machine E o) (r : M) (n a v c h : I) :=
  ∃ s, graphValue E r c.val s ∧ (decode D s).answer n a v c h

def bitF (P : Programs) (j : ℕ) (ω w a b c k t : α) : Form α :=
  Core.exist (Core.numeral j v0 ⊓ Tuples.bitForm P (u1 ω) (u1 w) v0 (u1 a) (u1 b) (u1 c) (u1 k) (u1 t))

def answerF (P : Programs) (ω r n a v c h : α) : Form α :=
  Core.exist (Core.eval (u1 r) (u1 c) v0 ⊓
    bitF P 12 (u1 ω) v0 (u1 n) (u1 a) (u1 c) (u1 h) (u1 v))

theorem ansIff (C : Context D P) (ρ : α → M) (ω r n a v c h : α)
    (N A V K H : I) (ho : ρ ω = o) (hn : ρ n = N.val) (ha : ρ a = A.val)
    (hv : ρ v = V.val) (hc : ρ c = K.val) (hh : ρ h = H.val) :
    Core.satisfies E (answerF P ω r n a v c h) ρ ↔ ans D (ρ r) N A V K H := by
  simp only [answerF,sat_ex,sat_inf,sat_eval,bitF,numSpec C,Option.elim,exists_eq_left,hc,ans]
  exact exists_congr fun s => and_congr_right'
    (Tuples.bitSpec C _ _ _ _ _ _ _ _ _ (D.ops.num 12) N A K H V ho rfl hn ha hc hh hv)

theorem smallIff (C : Context D P) (ρ : α → M) (j : ℕ) (ω z w a b : α)
    (A B : I) (ho : ρ ω = o) (hz : ρ z = D.ops.zero.val) (ha : ρ a = A.val)
    (hb : ρ b = B.val) :
    Core.satisfies E (bitF P j ω w a b z z z) ρ ↔
      E (address D (D.ops.num j) A B Z Z Z).val (ρ w) := by
  simp only [bitF,sat_ex,sat_inf,numSpec C,Option.elim,exists_eq_left]
  exact Tuples.bitSpec C _ _ _ _ _ _ _ _ _ (D.ops.num j) A B Z Z Z ho rfl ha hb hz hz hz

def domF (P : Programs) (ω z w a : α) := bitF P 0 ω w a z z z z
def edgeF (P : Programs) (ω z w a b : α) := bitF P 1 ω w a b z z z
def predF (P : Programs) (ω z w a : α) := bitF P 3 ω w a z z z z

def branchF (P : Programs) (ω z g w r n a v h t x y : α) : Form α :=
  Core.bex ω (Core.bex (u1 ω) (
    domF P (u2 ω) (u2 z) (u2 w) v1 ⊓ domF P (u2 ω) (u2 z) (u2 w) v0 ⊓
    lookupF P (u2 ω) (u2 z) (u2 g) (u2 a) (u2 v) (u2 h) (u2 x) v1 ⊓
    lookupF P (u2 ω) (u2 z) (u2 g) (u2 a) (u2 v) (u2 h) (u2 y) v0 ⊓
    ((Core.numeral 0 (u2 t) ⊓ Core.eq v1 v0) ⊔
    (Core.numeral 1 (u2 t) ⊓ edgeF P (u2 ω) (u2 z) (u2 w) v1 v0)))) ⊔
  (Core.numeral 2 t ⊓ Core.bex ω (domF P (u1 ω) (u1 z) (u1 w) v0 ⊓
    predF P (u1 ω) (u1 z) (u1 w) v0 ⊓
    lookupF P (u1 ω) (u1 z) (u1 g) (u1 a) (u1 v) (u1 h) (u1 x) v0)) ⊔
  (Core.numeral 3 t ⊓ (answerF P ω r n a v x h).imp (answerF P ω r n a v y h)) ⊔
  (Core.numeral 4 t ⊓ Core.ball ω ((domF P (u1 ω) (u1 z) (u1 w) v0).imp
    ((edgeF P (u1 ω) (u1 z) (u1 w) v0 (u1 n)).imp
      (Core.bex (u1 ω) (paired P (u2 ω) (u2 h) v1 v0 ⊓
       Core.bex (u2 ω) (Core.successor v1 v0 ⊓
        answerF P (u3 ω) (u3 r) (u3 n) (u3 a) (u3 v) (u3 x) v0))))))

omit [Nonempty M] in
theorem subAll {F : M → Prop} : (∀ x, E x o → F x) ↔ ∀ x : I, F x.val :=
  ⟨fun h x => h _ x.property,fun h x hx => h ⟨x,hx⟩⟩

def branch (D : Machine E o) (S : Strings D) (w r : M) (n a v h t x y : I) :=
  (decode D w).clause (language D S) n a v h t x y (ans D r n a v x h) (ans D r n a v y h)
    (fun b => ans D r n a v x (D.ops.succ (D.ops.pair h b)))

set_option maxHeartbeats 900000 in
theorem branchIff (C : Context D P) (S : Strings D) (ρ : α → M)
    (ω z g w r n a v h t x y : α) (N A V H T X Y : I)
    (ho : ρ ω = o) (hz : ρ z = D.ops.zero.val) (hg : ρ g = S.graph)
    (hn : ρ n = N.val) (ha : ρ a = A.val) (hv : ρ v = V.val) (hh : ρ h = H.val)
    (ht : ρ t = T.val) (hx : ρ x = X.val) (hy : ρ y = Y.val) :
    Core.satisfies E (branchF P ω z g w r n a v h t x y) ρ ↔
      branch D S (ρ w) (ρ r) N A V H T X Y := by
  have R := C.R
  unfold Machine.represents at R
  simp only [branchF,sat_or,sat_inf,sat_eq,sat_imp,Core.ball,sat_all,memClause,sat_bex,
    numSpec C,paired,show @Truth.operation = @call from rfl,call_clause,Compiler.sat_succ,
    Option.elim,ho,ht,hh,subEx (E := E) (o := o),subAll (E := E) (o := o),R,Machine.exec,
    nextSpec C,Subtype.val_inj,exists_eq_left,and_assoc,or_assoc,branch,Diagram.clause]
  refine or_congr (exists_congr fun b => exists_congr fun d => ?_)
    (or_congr (and_congr_right' (exists_congr fun b => ?_))
      (or_congr (and_congr_right' (imp_congr ?_ ?_)) (and_congr_right' (forall_congr' fun b => ?_))))
  · refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
      (or_congr Iff.rfl (and_congr_right' ?_)))))
    · exact smallIff C _ 0 _ _ _ _ _ b Z ho hz rfl hz
    · exact smallIff C _ 0 _ _ _ _ _ d Z ho hz rfl hz
    · exact lookupIff C S _ _ _ _ _ _ _ _ _ A V H X b ho hz hg ha hv hh hx rfl
    · exact lookupIff C S _ _ _ _ _ _ _ _ _ A V H Y d ho hz hg ha hv hh hy rfl
    · exact smallIff C _ 1 _ _ _ _ _ b d ho hz rfl rfl
  · refine and_congr ?_ (and_congr ?_ ?_)
    · exact smallIff C _ 0 _ _ _ _ _ b Z ho hz rfl hz
    · exact smallIff C _ 3 _ _ _ _ _ b Z ho hz rfl hz
    · exact lookupIff C S _ _ _ _ _ _ _ _ _ A V H X b ho hz hg ha hv hh hx rfl
  · exact ansIff C _ _ _ _ _ _ _ _ N A V X H ho hn ha hv hx hh
  · exact ansIff C _ _ _ _ _ _ _ _ N A V Y H ho hn ha hv hy hh
  · refine imp_congr ?_ (imp_congr ?_ ?_)
    · exact smallIff C _ 0 _ _ _ _ _ b Z ho hz rfl hz
    · exact smallIff C _ 1 _ _ _ _ _ b N ho hz rfl hn
    · exact ansIff C _ _ _ _ _ _ _ _ N A V X (D.ops.succ (D.ops.pair H b)) ho hn ha hv hx rfl

def lenF (ω g v k : α) : Form α :=
  Core.exist (Core.eval (u1 g) v0 (u1 v) ⊓ seqForm (u1 ω) (u1 k) v0)

theorem lenIff (C : Context D P) (S : Strings D) (V : I) (k : M) :
    (∃ t, graphValue E S.graph t V.val ∧ finiteSeq E o k t) ↔ k = (S.len V).val := by
  constructor
  · rintro ⟨t,ht,q⟩
    exact StringCoding.seqLength C q (S.length _ _ ht)
  · rintro rfl
    obtain ⟨t,ht⟩ := S.onto V
    exact ⟨_,ht,S.length _ _ ht⟩

def rowF (P : Programs) (ω z g w r n a v c h : α) : Form α :=
  Core.exist (lenF (u1 ω) (u1 g) (u1 h) v0 ⊓ validAt P true (u1 ω) (u1 z) v0 (u1 c)) ⊓
  Core.bex ω (Core.successor v0 (u1 c) ⊓
    Core.bex (u1 ω) (Core.bex (u2 ω) (paired P (u3 ω) v1 v0 v2 ⊓
      Core.bex (u3 ω) (Core.bex (u4 ω) (paired P (u5 ω) v1 v0 v2 ⊓
        branchF P (u5 ω) (u5 z) (u5 g) (u5 w) (u5 r)
          (u5 n) (u5 a) (u5 v) (u5 h) v3 v1 v0)))))

def rowOK (D : Machine E o) (S : Strings D) (w r : M) (n a v c h : I) :=
  D.accepts true (S.len h) c ∧ ∃ t x y, D.ops.mkNode t x y = c ∧ branch D S w r n a v h t x y

theorem rowIff (C : Context D P) (S : Strings D) (ρ : α → M)
    (ω z g w r n a v c h : α) (N A V K H : I)
    (ho : ρ ω = o) (hz : ρ z = D.ops.zero.val) (hg : ρ g = S.graph)
    (hn : ρ n = N.val) (ha : ρ a = A.val) (hv : ρ v = V.val) (hc : ρ c = K.val)
    (hh : ρ h = H.val) :
    Core.satisfies E (rowF P ω z g w r n a v c h) ρ ↔
      rowOK D S (ρ w) (ρ r) N A V K H := by
  have R := C.R
  unfold Machine.represents at R
  simp only [rowF,lenF,sat_ex,sat_inf,sat_eval,seqSpec,sat_bex,paired,
    show @Truth.operation = @call from rfl,call_clause,Compiler.sat_succ,Option.elim,
    ho,hg,hc,hh,lenIff C S,exists_eq_left,subEx (E := E) (o := o),R,Machine.exec,
    nextSpec C,Subtype.val_inj,rowOK]
  refine and_congr (accepts_clause C.R true _ _ _ _ _ (S.len H) K ho hz rfl hc) ?_
  refine Iff.trans (b := ∃ p : I, K = D.ops.succ p ∧ ∃ t u : I, p = D.ops.pair t u ∧
    ∃ x y : I, u = D.ops.pair x y ∧ branch D S (ρ w) (ρ r) N A V H t x y) ?_ ?_
  · exact exists_congr fun p => and_congr_right' (exists_congr fun t => exists_congr fun u =>
      and_congr_right' (exists_congr fun x => exists_congr fun y => and_congr_right'
        (branchIff C S _ _ _ _ _ _ _ _ _ _ _ _ _ N A V H t x y ho hz hg hn ha hv hh rfl rfl rfl)))
  · constructor
    · rintro ⟨p,rfl,t,u,rfl,x,y,rfl,hb⟩
      exact ⟨t,x,y,rfl,hb⟩
    · rintro ⟨t,x,y,rfl,hb⟩
      exact ⟨_,rfl,t,_,rfl,x,y,rfl,hb⟩

def addrF (P : Programs) (ω s tag a b c k t : α) : Form α :=
  Core.exist (paired P (u1 ω) (u1 k) (u1 t) v0 ⊓
   Core.exist (paired P (u2 ω) (u2 c) v1 v0 ⊓
    Core.exist (paired P (u3 ω) (u3 b) v1 v0 ⊓
     Core.exist (paired P (u4 ω) (u4 a) v1 v0 ⊓
      paired P (u4 ω) (u4 tag) v0 (u4 s)))))

theorem addrIff (C : Context D P) (ρ : α → M) (ω s tag a b c k t : α)
    (l x y d i j : I) (ho : ρ ω = o) (hl : ρ tag = l.val) (hx : ρ a = x.val)
    (hy : ρ b = y.val) (hd : ρ c = d.val) (hi : ρ k = i.val) (hj : ρ t = j.val) :
    Core.satisfies E (addrF P ω s tag a b c k t) ρ ↔
      ρ s = (address D l x y d i j).val := by
  have R := C.R
  unfold Machine.represents at R
  simp only [addrF,sat_ex,sat_inf,paired,show @Truth.operation = @call from rfl,
    call_clause,Option.elim,ho,hl,hx,hy,hd,hi,hj,R,Machine.exec,exists_eq_left,address]

theorem pairEq (C : Context D P) (a b x y : I) :
    D.ops.pair a b = D.ops.pair x y ↔ a = x ∧ b = y := by
  constructor
  · intro h
    exact ⟨by simpa only [C.Lw.fst] using congrArg D.ops.left h,
      by simpa only [C.Lw.snd] using congrArg D.ops.right h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def pageF (P : Programs) (ω z g w r c s : α) : Form α :=
  Core.bex ω (Core.bex (u1 ω) (Core.bex (u2 ω) (Core.bex (u3 ω)
    (Core.exist (Core.numeral 12 v0 ⊓ addrF P (u5 ω) (u5 s) v0 v4 v3 (u5 c) v1 v2) ⊓
      rowF P (u4 ω) (u4 z) (u4 g) (u4 w) (u4 r) v3 v2 v1 (u4 c) v0))))

def onPage (D : Machine E o) (S : Strings D) (w r : M) (c : I) (s : M) :=
  ∃ n a v h, s = (address D (D.ops.num 12) n a c h v).val ∧ rowOK D S w r n a v c h

theorem pageIff (C : Context D P) (S : Strings D) (ρ : α → M)
    (ω z g w r c s : α) (K : I) (ho : ρ ω = o) (hz : ρ z = D.ops.zero.val)
    (hg : ρ g = S.graph) (hc : ρ c = K.val) :
    Core.satisfies E (pageF P ω z g w r c s) ρ ↔ onPage D S (ρ w) (ρ r) K (ρ s) := by
  simp only [pageF,sat_bex,sat_inf,sat_ex,numSpec C,Option.elim,ho,
    subEx (E := E) (o := o),exists_eq_left,onPage]
  refine exists_congr fun n => exists_congr fun a => exists_congr fun v =>
    exists_congr fun h => and_congr ?_ ?_
  · exact addrIff C _ _ _ _ _ _ _ _ _ (D.ops.num 12) n a K h v ho rfl rfl rfl hc rfl rfl
  · exact rowIff C S _ _ _ _ _ _ _ _ _ _ _ n a v K h ho hz hg rfl rfl rfl hc rfl

theorem pageAt (C : Context D P) (S : Strings D) (w r : M) (n a v c h : I) :
    onPage D S w r c (address D (D.ops.num 12) n a c h v).val ↔ rowOK D S w r n a v c h := by
  constructor
  · rintro ⟨n',a',v',h',e,p⟩
    simp only [Subtype.val_inj,address,pairEq C] at e
    rcases e with ⟨_,rfl,rfl,_,rfl,rfl⟩
    exact p
  · exact fun h' => ⟨_,_,_,_,rfl,h'⟩

def pageRule (P : Programs) : Codes.Step 4 :=
  Core.bex (u2 0) (Core.functionGraph v2 v0 ⊓
    Core.exactSet (pageF P (u4 0) (u4 1) (u4 2) (u4 3) v3 v1 v0) v1)

def params (D : Machine E o) (S : Strings D) (w : M) :=
  ![o,D.ops.zero.val,S.graph,w]

theorem satGraph (ρ : α → M) (r c : α) :
    Core.satisfies E (Core.functionGraph r c) ρ ↔ graphOn E (ρ r) (ρ c) :=
  (graphFormulas E ρ r c c).2.2.1

theorem ruleIff (C : Context D P) (S : Strings D) (w r y : M) (K : I)
    (hr : graphOn E r K.val) :
    instanceRel E (pageRule P) (params D S w) r y ↔
    ∀ s, E s y ↔ onPage D S w r K s := by
  let ρ : Option (Option (Fin 4)) → M := fun i => i.elim y (fun j => j.elim r (params D S w))
  change Core.satisfies E (pageRule P) ρ ↔ _
  simp only [pageRule,sat_bex,sat_inf,satGraph,Core.exactSet,sat_all,sat_iff,memClause,Option.elim]
  have step (s : M) := pageIff C S (fun i => i.elim s (fun j => j.elim K.val ρ))
    (u4 (0 : Fin 4)) (u4 1) (u4 2) (u4 3) v3 v1 v0 K rfl rfl rfl rfl
  constructor
  · rintro ⟨k,_,hk,h⟩
    have eq : k = K.val := extSet C.H fun x => (hk.1.1 x).trans (hr.1.1 x).symm
    subst k
    exact fun s => (h s).trans (step s)
  · exact fun h => ⟨_,K.property,hr,fun s => (h s).trans (step s).symm⟩

theorem ruleUnique (C : Context D P) (S : Strings D) (w r : M) (K : I)
    (hr : graphOn E r K.val) :
    ∃! y, instanceRel E (pageRule P) (params D S w) r y := by
  let p : Form (Option (Fin 6)) := pageF P (u1 0) (u1 1) (u1 2) (u1 3) (u1 4) (u1 5) v0
  let env := ![o,D.ops.zero.val,S.graph,w,r,K.val]
  obtain ⟨y,hy,_⟩ := exactSubset E C.H p env o
  have e (s : M) : E s y ↔ onPage D S w r K s := by
    rw [hy]
    have st := pageIff C S (fun i => i.elim s env) (u1 (0 : Fin 6)) (u1 1) (u1 2)
      (u1 3) (u1 4) (u1 5) v0 K rfl rfl rfl rfl
    refine (and_congr_right' st).trans (and_iff_right_of_imp ?_)
    rintro ⟨n,a,v,h,rfl,_⟩
    exact (address D (D.ops.num 12) n a K h v).property
  exact ⟨y,(ruleIff C S w r y K hr).mpr e,fun t ht =>
    extSet C.H fun s => ((ruleIff C S w r t K hr).mp ht s).trans (e s).symm⟩

theorem rowRestrict (C : Context D P) (S : Strings D) (w f r : M) (n a v c h : I)
    (hr : isRestriction E f c.val r) :
    rowOK D S w r n a v c h ↔ rowOK D S w f n a v c h := by
  have same (x : I) (hx : E x.val c.val) : ans D r n a v x = ans D f n a v x := by
    funext b
    apply propext
    refine exists_congr fun s => and_congr ?_ Iff.rfl
    exact ⟨fun ⟨p,hp,l⟩ => ⟨p,((hr _).mp hp).1,l⟩,
      fun ⟨p,hp,l⟩ => ⟨p,(hr _).mpr ⟨hp,_,hx,_,l⟩,l⟩⟩
  refine and_congr_right' (exists_congr fun t => exists_congr fun x => exists_congr fun y =>
    and_congr_right fun e => ?_)
  have sub := Tuples.children C t x y
  rw [e] at sub
  unfold branch
  rw [same x sub.1,same y sub.2]

theorem table (C : Context D P) (S : Strings D) (w : M) :
    ∃ f, ∀ n a v c h, ans D f n a v c h ↔ rowOK D S w f n a v c h := by
  obtain ⟨f,hf,_⟩ := (omegaRecursion E C.H o C.ho (pageRule P) (params D S w)
    D.ops.zero.val (fun i hi _ r hr => ruleUnique C S w r ⟨i,hi⟩ hr)).2.1
  refine ⟨f,fun n a v c h => ?_⟩
  obtain ⟨y,hy,r,hr,step⟩ := hf.2 _ c.property
  have e : ans D f n a v c h ↔ (decode D y).answer n a v c h :=
    ⟨fun ⟨s,hs,g⟩ => (hf.1.1.2 _ c.property).unique hs hy ▸ g,fun g => ⟨_,hy,g⟩⟩
  rw [e]
  rcases step with ⟨empty,rfl⟩|⟨_,st⟩
  · constructor
    · exact fun h' => (C.Lw.empty _ h').elim
    · rintro ⟨_,t,x,y,he,_⟩
      have sm := Tuples.children C t x y
      rw [he] at sm
      exact (empty _ sm.1).elim
  · have gr := restrOn C.H hf.1 ((omegaOrder E C.H o C.ho).1 _ c.property) hr
    exact ((ruleIff C S w r y c gr).mp st _).trans
      ((pageAt C S w r n a v c h).trans (rowRestrict C S w f r n a v c h hr))

def sec (D : Machine E o) (S : Strings D) (w r : M) (n y c v : I) :=
  SyntaxOK D true (S.len v) c ∧
  (∀ b, (language D S).contains v b → (decode D w).dom b ∧ (decode D w).edge b n) ∧
  ∀ a, (decode D w).dom a → ((decode D w).edge a y ↔
    (decode D w).edge a n ∧ ans D r n a v c D.ops.zero)

def secF (P : Programs) (ω z g w r n y c v : α) : Form α :=
  Core.exist (lenF (u1 ω) (u1 g) (u1 v) v0 ⊓ sectionSyntax P true (u1 ω) (u1 z) v0 (u1 c)) ⊓
  Core.ball ω ((Core.bex (u1 ω) (readF (u2 g) (u2 v) v0 v1)).imp
    (domF P (u1 ω) (u1 z) (u1 w) v0 ⊓ edgeF P (u1 ω) (u1 z) (u1 w) v0 (u1 n))) ⊓
  Core.ball ω ((domF P (u1 ω) (u1 z) (u1 w) v0).imp
    ((edgeF P (u1 ω) (u1 z) (u1 w) v0 (u1 y)).iff
      (edgeF P (u1 ω) (u1 z) (u1 w) v0 (u1 n) ⊓
       answerF P (u1 ω) (u1 r) (u1 n) v0 (u1 v) (u1 c) (u1 z))))

theorem secIff (C : Context D P) (S : Strings D) (ρ : α → M)
    (ω z g w r n y c v : α) (N Y K V : I)
    (ho : ρ ω = o) (hz : ρ z = D.ops.zero.val) (hg : ρ g = S.graph)
    (hn : ρ n = N.val) (hy : ρ y = Y.val) (hc : ρ c = K.val) (hv : ρ v = V.val) :
    Core.satisfies E (secF P ω z g w r n y c v) ρ ↔ sec D S (ρ w) (ρ r) N Y K V := by
  simp only [secF,lenF,readF,sat_ex,sat_inf,sat_eval,seqSpec,Core.ball,sat_all,
    sat_iff,sat_imp,memClause,sat_bex,Option.elim,ho,hg,hv,lenIff C S,exists_eq_left,
    subAll (E := E) (o := o),subEx (E := E) (o := o),readIff S,and_assoc,sec]
  refine and_congr (syntaxSpec C true _ _ _ _ _ (S.len V) K ho hz rfl hc)
    (and_congr (forall_congr' fun b => imp_congr Iff.rfl (and_congr ?_ ?_))
      (forall_congr' fun a => imp_congr ?_ (iff_congr ?_ (and_congr ?_ ?_))))
  · exact smallIff C _ 0 _ _ _ _ _ b Z ho hz rfl hz
  · exact smallIff C _ 1 _ _ _ _ _ b N ho hz rfl hn
  · exact smallIff C _ 0 _ _ _ _ _ a Z ho hz rfl hz
  · exact smallIff C _ 1 _ _ _ _ _ a Y ho hz rfl hy
  · exact smallIff C _ 1 _ _ _ _ _ a N ho hz rfl hn
  · exact ansIff C _ _ _ _ _ _ _ _ N a V K Z ho hn rfl hv hc hz

def packedBit (D : Machine E o) (S : Strings D) (w r : M) (t n a c h v : I) :=
  (t = D.ops.num 12 ∧ ans D r n a v c h) ∨
  (t = D.ops.num 10 ∧ sec D S w r n a c v) ∨
  (t ≠ D.ops.num 12 ∧ t ≠ D.ops.num 10 ∧ E (address D t n a c h v).val w)

local notation "v5" => some (some (some (some (some none))))

def packF (P : Programs) (ω z g w r s : α) : Form α :=
  Core.bex ω (Core.bex (u1 ω) (Core.bex (u2 ω) (Core.bex (u3 ω)
    (Core.bex (u4 ω) (Core.bex (u5 ω)
    (addrF P (u6 ω) (u6 s) v5 v4 v3 v2 v1 v0 ⊓
      ((Core.numeral 12 v5 ⊓ answerF P (u6 ω) (u6 r) v4 v3 v0 v2 v1) ⊔
       (Core.numeral 10 v5 ⊓ secF P (u6 ω) (u6 z) (u6 g) (u6 w) (u6 r) v4 v3 v2 v0) ⊔
       ((Core.numeral 12 v5).not ⊓ (Core.numeral 10 v5).not ⊓ Core.mem (u6 s) (u6 w)))))))))

set_option maxHeartbeats 1000000 in
theorem packIff (C : Context D P) (S : Strings D) (ρ : α → M) (ω z g w r s : α)
    (ho : ρ ω = o) (hz : ρ z = D.ops.zero.val) (hg : ρ g = S.graph) :
    Core.satisfies E (packF P ω z g w r s) ρ ↔ ∃ t n a c h v,
      ρ s = (address D t n a c h v).val ∧ packedBit D S (ρ w) (ρ r) t n a c h v := by
  simp only [packF,sat_bex,sat_inf,sat_or,numSpec C,sat_not,memClause,Option.elim,ho,
    subEx (E := E) (o := o),Subtype.val_inj,or_assoc,and_assoc]
  refine exists_congr fun t => exists_congr fun n => exists_congr fun a =>
    exists_congr fun c => exists_congr fun h => exists_congr fun v => ?_
  have eq := addrIff C (fun i => i.elim v.val (fun j => j.elim h.val (fun k =>
    k.elim c.val (fun l => l.elim a.val (fun d => d.elim n.val (fun e => e.elim t.val ρ))))))
      (u6 ω) (u6 s) v5 v4 v3 v2 v1 v0 t n a c h v ho rfl rfl rfl rfl rfl rfl
  refine (and_congr eq Iff.rfl).trans (and_congr_right fun he => ?_)
  refine or_congr (and_congr_right' ?_) (or_congr (and_congr_right' ?_) ?_)
  · exact ansIff C _ _ _ _ _ _ _ _ n a v c h ho rfl rfl rfl rfl rfl
  · exact secIff C S _ _ _ _ _ _ _ _ _ _ n a c v ho hz hg rfl rfl rfl rfl
  · change ρ s = _ at he
    rw [he]

theorem packedExists (C : Context D P) (S : Strings D) (w r : M) :
    ∃ z, setIncl E z o ∧ ∀ t n a c h v,
      E (address D t n a c h v).val z ↔ packedBit D S w r t n a c h v := by
  let p : Form (Option (Fin 5)) := packF P (u1 0) (u1 1) (u1 2) (u1 3) (u1 4) v0
  let env := ![o,D.ops.zero.val,S.graph,w,r]
  obtain ⟨z,hz,_⟩ := exactSubset E C.H p env o
  refine ⟨z,fun x hx => ((hz x).mp hx).1,fun t n a c h v => ?_⟩
  let s := address D t n a c h v
  rw [hz,and_iff_right s.property]
  refine (packIff C S (fun i => i.elim s.val env) (u1 (0 : Fin 5)) (u1 1)
    (u1 2) (u1 3) (u1 4) v0 rfl rfl rfl).trans ?_
  constructor
  · rintro ⟨t',n',a',c',h',v',eq,b⟩
    change s.val = _ at eq
    simp only [s,Subtype.val_inj,address,pairEq C] at eq
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact b
  · exact fun b => ⟨_,_,_,_,_,_,rfl,b⟩

theorem enriched (C : Context D P) (S : Strings D) : Enriched D S := by
  intro w _
  obtain ⟨f,hf⟩ := table C S w
  obtain ⟨z,hz,bits⟩ := packedExists C S w f
  have keep (j : ℕ) (hj : j < 7) (a b k : I) :
      E (address D (D.ops.num j) a b k Z Z).val z ↔
      E (address D (D.ops.num j) a b k Z Z).val w := by
    have h1 : j ≠ 10 := by omega
    have h2 : j ≠ 12 := by omega
    simp [bits,packedBit,C.Lw.inject.eq_iff,h1,h2]
  have dom : (decode D z).dom = (decode D w).dom :=
    funext fun a => propext (keep 0 (by decide) a Z Z)
  have edge : (decode D z).edge = (decode D w).edge :=
    funext fun a => funext fun b => propext (keep 1 (by decide) a b Z)
  have pred : (decode D z).pred = (decode D w).pred :=
    funext fun a => propext (keep 3 (by decide) a Z Z)
  have answer : (decode D z).answer = ans D f := by
    funext n a v c h
    apply propext
    simp [decode,bits,packedBit,C.Lw.inject.eq_iff]
  refine ⟨z,hz,keep,?_,?_⟩
  · intro n a v c h
    unfold Diagram.clause
    rw [dom,edge,pred,answer]
    exact hf n a v c h
  · intro n y c v _ _
    rw [dom,edge,answer]
    have eq : (decode D z).sectionBit n y c v ↔ sec D S w f n y c v := by
      simp [decode,bits,packedBit,C.Lw.inject.eq_iff]
    rw [eq]
    unfold sec SyntaxOK
    rw [and_assoc]
    rfl

end Enrichment

theorem bridge : Expected.bridge.{u} :=
  bridgeOf (fun C S => Enrichment.enriched C S)

end PC2D1.FND06.InternalCertificateChecks
