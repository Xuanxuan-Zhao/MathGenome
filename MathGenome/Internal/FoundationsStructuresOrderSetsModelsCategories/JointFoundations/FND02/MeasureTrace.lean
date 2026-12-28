import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureTrace
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RelativeInner
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Measures
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02.Core.Trace
open Absolute Canonical Constructible Truth Codes Codes.Grid
open private extSet power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private graphSpec ordSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {S : Set M}
  {α : Type} {κ U : M}
local notation "I" => sub E S

def Equinum (R : M → M → Prop) (a b : M) :=
  ∃ f, graphOn R f a ∧
    (∀ y, R y b ↔ ∃ x, R x a ∧ graphValue R f x y) ∧
    ∀ y, R y b → ∀ x, R x a → ∀ z, R z a →
      graphValue R f x y ∧ graphValue R f z y → x = z

theorem equi (v : α → M) (a b : α) :
    satisfies E (equipotent a b) v ↔ Equinum E (v a) (v b) := by
  simp only [equipotent,bijectionOn,ball,sat_all,sat_ex,sat_inf,sat_imp,sat_iff,
    sat_bex,memClause,sat_eval,graphSpec,sat_eq,Option.elim,Equinum,and_assoc]

theorem initial (a : M) :
    satisfies E (initialOrdinal ()) (fun _ => a) ↔
      isOrdSet E a ∧ ∀ x, E x a → ¬ Equinum E a x := by
  simp only [initialOrdinal,ball,sat_all,sat_inf,sat_imp,sat_not,memClause,
    ordSpec,equi,Option.elim]

theorem cardinal (a b : M) :
    measureCardinality E a b ↔ isOrdSet E b ∧ Equinum E a b ∧
      ∀ x, E x b → ¬ Equinum E a x := by
  simp [measureCardinality,cardinalOf,ball,sat_all,sat_inf,sat_imp,sat_not,memClause,
    ordSpec,equi,Option.elim,and_assoc]

theorem omega (a : M) :
    satisfies E (omegaSet ()) (fun _ => a) ↔ Omega.leastInductive E a :=
  omegaReal (fun _ => a) ()

omit [Nonempty M] in
theorem equiUp (d : Down E S) {a b : S} (h : Equinum I a b) :
    Equinum E a.val b.val := by
  obtain ⟨f,g,r,j⟩ := h
  refine ⟨f.val,(graphIff d f a).mp g,?_,?_⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨x,hx,v⟩ := (r ⟨y,d _ _ hy b.property⟩).mp hy
      exact ⟨x.val,hx,(valueIff d _ _ _).mp v⟩
    · rintro ⟨x,hx,v⟩
      exact (r ⟨y,(valueMem d (f := f) v).2⟩).mpr
        ⟨⟨x,d _ _ hx a.property⟩,hx,(valueIff d _ _ _).mpr v⟩
  · rintro y hy x hx z hz ⟨v,u⟩
    exact congrArg Subtype.val (j ⟨y,d _ _ hy b.property⟩ hy
      ⟨x,d _ _ hx a.property⟩ hx ⟨z,d _ _ hz a.property⟩ hz
      ⟨(valueIff d _ _ _).mpr v,(valueIff d _ _ _).mpr u⟩)

variable [Nonempty S]

theorem smallUp (H : modelsZF E) (d : Down E S) {k a : S}
    (ok : isOrdSet E k.val) (h : sizeBelow I a k) : sizeBelow E a.val k.val := by
  obtain ⟨b,hb,cb⟩ := h
  have e := equiUp d ((cardinal _ _).mp cb).2.1
  obtain ⟨p,hp,_⟩ := exactSubset E H (n := 1) (equipotent (some 0) none)
    (fun _ => a.val) k.val
  have cut (x) : E x p ↔ E x k.val ∧ Equinum E a.val x :=
    (hp x).trans (and_congr_right fun _ => equi _ _ _)
  obtain ⟨x,hx,min⟩ := ok.2.1 p (fun y hy => ((cut y).mp hy).1)
    ⟨b.val,(cut _).mpr ⟨hb,e⟩⟩
  obtain ⟨lt,eq⟩ := (cut x).mp hx
  exact ⟨x,lt,(cardinal _ _).mpr ⟨ordMember ok lt,eq,fun y hy u =>
    min y ((cut y).mpr ⟨ok.1 x lt y hy,u⟩) hy⟩⟩

theorem meetSet (H : modelsZF E) (a b : M) :
    ∃ c, ∀ x, E x c ↔ E x a ∧ E x b := by
  obtain ⟨c,h,_⟩ := exactSubset E H (n := 1) (mem none (some 0)) (fun _ => b) a
  exact ⟨c,fun x => (h x).trans (and_congr_right fun _ => memClause E _ _ _)⟩

-- Adjoining a set meeting every filter member preserves properness.
theorem decide (H : modelsZF E) (u : powerUltrafilter E κ U) {a : M}
    (ha : boolSubset E a κ) (pos : ∀ b, E b U → ∃ x, E x b ∧ E x a) : E a U := by
  obtain ⟨p,hp⟩ := power H κ
  let q : Form (Option (Fin 2)) := bex (some 0)
    (ball none ((mem none (some (some (some 1)))).imp (mem none (some (some none)))))
  obtain ⟨F,hF,_⟩ := exactSubset E H q ![U,a] p
  have spec (z) : E z F ↔ boolSubset E z κ ∧
      ∃ b, E b U ∧ ∀ x, E x b → E x a → E x z := by
    rw [hF,hp]
    simp only [q,sat_bex,ball,sat_all,sat_imp,memClause,Option.elim,boolSubset]
    rfl
  have subF : boolSubset E U F :=
    fun b hb => (spec b).mpr ⟨u.1.1.1 b hb,b,hb,fun _ h _ => h⟩
  have proper : properPowerFilter E κ F := by
    refine ⟨⟨fun b h => ((spec b).mp h).1,subF _ u.1.1.2.1,?_,?_⟩,?_⟩
    · intro b c hb hc bc
      obtain ⟨_,z,hz,h⟩ := (spec b).mp hb
      exact (spec c).mpr ⟨hc,z,hz,fun x hx h' => bc x (h x hx h')⟩
    · intro b c hb hc
      obtain ⟨sb,z,hz,h⟩ := (spec b).mp hb
      obtain ⟨_,w,hw,g⟩ := (spec c).mp hc
      obtain ⟨v,hv,r⟩ := u.1.1.2.2.2 z w hz hw
      obtain ⟨m,l⟩ := meetSet H b c
      refine ⟨m,(spec m).mpr ⟨fun x hx => sb x ((l x).mp hx).1,v,hv,?_⟩,l⟩
      intro x hx xa
      exact (l x).mpr ⟨h x ((r x).mp hx).1 xa,g x ((r x).mp hx).2 xa⟩
    · intro b hb
      obtain ⟨_,z,hz,h⟩ := (spec b).mp hb
      obtain ⟨x,hx,xa⟩ := pos z hz
      exact ⟨x,h x hx xa⟩
  rw [← u.2 F proper subF]
  exact (spec a).mpr ⟨ha,κ,u.1.1.2.1,fun _ _ h => h⟩

omit [Nonempty M] [Nonempty S] in
theorem subsetUp (d : Down E S) {a b : S} (h : boolSubset I a b) :
    boolSubset E a.val b.val :=
  fun x hx => h ⟨x,d _ _ hx a.property⟩ hx

theorem filterDown (Z : modelsZF I) (d : Down E S) {k t : S}
    (tr : ∀ a : S, I a t ↔ E a.val U) (u : nonprincipalUltrafilter E k.val U)
    (H : modelsZF E) : nonprincipalUltrafilter I k t := by
  have f := u.1.1.1
  have p : properPowerFilter I k t := by
    refine ⟨⟨fun a ha x hx => f.1 _ ((tr a).mp ha) x.val hx,(tr k).mpr f.2.1,
      fun a b ha hb ab => (tr b).mpr (f.2.2.1 _ _ ((tr a).mp ha)
        (subsetUp d hb) (subsetUp d ab)),?_⟩,?_⟩
    · intro a b ha hb
      obtain ⟨c,hc⟩ := meetSet Z a b
      obtain ⟨m,hm,l⟩ := f.2.2.2 _ _ ((tr a).mp ha) ((tr b).mp hb)
      refine ⟨c,(tr c).mpr ?_,hc⟩
      have eq : c.val = m := by
        apply extSet H
        intro x
        rw [l]
        exact ⟨fun h => (hc ⟨x,d _ _ h c.property⟩).mp h,
          fun h => (hc ⟨x,d _ _ h.1 a.property⟩).mpr h⟩
      rwa [eq]
    · intro a ha
      obtain ⟨x,hx⟩ := u.1.1.2 _ ((tr a).mp ha)
      exact ⟨⟨x,d _ _ hx a.property⟩,hx⟩
  refine ⟨⟨p,?_⟩,?_⟩
  · intro F hF inc
    apply extSet Z
    intro a
    refine ⟨fun ha => (tr a).mpr ?_,inc a⟩
    apply decide H u.1 (subsetUp d (hF.1.1 a ha))
    intro b hb
    by_contra bad
    obtain ⟨c,hc,_⟩ := exactSubset I Z (n := 1) (mem none (some 0)).not (fun _ => a) k
    have comp (x : S) : I x c ↔ I x k ∧ ¬ I x a := by
      simpa only [sat_not,memClause,Option.elim] using hc x
    have ct : I c t := by
      apply (tr c).mpr
      refine f.2.2.1 b _ hb (subsetUp d (a := c) (b := k) fun x hx =>
        ((comp x).mp hx).1) ?_
      intro x hx
      have xk := f.1 b hb x hx
      exact (comp ⟨x,d _ _ xk k.property⟩).mpr ⟨xk,fun h => bad ⟨x,hx,h⟩⟩
    obtain ⟨m,hm,l⟩ := hF.1.2.2.2 a c ha (inc c ct)
    obtain ⟨x,hx⟩ := hF.2 m hm
    exact ((comp x).mp ((l x).mp hx).2).2 ((l x).mp hx).1
  · intro x hx a ha h
    apply u.2 x.val hx a.val _ ((tr a).mp h)
    intro y
    constructor
    · intro hy
      exact congrArg Subtype.val ((ha ⟨y,d _ _ hy a.property⟩).mp hy)
    · rintro rfl
      exact (ha x).mpr rfl

theorem completeDown (H : modelsZF E) (Z : modelsZF I) (d : Down E S) {k t : S}
    (ok : isOrdSet E k.val) (tr : ∀ a : S, I a t ↔ E a.val U)
    (u : kappaComplete E k.val k.val U) : kappaComplete I k k t := by
  intro A hA sm
  have au : boolSubset E A.val U :=
    fun x hx => (tr ⟨x,d _ _ hx A.property⟩).mp (hA _ hx)
  obtain ⟨b,hb,l⟩ := u A.val au (smallUp H d ok sm)
  obtain ⟨c,hc,_⟩ := exactSubset I Z (n := 1)
    (ball (some 0) (mem (some none) none)) (fun _ => A) k
  have spec (x : S) : I x c ↔ I x k ∧ ∀ a, I a A → I x a := by
    simpa only [ball,sat_all,sat_imp,memClause,Option.elim] using hc x
  refine ⟨c,(tr c).mpr ?_,spec⟩
  have eq : c.val = b := by
    apply extSet H
    intro x
    rw [l]
    constructor
    · intro hx
      obtain ⟨xk,g⟩ := (spec ⟨x,d _ _ hx c.property⟩).mp hx
      exact ⟨xk,fun a ha => g ⟨a,d _ _ ha A.property⟩ ha⟩
    · rintro ⟨xk,g⟩
      exact (spec ⟨x,d _ _ xk k.property⟩).mpr ⟨xk,fun a ha => g a.val ha⟩
  rwa [eq]

theorem normalDown (H : modelsZF E) (Z : modelsZF I) (d : Down E S) {t : S}
    (tr : ∀ a : S, I a t ↔ E a.val U)
    (u : normalOnPositiveSets E U) (p : properPowerFilter E κ U) :
    normalOnPositiveSets I t := by
  intro A hA f hf reg
  have extReg (x y) (hx : E x A.val) (v : graphValue E f.val x y) : E y x :=
    reg ⟨x,d _ _ hx A.property⟩ ⟨y,(valueMem d (f := f) v).2⟩ hx
      ((valueIff d _ _ _).mpr v)
  obtain ⟨y,b,hb,l⟩ := u A.val ((tr A).mp hA) f.val ((graphIff d _ _).mp hf) extReg
  obtain ⟨x,hx⟩ := p.2 b hb
  let z : S := ⟨y,(valueMem d (f := f) ((l x).mp hx).2).2⟩
  obtain ⟨c,hc,_⟩ := exactSubset I Z (n := 2) (eval (some 0) none (some 1)) ![f,z] A
  have spec (i : S) : I i c ↔ I i A ∧ graphValue I f i z :=
    (hc i).trans (and_congr_right fun _ => sat_eval _ _ _ _)
  refine ⟨z,c,(tr c).mpr ?_,spec⟩
  have eq : c.val = b := by
    apply extSet H
    intro i
    rw [l]
    constructor
    · intro h
      obtain ⟨a,v⟩ := (spec ⟨i,d _ _ h c.property⟩).mp h
      exact ⟨a,(valueIff d _ _ _).mp v⟩
    · rintro ⟨a,v⟩
      exact (spec ⟨i,d _ _ a A.property⟩).mpr ⟨a,(valueIff d _ _ _).mpr v⟩
  rwa [eq]

theorem transfer (H : modelsZF E) (Z : modelsZF I) (d : Down E S) {k t o : S}
    (oi : Omega.leastInductive I o) (oe : Omega.leastInductive E o.val)
    (tr : ∀ a : S, I a t ↔ E a.val U)
    (u : normalMeasure E k.val U) : normalMeasure I k t := by
  obtain ⟨⟨init,w,hw,wk⟩,⟨p,c⟩,n⟩ := u
  obtain ⟨ok,min⟩ := (initial _).mp init
  have ow := (omega _).mp hw
  have eq : o.val = w := extSet H fun x => ⟨oe.2 w ow.1 x,ow.2 o.val oe.1 x⟩
  refine ⟨⟨(initial _).mpr ⟨(Absolute.ordIff H d k).mpr ok,
    fun a ha h => min a.val ha (equiUp d h)⟩,o,(omega _).mpr oi,?_⟩,
    ⟨filterDown Z d tr p H,completeDown H Z d ok tr c⟩,normalDown H Z d tr n p.1.1⟩
  change E o.val k.val
  rwa [eq]

end JointFoundations.FND02.Core.Trace

namespace JointFoundations.FND02
open Core Core.Absolute Core.Canonical Core.Truth Core.Omega Core.Constructible Codes

set_option maxHeartbeats 600000 in
theorem measureTrace : Specs.JointFoundations.FND02.measureTrace_type.{w} := by
  obtain ⟨P,_,_,R⟩ := relativeInner.{w}
  obtain ⟨q,Q⟩ := ordersExist.{w} P true
  refine ⟨P,q,classOrder true q,?_⟩
  intro M _ E H
  obtain ⟨machines,agreement,inner⟩ := R E H
  refine ⟨machines,?_⟩
  intro κ U h F K
  obtain ⟨_,Z,_,_,⟨a,ha,tr,same,_⟩,_⟩ := inner U
  have ok := ((Trace.initial _).mp h.1.1).1
  let k : K := ⟨κ,Z.2.1 κ ((Reflection.ordIff E κ).mpr ok)⟩
  let t : K := ⟨a,ha⟩
  have ZK : innerModel E ZF K :=
    ⟨Z.1,Z.2.1,fun σ hs => Z.2.2 σ (Set.mem_insert_of_mem _ hs)⟩
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨D,l,r,_⟩ := machines o ho
  have C : Context D P := ⟨H,ho,l,r⟩
  have L := hierarchyLaws C false true U
  refine ⟨Z,orderLaws C (Q C U),k,t,rfl,tr,?_⟩
  intro _ I
  obtain ⟨w,hi,hw,pw,⟨B,lb,rb,_,J,syn,_⟩,st⟩ := agreement K ZK
  have X : Context B P := ⟨H,hw,lb,rb⟩
  have Y : Context J P := ⟨ZK.2.2,hi,syn.1,syn.2.1⟩
  have memT (x : K) : I x t ↔ E x.val U :=
    (tr x.val).trans (and_iff_left x.property)
  have iffStage (i m : K) : level I P false true t i m ↔ F i.val m.val :=
    ((st.2.2.2 false true t i).2.2 m).trans (same _ _)
  refine ⟨Trace.transfer H Y.H Z.1 hi hw memT h,orderLaws Y (Q Y t),?_,iffStage,?_⟩
  · intro x
    obtain ⟨i,m,f,hx⟩ := x.property
    let j : K := ⟨i,L.2.2.1 i (L.2.1 i m f).1⟩
    obtain ⟨n,g,_⟩ := (st.2.2.2 false true t j).2.1 (L.2.1 i m f).1
    refine ⟨j,n,g,?_⟩
    change E x.val n.val
    rwa [← (L.1 i (L.2.1 i m f).1).unique f ((iffStage j n).mp g)]
  · intro i oi
    let j : K := ⟨i,L.2.2.1 i oi⟩
    have stages (p : K) (hp : E p.val j.val ∨ p = j) :
        ∃ m : K, level I P false true t p m ∧ F p.val m.val ∧
          (true = true → ∀ x, E x m.val → (E x U ↔ E x t.val)) := by
      have op : isOrdSet E p.val := hp.elim (ordMember oi) (fun e => e.symm ▸
        (show isOrdSet E j.val from oi))
      obtain ⟨m,f,_⟩ := (st.2.2.2 false true t p).2.1 op
      exact ⟨m,f,(iffStage p m).mp f,fun _ x hx =>
        (memT ⟨x,Z.1 _ _ hx m.property⟩).symm⟩
    obtain ⟨m,f,g,_⟩ := stages j (.inr rfl)
    obtain ⟨u,v,b⟩ := absolute Z.1 X Y syn pw (Q X U) (Q Y t) j stages j (.inr rfl)
    exact ⟨j,m,u,rfl,g,f,b,v⟩

end JointFoundations.FND02
