import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SetLos
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CodedLos
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClassLos
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Measures
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClassEmbedding
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe i u v w b
namespace JointFoundations.FND02
theorem ultraproducts : Specs.JointFoundations.FND02.ultraproducts_type.{i,u,v,w,b} :=
  ⟨@setLosTuple, codedLos⟩

namespace UP
open Core Core.ClassRec Core.Los
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private dcReal relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private atPair pairSpec rangeCode rangeSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04
variable {V : Type w} [Nonempty V] {E : V → V → Prop} {o I U : V}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local macro "definable" : tactic =>
  `(tactic| (repeat' first | apply DP.both | apply DP.iffD | apply DP.impD | apply DP.orD | apply DP.notD | apply exD | apply allD | apply onD | apply valD | apply memD | apply eqD | apply constD | apply atD | apply varD))

variable (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
include H

theorem minimal (a : V) (h : ∃ x, E x a) :
    ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a :=
  (foundationSemantics E).mp (H _ ((memZF _).mpr (by simp))) a h

def Bij (E : V → V → Prop) (a b : V) :=
  ∃ f, graphOn E f a ∧
    (∀ y, E y b ↔ ∃ x, E x a ∧ graphValue E f x y) ∧
    ∀ y, E y b → ∀ x, E x a → ∀ z, E z a →
      graphValue E f x y ∧ graphValue E f z y → x = z

omit H in
theorem bijReal {α : Type} (x y : α) (s : α → V) :
    @Formula.Realize L V (interpret E) α (Core.equipotent x y) s ↔ Bij E (s x) (s y) := by
  let _ := interpret E
  simp only [Core.equipotent, Core.bijectionOn, existClause, Core.ball, Core.bex,
    Formula.realize_inf, univClause, Formula.realize_imp, Formula.realize_iff,
    memReal, eqReal, realGraph, realEval, Option.elim, Bij, and_assoc]

omit H in
theorem cardReal (a b : V) :
    Core.measureCardinality E a b ↔ isOrdSet E b ∧ Bij E a b ∧ ∀ y, E y b → ¬ Bij E a y := by
  let _ := interpret E
  have h := (ordinalRealize E (fun i : Bool => if i then b else a) true).2.1
  simp only [Core.satisfies] at h
  simp only [Core.measureCardinality, Core.cardinalOf, Core.satisfies, Core.ball,
    Formula.realize_inf, univClause, Formula.realize_imp, Formula.realize_not,
    memReal, bijReal, Option.elim, h, and_assoc]
  simp

omit H in
theorem omegaReal (a : V) :
    Core.satisfies E (Core.omegaSet ()) (fun _ => a) ↔ Omega.leastInductive E a := by
  let _ := interpret E
  simp only [Core.satisfies, Core.omegaSet, Core.inductiveSet, Core.subset, Core.ball, Core.bex,
    Core.empty, Core.successor, univClause, existClause, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_not, Formula.realize_sup, Formula.realize_iff, memReal, eqReal, Option.elim,
    Omega.leastInductive, Omega.inductiveSet, Omega.incl, Omega.voidSet, Omega.nextSet]

theorem below {a b : V} (ho : isOrdSet E o) (hb : isOrdSet E b)
    (sub : setIncl E b o) (h : Bij E a b) :
    Core.sizeBelow E a o ∨ Core.measureCardinality E a o := by
  by_cases l : ∃ x, E x b ∧ Bij E a x
  · obtain ⟨c,hc,_⟩ := exactSubset E H (n := 1) (Core.equipotent (some 0) none) (fun _ => a) b
    have k (x : V) : E x c ↔ E x b ∧ Bij E a x :=
      (hc x).trans (and_congr_right' (bijReal _ _ _))
    obtain ⟨x,hx⟩ := l
    obtain ⟨y,hy,m⟩ := minimal H c ⟨x,(k x).mpr hx⟩
    obtain ⟨yb,by'⟩ := (k y).mp hy
    exact .inl ⟨y,sub y yb,(cardReal _ _).mpr ⟨ordMember hb yb,by',
      fun z hz e => m z hz ((k z).mpr ⟨hb.1 y yb z hz,e⟩)⟩⟩
  have cb := (cardReal (E := E) a b).mpr ⟨hb,h,fun y hy e => l ⟨y,hy,e⟩⟩
  rcases (ordinalComparison E H b o hb ho).2.2.2.1.mp sub with m | rfl
  · exact .inl ⟨b,m,cb⟩
  · exact .inr cb

omit H in
theorem code {P : V → V → Prop} (d : Binary E P) :
    ∃ k, ∃ p : Rel k, ∃ v : Fin k → V, ∀ x y, instanceRel E p v x y ↔ P x y := by
  obtain ⟨ι,fi,b,φ,h⟩ := d
  let e := Fintype.equivFin ι
  let r : Bool ⊕ ι → Option (Option (Fin (Fintype.card ι))) :=
    Sum.elim (fun j => if j then none else some none) (some ∘ some ∘ e)
  refine ⟨_,Formula.relabel r φ,b ∘ e.symm,fun x y => ?_⟩
  let _ := interpret E
  refine Iff.trans ?_ (h (fun j => if j then y else x))
  simp only [instanceRel,Core.satisfies,Formula.realize_relabel]
  apply Iff.of_eq
  apply congrArg (Formula.Realize _)
  funext j
  rcases j with ((_ | _) | _) <;> simp [r]

include ac in
theorem chooseOn (a : V) (P : V → V → Prop) (d : Binary E P)
    (h : ∀ x, E x a → ∃ y, P x y) :
    ∃ f, graphOn E f a ∧ ∀ x, E x a → P x (atG E f x) := by
  obtain ⟨k,p,v,s⟩ := code d
  obtain ⟨f,hf,l⟩ := JointFoundations.FND02.Los.chooseGraph H ac (I := a) p v
    (by simp only [s]; exact h)
  exact ⟨f,hf,fun x hx => (s _ _).mp (l x hx _ (readG hf hx))⟩

theorem collapseBound {a h : V} (ho : isOrdSet E o)
    (sub : ∀ x, E x a → E (atG E h x) o)
    (inj : ∀ x, E x a → ∀ y, E y a → atG E h x = atG E h y → x = y) :
    ∃ b, isOrdSet E b ∧ setIncl E b o ∧ Bij E a b := by
  let P := fun x y => E (atG E h x) (atG E h y)
  obtain ⟨k,p,v,s⟩ := code (E := E) (P := P) (by unfold Binary P; definable)
  obtain ⟨r,_,hr⟩ := relationOf H a a P p v s
  have wf : Recursion.minimalProperty E a r := by
    intro c ca ne
    obtain ⟨d,hd⟩ := sep H o (fun i => ∃ x, E x c ∧ atG E h x = i)
      (by unfold Unary; definable)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨i,hi,l⟩ := minimal H d ⟨_,(hd _).mpr ⟨sub x (ca x hx),x,hx,rfl⟩⟩
    obtain ⟨_,y,hy,rfl⟩ := (hd i).mp hi
    exact ⟨y,hy,fun z hz e => l _ ((hr z y).mp e).2.2
      ((hd _).mpr ⟨sub z (ca z hz),z,hz,rfl⟩)⟩
  have ext : Collapse.extensional (fun x => E x a) (graphValue E r) := by
    intro x hx y hy e
    rcases ho.2.2.2.1 _ (sub x hx) _ (sub y hy) with t | t | t
    · exact inj x hx y hy t
    · exact False.elim (ho.2.2.1 _ (sub x hx)
        ((hr x x).mp ((e x hx).mpr ((hr x y).mpr ⟨hx,hy,t⟩))).2.2)
    · exact False.elim (ho.2.2.1 _ (sub y hy)
        ((hr y y).mp ((e y hy).mp ((hr y x).mpr ⟨hy,hx,t⟩))).2.2)
  obtain ⟨b,f,⟨hf,tr,dom,_,ran,one,_⟩,eqn,_⟩ := mostowski E H a r wf ext
  have ob : isOrdSet E b := by
    apply ordOfTransitiveMembers H tr
    intro z hz y hy c hc
    obtain ⟨x,fx⟩ := (ran z).mp hz
    obtain ⟨t,ht,rt,ft⟩ := (eqn x z fx y).mp hy
    obtain ⟨u,hu,ru,fu⟩ := (eqn t y ft c).mp hc
    have hx := dom _ _ fx
    exact (eqn _ _ fx c).mpr ⟨u,hu,(hr u x).mpr ⟨hu,hx,
      ho.2.2.2.2 _ (sub u hu) _ (sub t ht) _ (sub x hx)
        ⟨((hr _ _).mp ru).2.2,((hr _ _).mp rt).2.2⟩⟩,fu⟩
  have le : ∀ i, E i o → ∀ x, E x a → atG E h x = i → setIncl E (atG E f x) i := by
    refine internalInduction H o (fun i => ∀ x, E x a → atG E h x = i → setIncl E (atG E f x) i) (by unfold Unary setIncl; definable) ?_
    intro i hi ih x hx he z hz
    obtain ⟨t,ht,rt,ft⟩ := (eqn _ _ (readG hf hx) z).mp hz
    have m : E (atG E h t) i := he ▸ (show P t x from ((hr _ _).mp rt).2.2)
    have os := ordMember ho (sub t ht)
    have lt := ih _ m (sub t ht) t ht rfl
    rw [readEq hf ft] at lt
    have oz := ordMember ob ((ran z).mpr ⟨t,ft⟩)
    rcases (ordinalComparison E H _ _ oz os).2.2.2.1.mp lt with e | e
    · exact (ordMember ho hi).1 _ m _ e
    · exact e ▸ m
  refine ⟨b,ob,?_,f,hf,?_,fun y _ x _ z _ h' => one _ _ _ h'.1 h'.2⟩
  · intro z hz
    obtain ⟨x,fx⟩ := (ran z).mp hz
    have hx := dom _ _ fx
    have l := le _ (sub x hx) x hx rfl
    rw [readEq hf fx] at l
    rcases (ordinalComparison E H _ _ (ordMember ob hz) (ordMember ho (sub x hx))).2.2.2.1.mp l with e | e
    · exact ho.1 _ (sub x hx) _ e
    · exact e.symm ▸ sub x hx
  · intro y
    exact (ran y).trans ⟨fun ⟨x,e⟩ => ⟨x,dom _ _ e,e⟩,fun ⟨x,_,e⟩ => ⟨x,e⟩⟩

variable (u : Core.powerUltrafilter E I U)
include ac u in
theorem commonIndex (cc : Core.countablyComplete E I U) (ho : Omega.leastInductive E o)
    (P : V → V → Prop) (d : Binary E P)
    (tot : ∀ n, E n o → ∃ a, P n a ∧ E a U) :
    ∃ i, E i I ∧ ∀ n, E n o → ∃ a, P n a ∧ E i a := by
  obtain ⟨g,hg,l⟩ := chooseOn H ac o (fun n a => P n a ∧ E a U)
    (d.both (memD (varD true) (constD U))) tot
  obtain ⟨a,ha,_⟩ := existsRange E H g
  obtain ⟨h,_,s⟩ := chooseOn H ac a (fun x n => graphValue E g n x)
    (by unfold Binary; definable) (fun x hx => (ha x).mp hx)
  have sub (x) (hx : E x a) := (hg.1.1 _).mpr ⟨x,s x hx⟩
  have inj (x) (hx : E x a) (y) (hy : E y a) (e : atG E h x = atG E h y) : x = y :=
    (hg.1.2 _ (sub y hy)).unique (e ▸ s x hx) (s y hy)
  have oo := omegaOrder E H o ho
  have ord := ordOfTransitiveMembers H (a := o) oo.1 (fun x hx => (oo.2 x hx).1)
  obtain ⟨b,ob,sub',bij⟩ := collapseBound H ord sub inj
  have au : Core.boolSubset E a U := by
    intro x hx
    have t := (l _ (sub x hx)).2
    rwa [readEq hg (s x hx)] at t
  obtain ⟨c,hc,w⟩ := cc a au ⟨o,(omegaReal _).mpr ho,below H ord ob sub' bij⟩
  obtain ⟨i,hi⟩ := u.1.2 c hc
  exact ⟨i,((w i).mp hi).1,fun n hn =>
    ⟨_,(l n hn).1,((w i).mp hi).2 _ ((ha _).mpr ⟨n,readG hg hn⟩)⟩⟩

omit H in
theorem relD {α : Type} {k} (p : Rel k) (v : Fin k → V) (x y : α) :
    DP E fun a => instanceRel E p v (a x) (a y) := by
  refine ⟨Fin k,inferInstance,v,atPair p Sum.inr (.inl x) (.inl y),fun a => ?_⟩
  exact pairSpec _ _ _ _ _

def NoPath (E T : V → V → Prop) :=
  ∀ o, Omega.leastInductive E o → ∀ g, graphOn E g o →
    ¬ ∀ n, E n o → ∃ m, E m o ∧ Omega.nextSet E n m ∧
      ∃ x y, graphValue E g n x ∧ graphValue E g m y ∧ T y x

include ac u in
theorem noPath (cc : Core.countablyComplete E I U) {R T : V → V → Prop}
    {s : Rel 2} {v : Fin 2 → V} (l : Scott.laws E I U R (instanceRel E s v) T) :
    NoPath E T := by
  intro o ho g hg path
  let P := fun n f => ∃ x, graphValue E g n x ∧ instanceRel E s v f x
  have pd : Binary E P := by
    unfold Binary P
    apply exD
    apply DP.both
    · definable
    exact relD s v (some true) none
  obtain ⟨f,hf,h⟩ := chooseOn H ac o P pd (by
    intro n hn
    obtain ⟨_,_,_,x,y,hx,_,t⟩ := path n hn
    obtain ⟨_,a,_,ha,_⟩ := (l.2.2.2.1 y x).mp t
    exact ⟨a,x,hx,ha⟩)
  let Q := fun n a => ∃ m, E m o ∧ Omega.nextSet E n m ∧
    ∀ i, E i a ↔ E i I ∧ Scott.belongs E (atG E f m) (atG E f n) i
  have qd : Binary E Q := by
    unfold Binary Q Omega.nextSet Scott.belongs
    definable
  obtain ⟨i,hi,k⟩ := commonIndex H ac u cc ho Q qd (by
    intro n hn
    obtain ⟨m,hm,nm,x,y,gx,gy,t⟩ := path n hn
    obtain ⟨z,gz,hz⟩ := h n hn
    obtain ⟨w,gw,hw⟩ := h m hm
    rw [(hg.1.2 n hn).unique gx gz,(hg.1.2 m hm).unique gy gw] at t
    obtain ⟨a,ha,eq⟩ := ((l.2.2.2.2.1 _ _ _ _ hw hz).2).mp t
    exact ⟨a,⟨m,hm,nm,eq⟩,ha⟩)
  have graphs (n) (hn : E n o) : graphOn E (atG E f n) I := by
    obtain ⟨x,_,sx⟩ := h n hn
    exact ((l.1 _ _).mp sx).1
  obtain ⟨b,hb⟩ := tabSpec H o (fun n => atG E (atG E f n) i)
    (by unfold MapDef; definable)
  obtain ⟨c,hc,_⟩ := existsRange E H (tab E o (fun n => atG E (atG E f n) i))
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨y,hy,miny⟩ := minimal H c ⟨_,(hc _).mpr ⟨z,readG b hz⟩⟩
  obtain ⟨n,ny⟩ := (hc y).mp hy
  have hn := (b.1.1 n).mpr ⟨_,ny⟩
  obtain ⟨a,⟨m,hm,_,eq⟩,ia⟩ := k n hn
  obtain ⟨_,x,t,hx,ht,e⟩ := (eq i).mp ia
  have yt := (readEq b ny).symm.trans ((hb n hn).trans (readEq (graphs n hn) ht))
  rw [yt] at miny
  apply miny x e
  apply (hc x).mpr
  have ex := (hb m hm).trans (readEq (graphs m hm) hx)
  exact ⟨m,ex ▸ readG b hm⟩

include ac in
theorem wf {d : Dom 2} {t : Rel 2} {v : Fin 2 → V}
    (np : NoPath E (instanceRel E t v)) : wellFoundedSets E d t v := by
  intro a _ ne
  by_contra bad
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨x,hx⟩ := ne
  obtain ⟨k,p,w,s⟩ := code (E := E) (P := fun x y => instanceRel E t v y x)
    (relD t v true false)
  obtain ⟨r,hr,l⟩ := relationOf H a a _ p w s
  obtain ⟨g,hg,_,steps⟩ := dcReal.mp (acImpliesDC E H ac) o ho a r
    ⟨⟨x,hx⟩,hr,by
      intro z hz
      by_contra b
      exact bad ⟨z,hz,fun y hy e => b ⟨y,hy,(l _ _).mpr ⟨hz,hy,e.2⟩⟩⟩⟩ x hx
  apply np o ho g hg
  intro n hn
  obtain ⟨m,hm,nm,z,_,y,_,gz,gy,rzy⟩ := steps n hn
  exact ⟨m,hm,nm,z,y,gz,gy,((l _ _).mp rzy).2.2⟩

theorem ordinals {M : Set V} {j : V → M} (e : Core.classEmbedding E M j)
    (a : V) (ha : isOrdSet E a) :
    isOrdSet E (j a).val ∧ (E a (j a).val ∨ a = (j a).val) ∧ a ∈ M := by
  haveI : Nonempty M := Nonempty.map j inferInstance
  have ord (x : V) (hx : isOrdSet E x) : isOrdSet E (j x).val := by
    let p := boundedOrdinal (0 : Fin 1)
    have hp : Core.satisfies E p (fun _ => x) :=
      (ordinalBoundedTest E H (fun _ => x) (0 : Fin 1)).mp
        ((ordinalRealize E (fun _ => x) (0 : Fin 1)).2.1.mpr hx)
    have ht := (ordinalRealize (fun y z : M => E y.val z.val) (j ∘ (fun _ => x))
      (0 : Fin 1)).2.2.mp ((e.2.2 p (fun _ => x)).mp hp)
    apply ordOfTransitiveMembers H
    · intro y hy z hz
      have my := e.1 hy (j x).property
      exact ht.1 ⟨y,my⟩ hy ⟨z,e.1 hz my⟩ hz
    · intro y hy z hz t htz
      have my := e.1 hy (j x).property
      have mz := e.1 hz my
      exact ht.2 ⟨y,my⟩ hy ⟨z,mz⟩ hz ⟨t,e.1 htz mz⟩ htz
  have step (x : V) (ox : isOrdSet E x)
      (ih : ∀ y, E y x → setIncl E y (j y).val) : setIncl E x (j x).val := by
    intro y hy
    have oy := ordMember ox hy
    have m := (classMap_mem (e.2.2 _) y x).mp hy
    rcases (ordinalComparison E H _ _ oy (ord y oy)).2.2.2.1.mp (ih y hy) with l | l
    · exact (ord x ox).1 _ m _ l
    · exact l.symm ▸ m
  obtain ⟨g,hg,h⟩ := e.2.1 a
  have gg : graphOn E g a := (realGraph _ _ _).mp hg
  have val (x) (hx : E x a) : atG E g x = (j x).val :=
    readEq gg ((realEval _ _ _ _).mp (h x hx))
  have ha' := internalInduction H a (fun x => setIncl E x (atG E g x))
    (by unfold Unary setIncl; definable) (by
      intro x hx ih
      rw [val x hx]
      apply step x (ordMember ha hx)
      intro y hy
      have ya := ha.1 x hx y hy
      rw [← val y ya]
      exact ih y hy ya)
  have l := step a ha (fun y hy => by rw [← val y hy]; exact ha' y hy)
  have m := (ordinalComparison E H _ _ ha (ord a ha)).2.2.2.1.mp l
  exact ⟨ord a ha,m,m.elim (fun h' => e.1 h' (j a).property)
    (fun h' => h'.symm ▸ (j a).property)⟩


-- Recover the index set as the largest member of the filter.
def embeddingCode (s q : Rel 2) : Rel 1 :=
  Core.bex (some (some 0)) (Core.ball (some (some (some 0))) (Core.subset v0 v1) ⊓
    Core.exist (Core.functionGraph v0 v1 ⊓ Core.ball v1 (Core.eval v1 v0 v3) ⊓
      Core.exist (atPair s (Scott.params v2 (some (some (some (some (some 0)))))) v1 v0 ⊓
        atPair q (Scott.params v2 (some (some (some (some (some 0)))))) v0 v4)))

omit H [Nonempty V] in
theorem paramsComp {α : Type} (a b : α) (v : α → V) :
    v ∘ Scott.params a b = Scott.params (v a) (v b) := by
  funext i
  simp only [Function.comp_apply,Scott.params]
  split <;> rfl

def ConstantImage (E : V → V → Prop) (I : V) (S F : V → V → Prop) (x y : V) :=
  ∃ f A, graphOn E f I ∧ (∀ i, E i I → graphValue E f i x) ∧ S f A ∧ F A y

include u in
theorem embeddingReal (s q : Rel 2) (x y : V) :
    instanceRel E (embeddingCode s q) (fun _ => U) y x ↔
      ConstantImage E I (instanceRel E s (Scott.params I U))
        (instanceRel E q (Scott.params I U)) x y := by
  let _ := interpret E
  simp only [instanceRel,Core.satisfies,embeddingCode,Core.bex,Core.ball,Core.subset,
    univClause,existClause,Formula.realize_inf,Formula.realize_imp,memReal,realGraph,
    realEval,pairSpec,paramsComp,Option.elim,and_assoc]
  constructor
  · rintro ⟨a,ha,m,f,g,c,A,h,k⟩
    have e := extSet H (a := a) (b := I) fun z =>
      ⟨u.1.1.1 a ha z,m I u.1.1.2.1 z⟩
    subst a
    exact ⟨f,A,g,c,h,k⟩
  · rintro ⟨f,A,g,c,h,k⟩
    exact ⟨I,u.1.1.2.1,u.1.1.1,f,g,c,A,h,k⟩

theorem restriction {M : Set V} {j : V → M} {J : Rel 1}
    (d : Core.definesClassMap E M j J (fun _ => U)) (a : V) :
    Core.setRestrictionAt E M j a := by
  let P := fun x y => instanceRel E J (fun _ => U) y x
  have l (x y) : P x y ↔ (j x).val = y := d x y
  obtain ⟨g,hg,eq⟩ := makeGraph H a P (relD J (fun _ => U) true false)
    (fun x _ => ⟨_,(l _ _).mpr rfl,fun y hy => ((l _ _).mp hy).symm⟩)
  exact ⟨g,(realGraph _ _ _).mpr hg,fun x hx =>
    (realEval _ _ _ _).mpr ((eq _ _).mpr ⟨hx,(l _ _).mpr rfl⟩)⟩

omit H in
theorem isoTruth {A B : Type w} (R : A → A → Prop) (T : B → B → Prop)
    (f : A → B) (bij : Function.Bijective f) (pres : ∀ x y, R x y ↔ T (f x) (f y))
    {n} (p : TupleForm n) (a : Fin n → A) :
    truth R p a ↔ truth T p (f ∘ a) := by
  let _ := Core.interpret R
  let _ := Core.interpret T
  let e : L.Equiv A B := {
    toEquiv := Equiv.ofBijective f bij
    map_fun' := fun g => nomatch g
    map_rel' := fun r x => (pres (x (Fin.cast r.down.symm 0)) (x (Fin.cast r.down.symm 1))).symm }
  exact (StrongHomClass.realize_formula e p (v := a)).symm

end UP
open Core Core.ClassRec UP
open private rangeCode rangeSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04

set_option maxHeartbeats 1000000 in
theorem ultrapowers : Specs.JointFoundations.FND02.ultrapowers_type.{w} := by
  obtain ⟨r,s,t,sc⟩ := scottRepresentatives.{w}
  obtain ⟨B,q,collapse⟩ := classMostowski.{w} (rangeCode s) t
  refine ⟨classLos,r,s,t,rangeCode s,B,q,embeddingCode s q,?_⟩
  intro V _ E Z I U u
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have ac := Z _ ((memZFC _).mpr (.inl rfl))
  let v := Scott.params I U
  let S := instanceRel E s v
  let T := instanceRel E t v
  let D := point E (rangeCode s) v
  let F := instanceRel E q v
  let M : Set V := point E B v
  let A := {x : V // ∃ f, S f x}
  obtain ⟨hr,l'⟩ := sc E H
  have l := l' I U u
  have d (x) : D x ↔ ∃ f, S f x := rangeSpec s v x
  have los := classLos E Z I U u _ _ _ l
  have sl : setLikeRel E (rangeCode s) t v := by
    intro x hx
    obtain ⟨g,hg⟩ := (d x).mp hx
    obtain ⟨b,hb⟩ := l.2.2.2.2.2 _ _ hg
    refine ⟨b,fun y => (hb y).trans ⟨fun h => ⟨?_,h⟩,And.right⟩⟩
    obtain ⟨f,_,hf,_⟩ := (l.2.2.2.1 _ _).mp h
    exact (d _).mpr ⟨_,hf⟩
  have ext : Collapse.extensional D T := by
    intro x hx y hy e
    exact congrArg Subtype.val (los.2 ⟨x,(d _).mp hx⟩ ⟨y,(d _).mp hy⟩
      (fun z => e z.val ((d _).mpr z.property)))
  refine ⟨hr,l,d,sl,ext,fun cc => ?_⟩
  have np := noPath H ac u cc l
  have well := wf H ac (d := rangeCode s) np
  obtain ⟨iso,eqn,_⟩ := collapse E H v sl well ext
  refine ⟨np,well,iso,eqn,?_⟩
  obtain ⟨tr,dom,tot,ran,inj,pres⟩ := iso
  have total (x : A) : ∃ y : M, F x.val y.val := by
    obtain ⟨y,h,_⟩ := tot x.val ((d _).mpr x.property)
    exact ⟨⟨y,(ran _).mpr ⟨_,h⟩⟩,h⟩
  choose c hc using total
  have bij : Function.Bijective c := by
    constructor
    · intro x y e
      apply Subtype.ext
      exact inj _ _ _ (hc x) (by rw [e]; exact hc y)
    · intro y
      obtain ⟨x,hx⟩ := (ran _).mp y.property
      let z : A := ⟨x,(d _).mp (dom x _ hx)⟩
      exact ⟨z,Subtype.ext ((tot _ (dom x _ hx)).unique (hc z) hx)⟩
  have const (x : V) : ∃ f, graphOn E f I ∧ ∀ i, E i I → graphValue E f i x := by
    obtain ⟨g,h⟩ := Core.Los.tabSpec H I (fun _ => x) (Core.Los.constD x)
    refine ⟨_,g,fun i hi => ?_⟩
    have t := Core.Los.readG g hi
    rw [h i hi] at t
    exact t
  choose f hf using const
  have reps (x : V) : ∃ z : A, S (f x) z.val := by
    obtain ⟨z,hz,_⟩ := l.2.1 _ (hf x).1
    exact ⟨⟨z,_,hz⟩,hz⟩
  choose a ha using reps
  let j := c ∘ a
  have image (x) : ConstantImage E I S F x (j x).val :=
    ⟨_,_,(hf x).1,(hf x).2,ha x,hc (a x)⟩
  have defj : Core.definesClassMap E M j (embeddingCode s q) (fun _ => U) := by
    intro x y
    refine (embeddingReal H u s q x y).trans ⟨?_,fun e => e ▸ image x⟩
    rintro ⟨g,z,hg,k,hz,h⟩
    have eq : g = f x := Core.Los.graphExt H hg (hf x).1 fun i hi =>
      (Core.Los.readEq hg (k i hi)).trans (Core.Los.readEq (hf x).1 ((hf x).2 i hi)).symm
    subst g
    have za : z = (a x).val := (l.2.1 _ (hf x).1).unique hz (ha x)
    subst z
    exact (tot _ (dom _ _ h)).unique (hc (a x)) h
  have emb : Core.classEmbedding E M j := by
    refine ⟨fun _ _ m h => tr _ h _ m,UP.restriction H defj,?_⟩
    intro n p b
    have eq := isoTruth (fun x y : A => T x.val y.val) (fun x y : M => E x.val y.val)
      c bij (fun x y => pres _ _ _ _ (hc x) (hc y)) p (a ∘ b)
    have test := los.1 p (f ∘ b) (a ∘ b) (fun _ => b) (fun i => ha (b i))
      (fun i hi k => (hf (b k)).2 i hi)
    refine Iff.trans ?_ eq
    refine Iff.trans ?_ test.symm
    constructor
    · intro h
      exact ⟨I,u.1.1.2.1,fun _ => ⟨fun hi => ⟨hi,h⟩,And.left⟩⟩
    · rintro ⟨z,hz,k⟩
      obtain ⟨i,hi⟩ := u.1.2 _ hz
      exact ((k i).mp hi).2
  exact ⟨j,emb,defj,image,ordinals H emb⟩

end JointFoundations.FND02
