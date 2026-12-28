import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C02_01
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Collapse
open private extSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut restrOn realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
namespace Hartogs
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

private theorem rp {E : M → M → Prop} (x y z : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.pair x y z) s ↔
    kuratowski E (s x) (s y) (s z) :=
  (graphFormulas E s x y z).1

private theorem ro (x : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.ordinal x) s ↔ isOrdSet E (s x) :=
  (ordinalRealize E s x).2.1

private theorem rwOrder (x r : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (strictWellOrder x r) s ↔
    wellOrdersSet E (s x) (s r) := by
  let _ := interpret E
  simp only [Core.strictWellOrder, Core.relationOn, Core.strictWellOrderOn, Core.wellFoundedOn,
    Core.graphRel, Core.relAt, Core.empty, Core.subset, Core.ball, Core.bex, univClause, existClause,
    Formula.realize_imp, Formula.realize_relabel, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_not, memReal, eqReal, rp, realEval, Function.comp_def, Option.elim,
    not_forall, Classical.not_not, wellOrdersSet, Recursion.minimalProperty, Omega.incl,
    and_assoc, or_assoc, and_imp]

private def isoForm (y r b f : α) : Form α :=
  functionGraph f y ⊓
  univ ((mem v0 (some b)).iff (exist (Core.eval (↑₂ f) v0 v1))) ⊓
  univ (univ (univ ((Core.eval (↑₃ f) v2 v0).imp
    ((Core.eval (↑₃ f) v1 v0).imp (Core.eq v2 v1))))) ⊓
  univ (univ (univ (univ ((Core.eval (↑₄ f) v3 v1).imp
    ((Core.eval (↑₄ f) v2 v0).imp ((Core.eval (↑₄ r) v3 v2).iff (mem v1 v0)))))))

private theorem ri (y r b f : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (isoForm y r b f) s ↔
    graphOn E (s f) (s y) ∧ isRange E (s f) (s b) ∧
    (∀ x t z, graphValue E (s f) x z → graphValue E (s f) t z → x = t) ∧
    ∀ x t a c, graphValue E (s f) x a → graphValue E (s f) t c →
      (graphValue E (s r) x t ↔ E a c) := by
  let _ := interpret E
  simp only [isoForm, Formula.realize_inf, univClause, existClause, Formula.realize_imp,
    Formula.realize_iff, memReal, eqReal, realEval, realGraph, Option.elim, isRange, and_assoc]

private def codeForm (p b : α) : Form α :=
  Core.ordinal b ⊓ exist (exist (Core.pair v1 v0 (↑₂ p) ⊓ strictWellOrder v1 v0 ⊓
    exist (isoForm v2 v1 (↑₃ b) v0)))

private def code (E : M → M → Prop) (p b : M) :=
  isOrdSet E b ∧ ∃ y r, kuratowski E y r p ∧ wellOrdersSet E y r ∧ ∃ f, setIso E y r b f

private theorem rcCode (p b : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (codeForm p b) s ↔ code E (s p) (s b) := by
  let _ := interpret E
  simp only [codeForm, Formula.realize_inf, ro, existClause, rp, rwOrder, ri, Option.elim,
    and_assoc, code]
  constructor
  · rintro ⟨o,y,r,h,wf,f,g,ran,j,l⟩
    exact ⟨o,y,r,h,wf,f,g,o.1,fun x z hx => (g.1.1 x).mpr ⟨z,hx⟩,g.1.2,ran,j,l⟩
  · rintro ⟨o,y,r,h,wf,f,g,_,_,_,ran,j,l⟩
    exact ⟨o,y,r,h,wf,f,g,ran,j,l⟩

private theorem collect (H : modelsZF E) (A : M) :
    ∃ h, ∀ B, E B h ↔ subsetOrderType E A B := by
  obtain ⟨P,hP⟩ := power H A
  obtain ⟨D,hD,_⟩ := existsProduct E H A A
  obtain ⟨Q,hQ⟩ := power H D
  obtain ⟨U,hU,_⟩ := existsProduct E H P Q
  let v : Fin 1 → M := fun _ => A
  obtain ⟨W,hW⟩ := cut H U (fun p => ∃ b, code E p b)
    (exist (codeForm v1 v0)) v (by
      intro p
      let _ := interpret E
      simp only [Core.satisfies,existClause,rcCode,Option.elim])
  let φ : Form (Option (Option (Fin 1))) := codeForm v1 v0
  have spec (p b : M) : instanceRel E φ v p b ↔ code E p b :=
    rcCode v1 v0 (fun i => i.elim b (fun j => j.elim p v))
  have single (p : M) (hp : E p W) : ∃! b, instanceRel E φ v p b := by
    obtain ⟨b,hb⟩ := ((hW p).mp hp).2
    refine ⟨b,(spec p b).mpr hb,?_⟩
    intro c hc
    obtain ⟨ob,y,r,k,w,f,i⟩ := hb
    obtain ⟨oc,z,t,l,_,g,j⟩ := (spec p c).mp hc
    obtain ⟨rfl,rfl⟩ := (pairEquality E H y r z t p p k l).mp rfl
    obtain ⟨_,_,_,_,uniq⟩ := ordinalOrderType E H y r w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
    exact (uniq c g oc j).1.trans (uniq b f ob i).1.symm
  obtain ⟨h,hh,_⟩ := exactImage E H φ v W single
  refine ⟨h,fun b => (hh b).trans ?_⟩
  constructor
  · rintro ⟨p,hp,c⟩
    obtain ⟨o,y,r,k,w,f,i⟩ := (spec p b).mp c
    obtain ⟨z,hz,t,_,l⟩ := (hU p).mp ((hW p).mp hp).1
    obtain ⟨rfl,rfl⟩ := (pairEquality E H y r z t p p k l).mp rfl
    exact ⟨o,y,r,f,(hP y).mp hz,w,i⟩
  · rintro ⟨o,y,r,f,sub,w,i⟩
    obtain ⟨p,k,_⟩ := pairExists E H y r
    have c : code E p b := ⟨o,y,r,k,w,f,i⟩
    refine ⟨p,(hW p).mpr ⟨(hU p).mpr ⟨y,(hP y).mpr sub,r,(hQ r).mpr ?_,k⟩,b,c⟩,
      (spec p b).mpr c⟩
    intro z hz
    obtain ⟨x,hx,t,ht,q⟩ := w.1 z hz
    exact (hD z).mpr ⟨x,sub x hx,t,sub t ht,q⟩

private theorem inverse (H : modelsZF E) {f B : M}
    (r : isRange E f B)
    (j : ∀ x y z, graphValue E f x z → graphValue E f y z → x = y) :
    ∃ g, graphOn E g B ∧ ∀ x y, graphValue E g x y ↔ graphValue E f y x := by
  let φ : Form (Option (Option (Fin 1))) := Core.eval (↑₂ 0) v0 v1
  let v : Fin 1 → M := fun _ => f
  have spec (x y : M) : instanceRel E φ v x y ↔ graphValue E f y x :=
    (graphFormulas E (fun i : Option (Option (Fin 1)) => i.elim y (fun t => t.elim x v)) (↑₂ 0) v0 v1).2.1
  have single (x : M) (hx : E x B) : ∃! y, instanceRel E φ v x y := by
    obtain ⟨y,hy⟩ := (r x).mp hx
    exact ⟨y,(spec x y).mpr hy,fun z hz => j z y x ((spec x z).mp hz) hy⟩
  obtain ⟨g,⟨hg,val⟩,_⟩ := exactGraph E H φ v B single
  exact ⟨g,hg,fun x y => (val x y).trans
    ⟨fun h => (spec x y).mp h.2,fun h => ⟨(r x).mpr ⟨y,h⟩,(spec x y).mpr h⟩⟩⟩

theorem characterize (H : modelsZF E) (A B : M) :
    subsetOrderType E A B ↔ isOrdSet E B ∧ injectsInto E B A := by
  constructor
  · rintro ⟨o,Y,r,f,sub,_,_,_,dom,fn,ran,j,_⟩
    obtain ⟨g,hg,h⟩ := inverse H ran j
    refine ⟨o,g,hg,fun x y k => sub y (dom y x ((h x y).mp k)),?_⟩
    intro x y z hx hy
    have a := (h x z).mp hx
    exact (fn z (dom z x a)).unique a ((h y z).mp hy)
  rintro ⟨o,f,hf,into,j⟩
  obtain ⟨Y,ran,_⟩ := existsRange E H f
  have sub : setIncl E Y A := by
    intro y hy
    obtain ⟨x,hx⟩ := (ran y).mp hy
    exact into x y hx
  obtain ⟨g,hg,inv⟩ := inverse H ran j
  have rg (a : M) : E a B ↔ ∃ x, graphValue E g x a := by
    simp only [inv, ← hf.1.1]
  have inj (x y a : M) (hx : graphValue E g x a) (hy : graphValue E g y a) : x = y :=
    (hf.1.2 a ((rg a).mpr ⟨x,hx⟩)).unique ((inv x a).mp hx) ((inv y a).mp hy)
  obtain ⟨D,hD,_⟩ := existsProduct E H Y Y
  let P := fun p => ∃ x y a b, kuratowski E x y p ∧ graphValue E g x a ∧
    graphValue E g y b ∧ E a b
  obtain ⟨r,hr⟩ := cut H D P (k := 1)
    (exist (exist (exist (exist (Core.pair v3 v2 (↑₄ v0) ⊓
      Core.eval (↑₄ (some 0)) v3 v1 ⊓ Core.eval (↑₄ (some 0)) v2 v0 ⊓ mem v1 v0)))))
    (fun _ => g) (by
      intro p
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,rp,realEval,memReal,
        Option.elim,P,and_assoc])
  have dom (x a : M) (h : graphValue E g x a) := (hg.1.1 x).mpr ⟨a,h⟩
  have rel (x y a b : M) (hx : graphValue E g x a) (hy : graphValue E g y b) :
      graphValue E r x y ↔ E a b := by
    constructor
    · rintro ⟨p,hp,k⟩
      obtain ⟨u,v,c,d,l,hu,hv,cd⟩ := ((hr p).mp hp).2
      obtain ⟨rfl,rfl⟩ := (pairEquality E H x y u v p p k l).mp rfl
      obtain rfl := (hg.1.2 x (dom x a hx)).unique hx hu
      obtain rfl := (hg.1.2 y (dom y b hy)).unique hy hv
      exact cd
    · intro ab
      obtain ⟨p,k,_⟩ := pairExists E H x y
      exact ⟨p,(hr p).mpr ⟨(hD p).mpr ⟨x,dom x a hx,y,dom y b hy,k⟩,
        x,y,a,b,k,hx,hy,ab⟩,k⟩
  refine ⟨o,Y,r,g,sub,⟨fun p hp => (hD p).mp ((hr p).mp hp).1,?_,?_,?_,?_⟩,
    hg,o.1,dom,hg.1.2,rg,inj,rel⟩
  · intro S hs ne
    obtain ⟨T,ht⟩ := cut H B (fun a => ∃ x, E x S ∧ graphValue E g x a)
      (k := 2) (exist (mem v0 (↑₂ 0) ⊓ Core.eval (↑₂ 1) v0 v1))
      (fun i => if i = 0 then S else g) (by
        intro a
        let _ := interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,memReal,realEval]
        exact Iff.rfl)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨a,ha,_⟩ := hg.1.2 x (hs x hx)
    obtain ⟨b,hb,m⟩ := o.2.1 T (fun t h => ((ht t).mp h).1)
      ⟨a,(ht a).mpr ⟨(rg a).mpr ⟨x,ha⟩,x,hx,ha⟩⟩
    obtain ⟨y,hy,gy⟩ := ((ht b).mp hb).2
    refine ⟨y,hy,?_⟩
    intro z hz lt
    obtain ⟨c,gz,_⟩ := hg.1.2 z (hs z hz)
    exact m c ((ht c).mpr ⟨(rg c).mpr ⟨z,gz⟩,z,hz,gz⟩) ((rel z y c b gz gy).mp lt)
  · intro x hx lt
    obtain ⟨a,h,_⟩ := hg.1.2 x hx
    exact noSelf H a ((rel x x a a h h).mp lt)
  · intro x hx y hy
    obtain ⟨a,u,_⟩ := hg.1.2 x hx
    obtain ⟨b,v,_⟩ := hg.1.2 y hy
    rw [rel x y a b u v,rel y x b a v u]
    exact (o.2.2.2.1 a ((rg a).mpr ⟨x,u⟩) b ((rg b).mpr ⟨y,v⟩)).imp_left
      (fun e : a = b => inj x y b (e ▸ u) v)
  · intro x hx y hy z hz xy yz
    obtain ⟨a,u,_⟩ := hg.1.2 x hx
    obtain ⟨b,v,_⟩ := hg.1.2 y hy
    obtain ⟨c,t,_⟩ := hg.1.2 z hz
    exact (rel x z a c u t).mpr (o.2.2.2.2 a ((rg a).mpr ⟨x,u⟩) b ((rg b).mpr ⟨y,v⟩)
      c ((rg c).mpr ⟨z,t⟩) ⟨(rel x y a b u v).mp xy,(rel y z b c v t).mp yz⟩)

theorem restrictInjection (H : modelsZF E) {A B C : M} (sub : setIncl E C B)
    (i : injectsInto E B A) : injectsInto E C A := by
  obtain ⟨f,g,m,j⟩ := i
  obtain ⟨r,hr,_⟩ := existsRestriction E H f C
  have val (x y : M) (h : graphValue E r x y) : graphValue E f x y := by
    obtain ⟨p,hp,k⟩ := h
    exact ⟨p,((hr p).mp hp).1,k⟩
  exact ⟨r,restrOn H g sub hr,fun x y h => m x y (val x y h),
    fun x y z h k => j x y z (val x z h) (val y z k)⟩

end Hartogs

theorem hartogs : Specs.JointFoundations.FND02.hartogs_type.{w} := by
  intro M _ E H A
  obtain ⟨h,types⟩ := Hartogs.collect H A
  have memH (b : M) := (types b).trans (Hartogs.characterize H A b)
  have ords (b : M) (hb : E b h) := ((memH b).mp hb).1
  have oh : isOrdSet E h := by
    refine ⟨?_,(ordinalFamily E H h ords).1⟩
    intro b hb c hc
    obtain ⟨o,i⟩ := (memH b).mp hb
    exact (memH c).mpr ⟨ordMember o hc,Hartogs.restrictInjection H (o.1 c hc) i⟩
  refine ⟨h,oh,fun i => noSelf H h ((memH h).mpr ⟨oh,i⟩),?_,memH,types,?_⟩
  · intro b ob ni
    rcases (ordinalComparison E H h b oh ob).1 with lt | eq | gt
    · exact Or.inl lt
    · exact Or.inr eq
    · exact (ni ((memH b).mp gt).2).elim
  · intro empty x
    constructor
    · intro hx
      obtain ⟨_,f,g,m,_⟩ := (memH x).mp hx
      apply extSet H
      intro t
      refine ⟨fun ht => ?_,fun ht => (empty t ht).elim⟩
      obtain ⟨y,hy,_⟩ := g.1.2 t ht
      exact (empty y (m t y hy)).elim
    · intro e
      subst x
      have bad (a b : M) (k : graphValue E A a b) : False := by
        obtain ⟨p,hp,_⟩ := k
        exact empty p hp
      have o : isOrdSet E A := ⟨fun a ha => (empty a ha).elim,
        (ordinalFamily E H A (fun a ha => (empty a ha).elim)).1⟩
      exact (memH A).mpr ⟨o,A,⟨⟨fun a => ⟨fun ha => (empty a ha).elim,
        fun ⟨b,k⟩ => (bad a b k).elim⟩,fun a ha => (empty a ha).elim⟩,
        fun p hp => (empty p hp).elim⟩,fun a b k => (bad a b k).elim,
        fun a _ b k => (bad a b k).elim⟩

end JointFoundations.FND02
