import Mathlib.Tactic.MkIffOfInductiveProp
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FiniteStageTransfer
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ImageRankCut
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ParentFragment
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvaluation
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Relativize
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ChangeBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Mostowski
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteStageTransfer
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ImageRankCut
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ParentFragment
open JointFoundations.FND02 JointFoundations.FND02.Core FirstOrder.Language
universe u
namespace PC2D1.FND06.InternalEvaluation
open InternalIteration

namespace Syntax
structure World where
  carrier : Type u
  ne : Nonempty carrier
  rel : carrier → carrier → Prop

attribute [local instance] World.ne

variable {α : Type}
def Express (P : ∀ W : World.{u}, (α → W.carrier) → Prop) :=
  ∃ p : Form α, ∀ W s, Core.satisfies W.rel p s ↔ P W s

variable {P Q : ∀ W : World.{u}, (α → W.carrier) → Prop}

theorem both (h : Express P) (k : Express Q) : Express (fun W s => P W s ∧ Q W s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p ⊓ q,fun W s => ?_⟩
  let _ := Core.interpret W.rel
  exact Formula.realize_inf.trans (and_congr (hp W s) (hq W s))

theorem either (h : Express P) (k : Express Q) : Express (fun W s => P W s ∨ Q W s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p ⊔ q,fun W s => ?_⟩
  let _ := Core.interpret W.rel
  exact Formula.realize_sup.trans (or_congr (hp W s) (hq W s))

theorem implies (h : Express P) (k : Express Q) : Express (fun W s => P W s → Q W s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p.imp q,fun W s => ?_⟩
  let _ := Core.interpret W.rel
  exact Formula.realize_imp.trans (imp_congr (hp W s) (hq W s))

theorem equiv (h : Express P) (k : Express Q) : Express (fun W s => P W s ↔ Q W s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p.iff q,fun W s => ?_⟩
  let _ := Core.interpret W.rel
  exact Formula.realize_iff.trans (iff_congr (hp W s) (hq W s))

theorem neg (h : Express P) : Express (fun W s => ¬ P W s) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.not,fun W s => ?_⟩
  let _ := Core.interpret W.rel
  exact Formula.realize_not.trans (not_congr (hp W s))

variable {R : ∀ W : World.{u}, (α → W.carrier) → W.carrier → Prop}

theorem allQ (h : Express (fun W (s : Option α → W.carrier) => R W (s ∘ some) (s none))) :
    Express (fun W s => ∀ x, R W s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Core.univ p,fun W s => ?_⟩
  let _ := Core.interpret W.rel
  exact (univClause s p).trans (forall_congr' fun x => hp W (fun j => j.elim x s))

theorem someQ (h : Express (fun W (s : Option α → W.carrier) => R W (s ∘ some) (s none))) :
    Express (fun W s => ∃ x, R W s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Core.exist p,fun W s => ?_⟩
  let _ := Core.interpret W.rel
  exact (existClause s p).trans (exists_congr fun x => hp W (fun j => j.elim x s))

theorem member (x y : α) : Express.{u} (fun W s => W.rel (s x) (s y)) :=
  ⟨Core.mem x y,fun _ _ => Iff.rfl⟩

theorem equal (x y : α) : Express.{u} (fun _ s => s x = s y) :=
  ⟨Core.eq x y,fun _ _ => Iff.rfl⟩

theorem ordered (x : α) : Express.{u} (fun W s => isOrdSet W.rel (s x)) :=
  ⟨Core.ordinal x,fun W s => (ordinalRealize W.rel s x).2.1⟩

theorem pairing (x y z : α) : Express.{u} (fun W s => kuratowski W.rel (s x) (s y) (s z)) :=
  ⟨Core.pair x y z,fun W s => (graphFormulas W.rel s x y z).1⟩

theorem value (x y z : α) : Express.{u} (fun W s => graphValue W.rel (s x) (s y) (s z)) :=
  ⟨Core.eval x y z,fun W s => (graphFormulas W.rel s x y z).2.1⟩

theorem graph (x y : α) : Express.{u} (fun W s => graphOn W.rel (s x) (s y)) :=
  ⟨Core.functionGraph x y,fun W s => (graphFormulas W.rel s x y x).2.2.1⟩

set_option maxHeartbeats 1200000
theorem ZeroForm (x : α) : Express.{u} (fun W s =>
    Zero W.rel (s x)) := by
  unfold InternalIteration.Zero
  repeat' first
    | apply member | apply neg | apply allQ

theorem NextForm (x y : α) : Express.{u} (fun W s =>
    Next W.rel (s x) (s y)) := by
  unfold Next
  repeat' first
    | apply member | apply equal | apply either | apply equiv | apply allQ

theorem LeForm (x y : α) : Express.{u} (fun W s =>
    Le W.rel (s x) (s y)) := by
  unfold Le
  repeat' first
    | apply member | apply equal | apply either

theorem PairForm (p x y z : α) : Express.{u} (fun W s =>
    Pair W.rel (s p) (s x) (s y) (s z)) := by
  unfold Pair
  repeat' first
    | apply pairing | apply value | apply both | apply someQ

theorem MaximumForm (x y z : α) : Express.{u} (fun W s =>
    PreExtender.Maximum W.rel (s x) (s y) (s z)) := by
  unfold PreExtender.Maximum
  repeat' first
    | apply member | apply equal | apply both | apply either

theorem PairBeforeForm (x y a b : α) : Express.{u} (fun W s =>
    PreExtender.PairBefore W.rel (s x) (s y) (s a) (s b)) := by
  unfold PreExtender.PairBefore
  repeat' first
    | apply MaximumForm
    | apply member
    | apply equal
    | apply both
    | apply either
    | apply someQ

theorem CodingForm (p a : α) : Express.{u} (fun W s =>
    Coding W.rel (s p) (s a)) := by
  unfold Coding ExistsUnique
  repeat' first
    | apply PairBeforeForm
    | apply PairForm
    | apply member
    | apply equal
    | apply ordered
    | apply both
    | apply implies
    | apply equiv
    | apply allQ
    | apply someQ

theorem setInclForm (x y : α) : Express.{u} (fun W s =>
    setIncl W.rel (s x) (s y)) := by
  unfold setIncl
  repeat' first
    | apply member | apply implies | apply allQ

theorem AtomEqForm (p k g f a h b : α) : Express.{u} (fun W s =>
    Atom W.rel (s p) (s k) (s g) Eq (s f) (s a) (s h) (s b)) := by
  unfold Atom Binary
  repeat' first
    | apply PairForm
    | apply member
    | apply equal
    | apply value
    | apply both
    | apply implies
    | apply equiv
    | apply allQ
    | apply someQ

theorem AtomMemForm (p k g f a h b : α) : Express.{u} (fun W s =>
    Atom W.rel (s p) (s k) (s g) W.rel (s f) (s a) (s h) (s b)) := by
  unfold Atom Binary
  repeat' first
    | apply PairForm
    | apply member
    | apply value
    | apply both
    | apply implies
    | apply equiv
    | apply allQ
    | apply someQ

theorem PadForm (t i : α) : Express.{u} (fun W s =>
    Pad W.rel (s t) (s i)) := by
  unfold Pad
  repeat' first
    | apply ZeroForm | apply value | apply both | apply someQ

theorem ActiveForm (t i b k r g : α) : Express.{u} (fun W s =>
    Active W.rel (s t) (s i) (s b) (s k) (s r) (s g)) := by
  unfold Active
  repeat' first
    | apply pairing | apply value | apply both | apply someQ

theorem ParentForm (t i b : α) : Express.{u} (fun W s =>
    Parent W.rel (s t) (s i) (s b)) := by
  unfold Parent
  repeat' first
    | apply ActiveForm
    | apply PadForm
    | apply equal
    | apply both
    | apply either
    | apply someQ

theorem NodeForm (o t j : α) : Express.{u} (fun W s =>
    Node W.rel (s o) (s t) (s j)) := by
  unfold Node
  repeat' first
    | apply NextForm
    | apply ZeroForm
    | apply member
    | apply value
    | apply both
    | apply either
    | apply someQ

theorem LinkForm (t b j : α) : Express.{u} (fun W s =>
    Link W.rel (s t) (s b) (s j)) := by
  unfold Link
  repeat' first
    | apply ParentForm | apply NextForm | apply both | apply someQ

theorem AncestorForm (o t i j : α) : Express.{u} (fun W s =>
    Ancestor W.rel (s o) (s t) (s i) (s j)) := by
  unfold Ancestor
  repeat' first
    | apply LinkForm
    | apply NodeForm
    | apply LeForm
    | apply member
    | apply both
    | apply implies
    | apply allQ

theorem BoundForm (v : α) : Express.{u} (fun W s =>
    Bound W.rel (s v)) := by
  unfold Bound
  repeat' first
    | apply setInclForm
    | apply NextForm
    | apply ZeroForm
    | apply member
    | apply ordered
    | apply value
    | apply graph
    | apply both
    | apply neg
    | apply implies
    | apply equiv
    | apply allQ
    | apply someQ

theorem RepForm (P k r f a : α) : Express.{u} (fun W s =>
    Rep W.rel (s P) (s k) (s r) (s f) (s a)) := by
  unfold Rep
  repeat' first
    | apply member | apply graph | apply both

theorem NameForm (C f a x : α) : Express.{u} (fun W s =>
    Name W.rel (s C) (s f) (s a) (s x)) := by
  unfold Name
  repeat' first
    | apply PairForm

theorem CollapseForm (P k r g C : α) : Express.{u} (fun W s =>
    Collapse W.rel (s P) (s k) (s r) (s g) (s C)) := by
  unfold Collapse
  repeat' first
    | apply NameForm
    | apply RepForm
    | apply AtomMemForm
    | apply AtomEqForm
    | apply CodingForm
    | apply member
    | apply equal
    | apply pairing
    | apply graph
    | apply both
    | apply implies
    | apply equiv
    | apply allQ
    | apply someQ

theorem StepForm (t v D i T C : α) : Express.{u} (fun W s =>
    Step W.rel (s t) (s v) (s D) (s i) (s T) (s C)) := by
  unfold Step
  repeat' first
    | apply CollapseForm
    | apply NameForm
    | apply ActiveForm
    | apply PadForm
    | apply LeForm
    | apply ZeroForm
    | apply member
    | apply value
    | apply both
    | apply either
    | apply equiv
    | apply allQ
    | apply someQ

theorem CalculationForm (t j v D U : α) : Express.{u} (fun W s =>
    Calculation W.rel (s t) (s j) (s v) (s D) (s U)) := by
  unfold Calculation
  repeat' first
    | apply StepForm
    | apply BoundForm
    | apply NextForm
    | apply ZeroForm
    | apply member
    | apply value
    | apply graph
    | apply both
    | apply implies
    | apply allQ
    | apply someQ

theorem DomainForm (o t j x : α) : Express.{u} (fun W s =>
    Domain W.rel (s o) (s t) (s j) (s x)) := by
  unfold Domain
  repeat' first
    | apply CalculationForm
    | apply NodeForm
    | apply member
    | apply value
    | apply both
    | apply someQ

theorem QuotientNameForm (o t i f a x : α) : Express.{u} (fun W s =>
    QuotientName W.rel (s o) (s t) (s i) (s f) (s a) (s x)) := by
  unfold QuotientName
  repeat' first
    | apply CalculationForm
    | apply NameForm
    | apply NodeForm
    | apply NextForm
    | apply value
    | apply both
    | apply someQ

theorem EdgeForm (o t b n x y : α) : Express.{u} (fun W s =>
    Edge W.rel (s o) (s t) (s b) (s n) (s x) (s y)) := by
  unfold Edge
  repeat' first
    | apply QuotientNameForm
    | apply ActiveForm
    | apply PadForm
    | apply NextForm
    | apply member
    | apply equal
    | apply value
    | apply graph
    | apply both
    | apply either
    | apply implies
    | apply allQ
    | apply someQ

theorem MapForm (o t i j x y : α) : Express.{u} (fun W s =>
    Map W.rel (s o) (s t) (s i) (s j) (s x) (s y)) := by
  unfold Map
  repeat' first
    | apply EdgeForm
    | apply DomainForm
    | apply AncestorForm
    | apply LinkForm
    | apply member
    | apply value
    | apply graph
    | apply both
    | apply implies
    | apply equiv
    | apply allQ
    | apply someQ

theorem QueryForm (o t h z y : α) : Express.{u} (fun W s =>
    Query W.rel (s o) (s t) (s h) (s z) (s y)) := by
  unfold Query
  repeat' first
    | apply MapForm
    | apply QuotientNameForm
    | apply DomainForm
    | apply LeForm
    | apply NextForm
    | apply ZeroForm
    | apply member
    | apply pairing
    | apply both
    | apply either
    | apply someQ

end Syntax

theorem uniformFormulas :
    ∃ (d : TupleForm 4) (q m : TupleForm 6),
      ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), Uniform E d q m := by
  obtain ⟨d,hd⟩ := Syntax.DomainForm.{u} (0 : Fin 4) 1 2 3
  obtain ⟨q,hq⟩ := Syntax.QuotientNameForm.{u} (0 : Fin 6) 1 2 3 4 5
  obtain ⟨m,hm⟩ := Syntax.MapForm.{u} (0 : Fin 6) 1 2 3 4 5
  refine ⟨d,q,m,?_⟩
  intro M ne E
  let W : Syntax.World := ⟨M,ne,E⟩
  exact ⟨fun o t i x => hd W ![o,t,i,x], fun o t i f a x => hq W ![o,t,i,f,a,x],
    fun o t i j x y => hm W ![o,t,i,j,x,y]⟩

open Reflection
open private cut voidEq nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

variable {M : Type u} [Nonempty M] {E : M → M → Prop} (Z : modelsZF E)
  {o t s h : M}

theorem queryDef (E : M → M → Prop) (o t h : M) : Def₂ E (Query E o t h) := by
  intro α x y
  obtain ⟨p,hp⟩ := Syntax.QueryForm.{u} (0 : Fin 5) 1 2 3 4
  exact ⟨Fin 5,inferInstance,p,![.inr o,.inr t,.inr h,.inl x,.inl y],
    fun v => hp ⟨M,inferInstance,E⟩ _⟩

include Z

theorem partialTable {R : M → M → Prop} (d : Def₂ E R)
    (unique : ∀ z x y, R z x → R z y → x = y) (A : M) :
    ∃ B F, graphOn E F B ∧ ∀ z y, graphValue E F z y ↔ E z A ∧ R z y := by
  have e : D E (fun v : Unit → M => ∃ y, R (v ()) y) :=
    D.ex (R := fun v y => R (v ()) y) (d (some ()) none)
  obtain ⟨_,p,v,hp⟩ := one (P := fun x => ∃ y, R x y) e
  obtain ⟨B,hB⟩ := cut Z A _ p v hp
  obtain ⟨F,g,hF⟩ := ExtenderTruth.Codes.restriction Z @d B (by
    intro z hz
    obtain ⟨y,hy⟩ := ((hB z).mp hz).2
    exact ⟨y,hy,fun w hw => unique z w y hw hy⟩)
  refine ⟨B,F,g,fun z y => (hF z y).trans ?_⟩
  exact ⟨fun h => ⟨((hB z).mp h.1).1,h.2⟩,
    fun h => ⟨(hB z).mpr ⟨h.1,y,h.2⟩,h.2⟩⟩

private theorem coords {x y a b z : M} (p : kuratowski E x y z) (q : kuratowski E a b z) :
    x = a ∧ y = b := (pairEquality E Z _ _ _ _ _ _ p q).mp rfl

theorem queryUnique (ev : Evaluated E o t h) (z x y : M)
    (hx : Query E o t h z x) (hy : Query E o t h z y) : x = y := by
  obtain ⟨a,b,c,u,ha,hb,hc,hx⟩ := hx
  obtain ⟨a',b',c',v,ha',hb',hc',hy⟩ := hy
  obtain rfl := voidEq Z ha ha'
  obtain rfl := nextEq Z hb hb'
  obtain rfl := nextEq Z hc hc'
  have ab : a ≠ b := fun e => ha a (e ▸ ((hb a).mpr (.inr rfl)) : E a a)
  have ac : a ≠ c := by
    intro e
    subst c
    exact ha b ((hc b).mpr (.inr rfl))
  have bc : b ≠ c := by
    intro e
    subst c
    exact noSelf Z b ((hc b).mpr (.inr rfl))
  rcases hx with ⟨p,hx⟩|⟨p,hx⟩|⟨p,hx⟩ <;>
    rcases hy with ⟨q,hy⟩|⟨q,hy⟩|⟨q,hy⟩ <;>
    obtain ⟨e,rfl⟩ := coords Z p q
  · obtain ⟨_,_,r,_⟩ := hx
    obtain ⟨_,_,s,_⟩ := hy
    exact (coords Z r s).2
  · exact (ab e).elim
  · exact (ac e).elim
  · exact (ab e.symm).elim
  · obtain ⟨i,f,d,l,ih,r,m,n⟩ := hx
    obtain ⟨j,g,w,k,_,s,m',n'⟩ := hy
    obtain ⟨rfl,rfl⟩ := coords Z r s
    obtain ⟨rfl,rfl⟩ := coords Z m m'
    exact ev.functional i ih f d x y n n'
  · exact (bc e).elim
  · exact (ac e.symm).elim
  · exact (bc e.symm).elim
  · obtain ⟨i,j,d,l,jh,r,m,n⟩ := hx
    obtain ⟨i',j',w,k,_,s,m',n'⟩ := hy
    obtain ⟨rfl,rfl⟩ := coords Z r s
    obtain ⟨rfl,rfl⟩ := coords Z m m'
    obtain ⟨_,F,_,_,first,_,inside,_⟩ := n.2
    exact (ev.total i j jh n.1 d (inside _ _ first)).unique n n'

theorem tables (ev : Evaluated E o t h) : Table E o t h :=
  partialTable Z (queryDef E o t h) (queryUnique Z ev)

omit Z [Nonempty M] in
theorem Same.symm (a : Same E t s h) : Same E s t h :=
  fun i hi x => (a i hi x).symm

section
variable (ωo : Omega.leastInductive E o) (hh : E h o)
include ωo hh

theorem belowIncl {j : M} (jh : Le E j h) : setIncl E j h := by
  rcases jh with jh|rfl
  · exact ((omegaOrder E Z o ωo).2 _ hh).1 _ jh
  exact fun _ hj => hj

theorem leChain {i j : M} (ij : Le E i j) (jh : Le E j h) : Le E i h := by
  rcases ij with ij|rfl
  · exact .inl (belowIncl Z ωo hh jh i ij)
  exact jh

theorem succBelow {i j : M} (ih : E i h) (n : Next E i j) : Le E j h := by
  obtain ⟨l,_,il,hl⟩ := ((omegaOrder E Z o ωo).2 i
    ((omegaOrder E Z o ωo).1 _ hh i ih)).2.2.2.2
  rw [nextEq Z n il]
  exact ((hl h hh).mp ih).symm

variable (a : Same E t s h)
include a

theorem nodeSame {j : M} (jh : Le E j h) : Node E o t j ↔ Node E o s j := by
  apply and_congr_right'
  apply or_congr_right'
  intro _
  apply exists_congr
  intro i
  exact exists_congr fun x => and_congr_right fun n =>
    a i (belowIncl Z ωo hh jh i ((n i).mpr (.inr rfl))) x

theorem linkSame {j : M} (jh : Le E j h) (b : M) : Link E t b j ↔ Link E s b j := by
  apply exists_congr
  intro i
  apply and_congr_right
  intro n
  have hi := belowIncl Z ωo hh jh i ((n i).mpr (.inr rfl))
  simp only [Parent,Pad,Active,a i hi]

theorem calculationSame {j : M} (jh : Le E j h) (v D U : M) :
    Calculation E t j v D U ↔ Calculation E s j v D U := by
  unfold Calculation
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' ?_)))
  refine forall_congr' fun i => imp_congr_right fun ij => ?_
  simp only [Step,Pad,Active,a i (belowIncl Z ωo hh jh i ij)]

theorem domainSame {j : M} (jh : Le E j h) (x : M) :
    Domain E o t j x ↔ Domain E o s j x := by
  simp only [Domain,nodeSame Z ωo hh a jh,calculationSame Z ωo hh a jh]

theorem nameSame {i : M} (ih : E i h) (f b x : M) :
    QuotientName E o t i f b x ↔ QuotientName E o s i f b x := by
  refine exists_congr fun j => exists_congr fun v => exists_congr fun D =>
    exists_congr fun U => exists_congr fun C => and_congr_right fun n => ?_
  have jh := succBelow Z ωo hh ih n
  rw [nodeSame Z ωo hh a jh,calculationSame Z ωo hh a jh]

theorem edgeSame {j : M} (jh : Le E j h) (b x y : M) :
    Edge E o t b j x y ↔ Edge E o s b j x y := by
  refine exists_congr fun i => and_congr_right fun n => ?_
  have hi := belowIncl Z ωo hh jh i ((n i).mpr (.inr rfl))
  simp only [Pad,Active,a i hi,nameSame Z ωo hh a hi]

theorem ancestorSame {j : M} (jh : Le E j h) (i : M) :
    Ancestor E o t i j ↔ Ancestor E o s i j := by
  by_cases ij : Le E i j
  · unfold Ancestor
    rw [nodeSame Z ωo hh a jh,nodeSame Z ωo hh a (leChain Z ωo hh ij jh)]
    refine and_congr_right' (and_congr_right' (and_congr_right' ?_))
    refine forall_congr' fun A => imp_congr_right fun _ => imp_congr ?_ Iff.rfl
    refine forall_congr' fun b => forall_congr' fun n => imp_congr_right fun _ =>
      imp_congr_right fun nj => ?_
    rw [linkSame Z ωo hh a (leChain Z ωo hh nj jh)]
  simp only [Ancestor,ij,false_and,and_false]

theorem mapTransfer {j : M} (jh : Le E j h) {i x y : M} (m : Map E o t i j x y) :
    Map E o s i j x y := by
  obtain ⟨ij,d,F,hd,g,hx,hy,dom,edges⟩ := m
  have bound {n z} (nz : graphValue E F n z) : Le E n h :=
    leChain Z ωo hh ((hd n).mp ((g.1.1 n).mpr ⟨z,nz⟩)).2.2.2.1 jh
  refine ⟨(ancestorSame Z ωo hh a jh i).mp ij,d,F,?_,g,hx,hy,?_,?_⟩
  · intro n
    rw [hd,← ancestorSame Z ωo hh a jh n]
    exact and_congr_left fun nj => ancestorSame Z ωo hh a (leChain Z ωo hh nj.2.2.1 jh) i
  · exact fun n z nz => (domainSame Z ωo hh a (bound nz) z).mp (dom n z nz)
  · intro b n z w link bz nw
    exact (edgeSame Z ωo hh a (bound nw) b z w).mp
      (edges b n z w ((linkSame Z ωo hh a (bound nw) b).mpr link) bz nw)

theorem mapSame {j : M} (jh : Le E j h) (i x y : M) :
    Map E o t i j x y ↔ Map E o s i j x y :=
  ⟨mapTransfer Z ωo hh a jh,mapTransfer Z ωo hh a.symm jh⟩

theorem stable : Stable E o t s h :=
  ⟨fun _ jh => ⟨domainSame Z ωo hh a jh,calculationSame Z ωo hh a jh,
    fun i _ => ⟨ancestorSame Z ωo hh a jh i,mapSame Z ωo hh a jh i⟩⟩,
    fun _ ih => nameSame Z ωo hh a ih⟩
end

theorem evaluatedTransfer (ωo : Omega.leastInductive E o) (a : Same E t s h)
    (ev : Evaluated E o t h) : Evaluated E o s h := by
  have hh := ev.prefixOK.1
  have c := calculationSame Z ωo hh a (Or.inr rfl)
  have dom := @domainSame M _ E Z o t s h ωo hh a
  have nm := @nameSame M _ E Z o t s h ωo hh a
  have mp := @mapSame M _ E Z o t s h ωo hh a
  have an := @ancestorSame M _ E Z o t s h ωo hh a
  constructor
  · refine ⟨hh,fun i ih => ?_⟩
    simp only [← a i ih]
    exact ev.prefixOK.2 i ih
  · intro A
    obtain ⟨v,D,U,hcalc,⟨Av,cov⟩,larger⟩ := ev.bounds A
    refine ⟨v,D,U,(c _ _ _).mp hcalc,⟨Av,fun j T jh hj x hx dx =>
      cov j T jh hj x hx ((@dom j jh x).mpr dx)⟩,?_⟩
    intro w bw sub
    obtain ⟨F,G,hw⟩ := larger w bw sub
    exact ⟨F,G,(c _ _ _).mp hw⟩
  · exact fun v D U w F G cv cw => ev.overlap v D U w F G ((c _ _ _).mpr cv) ((c _ _ _).mpr cw)
  · exact fun v D U cv j T jh ht x hx => (@dom j jh x).mp
      (ev.restrictCut v D U ((c _ _ _).mpr cv) j T jh ht x hx)
  · exact fun v D U cv j T jh ht x =>
      (ev.exactCut v D U ((c _ _ _).mpr cv) j T jh ht x).trans
        (and_congr_right' (@dom j jh x))
  · exact fun v D U cv i C ih hc f b x nx => (@nm i ih f b x).mp
      (ev.restrictName v D U ((c _ _ _).mpr cv) i C ih hc f b x nx)
  · exact fun i ih f b x y nx ny =>
      ev.functional i ih f b x y ((@nm i ih f b x).mpr nx) ((@nm i ih f b y).mpr ny)
  · exact fun j jh x dx y hy => (@dom j jh y).mp (ev.trans j jh x ((@dom j jh x).mpr dx) y hy)
  · intro j jh x y
    rw [← @mp j jh,← @dom j jh,ev.identity j jh]
  · intro i j jh ij x hx
    have ij' := (@an j jh i).mpr ij
    have ih := leChain Z ωo hh ij'.2.2.1 jh
    simp only [← @mp j jh]
    exact ev.total i j jh ij' x ((@dom i ih x).mpr hx)
  · intro i j l lh ij jl x y
    have jh := leChain Z ωo hh jl.2.2.1 lh
    simp only [← @mp l lh,← @mp j jh]
    exact ev.compose i j l lh ((@an j jh i).mpr ij) ((@an l lh j).mpr jl) x y

theorem endExtension (ωo : Omega.leastInductive E o) (hh : E h o) (a : Same E t s h) :
    Stable E o t s h ∧ (Evaluated E o t h ↔ Evaluated E o s h) :=
  ⟨stable Z ωo hh a,evaluatedTransfer Z ωo a,evaluatedTransfer Z ωo a.symm⟩

open private successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

theorem higherLimit {a : M} (ha : isOrdSet E a) :
    ∃ b, isOrdSet E b ∧ E a b ∧ ∀ i, E i b → ∃ j, E j b ∧ E i j := by
  have grows : Reflection.Bound E (fun x y => isOrdSet E x → E x y) := by
    refine ⟨fun x y => (D.ord E x).imp (D.mem E x y),?_,
      fun x y z _ hz yz r hx => hz.1 y yz x (r hx)⟩
    intro x
    by_cases hx : isOrdSet E x
    · obtain ⟨b,hb,h⟩ := bigger Z hx
      exact ⟨b,hb,fun _ => h⟩
    exact ⟨a,ha,fun h => (hx h).elim⟩
  obtain ⟨A,aa,ord,more⟩ := iterateBound Z grows ha
  obtain ⟨b,hb,ob,_⟩ := (ordinalFamily E Z A ord).2
  have incl (x) (hx : E x A) : E x b := by
    obtain ⟨y,hy,r⟩ := more x hx
    exact (hb x).mpr ⟨y,hy,r (ord x hx)⟩
  refine ⟨b,ob,incl a aa,fun i hi => ?_⟩
  obtain ⟨j,hj,ij⟩ := (hb i).mp hi
  exact ⟨j,incl j hj,ij⟩

/-- Restrict the ambient cumulative hierarchy at a sufficiently high limit.
The rank characterization proves the recursion used in Calculation. -/
theorem rankBound (A : M) : ∃ v, InternalIteration.Bound E v ∧ E A v ∧ transSet E v := by
  obtain ⟨r,q,hh⟩ := cumulativeHierarchy.{u}
  have H := hh E Z Fin.elim0
  obtain ⟨a,ha⟩ := (H.1.1 A).exists
  obtain ⟨b,ob,ab,lim⟩ := higherLimit Z (H.1.2 A a ha).1
  obtain ⟨d,od,bd⟩ := successorOrd Z ob
  obtain ⟨v,hv⟩ := (H.2.2.1 b ob).exists
  obtain ⟨F,g,law⟩ := (exactGraph E Z q Fin.elim0 d
    (fun i hi => H.2.2.1 i (ordMember od hi))).exists
  have level := H.2.2.2.1
  refine ⟨v,⟨b,d,F,ob,fun z => z a ab,lim,bd,g,
    (law _ _).mpr ⟨(bd b).mpr (.inr rfl),hv⟩,?_⟩,
    ((level b v hv).2.2.2.2.2 A a ha).mpr ab,(level b v hv).1⟩
  intro i u iu x
  obtain ⟨hi,hu⟩ := (law i u).mp iu
  have oi := ordMember od hi
  obtain ⟨z,hz⟩ := (H.1.1 x).exists
  obtain ⟨oz,_,_,bound⟩ := H.1.2 x z hz
  rw [(level i u hu).2.2.2.2.2 x z hz]
  constructor
  · intro zi
    obtain ⟨w,hw⟩ := (H.2.2.1 z oz).exists
    refine ⟨z,w,zi,(law z w).mpr ⟨od.1 i hi z zi,hw⟩,fun y yx => ?_⟩
    obtain ⟨l,hl⟩ := (H.1.1 y).exists
    exact ((level z w hw).2.2.2.2.2 y l hl).mpr
      ((bound z oz).mp (fun _ => id) y yx l hl)
  · rintro ⟨j,w,ji,jw,xw⟩
    have oj := ordMember oi ji
    have sub : setIncl E z j := (bound j oj).mpr fun y yx l hl =>
      ((level j w ((law j w).mp jw).2).2.2.2.2.2 y l hl).mp (xw y yx)
    rcases (ordinalComparison E Z z j oz oj).2.2.2.1.mp sub with zj|rfl
    · exact oi.1 j ji z zj
    exact ji

open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private closeZero extendGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

omit Z [Nonempty M] in
theorem graphUnique {F d i x y : M} (g : graphOn E F d) (a : graphValue E F i x)
    (b : graphValue E F i y) : x = y :=
  (g.1.2 i ((g.1.1 i).mpr ⟨x,a⟩)).unique a b

theorem appendGraph {F d l : M} (g : graphOn E F d) (n : Next E d l) (x : M) :
    ∃ G, graphOn E G l ∧ graphValue E G d x ∧
      ∀ i, E i d → ∀ y, graphValue E G i y ↔ graphValue E F i y := by
  obtain ⟨G,app,hg⟩ := extendGraph Z g n x
  obtain ⟨p,hp⟩ := (pairExists E Z d x).exists
  refine ⟨G,hg,⟨p,(app p).mpr (.inr hp),hp⟩,?_⟩
  intro i hi y
  have up : ∀ w, graphValue E F i w → graphValue E G i w := by
    rintro w ⟨q,hq,k⟩
    exact ⟨q,(app q).mpr (.inl hq),k⟩
  obtain ⟨w,hw⟩ := (g.1.1 i).mp hi
  exact ⟨fun hy => graphUnique hg (up w hw) hy ▸ hw,up y⟩

omit Z [Nonempty M] in
theorem emptyGraph {z : M} (hz : InternalIteration.Zero E z) : graphOn E z z := by
  refine ⟨⟨fun x => ⟨fun h => (hz x h).elim,?_⟩,fun x h => (hz x h).elim⟩,
    fun x h => (hz x h).elim⟩
  rintro ⟨_,y,hy,_⟩
  exact (hz y hy).elim

section
variable {z : M} (hz : InternalIteration.Zero E z)
include hz

theorem rootCalculation (t v : M) (bv : InternalIteration.Bound E v) :
    ∃ D U, Calculation E t z v D U := by
  obtain ⟨d,hd⟩ := two Z z z
  have n : Next E z d := fun i => (hd i).trans (by simp [hz i])
  obtain ⟨D,g,gv,_⟩ := appendGraph Z (emptyGraph hz) n v
  exact ⟨D,z,bv,⟨d,n,g⟩,emptyGraph hz,fun x hx => (voidEq Z hz hx) ▸ gv,
    fun i hi => (hz i hi).elim⟩

omit Z [Nonempty M] in
theorem rootCut {v D U T : M} (hc : Calculation E t z v D U)
    (g : graphValue E D z T) : T = v := by
  obtain ⟨_,_,gd⟩ := hc.2.1
  exact graphUnique gd g (hc.2.2.2.1 z hz)

variable (ωo : Omega.leastInductive E o)
include ωo

theorem rootDomain (t x : M) : Domain E o t z x := by
  obtain ⟨v,bv,xv,_⟩ := rankBound Z x
  obtain ⟨D,U,c⟩ := rootCalculation Z hz t v bv
  exact ⟨⟨closeZero Z ωo.1 hz,.inl hz⟩,v,D,U,v,c,c.2.2.2.1 z hz,xv⟩

theorem rootMap (t x y : M) : Map E o t z z x y ↔ x = y := by
  constructor
  · rintro ⟨_,_,_,_,g,hx,hy,_⟩
    exact graphUnique g hx hy
  rintro rfl
  obtain ⟨d,hd⟩ := two Z z z
  have n : Next E z d := fun i => (hd i).trans (by simp [hz i])
  obtain ⟨F,g,gx,_⟩ := appendGraph Z (emptyGraph hz) n x
  have node := (rootDomain Z hz ωo t x).1
  have zz : Ancestor E o t z z := ⟨node,node,.inr rfl,fun _ h _ => h⟩
  have onlyZ (i) (hi : E i d) : i = z := or_self_iff.mp ((hd i).mp hi)
  refine ⟨zz,d,F,fun i => ⟨fun hi => ?_,fun h => ?_⟩,g,gx,gx,?_,?_⟩
  · obtain rfl := onlyZ i hi
    exact ⟨zz,zz⟩
  · exact (hd i).mpr (.inl (h.2.2.2.1.resolve_left (hz i)))
  · intro i u iu
    obtain rfl := onlyZ i ((g.1.1 i).mpr ⟨u,iu⟩)
    exact rootDomain Z hz ωo t u
  · rintro b j u w ⟨i,ij,_⟩ _ jw
    have e := onlyZ j ((g.1.1 j).mpr ⟨w,jw⟩)
    exact (hz i (e ▸ ((ij i).mpr (.inr rfl)))).elim

theorem root (t : M) : Evaluated E o t z ∧ ∀ x, Domain E o t z x := by
  refine ⟨?_,rootDomain Z hz ωo t⟩
  have onlyZ {i} (h : Le E i z) : i = z := h.resolve_left (hz i)
  constructor
  · exact ⟨closeZero Z ωo.1 hz,fun i h => (hz i h).elim⟩
  · intro A
    obtain ⟨v,bv,av,tr⟩ := rankBound Z A
    obtain ⟨D,U,c⟩ := rootCalculation Z hz t v bv
    refine ⟨v,D,U,c,⟨av,?_⟩,fun w bw _ => rootCalculation Z hz t w bw⟩
    intro j T jz jt x hx _
    rw [onlyZ jz] at jt
    rw [rootCut hz c jt]
    exact tr A av x hx
  · intro v D U w F G cv cw
    refine ⟨?_,fun i _ _ h => (hz i h).elim⟩
    intro sub i T R iz it ir
    rw [onlyZ iz] at it ir
    rwa [rootCut hz cv it,rootCut hz cw ir]
  · intro v D U c j T jz _ x _
    rw [onlyZ jz]
    exact rootDomain Z hz ωo t x
  · intro v D U c j T jz jt x
    rw [onlyZ jz] at jt ⊢
    rw [rootCut hz c jt,and_iff_left (rootDomain Z hz ωo t x)]
  · exact fun _ _ _ _ i _ h => (hz i h).elim
  · exact fun i h => (hz i h).elim
  · intro j jz x _ y _
    rw [onlyZ jz]
    exact rootDomain Z hz ωo t y
  · intro j jz x y
    rw [onlyZ jz,rootMap Z hz ωo, and_iff_right (rootDomain Z hz ωo t x)]
  · intro i j jz ij x _
    obtain rfl := onlyZ jz
    rw [onlyZ ij.2.2.1]
    exact ⟨x,(rootMap Z hz ωo _ _ _).mpr rfl,fun y h => ((rootMap Z hz ωo _ _ _).mp h).symm⟩
  · intro i j l lz ij jl x y
    obtain rfl := onlyZ lz
    obtain rfl := onlyZ jl.2.2.1
    rw [onlyZ ij.2.2.1]
    simp [rootMap Z hz ωo]
end

open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem restrictGraph {F d B : M} (g : graphOn E F d) (sub : setIncl E B d) :
    ∃ G, graphOn E G B ∧ ∀ i y, graphValue E G i y ↔ E i B ∧ graphValue E F i y := by
  obtain ⟨G,hG⟩ := (existsRestriction E Z F B).exists
  refine ⟨G,restrOn Z g sub hG,fun i y => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,k⟩
    obtain ⟨hf,x,hx,w,l⟩ := (hG p).mp hp
    obtain ⟨rfl,rfl⟩ := coords Z k l
    exact ⟨hx,p,hf,k⟩
  · rintro ⟨hi,p,hp,k⟩
    exact ⟨p,(hG p).mpr ⟨hp,i,hi,y,k⟩,k⟩

omit Z [Nonempty M] in
theorem stepTransfer {v D F i T C : M} (step : Step E t v D i T C)
    (sub : ∀ b, Le E b i → ∀ P, graphValue E D b P → graphValue E F b P) :
    Step E t v F i T C := by
  rcases step with ⟨p,g,z⟩|⟨b,k,r,l,P,a,bi,hk,hr,hl,g,c,u⟩
  · exact .inl ⟨p,sub _ (.inr rfl) _ g,z⟩
  exact .inr ⟨b,k,r,l,P,a,bi,hk,hr,hl,sub _ bi _ g,c,u⟩

section
variable {i j v D U : M} (ωo : Omega.leastInductive E o) (hi : E i o) (n : Next E i j)
include ωo hi n

theorem nextMem : E j o := by
  obtain ⟨l,hl,il⟩ := ωo.1.2 i hi
  rwa [nextEq Z n il]

omit Z [Nonempty M] ωo hi in
theorem leNext {b : M} (bi : Le E b i) : Le E b j :=
  .inl ((n b).mpr bi)

theorem rootLe {z : M} (hz : InternalIteration.Zero E z) : E z j := by
  have hj := nextMem Z ωo hi n
  have zj := ((omegaOrder E Z o ωo).2 j hj).2.2.2.1 z (closeZero Z ωo.1 hz)
  rcases zj with h|rfl|h
  · exact h
  · exact (hz i ((n i).mpr (.inr rfl))).elim
  exact (hz _ h).elim

theorem calculationRestrict (hc : Calculation E t j v D U) :
    ∃ F G, Calculation E t i v F G ∧
      (∀ b, Le E b i → ∀ x, graphValue E F b x ↔ graphValue E D b x) ∧
      ∀ b, E b i → ∀ x, graphValue E G b x ↔ graphValue E U b x := by
  obtain ⟨bv,⟨l,jl,gd⟩,gu,rt,steps⟩ := hc
  obtain ⟨F,gf,hf⟩ := restrictGraph Z gd (B := j) (fun b h => (jl b).mpr (.inl h))
  obtain ⟨G,gg,hg⟩ := restrictGraph Z gu (B := i) (fun b h => (n b).mpr (.inl h))
  refine ⟨F,G,⟨bv,⟨j,n,gf⟩,gg,fun z hz =>
    (hf z v).mpr ⟨rootLe Z ωo hi n hz,rt z hz⟩,?_⟩,
    fun b bi x => (hf b x).trans (and_iff_right ((n b).mpr bi)),
    fun b bi x => (hg b x).trans (and_iff_right bi)⟩
  intro b bi
  obtain ⟨l,T,C,bl,lt,bc,st⟩ := steps b ((n b).mpr (.inl bi))
  exact ⟨l,T,C,bl,(hf l T).mpr ⟨(n l).mpr (succBelow Z ωo hi bi bl),lt⟩,
    (hg b C).mpr ⟨bi,bc⟩,stepTransfer st (fun a ab P g =>
      (hf a P).mpr ⟨(n a).mpr (leChain Z ωo hi ab (.inl bi)),g⟩)⟩

theorem calculationAppend {T C : M} (hc : Calculation E t i v D U)
    (step : Step E t v D i T C) :
    ∃ F G, Calculation E t j v F G ∧ graphValue E F j T ∧ graphValue E G i C ∧
      (∀ b, Le E b i → ∀ x, graphValue E F b x ↔ graphValue E D b x) ∧
      ∀ b, E b i → ∀ x, graphValue E G b x ↔ graphValue E U b x := by
  obtain ⟨bv,⟨d,id',gd⟩,gu,rt,steps⟩ := hc
  obtain rfl := nextEq Z n id'
  obtain ⟨l,_,jl⟩ := ωo.1.2 j (nextMem Z ωo hi n)
  obtain ⟨F,gf,jt,hf⟩ := appendGraph Z gd jl T
  obtain ⟨G,gg,ic,hg⟩ := appendGraph Z gu n C
  refine ⟨F,G,⟨bv,⟨l,jl,gf⟩,gg,fun z hz =>
    (hf z (rootLe Z ωo hi n hz) v).mpr (rt z hz),?_⟩,jt,ic,
    fun b bi => hf b ((n b).mpr bi),hg⟩
  intro b bj
  rcases (n b).mp bj with bi|rfl
  · obtain ⟨l,T',C',bl,lt,bc,st⟩ := steps b bi
    exact ⟨l,T',C',bl,(hf l ((n l).mpr (succBelow Z ωo hi bi bl)) T').mpr lt,
      (hg b bi C').mpr bc,stepTransfer st (fun a ab P g =>
        (hf a ((n a).mpr (leChain Z ωo hi ab (.inl bi))) P).mpr g)⟩
  exact ⟨j,T,C,n,jt,ic,stepTransfer step (fun a ai P g => (hf a ((n a).mpr ai) P).mpr g)⟩
end

open private unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem adjoin (A x : M) : ∃ B, ∀ z, E z B ↔ E z A ∨ z = x := by
  obtain ⟨s,hs⟩ := two Z x x
  obtain ⟨p,hp⟩ := two Z A s
  obtain ⟨B,hB⟩ := unionSet Z p
  refine ⟨B,fun z => (hB z).trans ⟨?_,?_⟩⟩
  · rintro ⟨u,hu,zu⟩
    rcases (hp u).mp hu with rfl|rfl
    · exact .inl zu
    exact .inr (or_self_iff.mp ((hs z).mp zu))
  · rintro (h|rfl)
    · exact ⟨A,(hp A).mpr (.inl rfl),h⟩
    exact ⟨s,(hp s).mpr (.inr rfl),(hs _).mpr (.inl rfl)⟩

theorem newValue {F d j : M} (g : graphOn E F d) (fresh : ¬ E j d) (x : M) :
    ∃ B G, (∀ n, E n B ↔ E n d ∨ n = j) ∧ graphOn E G B ∧
      ∀ i y, graphValue E G i y ↔ graphValue E F i y ∨ (i = j ∧ y = x) := by
  obtain ⟨B,hB⟩ := adjoin Z d j
  obtain ⟨p,hp⟩ := (pairExists E Z j x).exists
  obtain ⟨G,hG⟩ := adjoin Z F p
  have law (i y) : graphValue E G i y ↔ graphValue E F i y ∨ (i = j ∧ y = x) := by
    constructor
    · rintro ⟨q,hq,k⟩
      rcases (hG q).mp hq with h|rfl
      · exact .inl ⟨q,h,k⟩
      exact .inr (coords Z k hp)
    · rintro (⟨q,hq,k⟩|⟨rfl,rfl⟩)
      · exact ⟨q,(hG q).mpr (.inl hq),k⟩
      exact ⟨p,(hG p).mpr (.inr rfl),hp⟩
  have tot (i) (hi : E i B) : ∃! y, graphValue E G i y := by
    rcases (hB i).mp hi with h|rfl
    · have ne : i ≠ j := by rintro rfl; exact fresh h
      simp only [law,ne,false_and,or_false]
      exact g.1.2 _ h
    refine ⟨x,(law _ _).mpr (.inr ⟨rfl,rfl⟩),fun y hy => ?_⟩
    exact ((law _ _).mp hy).resolve_left (fun h => fresh ((g.1.1 _).mpr ⟨y,h⟩)) |>.2
  refine ⟨B,G,hB,⟨⟨fun i => ⟨fun h => (tot i h).exists,?_⟩,tot⟩,?_⟩,law⟩
  · rintro ⟨y,hy⟩
    exact (hB i).mpr (((law _ _).mp hy).imp (fun h => (g.1.1 _).mpr ⟨y,h⟩) And.left)
  · intro q hq
    rcases (hG q).mp hq with h|rfl
    · obtain ⟨i,hi,w,k⟩ := g.2 q h
      exact ⟨i,(hB i).mpr (.inl hi),w,k⟩
    exact ⟨j,(hB j).mpr (.inr rfl),x,hp⟩

theorem prevUnique {i l j : M} (a : Next E i j) (b : Next E l j) : i = l := by
  rcases (b i).mp ((a i).mpr (.inr rfl)) with il|il
  · rcases (a l).mp ((b l).mpr (.inr rfl)) with li|li
    · obtain ⟨p,hp⟩ := two Z i l
      obtain ⟨x,hx,minimal⟩ := (foundationSemantics E).mp
        (Z _ ((memZF _).mpr (by simp))) p (by exact ⟨i,(hp i).mpr (.inl rfl)⟩)
      rcases (hp x).mp hx with rfl|rfl
      · exact (minimal l li ((hp l).mpr (.inr rfl))).elim
      exact (minimal i il ((hp i).mpr (.inl rfl))).elim
    exact li.symm
  exact il

omit Z [Nonempty M] in
theorem disjointEntries {i b k r g : M} (u : ∃! x, graphValue E t i x)
    (pad : Pad E t i) (act : Active E t i b k r g) : False := by
  obtain ⟨z,hz,zero⟩ := pad
  obtain ⟨x,y,_,hx,⟨a,_,d,_,p⟩,_⟩ := act
  obtain rfl := u.unique hz hx
  exact zero a ((p a).mpr (.inl rfl))

omit Z [Nonempty M] in
theorem ancestorRefl {i : M} (node : Node E o t i) : Ancestor E o t i i :=
  ⟨node,node,.inr rfl,fun _ h _ => h⟩

theorem parentUnique {i b c : M} (u : ∃! x, graphValue E t i x)
    (p : Parent E t i b) (q : Parent E t i c) : b = c := by
  rcases p with ⟨pad,rfl⟩|⟨k,r,g,act⟩ <;> rcases q with ⟨pad',rfl⟩|⟨k',r',g',act'⟩
  · rfl
  · exact (disjointEntries u pad act').elim
  · exact (disjointEntries u pad' act).elim
  obtain ⟨_,_,_,h,l,_⟩ := act
  obtain ⟨_,_,_,h',l',_⟩ := act'
  obtain rfl := u.unique h h'
  exact (coords Z l l').1

omit Z [Nonempty M] in
theorem inDomain {j x : M} (h : Domain E o t j x) : Node E o t j := h.1

theorem prefixNode (ωo : Omega.leastInductive E o) (p : Prefix E o t h)
    {a : M} (ah : Le E a h) : Node E o t a := by
  have ao : E a o := ah.elim ((omegaOrder E Z o ωo).1 _ p.1 _) (fun e => e.symm ▸ p.1)
  refine ⟨ao,?_⟩
  rcases ((omegaOrder E Z o ωo).2 a ao).2.2.1 with z|⟨w,_,n⟩
  · exact .inl z
  obtain ⟨x,hx⟩ := (p.2 w (belowIncl Z ωo p.1 ah _ ((n w).mpr (.inr rfl)))).exists
  exact .inr ⟨w,x,n,hx⟩

theorem linkDown (ωo : Omega.leastInductive E o) (ev : Evaluated E o t h)
    {a b : M} (ah : Le E a h) (l : Link E t b a) : E b a := by
  obtain ⟨i,n,p⟩ := l
  have ih := belowIncl Z ωo ev.prefixOK.1 ah i ((n i).mpr (.inr rfl))
  obtain ⟨_,_,_,hc,_⟩ := ev.bounds h
  obtain ⟨_,_,_,_,_,_,step⟩ := hc.2.2.2.2 i ih
  rw [n b]
  rcases step with ⟨pad,_⟩|⟨c,k,r,g,_,act,ci,_⟩
  · exact .inr (parentUnique Z (ev.prefixOK.2 i ih) p (.inl ⟨pad,rfl⟩))
  rw [parentUnique Z (ev.prefixOK.2 i ih) p (.inr ⟨k,r,g,act⟩)]
  exact ci

omit Z [Nonempty M] in
structure Last (E : M → M → Prop) (o t i j b : M) : Prop where
  omega : Omega.leastInductive E o
  old : Evaluated E o t i
  pref : Prefix E o t j
  next : Next E i j
  parent : Parent E t i b
  le : Le E b i

namespace Last
variable {i j b : M} (L : Last E o t i j b)
include L

omit Z [Nonempty M] in
theorem lt : E b j := (L.next b).mpr L.le

theorem unique {c : M} (l : Link E t c j) : c = b := by
  obtain ⟨m,n,p⟩ := l
  obtain rfl := prevUnique Z L.next n
  exact parentUnique Z (L.pref.2 _ ((L.next i).mpr (.inr rfl))) p L.parent

theorem down {a c : M} (aj : Le E a j) (l : Link E t c a) : E c a := by
  rcases aj with aj|rfl
  · exact linkDown Z L.omega L.old ((L.next a).mp aj) l
  rw [unique Z L l]
  exact L.lt

theorem ancestor (a : M) :
    Ancestor E o t a j ↔ a = j ∨ Ancestor E o t a b := by
  have nj := prefixNode Z L.omega L.pref (Or.inr rfl)
  have nb := prefixNode Z L.omega L.pref (Or.inl L.lt)
  constructor
  · rintro ⟨na,_,aj,meet⟩
    rcases aj with aj|aj
    · right
      obtain ⟨d,_,bd⟩ := L.omega.1.2 b nb.1
      have ne : a ≠ j := by rintro rfl; exact noSelf Z _ aj
      have aux (A : M) (ha : E b A) (closed : ∀ c m, E m A → Le E m b → Link E t c m → E c A) :
          E a A ∧ Le E a b := by
        obtain ⟨u,hu,_⟩ := exactSubset E Z (Core.mem none (some (0 : Fin 1))) (fun _ => d) A
        have hu' (x) : E x u ↔ E x A ∧ Le E x b := (hu x).trans (and_congr_right' (bd x))
        obtain ⟨B,hB⟩ := adjoin Z u j
        apply (hu' a).mp
        apply Or.resolve_right _ ne
        apply (hB a).mp
        apply meet B ((hB j).mpr (.inr rfl))
        intro c m hm mj link
        apply (hB c).mpr
        left
        apply (hu' c).mpr
        rcases (hB m).mp hm with h|rfl
        · obtain ⟨hA,mb⟩ := (hu' m).mp h
          exact ⟨closed _ _ hA mb link,
            .inl (belowIncl Z L.omega nb.1 mb _ (down Z L mj link))⟩
        rw [unique Z L link]
        exact ⟨ha,.inr rfl⟩
      exact ⟨na,nb,(aux d ((bd b).mpr (.inr rfl)) (fun c m _ mb l =>
        (bd c).mpr (.inl (belowIncl Z L.omega nb.1 mb c (down Z L
          (leChain Z L.omega L.pref.1 mb (.inl L.lt)) l))))).2,
        fun A h k => (aux A h k).1⟩
    exact .inl aj
  · rintro (rfl|⟨na,_,ab,k⟩)
    · exact ancestorRefl nj
    refine ⟨na,nj,leChain Z L.omega L.pref.1 ab (.inl L.lt),fun A h cl => ?_⟩
    exact k A (cl b j h (.inr rfl) ⟨i,L.next,L.parent⟩)
      (fun c m hm mb => cl c m hm (leChain Z L.omega L.pref.1 mb (.inl L.lt)))

theorem oldLt {a : M} (ab : Ancestor E o t a b) : E a j :=
  (L.next a).mpr (leChain Z L.omega L.old.prefixOK.1 ab.2.2.1 L.le)

theorem notSelf {a : M} (aj : E a j) : ¬ Le E j a := by
  rintro (ja|rfl)
  · exact noSelf Z _ (((omegaOrder E Z o L.omega).2 j L.pref.1).1 a aj j ja)
  exact noSelf Z _ aj

theorem identity (x y : M) : Map E o t j j x y ↔ Domain E o t j x ∧ x = y := by
  constructor
  · rintro ⟨_,_,_,_,g,hx,hy,dom,_⟩
    exact ⟨dom _ _ hx,graphUnique g hx hy⟩
  rintro ⟨hx,rfl⟩
  obtain ⟨d,hd⟩ := two Z j j
  obtain ⟨z,_,hz⟩ := L.omega.1.1
  obtain ⟨B,G,hB,g,valG⟩ := newValue Z (emptyGraph hz) (hz j) x
  have onlyJ (a) : E a B ↔ a = j := (hB a).trans (or_iff_right (hz a))
  have gx := (valG j x).mpr (.inr ⟨rfl,rfl⟩)
  have jj := ancestorRefl hx.1
  refine ⟨jj,B,G,fun a => (onlyJ a).trans ⟨?_,?_⟩,g,gx,gx,?_,?_⟩
  · rintro rfl
    exact ⟨jj,jj⟩
  · rintro ⟨ja,aj⟩
    exact aj.2.2.1.resolve_left (fun h => notSelf Z L h ja.2.2.1)
  · intro a y ay
    obtain rfl := (onlyJ a).mp ((g.1.1 a).mpr ⟨y,ay⟩)
    rwa [graphUnique g ay gx]
  · intro c a v w link cv aw
    obtain rfl := (onlyJ a).mp ((g.1.1 a).mpr ⟨w,aw⟩)
    obtain rfl := (onlyJ c).mp ((g.1.1 c).mpr ⟨v,cv⟩)
    exact (noSelf Z _ (down Z L (.inr rfl) link)).elim

theorem splitMap {a : M} (ab : Ancestor E o t a b) (x y : M) :
    Map E o t a j x y ↔ ∃ w, Map E o t a b x w ∧ Domain E o t j y ∧ Edge E o t b j w y := by
  have aj := (ancestor Z L a).mpr (.inr ab)
  have bj := (ancestor Z L b).mpr (.inr (ancestorRefl ab.2.1))
  constructor
  · rintro ⟨_,d,F,hd,g,hx,hy,dom,edges⟩
    obtain ⟨w,hw⟩ := (g.1.1 b).mp ((hd b).mpr ⟨ab,bj⟩)
    obtain ⟨B,hB,_⟩ := exactSubset E Z (Core.mem none (some (0 : Fin 1))) (fun _ => j) d
    have law (m) : E m B ↔ E m d ∧ E m j := hB m
    obtain ⟨G,gg,v⟩ := restrictGraph Z g (B := B) (fun m h => ((law m).mp h).1)
    have intv (m) : E m B ↔ Ancestor E o t a m ∧ Ancestor E o t m b := by
      rw [law,hd,ancestor Z L]
      constructor
      · rintro ⟨⟨am,h⟩,mj⟩
        exact ⟨am,h.resolve_left (by rintro rfl; exact noSelf Z _ mj)⟩
      exact fun h => ⟨⟨h.1,.inr h.2⟩,oldLt Z L h.2⟩
    exact ⟨w,⟨ab,B,G,intv,gg,(v a x).mpr ⟨(intv a).mpr ⟨ancestorRefl ab.1,ab⟩,hx⟩,
      (v b w).mpr ⟨(intv b).mpr ⟨ab,ancestorRefl ab.2.1⟩,hw⟩,
      fun m z h => dom m z ((v m z).mp h).2,
      fun c m z u l h k => edges c m z u l ((v c z).mp h).2 ((v m u).mp k).2⟩,
      dom _ _ hy,edges _ _ _ _ ⟨i,L.next,L.parent⟩ hw hy⟩
  · rintro ⟨w,⟨_,d,F,hd,g,hx,hw,dom,edges⟩,dy,e⟩
    have lt (m) (h : E m d) := oldLt Z L ((hd m).mp h).2
    obtain ⟨B,G,hB,gg,v⟩ := newValue Z g (j := j) (fun h => noSelf Z _ (lt j h)) y
    refine ⟨aj,B,G,?_,gg,(v a x).mpr (.inl hx),(v j y).mpr (.inr ⟨rfl,rfl⟩),?_,?_⟩
    · intro m
      rw [hB,hd,ancestor Z L]
      constructor
      · rintro (⟨am,mb⟩|rfl)
        · exact ⟨am,.inr mb⟩
        exact ⟨aj,.inl rfl⟩
      · rintro ⟨am,h|mb⟩
        · exact .inr h
        exact .inl ⟨am,mb⟩
    · intro m z h
      rcases (v m z).mp h with h|⟨rfl,rfl⟩
      · exact dom _ _ h
      exact dy
    · intro c m z u l h k
      rcases (v m u).mp k with mu|⟨rfl,rfl⟩
      · have mj := lt _ ((g.1.1 m).mpr ⟨u,mu⟩)
        rcases (v c z).mp h with cz|⟨rfl,_⟩
        · exact edges c m z u l cz mu
        exact (notSelf Z L mj (.inl (down Z L (.inl mj) l))).elim
      have cb := unique Z L l
      subst c
      rw [graphUnique gg h ((v b w).mpr (.inl hw))]
      exact e
end Last

omit Z [Nonempty M] in
theorem mapEnds {i j x y : M} (m : Map E o t i j x y) :
    Domain E o t i x ∧ Domain E o t j y := by
  obtain ⟨_,_,_,_,_,hx,hy,dom,_⟩ := m
  exact ⟨dom _ _ hx,dom _ _ hy⟩

theorem ancestorTrans (ωo : Omega.leastInductive E o) {i j k : M}
    (ij : Ancestor E o t i j) (jk : Ancestor E o t j k) : Ancestor E o t i k := by
  have up := @leChain M _ E Z o k ωo jk.2.1.1
  exact ⟨ij.1,jk.2.1,up ij.2.2.1 jk.2.2.1,fun A h cl =>
    ij.2.2.2 A (jk.2.2.2 A h cl) (fun a n hn nj => cl a n hn (up nj jk.2.2.1))⟩

namespace Last
variable {i j b : M} (L : Last E o t i j b)
include L

theorem compose {a c : M} (ac : Ancestor E o t a c) (cj : Ancestor E o t c j) (x y : M) :
    Map E o t a j x y ↔ ∃ z, Map E o t a c x z ∧ Map E o t c j z y := by
  rcases (ancestor Z L c).mp cj with rfl|cb
  · constructor
    · exact fun h => ⟨y,h,(identity Z L y y).mpr ⟨(mapEnds h).2,rfl⟩⟩
    rintro ⟨z,h,k⟩
    rwa [← ((identity Z L _ _).mp k).2]
  rw [splitMap Z L (ancestorTrans Z L.omega ac cb)]
  constructor
  · rintro ⟨w,h,k⟩
    obtain ⟨z,hz,zw⟩ := (L.old.compose a c b L.le ac cb x w).mp h
    exact ⟨z,hz,(splitMap Z L cb z y).mpr ⟨w,zw,k⟩⟩
  rintro ⟨z,hz,h⟩
  obtain ⟨w,zw,k⟩ := (splitMap Z L cb z y).mp h
  exact ⟨w,(L.old.compose a c b L.le ac cb x w).mpr ⟨z,hz,zw⟩,k⟩

theorem direct (x y : M) :
    Map E o t b j x y ↔ Domain E o t b x ∧ Domain E o t j y ∧ Edge E o t b j x y := by
  rw [splitMap Z L (ancestorRefl (prefixNode Z L.omega L.old.prefixOK L.le))]
  constructor
  · rintro ⟨w,h,k⟩
    obtain ⟨d,rfl⟩ := (L.old.identity b L.le x w).mp h
    exact ⟨d,k⟩
  exact fun h => ⟨x,(L.old.identity b L.le x x).mpr ⟨h.1,rfl⟩,h.2⟩

theorem total (edge : ∀ w, Domain E o t b w → ∃! y, Map E o t b j w y)
    {a : M} (aj : Ancestor E o t a j) {x : M} (hx : Domain E o t a x) :
    ∃! y, Map E o t a j x y := by
  rcases (ancestor Z L a).mp aj with rfl|ab
  · exact ⟨x,(identity Z L x x).mpr ⟨hx,rfl⟩,fun y h => ((identity Z L x y).mp h).2.symm⟩
  obtain ⟨w,hw,uw⟩ := L.old.total a b L.le ab x hx
  obtain ⟨y,hy,uy⟩ := edge w (mapEnds hw).2
  have bj := (ancestor Z L b).mpr (.inr (ancestorRefl ab.2.1))
  refine ⟨y,(compose Z L ab bj x y).mpr ⟨w,hw,hy⟩,fun z h => ?_⟩
  obtain ⟨v,hv,hz⟩ := (compose Z L ab bj x z).mp h
  obtain rfl := uw v hv
  exact uy z hz
end Last

omit Z [Nonempty M] in
theorem readStage {i v D U : M} (hc : Calculation E t i v D U) :
    ∃ T, graphValue E D i T := by
  obtain ⟨d,n,g⟩ := hc.2.1
  exact (g.1.1 i).mp ((n i).mpr (.inr rfl))

namespace PadStep
variable {i j : M} (L : Last E o t i j i) (pad : Pad E t i)
include L pad

theorem edge (x y : M) : Edge E o t i j x y ↔ x = y := by
  constructor
  · rintro ⟨m,n,h⟩
    obtain rfl := prevUnique Z L.next n
    rcases h with ⟨_,_,e⟩|⟨k,r,g,_,act,_⟩
    · exact e
    exact (disjointEntries (L.pref.2 _ L.lt) pad act).elim
  exact fun e => ⟨i,L.next,.inl ⟨pad,rfl,e⟩⟩

theorem lastEntries {v D U : M} (hc : Calculation E t j v D U) :
    (∀ T, graphValue E D j T → graphValue E D i T) ∧
    ∀ C, graphValue E U i C → InternalIteration.Zero E C := by
  obtain ⟨m,T,C,n,hT,hC,st⟩ := hc.2.2.2.2 i L.lt
  obtain rfl := nextEq Z L.next n
  obtain ⟨_,_,g⟩ := hc.2.1
  rcases st with ⟨_,it,z⟩|⟨_,_,_,_,_,act,_⟩
  · exact ⟨fun R h => (graphUnique g hT h) ▸ it,fun R h => (graphUnique hc.2.2.1 hC h) ▸ z⟩
  exact (disjointEntries (L.pref.2 _ L.lt) pad act).elim

theorem append {v D U T : M} (c : Calculation E t i v D U) (ht : graphValue E D i T) :
    ∃ F G, Calculation E t j v F G ∧ graphValue E F j T ∧
      ∀ b, Le E b i → ∀ x, graphValue E F b x ↔ graphValue E D b x := by
  obtain ⟨z,_,hz⟩ := L.omega.1.1
  obtain ⟨F,G,h,t',_,f,_⟩ := calculationAppend Z L.omega L.old.prefixOK.1 L.next c
    (C := z) (.inl ⟨pad,ht,hz⟩)
  exact ⟨F,G,h,t',f⟩

theorem domain (x : M) : Domain E o t j x ↔ Domain E o t i x := by
  constructor
  · rintro ⟨_,v,D,U,T,c,g,h⟩
    obtain ⟨F,G,c',f,_⟩ := calculationRestrict Z L.omega L.old.prefixOK.1 L.next c
    exact ⟨prefixNode Z L.omega L.old.prefixOK (.inr rfl),v,F,G,T,c',
      (f i (.inr rfl) T).mpr ((lastEntries Z L pad c).1 T g),h⟩
  rintro ⟨_,v,D,U,T,c,g,h⟩
  obtain ⟨F,G,c',f,_⟩ := append Z L pad c g
  exact ⟨prefixNode Z L.omega L.pref (.inr rfl),v,F,G,T,c',f,h⟩

theorem map (x y : M) : Map E o t i j x y ↔ Domain E o t i x ∧ x = y := by
  rw [Last.direct Z L,edge Z L pad,domain Z L pad]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨h,e⟩ => ⟨h,e ▸ h,e⟩⟩

theorem noName (f a x : M) : ¬ QuotientName E o t i f a x := by
  rintro ⟨m,v,D,U,C,n,_,c,g,_,_,p,hp,_⟩
  obtain rfl := nextEq Z L.next n
  exact (lastEntries Z L pad c).2 C g p hp

theorem bounds (A : M) :
    ∃ v D U, Calculation E t j v D U ∧ Covers E o t j A v D ∧
      ∀ w, InternalIteration.Bound E w → setIncl E v w → ∃ F G, Calculation E t j w F G := by
  obtain ⟨v,D,U,c,⟨av,cov⟩,large⟩ := L.old.bounds A
  obtain ⟨T,hT⟩ := readStage c
  obtain ⟨F,G,c',jt,prev⟩ := append Z L pad c hT
  refine ⟨v,F,G,c',⟨av,?_⟩,?_⟩
  · intro m R mj mr x hx dx
    rcases mj with mj|rfl
    · have mi := (L.next m).mp mj
      exact cov m R mi ((prev m mi R).mp mr) x hx dx
    obtain ⟨_,_,g⟩ := c'.2.1
    rw [graphUnique g mr jt]
    exact cov i T (.inr rfl) hT x hx ((domain Z L pad x).mp dx)
  · intro w bw sub
    obtain ⟨D',U',cw⟩ := large w bw sub
    obtain ⟨_,h⟩ := readStage cw
    obtain ⟨F',G',c'',_⟩ := append Z L pad cw h
    exact ⟨F',G',c''⟩
end PadStep

namespace Last
variable {i j b : M} (L : Last E o t i j b)
include L

/-- Assemble the induction invariant from the conditions at the single new node. -/
theorem finish
    (bounds : ∀ A, ∃ v D U, Calculation E t j v D U ∧ Covers E o t j A v D ∧
      ∀ w, InternalIteration.Bound E w → setIncl E v w → ∃ F G, Calculation E t j w F G)
    (mono : ∀ v D U w F G, Calculation E t j v D U → Calculation E t j w F G →
      setIncl E v w → (∀ T R, graphValue E D j T → graphValue E F j R → setIncl E T R) ∧
      ∀ C H, graphValue E U i C → graphValue E G i H → setIncl E C H)
    (exactAt : ∀ v D U, Calculation E t j v D U → ∀ T, graphValue E D j T →
      ∀ x, E x T ↔ E x v ∧ Domain E o t j x)
    (func : ∀ f a x y, QuotientName E o t i f a x → QuotientName E o t i f a y → x = y)
    (tr : ∀ x, Domain E o t j x → ∀ y, E y x → Domain E o t j y)
    (tot : ∀ x, Domain E o t b x → ∃! y, Map E o t b j x y)
    (rangeE : ∀ x y, Domain E o t b x → Edge E o t b j x y → Domain E o t j y) :
    ExtendsAt E o t i j b := by
  have nb := prefixNode Z L.omega L.old.prefixOK L.le
  refine ⟨?_,(ancestor Z L b).mpr (.inr (ancestorRefl nb)),fun x y => ?_⟩
  case refine_2 =>
    rw [direct Z L]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,rangeE x y h.1 h.2,h.2⟩⟩
  have nj := prefixNode Z L.omega L.pref (Or.inr rfl)
  have old := L.old
  have hi := old.prefixOK.1
  have toName (v D U) (c : Calculation E t j v D U) (C) (g : graphValue E U i C)
      (f a x) (h : Name E C f a x) : QuotientName E o t i f a x :=
    ⟨j,v,D,U,C,L.next,nj,c,g,h⟩
  refine ⟨L.pref,bounds,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v D U w F G c d
    obtain ⟨D',U',c',dc,uc⟩ := calculationRestrict Z L.omega hi L.next c
    obtain ⟨F',G',d',fd,gd⟩ := calculationRestrict Z L.omega hi L.next d
    have ov := old.overlap _ _ _ _ _ _ c' d'
    constructor
    · intro sub m T R mj mt mr
      rcases mj with mj|rfl
      · have mi := (L.next m).mp mj
        exact ov.1 sub m T R mi ((dc m mi T).mpr mt) ((fd m mi R).mpr mr)
      exact (mono _ _ _ _ _ _ c d sub).1 _ _ mt mr
    · intro m C H mj mc mh
      rcases (L.next m).mp mj with mi|rfl
      · exact ov.2 m C H mi ((uc m mi C).mpr mc) ((gd m mi H).mpr mh)
      exact ⟨fun sub => (mono _ _ _ _ _ _ c d sub).2 _ _ mc mh,
        fun f a x y hx hy => func f a x y (toName _ _ _ c C mc f a x hx)
          (toName _ _ _ d H mh f a y hy)⟩
  · intro v D U c m T mj mt x hx
    rcases mj with mj|rfl
    · obtain ⟨_,_,c',dc,_⟩ := calculationRestrict Z L.omega hi L.next c
      have mi := (L.next m).mp mj
      exact old.restrictCut _ _ _ c' m T mi ((dc m mi T).mpr mt) x hx
    exact ⟨nj,v,D,U,T,c,mt,hx⟩
  · intro v D U c m T mj mt x
    rcases mj with mj|rfl
    · obtain ⟨_,_,c',dc,_⟩ := calculationRestrict Z L.omega hi L.next c
      have mi := (L.next m).mp mj
      exact old.exactCut _ _ _ c' m T mi ((dc m mi T).mpr mt) x
    exact exactAt v D U c T mt x
  · intro v D U c m C mj mc f a x h
    rcases (L.next m).mp mj with mi|rfl
    · obtain ⟨_,_,c',_,uc⟩ := calculationRestrict Z L.omega hi L.next c
      exact old.restrictName _ _ _ c' m C mi ((uc m mi C).mpr mc) f a x h
    exact toName v D U c C mc f a x h
  · intro m mj
    rcases (L.next m).mp mj with mi|rfl
    · exact old.functional m mi
    exact func
  · intro m mj
    rcases mj with mj|rfl
    · exact old.trans m ((L.next m).mp mj)
    exact tr
  · intro m mj
    rcases mj with mj|rfl
    · exact old.identity m ((L.next m).mp mj)
    exact identity Z L
  · intro a m mj am x hx
    rcases mj with mj|rfl
    · exact old.total a m ((L.next m).mp mj) am x hx
    exact total Z L tot am hx
  · intro a c m mj ac cm
    rcases mj with mj|rfl
    · exact old.compose a c m ((L.next m).mp mj) ac cm
    exact compose Z L ac cm
end Last

theorem padStep (ωo : Omega.leastInductive E o) {i j : M} (ev : Evaluated E o t i)
    (p : Prefix E o t j) (n : Next E i j) (pad : Pad E t i) :
    ExtendsAt E o t i j i ∧ (∀ x, Domain E o t j x ↔ Domain E o t i x) ∧
      ∀ x y, Map E o t i j x y ↔ Domain E o t i x ∧ x = y := by
  have L : Last E o t i j i := ⟨ωo,ev,p,n,.inl ⟨pad,rfl⟩,.inr rfl⟩
  have dom := PadStep.domain Z L pad
  have m := PadStep.map Z L pad
  refine ⟨Last.finish Z L (PadStep.bounds Z L pad) ?_ ?_ ?_ ?_ ?_ ?_,dom,m⟩
  · intro v D U w F G c d sub
    obtain ⟨_,_,c',dc,_⟩ := calculationRestrict Z ωo ev.prefixOK.1 n c
    obtain ⟨_,_,d',fd,_⟩ := calculationRestrict Z ωo ev.prefixOK.1 n d
    have fc := PadStep.lastEntries Z L pad c
    have gd := PadStep.lastEntries Z L pad d
    exact ⟨fun T R ht hr => (ev.overlap _ _ _ _ _ _ c' d').1 sub i T R (.inr rfl)
      ((dc i (.inr rfl) T).mpr (fc.1 T ht)) ((fd i (.inr rfl) R).mpr (gd.1 R hr)),
      fun C _ hc _ x hx => (fc.2 C hc x hx).elim⟩
  · intro v D U c T ht x
    obtain ⟨_,_,c',dc,_⟩ := calculationRestrict Z ωo ev.prefixOK.1 n c
    have it := (dc i (.inr rfl) T).mpr ((PadStep.lastEntries Z L pad c).1 T ht)
    rw [dom x]
    exact ev.exactCut _ _ _ c' i T (.inr rfl) it x
  · exact fun f a x _ hx => (PadStep.noName Z L pad f a x hx).elim
  · exact fun x dx y hy => (dom y).mpr (ev.trans i (.inr rfl) x ((dom x).mp dx) y hy)
  · exact fun x hx => ⟨x,(m x x).mpr ⟨hx,rfl⟩,fun y h => ((m x y).mp h).2.symm⟩
  · intro x y dx e
    rw [← (PadStep.edge Z L pad x y).mp e]
    exact (dom x).mpr dx

section Coding
open ChangeBase.OrdCode

omit Z [Nonempty M] in
theorem validPair {p a : M} (c : Coding E p a) : ChangeBase.OrdCode.Valid E a (Pair E p) := by
  constructor
  · intro x hx y hy
    obtain ⟨z,hz⟩ := (c.2.1 x y hx hy).exists
    exact ⟨z,c.2.2.2.1 _ _ _ hx hy hz,hz⟩
  constructor
  · intro z hz
    obtain ⟨x,y,hx,hy,h⟩ := c.2.2.1 z hz
    exact ⟨x,hx,y,hy,h⟩
  exact fun _ hx _ hy _ _ _ ha _ hb _ _ u v =>
    (c.2.2.2.2 _ _ _ _ _ _ hx hy ha hb u v).2

theorem pairingSame {p q a x y : M} (c : Coding E p a) (d : Coding E q a)
    (hx : E x a) (hy : E y a) (z : M) : Pair E p x y z ↔ Pair E q x y z := by
  obtain ⟨j,hj⟩ := Syntax.PairForm.{u} (0 : Fin 5) 2 3 4
  have f (b : M) : entry E j b b = Pair E b := by
    funext l m n
    exact propext (hj ⟨M,inferInstance,E⟩ ![b,b,l,m,n])
  have sep : Sep E a := fun _ P v => (exactSubset E Z P v a).exists
  have ord : PreExtender.IsOrdinal E a := (ordinalRealize E (fun _ => a) ()).2.1.mpr c.1
  have cp : ChangeBase.OrdCode.Valid E a (entry E j p p) := (f p).symm ▸ validPair c
  have dq : ChangeBase.OrdCode.Valid E a (entry E j q q) := (f q).symm ▸ validPair d
  constructor
  · intro h
    have e := uniqueness ord sep cp dq x hx y hy z (c.2.2.2.1 _ _ _ hx hy h)
    rw [f p,f q] at e
    exact e h
  · intro h
    have e := uniqueness ord sep dq cp x hx y hy z (d.2.2.2.1 _ _ _ hx hy h)
    rw [f q,f p] at e
    exact e h

theorem atomTransfer {p q k r a b : M} (pk : Coding E p k) (qk : Coding E q k)
    (pr : Coding E p r) (qr : Coding E q r) (ha : E a r) (hb : E b r)
    {g f h : M} {R : M → M → Prop} (u : Atom E p k g R f a h b) :
    Atom E q k g R f a h b := by
  obtain ⟨X,Y,z,xy,ap,zy,repr⟩ := u
  exact ⟨X,Y,z,xy,(pairingSame Z pr qr ha hb z).mp ap,zy,fun i j w hi hj ij =>
    repr i j w hi hj ((pairingSame Z pk qk hi hj w).mpr ij)⟩

theorem atomSame {p q k r a b : M} (pk : Coding E p k) (qk : Coding E q k)
    (pr : Coding E p r) (qr : Coding E q r) (ha : E a r) (hb : E b r)
    {g f h : M} {R : M → M → Prop} :
    Atom E p k g R f a h b ↔ Atom E q k g R f a h b :=
  ⟨atomTransfer Z pk qk pr qr ha hb,atomTransfer Z qk pk qr pr ha hb⟩
end Coding

namespace Syntax
omit Z [Nonempty M] in
theorem disagreement {α : Type} (C D x : α) : Express.{u} (fun W s =>
    ∃ f a y, Name W.rel (s C) f a (s x) ∧ Name W.rel (s D) f a y ∧ ¬ s x = y) := by
  repeat' first | apply NameForm | apply equal | apply both | apply neg | apply someQ
end Syntax

open private minimalMember extMembers from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

/-- The induction is on a separated set of bad values, even if the ambient
membership relation admits an external descending chain. -/
theorem nameInduction {C D : M}
    (step : ∀ f a x y, Name E C f a x → Name E D f a y →
      (∀ h b z w, E z x → Name E C h b z → Name E D h b w → z = w) → x = y) :
    ∀ f a x y, Name E C f a x → Name E D f a y → x = y := by
  obtain ⟨p,hp⟩ := Syntax.disagreement.{u} (some (0 : Fin 2)) (some 1) none
  obtain ⟨A,hA⟩ := (existsRange E Z C).exists
  obtain ⟨B,hB⟩ := (exactSubset E Z p ![C,D] A).exists
  have bad (x) : E x B ↔ ∃ f a y, Name E C f a x ∧ Name E D f a y ∧ ¬ x = y := by
    refine (hB x).trans ((and_congr_right' (hp ⟨M,inferInstance,E⟩ (fun i => i.elim x ![C,D]))).trans ?_)
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,_,_,⟨z,_,g⟩,_⟩ := h
    exact (hA x).mpr ⟨z,g⟩
  intro f a x y hx hy
  by_contra ne
  obtain ⟨z,hz,minz⟩ := minimalMember Z B ⟨x,(bad x).mpr ⟨f,a,y,hx,hy,ne⟩⟩
  obtain ⟨l,b,w,h1,h2,neq⟩ := (bad z).mp hz
  apply neq (step l b z w h1 h2 ?_)
  intro m c u v uz hu hv
  by_contra n
  exact minz u ((bad u).mpr ⟨m,c,v,hu,hv,n⟩) uz

namespace Cut
variable {P Q k r g C D : M}

omit Z [Nonempty M] in
theorem repOfName (c : Collapse E P k r g C) {f a x : M} (h : Name E C f a x) :
    Rep E P k r f a := by
  obtain ⟨_,_,_,_,dom,graph,_⟩ := c
  obtain ⟨z,p,gx⟩ := h
  obtain ⟨l,b,rep,q⟩ := (dom z).mp ((graph.1.1 z).mpr ⟨x,gx⟩)
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique p q
  exact rep

theorem nameTotal (c : Collapse E P k r g C) {f a : M} (rep : Rep E P k r f a) :
    ∃! x, Name E C f a x := by
  obtain ⟨_,_,_,_,dom,graph,_⟩ := c
  obtain ⟨z,hz,uz⟩ := pairExists E Z f a
  obtain ⟨x,gx,ux⟩ := graph.1.2 z ((dom z).mpr ⟨f,a,rep,hz⟩)
  refine ⟨x,⟨z,hz,gx⟩,?_⟩
  rintro y ⟨w,hw,gy⟩
  obtain rfl := uz w hw
  exact ux y gy

theorem tests (c : Collapse E P k r g C) {p : M} (pk : Coding E p k) (pr : Coding E p r)
    {f a x h b y : M} (nx : Name E C f a x) (ny : Name E C h b y) :
    (x = y ↔ Atom E p k g Eq f a h b) ∧ (E x y ↔ Atom E p k g E f a h b) := by
  have ar := (repOfName c nx).2.2
  have br := (repOfName c ny).2.2
  obtain ⟨q,_,qk,qr,_,_,test⟩ := c
  obtain ⟨eq,mem⟩ := (test _ _ _ nx).1 _ _ _ ny
  exact ⟨eq.trans (atomSame Z qk pk qr pr ar br),mem.trans (atomSame Z qk pk qr pr ar br)⟩

omit Z [Nonempty M] in
theorem ontoMembers (c : Collapse E P k r g C) {f a x : M} (nx : Name E C f a x)
    {y : M} (hy : E y x) : ∃ h b, Name E C h b y := by
  obtain ⟨_,_,_,_,_,_,test⟩ := c
  exact (test _ _ _ nx).2 y hy

/-- Exactly the bounded modification property needed at the smaller cut. -/
def Downward (E : M → M → Prop) (P Q k r g : M) :=
  ∀ p, Coding E p k → Coding E p r →
    ∀ f a h b, Rep E P k r f a → Rep E Q k r h b → Atom E p k g E h b f a →
      ∃ l e, Rep E P k r l e ∧ Atom E p k g Eq h b l e

theorem compatible (c : Collapse E P k r g C) (d : Collapse E Q k r g D)
    (sub : setIncl E P Q) (down : Downward E P Q k r g) : setIncl E C D := by
  have larger {f a x} (h : Name E C f a x) : ∃ y, Name E D f a y := by
    have r' := repOfName c h
    exact (nameTotal Z d ⟨sub _ r'.1,r'.2⟩).exists
  obtain ⟨p,pk,pr⟩ : ∃ p, Coding E p k ∧ Coding E p r := by
    obtain ⟨p,_,pk,pr,_⟩ := c
    exact ⟨p,pk,pr⟩
  have equal : ∀ f a x y, Name E C f a x → Name E D f a y → x = y := by
    apply nameInduction Z
    intro f a x y nx ny ih
    apply extMembers Z
    intro z
    constructor
    · intro zx
      obtain ⟨h,b,nz⟩ := ontoMembers c nx zx
      obtain ⟨w,nw⟩ := larger nz
      rw [ih _ _ _ _ zx nz nw]
      exact (tests Z d pk pr nw ny).2.mpr ((tests Z c pk pr nz nx).2.mp zx)
    · intro zy
      obtain ⟨h,b,nz⟩ := ontoMembers d ny zy
      obtain ⟨l,e,rl,eq⟩ := down p pk pr f a h b (repOfName c nx) (repOfName d nz)
        ((tests Z d pk pr nz ny).2.mp zy)
      obtain ⟨w,nw⟩ := (nameTotal Z c rl).exists
      obtain ⟨u,nu⟩ := larger nw
      obtain rfl := (tests Z d pk pr nz nu).1.mpr eq
      have wx := (tests Z c pk pr nw nx).2.mpr ((tests Z d pk pr nu ny).2.mp zy)
      rwa [← ih _ _ _ _ wx nw nu]
  intro z hz
  obtain ⟨_,_,_,_,dom,graph,_⟩ := c
  obtain ⟨w,hw,x,hx⟩ := graph.2 z hz
  obtain ⟨f,a,_,fa⟩ := (dom w).mp hw
  have nx : Name E C f a x := ⟨w,fa,z,hz,hx⟩
  obtain ⟨y,ny⟩ := larger nx
  obtain rfl := equal f a x y nx ny
  obtain ⟨u,hu,l,hl,kl⟩ := ny
  obtain rfl := (pairExists E Z f a).unique fa hu
  obtain rfl := (pairExists E Z _ _).unique hx kl
  exact hl
end Cut

open private imageRule imageSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04
open private representOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_03

theorem preCollapse {A R : M} (wf : Core.Recursion.minimalProperty E A R) :
    ∃ C, graphOn E C A ∧ ∀ x y, graphValue E C x y →
      ∀ w, E w y ↔ ∃ z, graphValue E R z x ∧ graphValue E C z w := by
  have tot : Core.Recursion.totalRule E (imageRule 0) Fin.elim0 A R := by
    intro x _ b _ g _
    simp_rw [imageSpec]
    exact existsRange E Z g
  obtain ⟨C,_,gc,eqn⟩ := ((closureAndSetRecursion E Z).2 _ _ _ _ wf tot).exists
  refine ⟨C,gc,fun x y xy w => ?_⟩
  obtain ⟨b,hb,g,rest,y',xy',rule⟩ := eqn x ((gc.1.1 x).mpr ⟨y,xy⟩)
  obtain rfl := graphUnique gc xy xy'
  rw [(imageSpec _ _ _ _ |>.mp rule) w]
  constructor
  · rintro ⟨z,p,hp,k⟩
    obtain ⟨pc,t,ht,u,l⟩ := (rest p).mp hp
    obtain ⟨rfl,rfl⟩ := coords Z k l
    exact ⟨z,((hb z).mp ht).2,p,pc,k⟩
  · rintro ⟨z,hz,gz⟩
    have zb := (hb z).mpr ⟨(gc.1.1 z).mpr ⟨w,gz⟩,hz⟩
    obtain ⟨p,pc,k⟩ := gz
    exact ⟨z,p,(rest p).mpr ⟨pc,z,zb,w,k⟩,k⟩

namespace Syntax
omit Z [Nonempty M]
theorem onCut {α : Type} (P k r z : α) : Express.{u} (fun W s =>
    ∃ f a, Rep W.rel (s P) (s k) (s r) f a ∧ kuratowski W.rel f a (s z)) := by
  repeat' first | apply RepForm | apply pairing | apply both | apply someQ

theorem seedRelation {α : Type} (p k g x y : α) : Express.{u} (fun W s =>
    ∃ f a h b, kuratowski W.rel f a (s x) ∧ kuratowski W.rel h b (s y) ∧
      Atom W.rel (s p) (s k) (s g) W.rel f a h b) := by
  repeat' first | apply pairing | apply AtomMemForm | apply both | apply someQ

theorem collision {α : Type} (C p k g x : α) : Express.{u} (fun W s =>
    ∃ f a h b, Name W.rel (s C) f a (s x) ∧ Name W.rel (s C) h b (s x) ∧
      ¬ Atom W.rel (s p) (s k) (s g) Eq f a h b) := by
  repeat' first | apply NameForm | apply AtomEqForm | apply neg | apply both | apply someQ
end Syntax

namespace Cut
variable {P k r g p C : M}

theorem repSet (P k r : M) :
    ∃ d, ∀ z, E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z := by
  obtain ⟨A,hA⟩ := (existsProduct E Z P r).exists
  obtain ⟨q,hq⟩ := Syntax.onCut.{u} (some (0 : Fin 3)) (some 1) (some 2) none
  obtain ⟨d,hd⟩ := (exactSubset E Z q ![P,k,r] A).exists
  refine ⟨d,fun z => (hd z).trans ((and_congr_right' (hq ⟨M,inferInstance,E⟩
    (fun i => i.elim z ![P,k,r]))).trans ?_)⟩
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨f,a,u,v⟩ := h
  exact (hA z).mpr ⟨f,u.1,a,u.2.2,v⟩

theorem relationSet (d p k g : M) :
    ∃ R, ∀ f a h b x y, E x d → E y d → kuratowski E f a x → kuratowski E h b y →
      (graphValue E R x y ↔ Atom E p k g E f a h b) := by
  obtain ⟨q,hq⟩ := Syntax.seedRelation.{u} (some (some (0 : Fin 3)))
    (some (some 1)) (some (some 2)) (some none) none
  obtain ⟨R,hr⟩ := representOn Z ⊤ q ![p,k,g] d
  refine ⟨R,fun f a h b x y xd yd fx hy => (hr x xd y yd).trans ?_⟩
  have eqn : instanceRel E q ![p,k,g] x y ↔
      ∃ l c m e, kuratowski E l c x ∧ kuratowski E m e y ∧ Atom E p k g E l c m e :=
    hq ⟨M,inferInstance,E⟩ (fun i => i.elim y (fun j => j.elim x ![p,k,g]))
  constructor
  · intro e
    obtain ⟨l,c,m,w,lx,my,test⟩ := eqn.mp e.2
    obtain ⟨rfl,rfl⟩ := coords Z fx lx
    obtain ⟨rfl,rfl⟩ := coords Z hy my
    exact test
  exact fun test => ⟨by
    let _ := Core.interpret E
    exact fun h => h,eqn.mpr ⟨f,a,h,b,fx,hy,test⟩⟩

structure RecGraph (E : M → M → Prop) (P p k r g C : M) : Prop where
  domain : ∃ d, (∀ z, E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z) ∧ graphOn E C d
  equation : ∀ f a x, Name E C f a x →
    ∀ y, E y x ↔ ∃ h b, Name E C h b y ∧ Atom E p k g E h b f a

theorem recurse (wf : Founded E (fun x => E x P) p k r g) : ∃ C, RecGraph E P p k r g C := by
  obtain ⟨d,hd⟩ := repSet Z P k r
  obtain ⟨R,hr⟩ := relationSet Z d p k g
  have minimal : Core.Recursion.minimalProperty E d R := by
    intro A sub ne
    obtain ⟨f,a,x,hx,kx,minimal⟩ := wf A (fun z hz => (hd z).mp (sub z hz)) ne
    refine ⟨x,hx,fun y hy => ?_⟩
    obtain ⟨l,b,_,ky⟩ := (hd y).mp (sub y hy)
    exact fun h => minimal l b y hy ky ((hr _ _ _ _ _ _ (sub y hy) (sub x hx) ky kx).mp h)
  obtain ⟨C,gc,eqn⟩ := preCollapse Z minimal
  refine ⟨C,⟨d,hd,gc⟩,?_⟩
  rintro f a x ⟨u,ku,gx⟩ y
  have du := (gc.1.1 u).mpr ⟨x,gx⟩
  rw [eqn _ _ gx y]
  constructor
  · rintro ⟨v,vu,gy⟩
    have dv := (gc.1.1 v).mpr ⟨y,gy⟩
    obtain ⟨l,b,_,kv⟩ := (hd v).mp dv
    exact ⟨l,b,⟨v,kv,gy⟩,(hr _ _ _ _ _ _ dv du kv ku).mp vu⟩
  rintro ⟨l,b,⟨v,kv,gy⟩,mem⟩
  exact ⟨v,(hr _ _ _ _ _ _ ((gc.1.1 v).mpr ⟨y,gy⟩) du kv ku).mpr mem,gy⟩

/-- Atomic extensionality on the cut and substitution in the left argument. -/
structure Atomic (E : M → M → Prop) (P p k r g : M) : Prop where
  ext : ∀ f a h b, Rep E P k r f a → Rep E P k r h b →
    (Atom E p k g Eq f a h b ↔
      ∀ l e, Rep E P k r l e → (Atom E p k g E l e f a ↔ Atom E p k g E l e h b))
  subst : ∀ l e m d f a, Rep E P k r l e → Rep E P k r m d → Rep E P k r f a →
    Atom E p k g Eq l e m d → Atom E p k g E m d f a → Atom E p k g E l e f a

namespace RecGraph
variable (c : RecGraph E P p k r g C)
include c

omit Z [Nonempty M] in
theorem valid {f a x} (nx : Name E C f a x) : Rep E P k r f a := by
  obtain ⟨d,hd,gc⟩ := c.domain
  obtain ⟨z,kz,gx⟩ := nx
  obtain ⟨l,b,rl,k'⟩ := (hd z).mp ((gc.1.1 z).mpr ⟨x,gx⟩)
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique kz k'
  exact rl

theorem total {f a} (rf : Rep E P k r f a) : ∃ x, Name E C f a x := by
  obtain ⟨d,hd,gc⟩ := c.domain
  obtain ⟨z,kz⟩ := (pairExists E Z f a).exists
  obtain ⟨x,gx⟩ := (gc.1.1 z).mp ((hd z).mpr ⟨f,a,rf,kz⟩)
  exact ⟨x,z,kz,gx⟩

variable (aL : Atomic E P p k r g)
include aL

theorem sound {f a x h b y} (nx : Name E C f a x) (ny : Name E C h b y)
    (eq : Atom E p k g Eq f a h b) : x = y := by
  apply extMembers Z
  intro z
  rw [c.equation _ _ _ nx,c.equation _ _ _ ny]
  exact exists_congr fun l => exists_congr fun e => and_congr_right fun nz =>
    (aL.ext _ _ _ _ (c.valid nx) (c.valid ny)).mp eq l e (c.valid nz)

theorem reflects : ∀ f a h b x, Name E C f a x → Name E C h b x → Atom E p k g Eq f a h b := by
  obtain ⟨q,hq⟩ := Syntax.collision.{u} (some (0 : Fin 4)) (some 1) (some 2) (some 3) none
  obtain ⟨A,hA⟩ := (existsRange E Z C).exists
  obtain ⟨B,hB⟩ := (exactSubset E Z q ![C,p,k,g] A).exists
  have bad (x) : E x B ↔ ∃ f a h b, Name E C f a x ∧ Name E C h b x ∧ ¬ Atom E p k g Eq f a h b := by
    refine (hB x).trans ((and_congr_right' (hq ⟨M,inferInstance,E⟩
      (fun i => i.elim x ![C,p,k,g]))).trans ?_)
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,_,_,_,⟨z,_,v⟩,_⟩ := h
    exact (hA x).mpr ⟨z,v⟩
  intro f a h b x nx ny
  by_contra ne
  obtain ⟨z,hz,minz⟩ := minimalMember Z B ⟨x,(bad x).mpr ⟨f,a,h,b,nx,ny,ne⟩⟩
  obtain ⟨u,i,v,j,nu,nv,neq⟩ := (bad z).mp hz
  have transport {l e m d s t} (nl : Name E C l e z) (nm : Name E C m d z)
      (rs : Rep E P k r s t) (mem : Atom E p k g E s t l e) : Atom E p k g E s t m d := by
    obtain ⟨w,nw⟩ := total Z c rs
    have wz := (c.equation _ _ _ nl w).mpr ⟨s,t,nw,mem⟩
    obtain ⟨l',e',nw',m'⟩ := (c.equation _ _ _ nm w).mp wz
    apply aL.subst _ _ _ _ _ _ rs (c.valid nw') (c.valid nm) _ m'
    by_contra n
    exact minz w ((bad w).mpr ⟨s,t,l',e',nw,nw',n⟩) wz
  exact neq ((aL.ext _ _ _ _ (c.valid nu) (c.valid nv)).mpr fun _ _ rs =>
    ⟨transport nu nv rs,transport nv nu rs⟩)

theorem collapse (pk : Coding E p k) (pr : Coding E p r) : Collapse E P k r g C := by
  obtain ⟨d,hd,gc⟩ := c.domain
  refine ⟨p,d,pk,pr,hd,gc,fun f a x nx => ⟨?_,?_⟩⟩
  · intro h b y ny
    refine ⟨⟨?_,sound Z c aL nx ny⟩,⟨?_,fun h => (c.equation _ _ _ ny x).mpr ⟨_,_,nx,h⟩⟩⟩
    · rintro rfl
      exact reflects Z c aL _ _ _ _ _ nx ny
    intro xy
    obtain ⟨l,e,nl,mem⟩ := (c.equation _ _ _ ny x).mp xy
    exact aL.subst _ _ _ _ _ _ (c.valid nx) (c.valid nl) (c.valid ny)
      (reflects Z c aL _ _ _ _ _ nx nl) mem
  · intro y yx
    obtain ⟨l,e,nl,_⟩ := (c.equation _ _ _ nx y).mp yx
    exact ⟨l,e,nl⟩
end RecGraph

theorem collapseExists (pk : Coding E p k) (pr : Coding E p r)
    (wf : Founded E (fun x => E x P) p k r g) (atms : Atomic E P p k r g) :
    ∃ C, Collapse E P k r g C := by
  obtain ⟨C,c⟩ := recurse Z wf
  exact ⟨C,RecGraph.collapse Z c atms pk pr⟩
end Cut

omit Z [Nonempty M] in
theorem boundTrans {v : M} (h : InternalIteration.Bound E v) : transSet E v := by
  obtain ⟨a,_,_,ord,_,_,_,_,av,eqn⟩ := h
  intro x hx y hy
  obtain ⟨i,w,ia,iw,xw⟩ := (eqn a v av x).mp hx
  obtain ⟨j,u,ji,ju,yu⟩ := (eqn i w iw y).mp (xw y hy)
  exact (eqn a v av y).mpr ⟨j,u,ord.1 i ia j ji,ju,yu⟩

theorem activeUnique {i b k r g b' k' r' g' : M} (u : ∃! x, graphValue E t i x)
    (a : Active E t i b k r g) (a' : Active E t i b' k' r' g') :
    b = b' ∧ k = k' ∧ r = r' ∧ g = g' := by
  obtain ⟨x,y,z,hx,l,m,w⟩ := a
  obtain ⟨x',y',z',hx',l',m',w'⟩ := a'
  obtain rfl := u.unique hx hx'
  obtain ⟨rfl,rfl⟩ := coords Z l l'
  obtain ⟨rfl,rfl⟩ := coords Z m m'
  exact ⟨rfl,rfl,coords Z w w'⟩

omit Z [Nonempty M] in
theorem liftName {C D f a x : M} (sub : setIncl E C D) (h : Name E C f a x) :
    Name E D f a x := by
  obtain ⟨z,k,y,hy,l⟩ := h
  exact ⟨z,k,y,sub y hy,l⟩

omit Z [Nonempty M] in
theorem readEarlier {i b v D U : M} (c : Calculation E t i v D U) (bi : Le E b i) :
    ∃ P, graphValue E D b P := by
  obtain ⟨_,n,g⟩ := c.2.1
  exact (g.1.1 b).mp ((n b).mpr bi)

namespace ActiveStep

/-- The first-order cut properties used independently of any external
well-foundedness. -/
def Part (E : M → M → Prop) (S : M → Prop) (v P : M) :=
  InternalIteration.Bound E v ∧ ∀ x, E x P ↔ E x v ∧ S x

structure Data (E : M → M → Prop) (o t i j b k r g : M) : Prop where
  last : Last E o t i j b
  active : Active E t i b k r g
  usable : Usable E (Domain E o t i) (Domain E o t b) o k r g

structure LocalLaws (E : M → M → Prop) (P : M → Prop) (k r g : M) : Prop where
  atomic : ∀ v A, Part E P v A → E k v → E r v → E g v →
    ∀ p, Coding E p k → Coding E p r → Cut.Atomic E A p k r g
  downward : ∀ v A w B, Part E P v A → Part E P w B → E k v → E r v → E g v →
    setIncl E v w → Cut.Downward E A B k r g

variable {i j b k r g : M} (d : Data E o t i j b k r g)
include d

omit Z [Nonempty M] in
theorem pairExistsAt : ∃ p, Coding E p k ∧ Coding E p r := by
  obtain ⟨_,_,_,_,_,_,_,p,_,pk,pr,_⟩ := d.usable.1
  exact ⟨p,pk,pr⟩

theorem lastStep {v D U T C : M} (hc : Calculation E t j v D U)
    (ht : graphValue E D j T) (hc' : graphValue E U i C) :
    E k v ∧ E r v ∧ E g v ∧
    (∃ P, Part E (Domain E o t b) v P ∧ Collapse E P k r g C) ∧
    ∀ x, E x T ↔ E x v ∧ ∃ f a, Name E C f a x := by
  have L := d.last
  have ij := (L.next i).mpr (.inr rfl)
  have u := L.pref.2 i ij
  obtain ⟨m,R,H,n,mr,ih,st⟩ := hc.2.2.2.2 i ij
  obtain rfl := nextEq Z L.next n
  obtain ⟨_,_,gd⟩ := hc.2.1
  obtain rfl := graphUnique gd ht mr
  obtain rfl := graphUnique hc.2.2.1 hc' ih
  rcases st with ⟨pad,_⟩|⟨_,_,_,_,P,a,_,kv,rv,gv,bp,col,eqn⟩
  · exact (disjointEntries u pad d.active).elim
  obtain ⟨rfl,rfl,rfl,rfl⟩ := activeUnique Z u d.active a
  obtain ⟨_,_,c',back,_⟩ := calculationRestrict Z L.omega L.old.prefixOK.1 L.next hc
  exact ⟨kv,rv,gv,⟨P,⟨hc.1,L.old.exactCut _ _ _ c' b P L.le
    ((back b L.le P).mpr bp)⟩,col⟩,eqn⟩

theorem quotientCut {f a x : M} (nx : QuotientName E o t i f a x) :
    ∃ v P C, Part E (Domain E o t b) v P ∧ E k v ∧ E r v ∧ E g v ∧
      Collapse E P k r g C ∧ Name E C f a x := by
  obtain ⟨l,v,D,U,C,n,_,c,gc,h⟩ := nx
  obtain rfl := nextEq Z d.last.next n
  obtain ⟨_,ht⟩ := readStage c
  obtain ⟨kv,rv,gv,⟨P,part,col⟩,_⟩ := lastStep Z d c ht gc
  exact ⟨v,P,C,part,kv,rv,gv,col,h⟩

theorem legalNames {f a x : M} (nx : QuotientName E o t i f a x) :
    Valid E (Domain E o t b) k r f a := by
  obtain ⟨_,_,_,part,_,_,_,col,h⟩ := quotientCut Z d nx
  obtain ⟨fp,gf,ar⟩ := Cut.repOfName col h
  exact ⟨((part.2 f).mp fp).2,gf,ar⟩

variable (law : LocalLaws E (Domain E o t b) k r g)
include law

theorem collapseAt {v P : M} (part : Part E (Domain E o t b) v P)
    (kv : E k v) (rv : E r v) (gv : E g v) :
    ∃ C, Collapse E P k r g C := by
  obtain ⟨p,pk,pr⟩ := pairExistsAt d
  apply Cut.collapseExists Z pk pr _ (law.atomic v P part kv rv gv p pk pr)
  intro A hA ne
  apply d.usable.2 p pk pr A _ ne
  intro z hz
  obtain ⟨f,a,⟨fp,gf,ar⟩,fa⟩ := hA z hz
  exact ⟨f,a,⟨((part.2 f).mp fp).2,gf,ar⟩,fa⟩

theorem append {v D U : M} (hc : Calculation E t i v D U)
    (kv : E k v) (rv : E r v) (gv : E g v) : ∃ F G, Calculation E t j v F G := by
  have L := d.last
  obtain ⟨P,bp⟩ := readEarlier hc L.le
  obtain ⟨C,col⟩ := collapseAt Z d law ⟨hc.1,L.old.exactCut _ _ _ hc b P L.le bp⟩ kv rv gv
  obtain ⟨A,hA⟩ := (existsRange E Z C).exists
  obtain ⟨T,hT⟩ := cut Z v (fun x => E x A) (Core.mem none (some (0 : Fin 1))) (fun _ => A)
    (fun _ => Iff.rfl)
  have st : Step E t v D i T C := by
    refine .inr ⟨b,k,r,g,P,d.active,L.le,kv,rv,gv,bp,col,fun x =>
      (hT x).trans (and_congr_right' ((hA x).trans ?_))⟩
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨_,_,_,_,dom,gc,_⟩ := col
      obtain ⟨f,a,_,fa⟩ := (dom z).mp ((gc.1.1 z).mpr ⟨x,hz⟩)
      exact ⟨f,a,z,fa,hz⟩
    rintro ⟨_,_,z,_,hz⟩
    exact ⟨z,hz⟩
  obtain ⟨F,G,c,_⟩ := calculationAppend Z L.omega L.old.prefixOK.1 L.next hc st
  exact ⟨F,G,c⟩

theorem available (A : M) :
    ∃ v D U, Calculation E t j v D U ∧ E A v ∧
      ∀ w, InternalIteration.Bound E w → setIncl E v w → ∃ F G, Calculation E t j w F G := by
  obtain ⟨B,hB⟩ := two Z A k
  obtain ⟨H,hH⟩ := two Z r g
  obtain ⟨Y,hY⟩ := two Z B H
  obtain ⟨v,D,U,c,⟨yv,_⟩,large⟩ := d.last.old.bounds Y
  have tr := boundTrans c.1
  have bv := tr Y yv B ((hY B).mpr (.inl rfl))
  have hv := tr Y yv H ((hY H).mpr (.inr rfl))
  have kv := tr B bv k ((hB k).mpr (.inr rfl))
  have rv := tr H hv r ((hH r).mpr (.inl rfl))
  have gv := tr H hv g ((hH g).mpr (.inr rfl))
  obtain ⟨F,G,h⟩ := append Z d law c kv rv gv
  refine ⟨v,F,G,h,tr B bv A ((hB A).mpr (.inl rfl)),fun w bw vw => ?_⟩
  obtain ⟨_,_,cw⟩ := large w bw vw
  exact append Z d law cw (vw k kv) (vw r rv) (vw g gv)

omit d in
theorem comparison {v P C w Q H : M}
    (part : Part E (Domain E o t b) v P) (large : Part E (Domain E o t b) w Q)
    (kv : E k v) (rv : E r v) (gv : E g v)
    (c : Collapse E P k r g C) (h : Collapse E Q k r g H) (vw : setIncl E v w) :
    setIncl E C H := by
  apply Cut.compatible Z c h _ (law.downward _ _ _ _ part large kv rv gv vw)
  intro x xp
  obtain ⟨xv,dx⟩ := (part.2 x).mp xp
  exact (large.2 x).mpr ⟨vw x xv,dx⟩

omit Z [Nonempty M] law in
theorem readLast {v D U : M} (c : Calculation E t j v D U) : ∃ C, graphValue E U i C :=
  (c.2.2.1.1.1 i).mp ((d.last.next i).mpr (.inr rfl))

theorem monotone (v D U w F G : M) (c : Calculation E t j v D U) (h : Calculation E t j w F G)
    (vw : setIncl E v w) :
    (∀ T R, graphValue E D j T → graphValue E F j R → setIncl E T R) ∧
    ∀ C H, graphValue E U i C → graphValue E G i H → setIncl E C H := by
  have same (C H) (ic : graphValue E U i C) (ih : graphValue E G i H) : setIncl E C H := by
    obtain ⟨_,ht⟩ := readStage c
    obtain ⟨_,hr⟩ := readStage h
    obtain ⟨kv,rv,gv,⟨_,pa,col⟩,_⟩ := lastStep Z d c ht ic
    obtain ⟨_,_,_,⟨_,pb,col'⟩,_⟩ := lastStep Z d h hr ih
    exact comparison Z law pa pb kv rv gv col col' vw
  refine ⟨?_,same⟩
  intro T R jt jr x xt
  obtain ⟨C,ic⟩ := readLast d c
  obtain ⟨H,ih⟩ := readLast d h
  obtain ⟨xv,f,a,nx⟩ := ((lastStep Z d c jt ic).2.2.2.2 x).mp xt
  exact ((lastStep Z d h jr ih).2.2.2.2 x).mpr ⟨vw x xv,f,a,liftName (same C H ic ih) nx⟩

theorem together {f a x l e y : M} (nx : QuotientName E o t i f a x)
    (ny : QuotientName E o t i l e y) :
    ∃ P C, Collapse E P k r g C ∧ Name E C f a x ∧ Name E C l e y := by
  obtain ⟨v,_,_,pa,kv,rv,gv,col,hx⟩ := quotientCut Z d nx
  obtain ⟨w,_,_,pb,kw,rw,gw,col',hy⟩ := quotientCut Z d ny
  obtain ⟨A,hA⟩ := two Z v w
  obtain ⟨u,_,_,c,au,_⟩ := available Z d law A
  obtain ⟨C,ic⟩ := readLast d c
  obtain ⟨_,ht⟩ := readStage c
  obtain ⟨_,_,_,⟨P,pc,cc⟩,_⟩ := lastStep Z d c ht ic
  have tr := boundTrans c.1
  exact ⟨P,C,cc,
    liftName (comparison Z law pa pc kv rv gv col cc
      (tr v (tr A au v ((hA v).mpr (.inl rfl))))) hx,
    liftName (comparison Z law pb pc kw rw gw col' cc
      (tr w (tr A au w ((hA w).mpr (.inr rfl))))) hy⟩

theorem functional (f a x y : M) (nx : QuotientName E o t i f a x)
    (ny : QuotientName E o t i f a y) : x = y := by
  obtain ⟨_,_,col,hx,hy⟩ := together Z d law nx ny
  exact (Cut.nameTotal Z col (Cut.repOfName col hx)).unique hx hy

theorem names (f a : M) (valid : Valid E (Domain E o t b) k r f a) :
    ∃! x, QuotientName E o t i f a x := by
  obtain ⟨v,D,U,c,fv,_⟩ := available Z d law f
  obtain ⟨C,ic⟩ := readLast d c
  obtain ⟨_,ht⟩ := readStage c
  obtain ⟨_,_,_,⟨P,pa,col⟩,_⟩ := lastStep Z d c ht ic
  obtain ⟨x,hx⟩ := (Cut.nameTotal Z col (a := a) ⟨(pa.2 f).mpr ⟨fv,valid.1⟩,valid.2⟩).exists
  have nj := prefixNode Z d.last.omega d.last.pref (Or.inr rfl)
  have q : QuotientName E o t i f a x := ⟨j,v,D,U,C,d.last.next,nj,c,ic,hx⟩
  exact ⟨x,q,fun y hy => functional Z d law f a y x hy q⟩

theorem target (x : M) : Domain E o t j x ↔ ∃ f a, QuotientName E o t i f a x := by
  constructor
  · rintro ⟨nj,v,D,U,T,c,jt,xt⟩
    obtain ⟨C,ic⟩ := readLast d c
    obtain ⟨_,f,a,nx⟩ := ((lastStep Z d c jt ic).2.2.2.2 x).mp xt
    exact ⟨f,a,j,v,D,U,C,d.last.next,nj,c,ic,nx⟩
  rintro ⟨f,a,nx⟩
  obtain ⟨v,_,_,pa,kv,rv,gv,col,hx⟩ := quotientCut Z d nx
  obtain ⟨A,hA⟩ := two Z v x
  obtain ⟨w,D,U,c,aw,_⟩ := available Z d law A
  obtain ⟨C,ic⟩ := readLast d c
  obtain ⟨T,jt⟩ := readStage c
  obtain ⟨_,_,_,⟨_,pc,cc⟩,eqn⟩ := lastStep Z d c jt ic
  have tr := boundTrans c.1
  have sub := comparison Z law pa pc kv rv gv col cc (tr v (tr A aw v ((hA v).mpr (.inl rfl))))
  exact ⟨prefixNode Z d.last.omega d.last.pref (.inr rfl),w,D,U,T,c,jt,
    (eqn x).mpr ⟨tr A aw x ((hA x).mpr (.inr rfl)),f,a,liftName sub hx⟩⟩

theorem trans (x : M) (dx : Domain E o t j x) (y : M) (yx : E y x) : Domain E o t j y := by
  obtain ⟨f,a,nx⟩ := (target Z d law x).mp dx
  obtain ⟨l,v,D,U,C,n,nj,c,ic,hx⟩ := nx
  obtain rfl := nextEq Z d.last.next n
  obtain ⟨_,ht⟩ := readStage c
  obtain ⟨_,_,_,⟨_,_,col⟩,_⟩ := lastStep Z d c ht ic
  obtain ⟨h,b,hy⟩ := Cut.ontoMembers col hx yx
  exact (target Z d law y).mpr ⟨h,b,_,v,D,U,C,d.last.next,nj,c,ic,hy⟩

omit law in
theorem criticalNonempty : ∃ x, E x k := by
  obtain ⟨_,_,_,_,kr,_,_,_,_,_,_,pres,_⟩ := d.usable.1
  obtain ⟨⟨_,_,gg⟩,_,top,_,_,_,ops⟩ := pres
  obtain ⟨A,B,ab,ca,cb⟩ := (ops k r top).1
  by_contra h
  have e : A = k := extMembers Z fun x => (ca x).trans
    ⟨And.left,fun hx => (h ⟨x,hx⟩).elim⟩
  subst A
  obtain rfl := graphUnique gg ab top
  exact ((cb k).mp kr).2 kr

omit law in
theorem edgeIff (x y : M) : Edge E o t b j x y ↔
    ∃ f, graphOn E f k ∧ (∀ z, E z k → graphValue E f z x) ∧ QuotientName E o t i f k y := by
  constructor
  · rintro ⟨m,n,h⟩
    obtain rfl := prevUnique Z d.last.next n
    have u := d.last.pref.2 i ((d.last.next i).mpr (.inr rfl))
    rcases h with ⟨pad,_⟩|⟨l,s,w,f,a,gf,hf,nf⟩
    · exact (disjointEntries u pad d.active).elim
    obtain ⟨_,rfl,rfl,rfl⟩ := activeUnique Z u d.active a
    exact ⟨f,gf,hf,nf⟩
  rintro ⟨f,gf,hf,nf⟩
  exact ⟨i,d.last.next,.inr ⟨k,r,g,f,d.active,gf,hf,nf⟩⟩

theorem edgeEnds {x y : M} (e : Edge E o t b j x y) :
    Domain E o t b x ∧ Domain E o t j y := by
  obtain ⟨f,gf,hf,nf⟩ := (edgeIff Z d x y).mp e
  obtain ⟨z,hz⟩ := criticalNonempty Z d
  obtain ⟨u,hu,_,_,w,hw,pair⟩ := hf z hz
  have tr := d.last.old.trans b d.last.le
  have du := tr f (legalNames Z d nf).1 u hu
  exact ⟨tr w (tr u du w ((pair w).mpr (.inr rfl))) x ((hw x).mpr (.inr rfl)),
    (target Z d law y).mpr ⟨f,k,nf⟩⟩

theorem mapIff (x y : M) : Map E o t b j x y ↔ Edge E o t b j x y :=
  (Last.direct Z d.last x y).trans ⟨fun h => h.2.2,fun e =>
    ⟨(edgeEnds Z d law e).1,(edgeEnds Z d law e).2,e⟩⟩

open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

def Constants (E : M → M → Prop) (P : M → Prop) (k : M) :=
  ∀ x, P x → ∃ f, P f ∧ graphOn E f k ∧ ∀ z, E z k → graphValue E f z x

theorem edgeTotal (const : Constants E (Domain E o t b) k)
    (x : M) (dx : Domain E o t b x) : ∃! y, Map E o t b j x y := by
  obtain ⟨f,df,gf,hf⟩ := const x dx
  obtain ⟨y,ny,uy⟩ := names Z d law f k ⟨df,gf,d.usable.1.2.2.2.2.1⟩
  refine ⟨y,(mapIff Z d law x y).mpr ((edgeIff Z d x y).mpr ⟨f,gf,hf,ny⟩),?_⟩
  intro w m
  obtain ⟨l,gl,hl,nl⟩ := (edgeIff Z d x w).mp ((mapIff Z d law x w).mp m)
  have eq : f = l := by
    apply graphExt Z gf gl
    intro z u
    constructor
    · intro zu
      have zk := (gf.1.1 z).mpr ⟨u,zu⟩
      rw [graphUnique gf zu (hf z zk)]
      exact hl z zk
    intro zu
    have zk := (gl.1.1 z).mpr ⟨u,zu⟩
    rw [graphUnique gl zu (hl z zk)]
    exact hf z zk
  subst l
  exact uy _ nl

def Truncates (E : M → M → Prop) (o t i k r g : M) :=
  ∀ v, InternalIteration.Bound E v → E k v → E r v → E g v → ∀ f a x,
    QuotientName E o t i f a x → E x v → ∃ h e, E h v ∧ QuotientName E o t i h e x

variable (trunc : Truncates E o t i k r g)
include trunc

theorem exactAt (v D U : M) (hc : Calculation E t j v D U) (T : M)
    (ht : graphValue E D j T) (x : M) : E x T ↔ E x v ∧ Domain E o t j x := by
  obtain ⟨C,ic⟩ := readLast d hc
  obtain ⟨kv,rv,gv,⟨P,pa,col⟩,eqn⟩ := lastStep Z d hc ht ic
  have nj := prefixNode Z d.last.omega d.last.pref (Or.inr rfl)
  refine ⟨fun h => ⟨((eqn x).mp h).1,nj,v,D,U,T,hc,ht,h⟩,?_⟩
  rintro ⟨xv,dx⟩
  obtain ⟨f,a,nx⟩ := (target Z d law x).mp dx
  obtain ⟨l,e,lv,nl⟩ := trunc v hc.1 kv rv gv f a x nx xv
  obtain ⟨dl,gl,er⟩ := legalNames Z d nl
  obtain ⟨y,ny⟩ := (Cut.nameTotal Z col (f := l) (a := e) ⟨(pa.2 l).mpr ⟨lv,dl⟩,gl,er⟩).exists
  obtain rfl := functional Z d law l e x y nl ⟨j,v,D,U,C,d.last.next,nj,hc,ic,ny⟩
  exact (eqn x).mpr ⟨xv,l,e,ny⟩

theorem bounds (A : M) :
    ∃ v D U, Calculation E t j v D U ∧ Covers E o t j A v D ∧
      ∀ w, InternalIteration.Bound E w → setIncl E v w → ∃ F G, Calculation E t j w F G := by
  obtain ⟨v,D,U,c,av,large⟩ := available Z d law A
  refine ⟨v,D,U,c,⟨av,?_⟩,large⟩
  intro m T mj mt x hx dx
  have xv := boundTrans c.1 A av x hx
  rcases mj with mj|rfl
  · have L := d.last
    obtain ⟨_,_,c',dc,_⟩ := calculationRestrict Z L.omega L.old.prefixOK.1 L.next c
    have mi := (L.next m).mp mj
    exact (L.old.exactCut _ _ _ c' m T mi ((dc m mi T).mpr mt) x).mpr ⟨xv,dx⟩
  exact (exactAt Z d law trunc v D U c T mt x).mpr ⟨xv,dx⟩

theorem realizes (const : Constants E (Domain E o t b) k) :
    Realizes E o t i j b k r g := by
  refine ⟨Last.finish Z d.last (bounds Z d law trunc) (monotone Z d law)
    (exactAt Z d law trunc) (functional Z d law) (trans Z d law) (edgeTotal Z d law const)
    (fun _ _ _ e => (edgeEnds Z d law e).2),names Z d law,target Z d law,
    fun _ _ _ => legalNames Z d,?_,fun x y => (mapIff Z d law x y).trans (edgeIff Z d x y)⟩
  intro p pk pr f a x h e y nx ny
  obtain ⟨_,_,col,hx,hy⟩ := together Z d law nx ny
  exact Cut.tests Z col pk pr hx hy
end ActiveStep

namespace ActiveStep
open Core.Absolute

def constantPair : BinaryForm (Fin 1) := Core.pair (some none) (some (some 0)) none

noncomputable def constantFragment : Finset L.Sentence := by
  classical
  exact {Core.pairingAx,Core.replacement constantPair}

omit Z [Nonempty M] in
theorem constantSubset : (constantFragment : L.Theory) ⊆ Core.ZFC := by
  classical
  intro σ hs
  simp only [Finset.mem_coe,constantFragment,Finset.mem_insert,Finset.mem_singleton] at hs
  apply Or.inr
  rcases hs with rfl|rfl
  · exact (memZF _).mpr (by simp)
  exact (memZF _).mpr (by right; right; right; right; right; right; right
                          exact .inr ⟨1,constantPair,rfl⟩)

theorem constants {P : Set M} (model : SetTheory.transitiveModel E P constantFragment)
    {k : M} (pk : k ∈ P) : Constants E P k := by
  classical
  let _ : Nonempty P := ⟨⟨k,pk⟩⟩
  have tr : Down E P := model.2.1
  have pair := (pairingSemantics (sub E P)).mp
    (model.2.2 Core.pairingAx (by simp [constantFragment]))
  have repl := (replacementSemantics (sub E P) constantPair).mp
    (model.2.2 _ (by simp [constantFragment]))
  intro x px
  let X : P := ⟨x,px⟩
  let K : P := ⟨k,pk⟩
  have law (i y : P) :
      Core.satisfies (sub E P) constantPair (fun j => j.elim y (fun l => l.elim i (fun _ => X))) ↔
        kuratowski E i.val x y.val := by
    let v : Option (Option (Fin 1)) → P := fun j => j.elim y (fun l => l.elim i (fun _ => X))
    exact (graphFormulas (sub E P) v (some none) (some (some 0)) none).1.trans
      ⟨pairUp tr,pairDown tr (i := i) (j := X) (z := y)⟩
  have total (i : P) : ∃! y : P, kuratowski E i.val x y.val := by
    obtain ⟨s,hs⟩ := pair i i
    obtain ⟨p,hp⟩ := pair i X
    obtain ⟨z,hz⟩ := pair s p
    have hz' : kuratowski E i.val x z.val := pairUp tr (i := i) (j := X) (z := z)
      ⟨s,hs,p,hp,hz⟩
    exact ⟨z,hz',fun w hw => Subtype.ext ((pairExists E Z _ _).unique hw hz')⟩
  obtain ⟨F,hF⟩ := repl K (fun _ => X) (by
    intro i _
    simp_rw [law]
    exact total i)
  have spec (z) : E z F.val ↔ ∃ i, E i k ∧ kuratowski E i x z := by
    constructor
    · intro hz
      let z' : P := ⟨z,tr _ _ hz F.property⟩
      obtain ⟨i,hi,h⟩ := (hF z').mp hz
      exact ⟨i.val,hi,(law i z').mp h⟩
    rintro ⟨i,hi,h⟩
    let i' : P := ⟨i,tr _ _ hi pk⟩
    obtain ⟨w,hw⟩ := (total i').exists
    rw [(pairExists E Z _ _).unique h hw]
    exact (hF w).mpr ⟨i',hi,(law i' w).mpr hw⟩
  have val (i y) : graphValue E F.val i y ↔ E i k ∧ y = x := by
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨l,hl,h'⟩ := (spec z).mp hz
      obtain ⟨rfl,rfl⟩ := coords Z h h'
      exact ⟨hl,rfl⟩
    rintro ⟨hi,rfl⟩
    obtain ⟨z,hz⟩ := (pairExists E Z i _).exists
    exact ⟨z,(spec z).mpr ⟨i,hi,hz⟩,hz⟩
  have vf := fun i hi => (val i x).mpr ⟨hi,rfl⟩
  refine ⟨F.val,F.property,⟨⟨fun i => ⟨fun hi => ⟨x,vf i hi⟩,?_⟩,
    fun i hi => ⟨x,vf i hi,fun y h => ((val i y).mp h).2⟩⟩,?_⟩,vf⟩
  · rintro ⟨y,h⟩
    exact ((val i y).mp h).1
  · intro z hz
    obtain ⟨i,hi,h⟩ := (spec z).mp hz
    exact ⟨i,hi,x,h⟩
end ActiveStep

omit Z [Nonempty M] in
theorem restrictTheory {P : Set M} {T U : L.Theory} (h : SetTheory.transitiveModel E P U)
    (sub : T ⊆ U) : SetTheory.transitiveModel E P T :=
  ⟨h.1,h.2.1,fun σ hσ => h.2.2 σ (sub hσ)⟩

open ActiveStep

namespace BranchCoding
open Core.Absolute
open PreExtender (Below Branch)
omit Z [Nonempty M]
variable {S : Set M} (tr : Down E S) {a w : S} {p A : M}
  {C : PreExtender.Coding (sub E S) a}
  (coding : Coding E p a.val)
  (pair : ∀ x y, Pair E p x.val.val y.val.val (C.pair x y).val.val)
include tr

theorem valueBound {f : S} (g : graphOn (sub E S) f w)
    (bound : ∀ i, sub E S i w → ∃ x : Below (sub E S) a, graphValue (sub E S) f i x.val) :
    Into E f.val w.val a.val := by
  have gf := (graphIff tr f w).mp g
  refine ⟨gf,fun i y hy => ?_⟩
  have iw := (gf.1.1 i).mpr ⟨y,hy⟩
  let I : S := ⟨i,tr _ _ iw w.property⟩
  obtain ⟨x,hx⟩ := bound I iw
  rw [graphUnique gf hy ((valueIff tr f I x.val).mp hx)]
  exact x.property

include pair in
theorem meets {R : M → M → Prop} {test : S → Below (sub E S) a → Prop}
    (testUp : ∀ i y, test i y → ∃ X, graphValue E A i.val X ∧ R X y.val.val)
    (branch : Branch C w test) : Meets E S w.val p a.val A R := by
  obtain ⟨f,c,gf,gc,steps⟩ := branch
  refine ⟨f.val,c.val,f.property,c.property,valueBound tr gf ?_,
    ⟨valueBound tr gc ?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,_,hx,_⟩ := steps i hi
    exact ⟨x,hx⟩
  · intro i hi
    obtain ⟨_,y,_,hy,_⟩ := steps i hi
    exact ⟨y,hy⟩
  · intro i hi
    let I : S := ⟨i,tr _ _ hi w.property⟩
    obtain ⟨x,y,hx,hy,_,zero,next⟩ := steps I hi
    refine ⟨x.val.val,y.val.val,(valueIff tr _ _ _).mp hx,(valueIff tr _ _ _).mp hy,?_,?_⟩
    · intro zi
      exact congrArg (fun t => t.val.val) (zero (fun z => zi z.val))
    intro j ji
    let J : S := ⟨j,tr _ _ ((ji j).mpr (.inr rfl)) I.property⟩
    have n : Next (sub E S) J I := fun z =>
      (ji z.val).trans (or_congr Iff.rfl (show z.val = J.val ↔ z = J from Subtype.val_inj))
    obtain ⟨z,hz,e⟩ := next J n
    exact ⟨z.val.val,(valueIff tr _ _ _).mp hz,e.symm ▸ pair z x⟩
  · intro i hi
    let I : S := ⟨i,tr _ _ hi w.property⟩
    obtain ⟨_,y,_,hy,t,_⟩ := steps I hi
    obtain ⟨X,hX,u⟩ := testUp I y t
    exact ⟨X,y.val.val,hX,(valueIff tr _ _ _).mp hy,u⟩

include coding pair in
theorem branch {R : M → M → Prop} {test : S → Below (sub E S) a → Prop}
    (testDown : ∀ i y X, graphValue E A i.val X → R X y.val.val → test i y)
    (m : Meets E S w.val p a.val A R) : Branch C w test := by
  obtain ⟨f,c,sf,sc,⟨gf,rf⟩,⟨⟨gc,rc⟩,fold⟩,tests⟩ := m
  let F : S := ⟨f,sf⟩
  let U : S := ⟨c,sc⟩
  let seed (z) (h : E z a.val) : Below (sub E S) a := ⟨⟨z,tr _ _ h a.property⟩,h⟩
  refine ⟨F,U,(graphIff tr F w).mpr gf,(graphIff tr U w).mpr gc,fun i hi => ?_⟩
  obtain ⟨x,y,hx,hy,zero,next⟩ := fold i.val hi
  let X := seed x (rf _ _ hx)
  let Y := seed y (rc _ _ hy)
  refine ⟨X,Y,(valueIff tr F i X.val).mpr hx,(valueIff tr U i Y.val).mpr hy,?_,?_,?_⟩
  · obtain ⟨v,z,hv,hz,t⟩ := tests i.val hi
    obtain rfl := graphUnique gc hy hz
    exact testDown i Y v hv t
  · intro zi
    exact Subtype.ext (Subtype.ext (zero (voidUp tr zi)))
  intro j ji
  obtain ⟨z,hz,hp⟩ := next j.val (nextUp tr ji)
  let B := seed z (rc _ _ hz)
  refine ⟨B,(valueIff tr U j B.val).mpr hz,Subtype.ext (Subtype.ext ?_)⟩
  exact (coding.2.1 z x (rc _ _ hz) (rf _ _ hx)).unique hp (pair B X)

end BranchCoding
namespace BranchCoding
open Core.Absolute
variable {S : Set M} (tr : Down E S)
include tr
theorem omegaInside (ωo : Omega.leastInductive E o) [Nonempty S] (z : modelsZF (sub E S)) :
    ∃ w : S, w.val = o ∧ Omega.leastInductive (sub E S) w := by
  obtain ⟨v,hv,_⟩ := (omegaExists _ z).exists
  have up := omegaUp Z tr hv (fun i hi => ((omegaOrder _ z v hv).2 i hi).2.2.1)
  exact ⟨v,extMembers Z (fun x => ⟨up.2 o ωo.1 x,ωo.2 _ up.1 x⟩),hv⟩
end BranchCoding

namespace BranchCoding
open Core.Absolute
open PreExtender (Below Branch)
variable {S : Set M} (tr : Down E S) {p : M}
include tr

omit Z [Nonempty M] in
theorem sequence {r : S → S → Prop} (hr : r = sub E S) {K R G w : S}
    {c : PreExtender.Coding r K} {d : PreExtender.Coding r R}
    (pk : Coding E p K.val)
    (small : ∀ x y, Pair E p x.val.val y.val.val (c.pair x y).val.val)
    (large : ∀ x y, Pair E p x.val.val y.val.val (d.pair x y).val.val)
    (comp : Complete E S w.val p K.val R.val G.val)
    (A : S) (ga : graphOn r A w)
    (sets : ∀ i, r i w → ∃ a, graphValue r A i a ∧ ∀ z, r z a → r z K)
    (t : S → Below r R → Prop)
    (up : ∀ i y, t i y → ∃ a b, graphValue r A i a ∧ graphValue r G a b ∧ r y.val b)
    (br : Branch d w t) :
    Branch c w (fun i y => ∃ a, graphValue r A i a ∧ r y.val a) := by
  subst r
  have ga' := (graphIff tr A w).mp ga
  have incl (i X : M) (h : graphValue E A.val i X) : setIncl E X K.val := by
    have iw := (ga'.1.1 i).mpr ⟨X,h⟩
    let I : S := ⟨i,tr _ _ iw w.property⟩
    obtain ⟨a,ha,suba⟩ := sets I iw
    rw [graphUnique ga' h ((valueIff tr _ _ _).mp ha)]
    exact fun z hz => suba ⟨z,tr _ _ hz a.property⟩ hz
  apply branch tr pk small (R := fun X y => E y X) (A := A.val)
  · intro i y X h e
    let a : S := ⟨X,(valueMem tr (f := A) h).2⟩
    exact ⟨a,(valueIff tr A i a).mpr h,e⟩
  apply comp A.val A.property ga' incl
  apply meets tr large _ br
  intro i y hy
  obtain ⟨a,b,ia,ab,m⟩ := up i y hy
  exact ⟨a.val,(valueIff tr _ _ _).mp ia,b.val,(valueIff tr _ _ _).mp ab,m⟩

theorem internalComplete [Nonempty S] (zf : modelsZF (sub E S))
    (ωo : Omega.leastInductive E o) {B : PreExtender.Base S S}
    (hr : B.r = sub E S) {F : PreExtender.Short B} {G : S} (graph : PreExtender.Graph F G)
    (pk : Coding E p B.κ.val)
    (small : ∀ x y, Pair E p x.val.val y.val.val (B.small.pair x y).val.val)
    (large : ∀ x y, Pair E p x.val.val y.val.val (B.large.pair x y).val.val)
    (comp : Complete E S o p B.κ.val B.support.val G.val) :
    PreExtender.InternalComplete F := by
  obtain ⟨w,wo,hw⟩ := omegaInside Z tr ωo zf
  have hz : modelsZF B.r := hr.symm ▸ zf
  have least : Omega.leastInductive B.r w := hr.symm ▸ hw
  refine ⟨w,(UP.omegaReal _).mpr least,?_⟩
  intro A ga sets br
  rw [← wo] at comp
  refine sequence tr hr pk small large comp A ga ?_ _ ?_ br
  · intro i hi
    obtain ⟨a,ha,X,n⟩ := sets i hi
    exact ⟨a,ha,n.1⟩
  · rintro i y ⟨a,ia,X,n,m⟩
    obtain ⟨x,b,nx,nb,xb⟩ := graph.1 X
    have ax : a = x := by
      apply extMembers hz
      intro z
      exact ⟨fun h => (nx.2 ⟨z,n.1 z h⟩).mpr ((n.2 _).mp h),
        fun h => (n.2 ⟨z,nx.1 z h⟩).mpr ((nx.2 _).mp h)⟩
    subst x
    exact ⟨a,b,ia,xb,(nb.2 y).mpr m⟩
end BranchCoding

namespace SupplierModel
open Core.Absolute
open PreExtender (Below)
variable {S : Set M} (tr : Down E S)
include tr

theorem inaccessible (s : S.Nonempty) (ωo : Omega.leastInductive E o)
    (zf : ∀ σ ∈ Core.ZF, Core.inside E S σ default)
    (r : S) (h : InternalIteration.Inaccessible E S o r.val) :
    Iteration.Inaccessible (stage E S s) r := by
  let _ : Nonempty S := ⟨r⟩
  obtain ⟨w,wo,hw⟩ := BranchCoding.omegaInside Z tr ωo zf
  refine ⟨(ordinalRealize (sub E S) (fun _ => r) ()).2.1.mpr
    ((Absolute.ordIff Z tr r).mpr h.1),⟨w,hw,show E w.val r.val from wo.symm ▸ h.2.1⟩,?_,?_⟩
  · intro d dr f gf into
    have g := (graphIff tr f d).mp gf
    have bound (i y) (v : graphValue E f.val i y) : E y r.val := by
      obtain ⟨si,sy⟩ := valueMem tr (f := f) v
      exact into ⟨i,si⟩ ⟨y,sy⟩ ((g.1.1 i).mpr ⟨y,v⟩) ((valueIff tr _ _ _).mpr v)
    obtain ⟨b,br,_,bh⟩ := h.2.2.1 d.val f.val dr f.property ⟨g,bound⟩
    exact ⟨⟨b,tr _ _ br r.property⟩,br,fun i y _ v => bh _ _ ((valueIff tr f i y).mp v)⟩
  · rintro d dr ⟨f,gf,subsets,inj⟩
    have g := (graphIff tr f r).mp gf
    apply h.2.2.2 d.val dr
    refine ⟨f.val,f.property,g,?_,?_⟩
    · intro i y v z zy
      obtain ⟨si,sy⟩ := valueMem tr (f := f) v
      exact subsets ⟨i,si⟩ ⟨y,sy⟩ ((g.1.1 i).mpr ⟨y,v⟩)
        ((valueIff tr _ _ _).mpr v) ⟨z,tr _ _ zy sy⟩ zy
    intro i j y v u
    obtain ⟨si,sy⟩ := valueMem tr (f := f) v
    have sj := (valueMem tr (f := f) u).1
    exact congrArg Subtype.val (inj ⟨i,si⟩ ⟨j,sj⟩ ⟨y,sy⟩
      ((g.1.1 i).mpr ⟨y,v⟩) ((g.1.1 j).mpr ⟨y,u⟩)
      ((valueIff tr _ _ _).mpr v) ((valueIff tr _ _ _).mpr u))

omit Z [Nonempty M] tr in
theorem before (x y a b : S) :
    PreExtender.PairBefore (sub E S) x y a b ↔
      PreExtender.PairBefore E x.val y.val a.val b.val := by
  have maximum (i j l : S) : PreExtender.Maximum (sub E S) i j l ↔
      PreExtender.Maximum E i.val j.val l.val := by
    simp only [PreExtender.Maximum,sub,Subtype.val_inj]
  constructor
  · rintro ⟨i,j,u,v,h⟩
    exact ⟨i.val,j.val,(maximum _ _ _).mp u,(maximum _ _ _).mp v,by
      simpa only [Subtype.val_inj] using h⟩
  rintro ⟨i,j,u,v,h⟩
  have liftMax (l m : S) (t : M) (mt : PreExtender.Maximum E l.val m.val t) : t ∈ S := by
    rcases mt with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact l.property
    exact m.property
  let I : S := ⟨i,liftMax _ _ _ u⟩
  let J : S := ⟨j,liftMax _ _ _ v⟩
  refine ⟨I,J,(maximum x y I).mpr u,(maximum a b J).mpr v,?_⟩
  exact h.imp id (fun t => ⟨Subtype.ext t.1,t.2.imp id (fun k => ⟨Subtype.ext k.1,k.2⟩)⟩)

theorem coding {p : M} (a : S) (c : Coding E p a.val) :
    ∃ C : PreExtender.Coding (sub E S) a,
      ∀ x y, Pair E p x.val.val y.val.val (C.pair x y).val.val := by
  let _ : Nonempty S := ⟨a⟩
  let K := Below (sub E S) a
  have total (x y : K) : ∃ z : K, Pair E p x.val.val y.val.val z.val.val := by
    obtain ⟨z,hz⟩ := (c.2.1 _ _ x.property y.property).exists
    have za := c.2.2.2.1 _ _ _ x.property y.property hz
    exact ⟨⟨⟨z,tr _ _ za a.property⟩,za⟩,hz⟩
  choose f hf using total
  have ord : PreExtender.IsOrdinal (sub E S) a :=
    (ordinalRealize _ (fun _ => a) ()).2.1.mpr ((Absolute.ordIff Z tr a).mpr c.1)
  refine ⟨⟨ord,f,?_,?_,?_⟩,hf⟩
  · intro z
    obtain ⟨x,y,hx,hy,h⟩ := c.2.2.1 z.val.val z.property
    let X : K := ⟨⟨x,tr _ _ hx a.property⟩,hx⟩
    let Y : K := ⟨⟨y,tr _ _ hy a.property⟩,hy⟩
    exact ⟨X,Y,Subtype.ext (Subtype.ext ((c.2.1 x y hx hy).unique (hf X Y) h))⟩
  · intro x y b d e
    obtain ⟨u,v⟩ := (c.2.2.2.2 _ _ _ _ _ _ x.property y.property b.property d.property
      (hf x y) (hf b d)).1.mp (congrArg (fun z : K => z.val.val) e)
    exact ⟨Subtype.ext (Subtype.ext u),Subtype.ext (Subtype.ext v)⟩
  intro x y b d
  exact (c.2.2.2.2 _ _ _ _ _ _ x.property y.property b.property d.property
    (hf x y) (hf b d)).2.trans (before _ _ _ _).symm
end SupplierModel

namespace SupplierModel
open Core.Absolute
open PreExtender (Below)
variable {S P : Set M} (tr : Down E S)
include tr

/-- Restrict the given pair graph to the product in the supplying model.
No assumption on entries of the code outside the product is needed. -/
theorem coded [Nonempty S] (zf : modelsZF (sub E S))
    {a p : S} (c : Coding E p.val a.val) (C : PreExtender.Coding (sub E S) a)
    (pair : ∀ x y, Pair E p.val x.val.val y.val.val (C.pair x y).val.val) : C.coded := by
  obtain ⟨D,prod⟩ := (existsProduct _ zf a a).exists
  obtain ⟨F,hF⟩ := (existsRestriction _ zf p D).exists
  have restricted (z w : S) : graphValue (sub E S) F z w ↔
      sub E S z D ∧ graphValue (sub E S) p z w := by
    constructor
    · rintro ⟨t,ht,k⟩
      obtain ⟨pt,i,hi,y,l⟩ := (hF t).mp ht
      obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique k l
      exact ⟨hi,t,pt,k⟩
    rintro ⟨hz,t,ht,k⟩
    exact ⟨t,(hF t).mpr ⟨ht,z,hz,w,k⟩,k⟩
  refine ⟨F,fun z w => (restricted z w).trans ?_⟩
  constructor
  · rintro ⟨hz,h⟩
    obtain ⟨x,hx,y,hy,l⟩ := (prod z).mp hz
    let X : Below (sub E S) a := ⟨x,hx⟩
    let Y : Below (sub E S) a := ⟨y,hy⟩
    exact ⟨X,Y,l,Subtype.ext ((c.2.1 _ _ hx hy).unique (pair X Y)
      ⟨z.val,pairUp tr l,(valueIff tr _ _ _).mp h⟩)⟩
  rintro ⟨x,y,h,rfl⟩
  obtain ⟨u,hu,hv⟩ := pair x y
  refine ⟨(prod z).mpr ⟨x.val,x.property,y.val,y.property,h⟩,(valueIff tr _ _ _).mpr ?_⟩
  rwa [(pairExists E Z _ _).unique (pairUp tr h) hu]

variable (tp : Down E P)
include tp

omit Z [Nonempty M] in
theorem agree {B : PreExtender.Base S P} (sr : B.r = sub E S) (ps : B.s = sub E P)
    (same : B.cut.val = B.κ.val)
    (ident : ∀ x, (B.identify x).val.val = x.val.val)
    (subsets : ∀ X, setIncl E X B.κ.val → (X ∈ S ↔ X ∈ P)) : ChangeBase.Agree B := by
  intro A
  constructor
  · rintro ⟨x,hx,eqn⟩
    have subx : setIncl E x.val B.κ.val := by
      rw [← same]
      intro y hy
      rw [ps] at hx
      exact hx ⟨y,tp _ _ hy x.property⟩ hy
    let y : S := ⟨x.val,(subsets _ subx).mpr x.property⟩
    refine ⟨y,?_,fun i => (eqn i).trans ?_⟩
    · change ∀ z, B.r z y → B.r z B.κ
      rw [sr]
      exact fun z => subx z.val
    change B.s (B.identify i).val x ↔ B.r i.val y
    rw [congrFun (congrFun sr i.val) y,congrFun (congrFun ps (B.identify i).val) x]
    change E (B.identify i).val.val x.val ↔ E i.val.val x.val
    exact iff_of_eq (congrArg (fun z => E z x.val) (ident i))
  · rintro ⟨y,hy,eqn⟩
    change ∀ z, B.r z y → B.r z B.κ at hy
    rw [sr] at hy
    have suby : setIncl E y.val B.κ.val :=
      fun z hz => hy ⟨z,tr _ _ hz y.property⟩ hz
    let x : P := ⟨y.val,(subsets _ suby).mp y.property⟩
    refine ⟨x,?_,fun i => (eqn i).trans ?_⟩
    · rw [ps]
      intro z hz
      change E z.val B.cut.val
      rw [same]
      exact suby _ hz
    change B.r i.val y ↔ B.s (B.identify i).val x
    rw [congrFun (congrFun sr i.val) y,congrFun (congrFun ps (B.identify i).val) x]
    change E i.val.val y.val ↔ E (B.identify i).val.val y.val
    rw [ident]

theorem base [Nonempty S] (zf : modelsZF (sub E S))
    (K R p : S) (L : P) (lk : L.val = K.val) (kr : E K.val R.val)
    (ck : Coding E p.val K.val) (cr : Coding E p.val R.val)
    (subsets : ∀ X, setIncl E X K.val → (X ∈ S ↔ X ∈ P)) :
    ∃ B : PreExtender.Base S P, B.r = sub E S ∧ B.s = sub E P ∧ B.κ = K ∧
      B.support = R ∧ B.cut = L ∧ (∀ x, (B.identify x).val.val = x.val.val) ∧
      ChangeBase.Agree B ∧
      (∀ x y, Pair E p.val x.val.val y.val.val (B.small.pair x y).val.val) ∧
      ∀ x y, Pair E p.val x.val.val y.val.val (B.large.pair x y).val.val := by
  obtain ⟨sm,hs⟩ := coding Z tr K ck
  obtain ⟨lg,hl⟩ := coding Z tr R cr
  obtain ⟨gr,hg⟩ := coding Z tp L (p := p.val) (lk.symm ▸ ck)
  let e : Below (sub E S) K ≃ Below (sub E P) L := {
    toFun := fun x =>
      let h : E x.val.val L.val := lk.symm ▸ (show E x.val.val K.val from x.property)
      ⟨⟨x.val.val,tp _ _ h L.property⟩,h⟩
    invFun := fun x =>
      let h : E x.val.val K.val := lk ▸ (show E x.val.val L.val from x.property)
      ⟨⟨x.val.val,tr _ _ h K.property⟩,h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have incl : ∀ x : S, sub E S x K → sub E S x R := fun x => cr.1.1 _ kr x.val
  let B : PreExtender.Base S P := {
    r := sub E S
    s := sub E P
    κ := K
    support := R
    cut := L
    lt := kr
    small := sm
    large := lg
    ambientCode := coded Z tr zf cr lg hl
    ground := gr
    incl := incl
    identify := e
    sameOrder := fun _ _ => Iff.rfl
    samePair := fun x y => Subtype.ext (Subtype.ext
      ((ck.2.1 _ _ x.property y.property).unique (hs x y) (hg (e x) (e y))))
    restrictPair := fun x y => Subtype.ext
      ((cr.2.1 _ _ (incl _ x.property) (incl _ y.property)).unique (hs x y)
        (hl ⟨_,incl _ x.property⟩ ⟨_,incl _ y.property⟩)) }
  exact ⟨B,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,
    agree tr tp (B := B) rfl rfl lk (fun _ => rfl) subsets,hs,hl⟩
end SupplierModel

namespace SupplierModel
open Core.Absolute
open PreExtender (Names)
open ChangeBase (supplier)
variable {S P : Set M} {B : PreExtender.Base S P} {G : S}

structure ActionGraph (B : PreExtender.Base S P) (G : S) (F : (supplier B).Action) : Prop where
  total : ∀ X : (supplier B).Input, ∃ a b, Names a X.val ∧ Names b (F X) ∧ graphValue B.r G a b
  exactPairs : ∀ z, B.r z G → ∃ (X : (supplier B).Input) (a b : S),
    Names a X.val ∧ Names b (F X) ∧ kuratowski B.r a b z

omit Z [Nonempty M] in
theorem ActionGraph.graph {F : (supplier B).Action} (h : ActionGraph B G F)
    (laws : PreExtender.Preserves (supplier B) F) :
    PreExtender.Graph (⟨F,laws⟩ : PreExtender.Short (supplier B)) G :=
  ⟨h.total,h.exactPairs⟩

omit Z [Nonempty M] in
theorem ActionGraph.read {F : (supplier B).Action} (h : ActionGraph B G F)
    (a b : S) (ab : graphValue B.r G a b) :
    ∃ X : (supplier B).Input, Names a X.val ∧ Names b (F X) := by
  obtain ⟨z,hz,k⟩ := ab
  obtain ⟨X,u,v,hu,hv,l⟩ := h.exactPairs z hz
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique k l
  exact ⟨X,hu,hv⟩

variable (tr : Down E S) (hr : B.r = sub E S)
include tr hr

theorem action {p : M} (pres : Preserves E S o p B.κ.val B.support.val G.val) :
    ∃ F : (supplier B).Action, ActionGraph B G F ∧
      ∀ (X : (supplier B).Input) (x y : S), Names x X.val → graphValue B.r G x y →
        Names y (F X) := by
  obtain ⟨⟨D,dom,graph⟩,out,_⟩ := pres
  have absVal (x y : S) : graphValue B.r G x y ↔ graphValue E G.val x.val y.val := by
    rw [hr]
    exact valueIff tr G x y
  have inside (x : S) (hx : ∀ z, B.r z x → B.r z B.κ) : E x.val D := by
    rw [hr] at hx
    exact (dom _).mpr ⟨x.property,fun z h => hx ⟨z,tr _ _ h x.property⟩ h⟩
  have witness (X : (supplier B).Input) :
      ∃ x y : S, Names x X.val ∧ graphValue B.r G x y := by
    obtain ⟨x,hx,m⟩ := X.property
    obtain ⟨y,xy⟩ := (graph.1.1 _).mp (inside x hx)
    let Y : S := ⟨y,(out _ _ xy).1⟩
    exact ⟨x,Y,⟨hx,fun z => (m z).symm⟩,(absVal x Y).mpr xy⟩
  choose a b hab using witness
  let F : (supplier B).Action := fun X => {i | B.r i.val (b X)}
  have read (X : (supplier B).Input) (x y : S) (n : Names x X.val)
      (h : graphValue B.r G x y) : Names y (F X) := by
    have eq : x = a X := by
      have ax := (hab X).1
      have e (z : S) : B.r z x ↔ B.r z (a X) :=
        ⟨fun m => (ax.2 ⟨z,n.1 z m⟩).mpr ((n.2 _).mp m),
         fun m => (n.2 ⟨z,ax.1 z m⟩).mpr ((ax.2 _).mp m)⟩
      rw [hr] at e
      apply Subtype.ext
      apply extMembers Z
      intro z
      exact ⟨fun m => (e ⟨z,tr _ _ m x.property⟩).mp m,
        fun m => (e ⟨z,tr _ _ m (a X).property⟩).mpr m⟩
    have v := (absVal x y).mp h
    have v' := (absVal (a X) (b X)).mp (hab X).2
    rw [eq] at v
    have e : y = b X := Subtype.ext (graphUnique graph v v')
    refine ⟨?_,fun i => ?_⟩
    · change ∀ z, B.r z y → B.r z B.support
      rw [hr]
      exact fun z hz => (out _ _ v).2.1 _ hz
    rw [e]
    rfl
  refine ⟨F,⟨fun X => ⟨a X,b X,(hab X).1,read X _ _ (hab X).1 (hab X).2,(hab X).2⟩,?_⟩,read⟩
  intro z hz
  rw [hr] at hz
  obtain ⟨x,xd,y,k⟩ := graph.2 z.val hz
  obtain ⟨sx,hx⟩ := (dom x).mp xd
  let X : S := ⟨x,sx⟩
  let Y : S := ⟨y,(out x y ⟨z.val,hz,k⟩).1⟩
  have subx : ∀ w, B.r w X → B.r w B.κ := by
    rw [hr]
    exact fun w hw => hx _ hw
  let W : (supplier B).Input := ⟨{i | B.r i.val X}, X, subx, fun _ => Iff.rfl⟩
  have n : Names X W.val := ⟨subx,fun _ => Iff.rfl⟩
  refine ⟨W,X,Y,n,read W X Y n ((absVal X Y).mpr ⟨z.val,hz,k⟩),?_⟩
  rw [hr]
  exact pairDown tr (i := X) (j := Y) (z := z) k
end SupplierModel

namespace SupplierModel
open Core.Absolute
open ExtenderTruth (Fn value ground readVal atom)
variable {S P : Set M} {B : PreExtender.Base S P} {p : M}

/-- Common ambient coordinates of a change of base. -/
structure Frame (E : M → M → Prop) {S P : Set M} (B : PreExtender.Base S P) (p : M) : Prop where
  supply : Down E S
  parent : Down E P
  sr : B.r = sub E S
  ps : B.s = sub E P
  same : B.cut.val = B.κ.val
  identify : ∀ x, (B.identify x).val.val = x.val.val
  pk : Coding E p B.κ.val
  pr : Coding E p B.support.val
  small : ∀ x y, Pair E p x.val.val y.val.val (B.small.pair x y).val.val
  large : ∀ x y, Pair E p x.val.val y.val.val (B.large.pair x y).val.val

namespace Frame
omit Z [Nonempty M]
variable (e : Frame E B p)
include e

theorem supplier : Frame E (ChangeBase.supplier B) p :=
  ⟨e.supply,e.supply,e.sr,e.sr,rfl,fun _ => rfl,e.pk,e.pr,e.small,e.large⟩

theorem smallMem (x : B.K) : E x.val.val B.κ.val := by
  have h := x.property
  rw [congrFun e.sr x.val] at h
  exact h

theorem largeMem (x : B.Lg) : E x.val.val B.support.val := by
  have h := x.property
  rw [congrFun e.sr x.val] at h
  exact h

def coord (x : M) (hx : E x B.κ.val) : B.K :=
  ⟨⟨x,e.supply _ _ hx B.κ.property⟩,by rw [e.sr]; exact hx⟩

def seed (x : M) (hx : E x B.support.val) : B.Lg :=
  ⟨⟨x,e.supply _ _ hx B.support.property⟩,by rw [e.sr]; exact hx⟩

theorem functionGraph (f : Fn B) : graphOn E f.val.val B.κ.val := by
  rw [← e.same]
  apply (graphIff e.parent f.val B.cut).mp
  rw [← e.ps]
  exact f.property

theorem read (f : Fn B) (x : B.K) : graphValue E f.val.val x.val.val (value f x).val := by
  have h : graphValue (sub E P) f.val (ground x) (value f x) := by
    rw [← e.ps]
    exact readVal f x
  have v := (valueIff e.parent _ _ _).mp h
  rw [← e.identify x]
  exact v

theorem binary (R : M → M → Prop) (f h : Fn B) (X : S)
    (A : B.Input) (n : PreExtender.Names X A.val) :
    Binary E p B.κ.val X.val (fun i j => ∃ x y,
      graphValue E f.val.val i x ∧ graphValue E h.val.val j y ∧ R x y) ↔
      ∀ t : Fin 2 → B.K, R (value f (t 0)).val (value h (t 1)).val ↔
        B.small.pair (t 0) (t 1) ∈ A.val := by
  have eqn (x y : B.K) :
      E (B.small.pair x y).val.val X.val ↔ B.small.pair x y ∈ A.val :=
    (iff_of_eq (congrFun (congrFun e.sr (B.small.pair x y).val) X).symm).trans (n.2 _)
  have vals (x y : B.K) :
      (∃ u v, graphValue E f.val.val x.val.val u ∧ graphValue E h.val.val y.val.val v ∧ R u v) ↔
        R (value f x).val (value h y).val := by
    constructor
    · rintro ⟨u,v,hu,hv,r⟩
      rwa [← graphUnique (e.functionGraph f) hu (e.read f x),
        ← graphUnique (e.functionGraph h) hv (e.read h y)]
    exact fun r => ⟨_,_,e.read f x,e.read h y,r⟩
  constructor
  · intro q t
    exact (vals _ _).symm.trans ((q _ _ _ (e.smallMem (t 0)) (e.smallMem (t 1))
      (e.small _ _)).symm.trans (eqn _ _))
  intro q i j z hi hj ij
  let x := e.coord i hi
  let y := e.coord j hj
  rw [(e.pk.2.1 i j hi hj).unique ij (e.small x y)]
  exact (eqn x y).trans ((q ![x,y]).symm.trans (vals x y).symm)

theorem atomTest {F : PreExtender.Short B} {G : S} (graph : PreExtender.Graph F G)
    (R : M → M → Prop) (f h : Fn B) (a b : B.Lg) :
    atom F (fun x y => R x.val y.val) (f,a) (h,b) ↔
      Atom E p B.κ.val G.val R f.val.val a.val.val h.val.val b.val.val := by
  have atSeed (A : B.Input) (Y : S) (ny : PreExtender.Names Y (F.image A)) :
      E (B.large.pair a b).val.val Y.val ↔ B.large.pair a b ∈ F.image A :=
    (iff_of_eq (congrFun (congrFun e.sr (B.large.pair a b).val) Y).symm).trans (ny.2 _)
  constructor
  · rintro ⟨D,⟨A,hA,hD⟩,hit⟩
    obtain ⟨X,Y,nx,ny,g⟩ := graph.1 A
    rw [e.sr] at g
    exact ⟨X.val,Y.val,_,(valueIff e.supply _ _ _).mp g,e.large a b,
      (atSeed A Y ny).mpr ((hD ![a,b]).mp hit),(binary e R f h X A nx).mpr hA⟩
  rintro ⟨X,Y,z,⟨t,tg,kt⟩,pair,hit,hx⟩
  let T : S := ⟨t,e.supply _ _ tg G.property⟩
  have tg' : B.r T G := by rw [e.sr]; exact tg
  obtain ⟨A,U,V,nu,nv,k'⟩ := graph.2 T tg'
  rw [e.sr] at k'
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique kt (pairUp e.supply k')
  rw [(e.pr.2.1 _ _ (e.largeMem a) (e.largeMem b)).unique pair (e.large a b)] at hit
  exact ⟨fun t => B.large.pair (t 0) (t 1) ∈ F.image A,
    ⟨A,(binary e R f h U A nu).mp hx,fun _ => Iff.rfl⟩,(atSeed A V nv).mp hit⟩
end Frame
end SupplierModel

namespace SupplierModel.Frame
open Core.Absolute
open ExtenderTruth (Fn value ground atom)
omit Z [Nonempty M]
variable {S P : Set M} {B : PreExtender.Base S P} {p : M}
    (e : Frame E B p)
include e

def fn (x : M) (xp : x ∈ P) (h : graphOn E x B.κ.val) : Fn B :=
  ⟨⟨x,xp⟩,by
    rw [e.ps]
    apply (graphIff e.parent _ _).mpr
    rw [e.same]
    exact h⟩

theorem atomEq {F : PreExtender.Short B} {G : S} (graph : PreExtender.Graph F G)
    (f h : Fn B) (a b : B.Lg) :
    atom F Eq (f,a) (h,b) ↔
      Atom E p B.κ.val G.val Eq f.val.val a.val.val h.val.val b.val.val := by
  have eq : (Eq : P → P → Prop) = (fun x y : P => x.val = y.val) := by
    funext x y
    exact propext Subtype.val_inj.symm
  rw [eq]
  exact e.atomTest graph Eq f h a b

theorem atomMem {F : PreExtender.Short B} {G : S} (graph : PreExtender.Graph F G)
    (f h : Fn B) (a b : B.Lg) :
    atom F B.s (f,a) (h,b) ↔
      Atom E p B.κ.val G.val E f.val.val a.val.val h.val.val b.val.val := by
  exact (iff_of_eq (congrArg (fun R => atom F R (f,a) (h,b)) e.ps)).trans
    (e.atomTest graph E f h a b)

theorem identity (I : Fn B) : (∀ x, value I x = ground x) ↔
    ∀ i, E i B.κ.val → graphValue E I.val.val i i := by
  constructor
  · intro ident i hi
    let x := e.coord i hi
    have h := e.read I x
    rw [ident x,ground,e.identify x] at h
    exact h
  intro id x
  apply Subtype.ext
  exact (graphUnique (e.functionGraph I) (e.read I x) (id _ (e.smallMem x))).trans
    (e.identify x).symm

theorem present {F : PreExtender.Short (ChangeBase.supplier B)} {G : S}
    (graph : PreExtender.Graph F G) (X : S) (subX : setIncl E X.val B.support.val) :
    Present E S p B.κ.val B.support.val G.val X.val ↔ Iteration.Present F X := by
  constructor
  · rintro ⟨I,f,a,si,gi,id,sf,gf,ar,eqn⟩
    let I' := e.supplier.fn I si gi
    let f' := e.supplier.fn f sf gf
    let a' := e.supplier.seed a ar
    refine ⟨I',(f',a'),(e.supplier.identity I').mpr id,?_⟩
    rintro ⟨h,b⟩
    refine (e.supplier.atomMem graph h f' b a').trans
      ((eqn _ _ h.val.property (e.supplier.functionGraph h) (e.supplier.largeMem b)).trans ?_)
    constructor
    · rintro ⟨c,cx,eq⟩
      let C := e.supplier.seed c (subX c cx)
      refine ⟨C,?_,(e.supplier.atomEq graph h I' b C).mpr eq⟩
      exact (iff_of_eq (congrFun (congrFun e.sr C.val) X)).mpr cx
    rintro ⟨c,cx,eq⟩
    exact ⟨c.val.val,(iff_of_eq (congrFun (congrFun e.sr c.val) X)).mp cx,
      (e.supplier.atomEq graph h I' b c).mp eq⟩
  rintro ⟨I,⟨f,a⟩,ident,eqn⟩
  refine ⟨I.val.val,f.val.val,a.val.val,I.val.property,e.supplier.functionGraph I,
    (e.supplier.identity I).mp ident,f.val.property,e.supplier.functionGraph f,
    e.supplier.largeMem a,?_⟩
  intro h b sh gh br
  let H := e.supplier.fn h sh gh
  let B' := e.supplier.seed b br
  refine (e.supplier.atomMem graph H f B' a).symm.trans ((eqn (H,B')).trans ?_)
  constructor
  · rintro ⟨c,cx,eq⟩
    exact ⟨c.val.val,(iff_of_eq (congrFun (congrFun e.sr c.val) X)).mp cx,
      (e.supplier.atomEq graph H I B' c).mp eq⟩
  rintro ⟨c,cx,eq⟩
  let C := e.supplier.seed c (subX c cx)
  exact ⟨C,(iff_of_eq (congrFun (congrFun e.sr C.val) X)).mpr cx,
    (e.supplier.atomEq graph H I B' C).mpr eq⟩

theorem missing {F : PreExtender.Short (ChangeBase.supplier B)} {G : S}
    (graph : PreExtender.Graph F G) (d : S) (sd : setIncl E d.val B.support.val) :
    Missing E S p B.κ.val B.support.val G.val d.val ↔ Iteration.Missing F d := by
  have subX (x : S) : (∀ z, B.r z x → B.r z d) ↔ setIncl E x.val d.val := by
    rw [e.sr]
    exact inclIff e.supply x d
  constructor
  · rintro ⟨X,sx,xd,no⟩
    let x : S := ⟨X,sx⟩
    exact ⟨x,(subX x).mpr xd,fun h =>
      no ((e.present graph x (fun z hz => sd z (xd z hz))).mpr h)⟩
  rintro ⟨x,xd,no⟩
  have subx := (subX x).mp xd
  exact ⟨x.val,x.property,subx,fun h =>
    no ((e.present graph x (fun z hz => sd z (subx z hz))).mp h)⟩
end SupplierModel.Frame

namespace SupplierModel
open Core.Absolute

def Built (E : M → M → Prop) (S P : Set M) (k r g : M) :=
  ∃ (s : S.Nonempty) (_q : P.Nonempty) (B : PreExtender.Base S P)
    (H : PreExtender.Extender (ChangeBase.supplier B)) (F : PreExtender.Short B) (p : M),
    Frame E B p ∧ B.κ.val = k ∧ B.support.val = r ∧ H.graph.val = g ∧
    ChangeBase.Agree B ∧ ChangeBase.Uses H.toShort F ∧ PreExtender.Graph F H.graph ∧
    ExtenderTruth.Fragment B ∧ ExtenderTruth.Fragment (ChangeBase.supplier B) ∧
    Iteration.Inaccessible (stage E S s) B.support ∧ Iteration.Missing H.toShort B.support ∧
    ∀ d, B.r d B.support → ¬ Iteration.Missing H.toShort d

omit Z [Nonempty M] in
theorem Built.supplier {S P : Set M} {k r g : M} (h : Built E S P k r g) :
    Supplier E S P k r g := by
  obtain ⟨s,q,B,H,F,_,frame,bk,br,hg,rest⟩ := h
  exact ⟨s,q,B,H,F,frame.sr,frame.ps,bk,frame.same.trans bk,br,hg,frame.identify,rest⟩

theorem supplierOf {S P : Set M} {k r g : M} (ωo : Omega.leastInductive E o)
    (sm : SetTheory.transitiveModel E S Core.ZFC) (pm : SetTheory.transitiveModel E P Core.ZFC)
    (legal : Legal E S P o k r g)
    (finiteLaws : ∀ (B : PreExtender.Base S P) (p G : S), Frame E B p.val →
      Preserves E S o p.val B.κ.val B.support.val G.val →
      ∀ F, ActionGraph B G F → PreExtender.Preserves (ChangeBase.supplier B) F)
    (fragment : ∀ (B : PreExtender.Base S P) (p : S), Frame E B p.val →
      ChangeBase.Agree B → ExtenderTruth.Fragment B) : Built E S P k r g := by
  obtain ⟨sk,sr,sg,pk,kr,subsets,inacc,p,sp,ck,cr,pres,comp,miss,least⟩ := legal
  let _ : Nonempty S := ⟨⟨k,sk⟩⟩
  have zf : modelsZF (sub E S) := fun σ h => sm.2.2 σ (.inr h)
  let K : S := ⟨k,sk⟩
  let R : S := ⟨r,sr⟩
  let G : S := ⟨g,sg⟩
  let L : P := ⟨k,pk⟩
  let J : S := ⟨p,sp⟩
  obtain ⟨B,bs,bp,bk,br,bl,ident,agreement,small,large⟩ :=
    base Z sm.2.1 pm.2.1 zf K R J L rfl kr ck cr subsets
  have same : B.cut.val = B.κ.val := by rw [bl,bk]
  have ck' : Coding E p B.κ.val := by rw [bk]; exact ck
  have cr' : Coding E p B.support.val := by rw [br]; exact cr
  have frame : Frame E B p := ⟨sm.2.1,pm.2.1,bs,bp,same,ident,ck',cr',small,large⟩
  have pres' : Preserves E S o p B.κ.val B.support.val G.val := by rw [bk,br]; exact pres
  obtain ⟨F,graph,_⟩ := action Z sm.2.1 bs pres'
  have laws := finiteLaws B J G frame pres' F graph
  let short : PreExtender.Short (ChangeBase.supplier B) := ⟨F,laws⟩
  have hg : PreExtender.Graph short G := graph.graph laws
  have cmp : Complete E S o p B.κ.val B.support.val G.val := by rw [bk,br]; exact comp
  have ic : PreExtender.InternalComplete short :=
    BranchCoding.internalComplete Z sm.2.1 zf ωo bs hg ck' small large cmp
  let H : PreExtender.Extender (ChangeBase.supplier B) := ⟨short,G,hg,ic⟩
  obtain ⟨T,uses,gt⟩ := ChangeBase.transfer agreement short
  have zfc : SetTheory.models B.r Core.ZFC := by
    rw [bs]
    exact sm.2.2
  refine ⟨sm.1,pm.1,B,H,T,p,frame,congrArg Subtype.val bk,
    congrArg Subtype.val br,rfl,agreement,uses,gt _ hg,fragment B J frame agreement,
    ChangeBase.supplyingFragment zfc,?_,?_,?_⟩
  · rw [br]
    exact inaccessible Z sm.2.1 sm.1 ωo zf R inacc
  · apply (frame.missing hg B.support (fun _ => id)).mp
    rw [bk,br]
    exact miss
  intro d dr md
  have ds : E d.val B.support.val := (iff_of_eq (congrFun (congrFun bs d) B.support)).mp dr
  have bad := (frame.missing hg d (cr'.1.1 d.val ds)).mpr md
  rw [br] at ds
  rw [bk,br] at bad
  exact least d.val ds bad
end SupplierModel

namespace SupplierModel
open Core.Absolute
open ExtenderTruth (Fn value ground Ult name edge laws)

/-- Quotient facts that precede the proof that every rank cut is exact.
They give an elementary map without using the new stage's evaluation invariant. -/
structure QuotientFacts (E : M → M → Prop) (o t i j b k r g : M) : Prop where
  names : ∀ f a, Valid E (Domain E o t b) k r f a → ∃! x, QuotientName E o t i f a x
  exactDomain : ∀ x, Domain E o t j x ↔ ∃ f a, QuotientName E o t i f a x
  legalNames : ∀ f a x, QuotientName E o t i f a x → Valid E (Domain E o t b) k r f a
  tests : ∀ p, Coding E p k → Coding E p r → ∀ f a x h c y,
    QuotientName E o t i f a x → QuotientName E o t i h c y →
    (x = y ↔ Atom E p k g Eq f a h c) ∧ (E x y ↔ Atom E p k g E f a h c)
  constants : ∀ x y, Map E o t b j x y ↔
    ∃ f, graphOn E f k ∧ (∀ z, E z k → graphValue E f z x) ∧ QuotientName E o t i f k y
  total : ∀ x, Domain E o t b x → ∃! y, Map E o t b j x y

omit Z [Nonempty M] in
theorem presentationOf {i j b k r g : M}
    (built : Built E (Domain E o t i) (Domain E o t b) k r g)
    (real : QuotientFacts E o t i j b k r g) : Presentation E o t i j b k r g := by
  let S : Set M := Domain E o t i
  let P : Set M := Domain E o t b
  let T : Set M := Domain E o t j
  change Built E S P k r g at built
  obtain ⟨s,q,B,H,F,p,e,bk,br,hg,agree,uses,graph,fr,_,inacc,miss,least⟩ := built
  let rank : ExtenderTruth.Rep B → Ordinal.{u} := fun _ => 0
  have L := laws fr F rank
  have pk : Coding E p k := bk ▸ e.pk
  have pr : Coding E p r := br ▸ e.pr
  have val (x : ExtenderTruth.Rep B) : Valid E P k r x.1.val.val x.2.val.val :=
    ⟨x.1.val.property,bk ▸ e.functionGraph x.1,br ▸ e.largeMem x.2⟩
  choose v hv using fun x => (real.names _ _ (val x)).exists
  let point (x : ExtenderTruth.Rep B) : T :=
    ⟨v x,(real.exactDomain _).mpr ⟨_,_,hv x⟩⟩
  have eqn (x y : ExtenderTruth.Rep B) :
      point x = point y ↔ name F rank x = name F rank y := by
    have u := e.atomEq graph x.1 y.1 x.2 y.2
    rw [bk,hg] at u
    exact Subtype.ext_iff.trans (((real.tests p pk pr _ _ _ _ _ _ (hv x) (hv y)).1.trans
      u.symm).trans (L.equal x y).symm)
  have mem (x y : ExtenderTruth.Rep B) :
      E (point x).val (point y).val ↔ edge F rank (name F rank x) (name F rank y) := by
    have u := e.atomMem graph x.1 y.1 x.2 y.2
    rw [bk,hg] at u
    exact ((real.tests p pk pr _ _ _ _ _ _ (hv x) (hv y)).2.trans
      u.symm).trans (L.member x y).symm
  let pick (u : Ult F rank) := u.property.choose
  have hpick (u : Ult F rank) : name F rank (pick u) = u := Subtype.ext u.property.choose_spec
  let move (u : Ult F rank) := point (pick u)
  have mv (x) : move (name F rank x) = point x := (eqn _ _).mpr (hpick _)
  have bij : Function.Bijective move := by
    constructor
    · intro u w h
      exact (hpick u).symm.trans (((eqn _ _).mp h).trans (hpick w))
    intro y
    obtain ⟨f,a,ny⟩ := (real.exactDomain y.val).mp y.property
    obtain ⟨df,gf,ar⟩ := real.legalNames _ _ _ ny
    let x : ExtenderTruth.Rep B := (e.fn f df (bk.symm ▸ gf),e.seed a (br.symm ▸ ar))
    refine ⟨name F rank x,(mv x).trans (Subtype.ext ?_)⟩
    exact (real.names _ _ (val x)).unique (hv x) ny
  let iso := Equiv.ofBijective move bij
  have same (u w : Ult F rank) : edge F rank u w ↔ E (iso u).val (iso w).val := by
    have m := mem (pick u) (pick w)
    rw [hpick,hpick] at m
    exact m.symm
  obtain ⟨c,h,hc,he,el,_⟩ := L.embedding
  have w : T.Nonempty := ⟨_,(move (h B.cut)).property⟩
  let A : Iteration.Active (stage E S s) (stage E P q) (stage E T w) :=
    ⟨B,e.sr,e.ps,agree,H,F,uses,fr,rank,iso,UP.isoTruth _ _ move bij same,c,hc⟩
  have names (f : Fn B) (a : B.Lg) :
      QuotientName E o t i f.val.val a.val.val (move (name F rank (f,a))).val := by
    rw [mv]
    exact hv (f,a)
  refine ⟨s,q,w,A,⟨inacc,miss,fun d hd => least d ((iff_of_eq (congrFun (congrFun e.sr d) B.support)).mpr hd)⟩,bk,e.same.trans bk,br,hg,e.identify,names,?_,?_⟩
  · intro x y
    have mx : Map E o t b j x.val (A.map x).val := by
      have nx := names (c x) ⟨B.κ,B.lt⟩
      change QuotientName E o t i (c x).val.val B.κ.val (A.map x).val at nx
      rw [bk] at nx
      refine (real.constants _ _).mpr ⟨(c x).val.val,bk ▸ e.functionGraph (c x),?_,nx⟩
      intro z hz
      let l := e.coord z (bk.symm ▸ hz)
      have v' := e.read (c x) l
      rw [congrArg Subtype.val (hc x l)] at v'
      exact v'
    exact ⟨fun m => Subtype.ext ((real.total _ x.property).unique mx m),fun eq => eq ▸ mx⟩
  · have mapEq : A.map = iso ∘ h := by
      funext x
      exact congrArg iso (he x ⟨B.κ,B.lt⟩).symm
    rw [mapEq,← A.parent]
    exact fun _ φ v => (el φ v).trans (A.iso φ (h ∘ v))

omit Z [Nonempty M] in
theorem presentation {i j b k r g : M}
    (built : Built E (Domain E o t i) (Domain E o t b) k r g)
    (real : Realizes E o t i j b k r g) : Presentation E o t i j b k r g :=
  presentationOf built ⟨real.names,real.exactDomain,real.legalNames,real.tests,real.constants,
    real.extended.1.total b j (.inr rfl) real.extended.2.1⟩
end SupplierModel

open SupplierModel

namespace Standard
open Core.Absolute
open PreExtender (tuple)

structure Numerals (E : M → M → Prop) (S : Set M) (o : M) (ν : ℕ → M) : Prop where
  zero : InternalIteration.Zero E (ν 0)
  step : ∀ n, Next E (ν n) (ν (n+1))
  mem : ∀ n, E (ν n) o
  inside : ∀ n, ν n ∈ S

theorem numerals {S : Set M} (ωo : Omega.leastInductive E o)
    (sm : SetTheory.transitiveModel E S Core.ZFC) : ∃ ν, Numerals E S o ν := by
  let _ : Nonempty S := ⟨⟨_,sm.1.choose_spec⟩⟩
  obtain ⟨w,wo,_⟩ := BranchCoding.omegaInside Z sm.2.1 ωo (fun σ h => sm.2.2 σ (.inr h))
  obtain ⟨z,hz,zero⟩ := ωo.1.1
  let N := {x // E x o}
  have suc (x : N) : ∃ y : N, Next E x.val y.val := by
    obtain ⟨y,hy,n⟩ := ωo.1.2 _ x.property
    exact ⟨⟨y,hy⟩,n⟩
  choose f hf using suc
  let ν (n : ℕ) : N := Nat.rec ⟨z,hz⟩ (fun _ => f) n
  exact ⟨fun n => (ν n).val,zero,fun n => hf (ν n),fun n => (ν n).property,
    fun n => sm.2.1 _ _ (ν n).property (wo ▸ w.property)⟩

def Word (E : M → M → Prop) (ν : ℕ → M) {n : ℕ} (t : Fin n → M) (f : M) :=
  graphOn E f (ν n) ∧ ∀ i, graphValue E f (ν i.val) (t i)

variable {S : Set M} {ν : ℕ → M} (N : Numerals E S o ν)
include N

omit Z [Nonempty M] in
theorem lt {a b : ℕ} (ab : a < b) : E (ν a) (ν b) := by
  induction b with
  | zero => exact (Nat.not_lt_zero a ab).elim
  | succ b ih =>
    rw [N.step b]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ab) with h|rfl
    · exact .inl (ih h)
    exact .inr rfl

omit Z [Nonempty M] in
theorem index {n : ℕ} {x : M} (h : E x (ν n)) : ∃ i : Fin n, x = ν i.val := by
  induction n with
  | zero => exact (N.zero x h).elim
  | succ n ih =>
    rcases (N.step n x).mp h with h|rfl
    · obtain ⟨i,e⟩ := ih h
      exact ⟨i.castSucc,e⟩
    exact ⟨Fin.last n,rfl⟩

omit Z [Nonempty M] in
theorem into {n : ℕ} {t : Fin n → M} {f a : M} (h : Word E ν t f)
    (ha : ∀ i, E (t i) a) : Into E f (ν n) a := by
  refine ⟨h.1,fun x y g => ?_⟩
  obtain ⟨i,rfl⟩ := index N ((h.1.1.1 x).mpr ⟨y,g⟩)
  rw [graphUnique h.1 g (h.2 i)]
  exact ha i

omit Z [Nonempty M] in
theorem word {n : ℕ} (sm : SetTheory.transitiveModel E S Core.ZFC)
    (t : Fin n → M) (st : ∀ i, t i ∈ S) : ∃ f, f ∈ S ∧ Word E ν t f := by
  let _ : Nonempty S := ⟨⟨_,N.inside 0⟩⟩
  have zf : modelsZF (sub E S) := fun σ h => sm.2.2 σ (.inr h)
  let v (i) : S := ⟨ν i,N.inside i⟩
  have step (n) : Next (sub E S) (v n) (v (n+1)) := fun x =>
    (N.step n x.val).trans (or_congr Iff.rfl (show x.val = (v n).val ↔ x = v n from Subtype.val_inj))
  induction n with
  | zero =>
    exact ⟨ν 0,N.inside 0,emptyGraph N.zero,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f,sf,g,read⟩ := ih (fun i => t i.castSucc) (fun i => st i.castSucc)
    let F : S := ⟨f,sf⟩
    let X (i) : S := ⟨t i,st i⟩
    obtain ⟨G,gg,last,prev⟩ := appendGraph zf ((graphIff sm.2.1 F (v n)).mpr g)
      (step n) (X (Fin.last n))
    refine ⟨G.val,G.property,(graphIff sm.2.1 G (v (n+1))).mp gg,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (valueIff sm.2.1 _ _ _).mp last
    exact (valueIff sm.2.1 G (v j.val) (X j.castSucc)).mp
      ((prev (v j.val) (lt N j.isLt) _).mpr
        ((valueIff sm.2.1 F (v j.val) (X j.castSucc)).mpr (read j)))

/-- A Lean positive tuple in a segment equipped with the coded pairing. -/
structure Segment (E : M → M → Prop) (p a : M) (X : Type u) where
  val : X → M
  pair : X → X → X
  mem : ∀ x, E (val x) a
  onto : ∀ z, E z a → ∃ x, val x = z
  code : ∀ x y, Pair E p (val x) (val y) (val (pair x y))
  coding : Coding E p a

variable {X : Type u} {p a : M} (K : Segment E p a X)
include K

theorem run (n : ℕ) (t : Fin (n+1) → X) {f : M}
    (read : ∀ i : Fin (n+1), graphValue E f (ν i.val) (K.val (t i))) :
    ∃ c, Fold E p a f (ν (n+1)) c ∧ graphValue E c (ν n) (K.val (tuple K.pair n t)) := by
  induction n with
  | zero =>
    obtain ⟨c,g,v,_⟩ := appendGraph Z (emptyGraph N.zero) (N.step 0) (K.val (t 0))
    have only0 (i) (h : E i (ν 1)) := ((N.step 0 i).mp h).resolve_left (N.zero i)
    refine ⟨c,⟨⟨g,?_⟩,?_⟩,v⟩
    · intro i y iy
      rw [only0 i ((g.1.1 i).mpr ⟨y,iy⟩)] at iy
      rw [graphUnique g iy v]
      exact K.mem _
    intro i hi
    rw [only0 i hi]
    exact ⟨_,_,read 0,v,fun _ => rfl,fun j h => (N.zero j ((h j).mpr (.inr rfl))).elim⟩
  | succ n ih =>
    obtain ⟨c,⟨⟨g,into'⟩,fold⟩,v⟩ := ih (fun i => t i.castSucc) (fun i => read i.castSucc)
    obtain ⟨d,gd,last,prev⟩ := appendGraph Z g (N.step (n+1)) (K.val (tuple K.pair (n+1) t))
    refine ⟨d,⟨⟨gd,?_⟩,?_⟩,last⟩
    · intro i y iy
      rcases (N.step (n+1) i).mp ((gd.1.1 i).mpr ⟨y,iy⟩) with h|rfl
      · exact into' i y ((prev i h y).mp iy)
      rw [graphUnique gd iy last]
      exact K.mem _
    intro i hi
    rcases (N.step (n+1) i).mp hi with h|rfl
    · obtain ⟨x,y,gx,gy,z,s⟩ := fold i h
      refine ⟨x,y,gx,(prev i h y).mpr gy,z,fun j ji => ?_⟩
      obtain ⟨u,gu,q⟩ := s j ji
      exact ⟨u,(prev j ((g.1.1 j).mpr ⟨u,gu⟩) _).mpr gu,q⟩
    have nn := lt N (Nat.lt_succ_self n)
    refine ⟨_,_,read (Fin.last (n+1)),last,fun z => (z _ nn).elim,fun j ji => ?_⟩
    obtain rfl := prevUnique Z (N.step n) ji
    exact ⟨_,(prev _ nn _).mpr v,K.code _ _⟩

omit Z [Nonempty M] in
theorem lastCode {f c d : M} (gf : graphOn E f d) (fold : Fold E p a f d c)
    (n : ℕ) (t : Fin (n+1) → X)
    (read : ∀ i : Fin (n+1), graphValue E f (ν i.val) (K.val (t i))) :
    graphValue E c (ν n) (K.val (tuple K.pair n t)) := by
  induction n with
  | zero =>
    obtain ⟨x,y,fx,cy,z,_⟩ := fold.2 (ν 0) ((gf.1.1 _).mpr ⟨_,read 0⟩)
    rw [z N.zero,graphUnique gf fx (read 0)] at cy
    exact cy
  | succ n ih =>
    have v := ih (fun i => t i.castSucc) (fun i => read i.castSucc)
    have r := read (Fin.last (n+1))
    obtain ⟨x,y,fx,cy,_,step⟩ := fold.2 (ν (n+1)) ((gf.1.1 _).mpr ⟨_,r⟩)
    obtain ⟨z,cz,q⟩ := step (ν n) (N.step n)
    rw [graphUnique gf fx r,graphUnique fold.1.1 cz v] at q
    rw [(K.coding.2.1 _ _ (K.mem _) (K.mem _)).unique q (K.code _ _)] at cy
    exact cy

theorem codeWord {n : ℕ} {t : Fin (n+1) → X} {f : M} (h : Word E ν (K.val ∘ t) f) :
    Tuple E p a (ν (n+1)) f (K.val (tuple K.pair n t)) := by
  obtain ⟨c,fold,v⟩ := run Z N K n t h.2
  exact ⟨into N h (fun _ => K.mem _),c,ν n,N.step n,fold,v⟩

theorem uniqueCode {n : ℕ} {t : Fin (n+1) → X} {f y : M} (h : Word E ν (K.val ∘ t) f)
    (c : Tuple E p a (ν (n+1)) f y) : y = K.val (tuple K.pair n t) := by
  obtain ⟨_,_,_,step,fold,v⟩ := c
  obtain rfl := prevUnique Z (N.step n) step
  exact graphUnique fold.1.1 v (lastCode N K h.1 fold n t h.2)

variable (sm : SetTheory.transitiveModel E S Core.ZFC) (sa : a ∈ S)
include sm sa

omit Z [Nonempty M] in
theorem wordOf {n : ℕ} (t : Fin n → X) : ∃ f, f ∈ S ∧ Word E ν (K.val ∘ t) f :=
  word N sm _ (fun _ => sm.2.1 _ _ (K.mem _) sa)

theorem subst {n m : ℕ} {f U V : M} (u : Fin (n+1) → Fin (m+1))
    (hf : Word E ν (fun i => ν (u i).val) f)
    (s : Substitution E S p a (ν (n+1)) (ν (m+1)) f U V)
    (t : Fin (m+1) → X) :
    E (K.val (tuple K.pair m t)) V ↔ E (K.val (tuple K.pair n (t ∘ u))) U := by
  obtain ⟨l,sl,hl⟩ := wordOf N K sm sa t
  rw [s l _ sl (codeWord Z N K hl)]
  constructor
  · rintro ⟨w,y,_,c,hy,read⟩
    have hw : Word E ν (K.val ∘ (t ∘ u)) w :=
      ⟨c.1.1,fun i => read _ _ _ (hf.2 i) (hl.2 (u i))⟩
    rwa [← uniqueCode Z N K hw c]
  intro h
  obtain ⟨w,sw,hw⟩ := wordOf N K sm sa (t ∘ u)
  refine ⟨w,_,sw,codeWord Z N K hw,h,?_⟩
  intro i j z ij jz
  obtain ⟨b,rfl⟩ := index N ((hf.1.1.1 i).mpr ⟨j,ij⟩)
  obtain rfl := graphUnique hf.1 ij (hf.2 b)
  rw [graphUnique hl.1 jz (hl.2 (u b))]
  exact hw.2 b

theorem proj {n : ℕ} {U V : M} (i : Fin (n+1))
    (s : Projection E S p a (ν (n+1)) (ν i.val) U V)
    (t : Fin (n+1) → X) :
    E (K.val (tuple K.pair n t)) V ↔
      ∃ z : X, E (K.val z) (K.val (t i)) ∧
        E (K.val (tuple K.pair (n+1) (Fin.snoc (α := fun _ => X) t z))) U := by
  obtain ⟨l,sl,hl⟩ := wordOf N K sm sa t
  have last (z : X) : tuple K.pair (n+1) (Fin.snoc (α := fun _ => X) t z) =
      K.pair (tuple K.pair n t) z := by
    simp only [PreExtender.tuple,Fin.snoc_castSucc,Fin.snoc_last]
  rw [s l _ sl (codeWord Z N K hl)]
  constructor
  · rintro ⟨b,z,w,hb,zb,hp,hw⟩
    have e : b = K.val (t i) := graphUnique hl.1 hb (hl.2 i)
    subst b
    obtain ⟨x,rfl⟩ := K.onto z (K.coding.1.1 _ (K.mem (t i)) z zb)
    refine ⟨x,zb,?_⟩
    rw [last,← (K.coding.2.1 _ _ (K.mem _) (K.mem x)).unique hp (K.code _ x)]
    exact hw
  rintro ⟨z,zt,hz⟩
  rw [last] at hz
  exact ⟨_,_,_,hl.2 i,zt,K.code _ _,hz⟩
end Standard

namespace SupplierModel.Frame
open Core.Absolute Standard
open PreExtender (tuple)
variable {S P : Set M} {p G : S} {B : PreExtender.Base S P}
    {F : (ChangeBase.supplier B).Action}
    (e : Frame E B p.val) (pres : Preserves E S o p.val B.κ.val B.support.val G.val)
    (ag : ActionGraph B G F)
include e

def smallSegment : Segment E p.val B.κ.val B.K :=
  ⟨fun x => x.val.val,B.small.pair,e.smallMem,fun z hz => ⟨e.coord z hz,rfl⟩,e.small,e.pk⟩
def largeSegment : Segment E p.val B.support.val B.Lg :=
  ⟨fun x => x.val.val,B.large.pair,e.largeMem,fun z hz => ⟨e.seed z hz,rfl⟩,e.large,e.pr⟩

omit Z [Nonempty M] in
theorem pairRel {X Y : M} (q : M → M → Prop)
    (x : Binary E p.val B.κ.val X q) (y : Binary E p.val B.support.val Y q) (n : ℕ)
    (t : Fin (n+2) → B.K) (s : Fin (n+2) → B.Lg) :
    (E (tuple B.small.pair (n+1) t).val.val X ↔
      q (tuple B.small.pair n (fun i => t i.castSucc)).val.val (t (Fin.last (n+1))).val.val) ∧
    (E (tuple B.large.pair (n+1) s).val.val Y ↔
      q (tuple B.large.pair n (fun i => s i.castSucc)).val.val (s (Fin.last (n+1))).val.val) :=
  ⟨x _ _ _ (e.smallMem _) (e.smallMem _) (e.small _ _),
    y _ _ _ (e.largeMem _) (e.largeMem _) (e.large _ _)⟩

include ag
omit Z [Nonempty M] in
theorem maps {n : ℕ} (A : (Fin (n+1) → B.K) → Prop) (D : (Fin (n+1) → B.Lg) → Prop) :
    (ChangeBase.supplier B).Maps F (n+1) A D ↔
      ∃ X Y, graphValue E G.val X Y ∧
        (∀ t, A t ↔ E (tuple B.small.pair n t).val.val X) ∧
        ∀ t, D t ↔ E (tuple B.large.pair n t).val.val Y := by
  have eqn (W : (ChangeBase.supplier B).Input) (x y : S)
      (nx : PreExtender.Names x W.val) (ny : PreExtender.Names y (F W)) :
      (∀ i : B.K, i ∈ W.val ↔ E i.val.val x.val) ∧
      (∀ i : B.Lg, i ∈ F W ↔ E i.val.val y.val) :=
    ⟨fun i => (nx.2 i).symm.trans (iff_of_eq (congrFun (congrFun e.sr i.val) x)),
     fun i => (ny.2 i).symm.trans (iff_of_eq (congrFun (congrFun e.sr i.val) y))⟩
  constructor
  · rintro ⟨W,a,d⟩
    obtain ⟨x,y,nx,ny,h⟩ := ag.total W
    rw [e.sr] at h
    exact ⟨_,_,(valueIff e.supply _ _ _).mp h,fun t => (a t).trans ((eqn W x y nx ny).1 _),
      fun t => (d t).trans ((eqn W x y nx ny).2 _)⟩
  rintro ⟨X,Y,⟨z,zg,k⟩,a,d⟩
  let Z' : S := ⟨z,e.supply _ _ zg G.property⟩
  have h : B.r Z' G := by rw [e.sr]; exact zg
  obtain ⟨W,x,y,nx,ny,l⟩ := ag.exactPairs Z' h
  rw [e.sr] at l
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique k (pairUp e.supply l)
  exact ⟨W,fun t => (a t).trans ((eqn W x y nx ny).1 _).symm,
    fun t => (d t).trans ((eqn W x y nx ny).2 _).symm⟩

include pres
omit Z [Nonempty M] in
theorem top (n : ℕ) : (ChangeBase.supplier B).Maps F n (fun _ => True) (fun _ => True) := by
  cases n with
  | zero => exact Iff.rfl
  | succ n =>
    exact (e.maps ag _ _).mpr ⟨_,_,pres.2.2.1,fun t => iff_of_true trivial (e.smallMem _),
      fun t => iff_of_true trivial (e.largeMem _)⟩

omit Z [Nonempty M] in
theorem negative {n : ℕ} {A : (Fin n → B.K) → Prop} {D : (Fin n → B.Lg) → Prop}
    (h : (ChangeBase.supplier B).Maps F n A D) :
    (ChangeBase.supplier B).Maps F n (fun t => ¬ A t) (fun t => ¬ D t) := by
  cases n with
  | zero => exact not_congr h
  | succ n =>
    obtain ⟨X,Y,xy,a,d⟩ := (e.maps ag _ _).mp h
    obtain ⟨_,_,g,x,y⟩ := (pres.2.2.2.2.2.2 X Y xy).1
    exact (e.maps ag _ _).mpr ⟨_,_,g,fun t => (not_congr (a t)).trans
      ((and_iff_right (e.smallMem _)).symm.trans (x _).symm),
      fun t => (not_congr (d t)).trans ((and_iff_right (e.largeMem _)).symm.trans (y _).symm)⟩

omit Z [Nonempty M] in
theorem intersect {n : ℕ} {A C : (Fin n → B.K) → Prop} {D H : (Fin n → B.Lg) → Prop}
    (h : (ChangeBase.supplier B).Maps F n A D) (l : (ChangeBase.supplier B).Maps F n C H) :
    (ChangeBase.supplier B).Maps F n (fun t => A t ∧ C t) (fun t => D t ∧ H t) := by
  cases n with
  | zero => exact and_congr h l
  | succ n =>
    obtain ⟨X,Y,xy,a,d⟩ := (e.maps ag _ _).mp h
    obtain ⟨U,V,uv,c,f⟩ := (e.maps ag _ _).mp l
    obtain ⟨_,_,g,x,y⟩ := (pres.2.2.2.2.2.2 X Y xy).2.1 U V uv
    exact (e.maps ag _ _).mpr ⟨_,_,g,
      fun t => (and_congr (a t) (c t)).trans (x _).symm,
      fun t => (and_congr (d t) (f t)).trans (y _).symm⟩

variable {ν : ℕ → M} (N : Numerals E S o ν) (sm : SetTheory.transitiveModel E S Core.ZFC)
include N sm

theorem substitution {n m : ℕ} {A : (Fin n → B.K) → Prop} {D : (Fin n → B.Lg) → Prop}
    (h : (ChangeBase.supplier B).Maps F n A D) (u : Fin n → Fin m) :
    (ChangeBase.supplier B).Maps F m (fun t => A (t ∘ u)) (fun t => D (t ∘ u)) := by
  cases n with
  | zero =>
    have ha : (fun t : Fin m → B.K => A (t ∘ u)) = (fun _ => A Fin.elim0) :=
      funext fun _ => congrArg A (Subsingleton.elim _ _)
    have hd : (fun t : Fin m → B.Lg => D (t ∘ u)) = (fun _ => A Fin.elim0) :=
      funext fun _ => (congrArg D (Subsingleton.elim _ Fin.elim0)).trans (propext h).symm
    erw [ha,hd]
    by_cases p0 : A Fin.elim0
    · rw [eq_true p0]
      exact e.top pres ag m
    rw [show A Fin.elim0 = (¬ True) from propext (iff_of_false p0 (fun h => h trivial))]
    exact e.negative pres ag (e.top pres ag m)
  | succ n =>
    cases m with
    | zero => exact Fin.elim0 (u 0)
    | succ m =>
      obtain ⟨X,Y,xy,a,d⟩ := (e.maps ag _ _).mp h
      obtain ⟨f,sf,hf⟩ := word N sm (fun i => ν (u i).val) (fun i => N.inside _)
      have nz : ¬ InternalIteration.Zero E (ν (n+1)) :=
        fun z => z _ (lt N (Nat.lt_succ_self n))
      obtain ⟨U,V,g,sk,sr⟩ := ((pres.2.2.2.2.2.2 X Y xy).2.2 _ (N.mem (n+1)) nz).1
        _ f (N.mem (m+1)) sf (into N hf (fun i => lt N (u i).isLt))
      exact (e.maps ag _ _).mpr ⟨U,V,g,fun t =>
        (a _).trans (Standard.subst Z N e.smallSegment sm B.κ.property u hf sk t).symm,
        fun t => (d _).trans (Standard.subst Z N e.largeSegment sm B.support.property u hf sr t).symm⟩

theorem projection {n : ℕ} {A : (Fin (n+1) → B.K) → Prop} {D : (Fin (n+1) → B.Lg) → Prop}
    (h : (ChangeBase.supplier B).Maps F (n+1) A D) (i : Fin n) :
    (ChangeBase.supplier B).Maps F n
      (PreExtender.project (fun x y => B.r x.val y.val) i A)
      (PreExtender.project (fun x y => B.r x.val y.val) i D) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨X,Y,xy,a,d⟩ := (e.maps ag _ _).mp h
    have nz : ¬ InternalIteration.Zero E (ν (n+1)) :=
      fun z => z _ (lt N (Nat.lt_succ_self n))
    obtain ⟨U,V,g,sk,sr⟩ := ((pres.2.2.2.2.2.2 X Y xy).2.2 _ (N.mem (n+1)) nz).2
      _ (lt N i.isLt)
    refine (e.maps ag _ _).mpr ⟨U,V,g,fun t => ?_,fun t => ?_⟩
    · refine Iff.trans ?_ (Standard.proj Z N e.smallSegment sm B.κ.property i sk t).symm
      exact exists_congr fun z => and_congr
        (iff_of_eq (congrFun (congrFun e.sr z.val) (t i).val)) (a _)
    refine Iff.trans ?_ (Standard.proj Z N e.largeSegment sm B.support.property i sr t).symm
    exact exists_congr fun z => and_congr
      (iff_of_eq (congrFun (congrFun e.sr z.val) (t i).val)) (d _)

omit N in
theorem preserves (ωo : Omega.leastInductive E o) :
    PreExtender.Preserves (ChangeBase.supplier B) F := by
  obtain ⟨ν,N⟩ := numerals Z ωo sm
  obtain ⟨X,Y,g,x,y⟩ := pres.2.2.2.2.1
  have diag (n : ℕ) : (ChangeBase.supplier B).Maps F (n+2)
      (PreExtender.codeGraph B.small.pair n) (PreExtender.codeGraph B.large.pair n) := by
    apply (e.maps ag _ _).mpr
    refine ⟨X,Y,g,fun t => ?_,fun t => ?_⟩
    · exact (iff_of_eq (by simp only [PreExtender.codeGraph,Subtype.val_inj] :
        PreExtender.codeGraph B.small.pair n t =
          ((tuple B.small.pair n (fun i => t i.castSucc)).val.val =
            (t (Fin.last (n+1))).val.val))).trans
          (x _ _ _ (e.smallMem _) (e.smallMem _) (e.small _ _)).symm
    exact (iff_of_eq (by simp only [PreExtender.codeGraph,Subtype.val_inj] :
        PreExtender.codeGraph B.large.pair n t =
          ((tuple B.large.pair n (fun i => t i.castSucc)).val.val =
            (t (Fin.last (n+1))).val.val))).trans
          (y _ _ _ (e.largeMem _) (e.largeMem _) (e.large _ _)).symm
  refine ⟨e.top pres ag,?_,?_,e.negative pres ag,e.intersect pres ag,
    substitution Z e pres ag N sm,diag 0,?_,diag,projection Z e pres ag N sm⟩
  · intro i
    exact (e.maps ag _ _).mpr ⟨_,_,pres.2.2.2.1 _ (e.smallMem i),
      fun t => iff_of_eq (congrFun (congrFun e.sr (t 0).val) i.val),
      fun t => iff_of_eq (congrFun (congrFun e.sr (t 0).val) i.val)⟩
  · intro W i
    obtain ⟨a,b,ha,hb,ab⟩ := ag.total W
    rw [e.sr] at ab
    have test := (pres.2.1 _ _ ((valueIff e.supply _ _ _).mp ab)).2.2 _ (e.smallMem i)
    exact (hb.2 _).symm.trans ((iff_of_eq (congrFun (congrFun e.sr i.val) b)).trans
      (test.symm.trans ((iff_of_eq (congrFun (congrFun e.sr i.val) a)).symm.trans (ha.2 _))))
  obtain ⟨U,V,uv,s,l⟩ := pres.2.2.2.2.2.1
  exact (e.maps ag _ _).mpr ⟨U,V,uv,
    fun t => (iff_of_eq (congrFun (congrFun e.sr (t 0).val) (t 1).val)).trans
      (s _ _ _ (e.smallMem (t 0)) (e.smallMem (t 1)) (e.small _ _)).symm,
    fun t => (iff_of_eq (congrFun (congrFun e.sr (t 0).val) (t 1).val)).trans
      (l _ _ _ (e.largeMem (t 0)) (e.largeMem (t 1)) (e.large _ _)).symm⟩
end SupplierModel.Frame

omit Z [Nonempty M] in
theorem assemble (T : Finset L.Sentence) (sub : (T : L.Theory) ⊆ Core.ZFC)
    (fragment : ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
      ∀ S P : Set V, SetTheory.transitiveModel r S Core.ZFC → SetTheory.transitiveModel r P Core.ZFC →
      ∀ (B : PreExtender.Base S P) (p : S), Frame r B p.val →
      ChangeBase.Agree B → ExtenderTruth.Fragment B)
    (localStep : ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
      ∀ o t i j b k a g, Data r o t i j b k a g →
      SetTheory.transitiveModel r (Domain r o t i) T →
      SetTheory.transitiveModel r (Domain r o t b) T →
      LocalLaws r (Domain r o t b) k a g ∧ Truncates r o t i k a g) :
    Expected.evaluate.{u} := by
  classical
  obtain ⟨d,q,m,forms⟩ := uniformFormulas.{u}
  refine ⟨d,q,m,T ∪ constantFragment,?_,?_⟩
  · intro σ hs
    rcases Finset.mem_union.mp hs with h|h
    · exact sub h
    exact constantSubset h
  intro V ne r H
  have ZF' : modelsZF r := fun σ h => H σ (.inr h)
  refine ⟨forms r,fun w hw =>
    ⟨fun t _ hz => root ZF' hz hw t,fun _ _ _ hh a => endExtension ZF' hw hh a,
      fun _ _ ev => tables ZF' ev,fun _ _ _ => padStep ZF' hw,?_,?_⟩⟩
  · intro S P k a g sm pm legal
    exact (supplierOf ZF' hw sm pm legal (fun _ _ _ frame pres _ ag => SupplierModel.Frame.preserves ZF' frame pres ag sm hw)
      (fragment r H S P sm pm)).supplier
  intro t i j b k a g ev pref n act bi
  dsimp only
  intro s p u
  have data : Data r w t i j b k a g :=
    ⟨⟨hw,ev,pref,n,.inr ⟨k,a,g,act⟩,bi⟩,act,u⟩
  have inc : (T : L.Theory) ⊆ ((T ∪ constantFragment : Finset _) : L.Theory) :=
    fun _ h => Finset.mem_union.mpr (.inl h)
  obtain ⟨laws,cut⟩ := localStep r H w t i j b k a g data (restrictTheory s inc)
    (restrictTheory p inc)
  have pm := restrictTheory p (T := (constantFragment : L.Theory))
    (fun _ h => Finset.mem_union.mpr (.inr h))
  have real := realizes ZF' data laws cut (constants ZF' pm u.1.2.2.2.1)
  exact ⟨real,fun s' p' => presentation
    (supplierOf ZF' hw s' p' u.1 (fun _ _ _ frame pres _ ag => SupplierModel.Frame.preserves ZF' frame pres ag s' hw) (fragment r H _ _ s' p')) real⟩



namespace Limit
open Core.Absolute
variable {v A k f : M}
omit Z [Nonempty M]

/-- A union does not raise a rank bound. Each earlier level in the supplied
hierarchy is transitive by its defining membership rule. -/
theorem unionBelow (bv : InternalIteration.Bound E v) (fv : E f v)
    (h : ∀ x, E x A → ∃ y, E y f ∧ E x y) : E A v := by
  obtain ⟨a,_,_,oa,_,_,_,_,av,rule⟩ := bv
  obtain ⟨i,u,ia,iu,fu⟩ := (rule _ _ av f).mp fv
  refine (rule _ _ av A).mpr ⟨i,u,ia,iu,fun x hx => ?_⟩
  obtain ⟨y,yf,xy⟩ := h x hx
  obtain ⟨j,w,ji,jw,yw⟩ := (rule _ _ iu y).mp (fu y yf)
  obtain ⟨l,t,lj,lt,xt⟩ := (rule _ _ jw x).mp (yw x xy)
  exact (rule _ _ iu x).mpr ⟨l,t,(ordMember oa ia).1 j ji l lj,lt,xt⟩

/-- Three higher levels suffice to include the default value, the two
unordered pairs and their Kuratowski pair. The graph is a subset of that level. -/
theorem graphBelow (bv : InternalIteration.Bound E v) (kv : E k v) (av : E A v)
    (gf : graphOn E f k)
    (out : ∀ i y, graphValue E f i y → E y A ∨ InternalIteration.Zero E y) : E f v := by
  obtain ⟨a,d,H,oa,_,lim,n,g,hv,rule⟩ := bv
  obtain ⟨i,u,ia,iu,ku⟩ := (rule _ _ hv k).mp kv
  obtain ⟨j,w,ja,jw,aw⟩ := (rule _ _ hv A).mp av
  have mono {m l X Y : M} (la : E l a) (ml : E m l)
      (mx : graphValue E H m X) (ly : graphValue E H l Y) : setIncl E X Y := by
    intro z hz
    obtain ⟨b,U,bm,bu,zu⟩ := (rule _ _ mx z).mp hz
    exact (rule _ _ ly z).mpr ⟨b,U,(ordMember oa la).1 m ml b bm,bu,zu⟩
  have high : ∃ m, E m a ∧ E i m ∧ E j m := by
    rcases oa.2.2.2.1 i ia j ja with rfl|ij|ji
    · obtain ⟨m,ma,im⟩ := lim _ ia
      exact ⟨m,ma,im,im⟩
    · obtain ⟨m,ma,jm⟩ := lim _ ja
      exact ⟨m,ma,(ordMember oa ma).1 j jm i ij,jm⟩
    · obtain ⟨m,ma,im⟩ := lim _ ia
      exact ⟨m,ma,im,(ordMember oa ma).1 i im j ji⟩
  obtain ⟨m,ma,im,jm⟩ := high
  obtain ⟨l,la,ml⟩ := lim _ ma
  obtain ⟨b,ba,lb⟩ := lim _ la
  have level (c) (ca : E c a) := (g.1.1 c).mp ((n c).mpr (.inl ca))
  obtain ⟨X,mx⟩ := level m ma
  obtain ⟨Y,ly⟩ := level l la
  obtain ⟨V,bv⟩ := level b ba
  refine (rule _ _ hv f).mpr ⟨b,V,ba,bv,fun z hz => ?_⟩
  obtain ⟨x,xk,y,xy⟩ := gf.2 z hz
  have xx := mono ma im iu mx x (ku x xk)
  have yx : E y X := by
    rcases out _ _ ⟨z,hz,xy⟩ with ya|none
    · exact mono ma jm jw mx y (aw y ya)
    exact (rule _ _ mx y).mpr ⟨j,w,jm,jw,fun t ht => (none t ht).elim⟩
  obtain ⟨s,hs,p,hp,hz'⟩ := xy
  refine (rule _ _ bv z).mpr ⟨l,Y,lb,ly,fun t ht => ?_⟩
  refine (rule _ _ ly t).mpr ⟨m,X,ml,mx,?_⟩
  rcases (hz' t).mp ht with rfl|rfl
  · intro r hr
    rcases (hs r).mp hr with rfl|rfl <;> exact xx
  intro r hr
  rcases (hp r).mp hr with rfl|rfl
  · exact xx
  exact yx

variable {P : Set M} (pm : SetTheory.transitiveModel E P Core.ZFC)
include pm
omit Z [Nonempty M]

theorem parentUnion (bv : InternalIteration.Bound E v) (fv : E f v) (fp : f ∈ P) :
    ∃ U, U ∈ P ∧ E U v ∧ ∀ x, E x U ↔ ∃ y, E y f ∧ E x y := by
  let _ : Nonempty P := ⟨⟨f,fp⟩⟩
  have zp : modelsZF (sub E P) := fun σ h => pm.2.2 σ (.inr h)
  obtain ⟨U,hU⟩ := unionSet zp ⟨f,fp⟩
  have tr := pm.2.1
  have law (x : M) : E x U.val ↔ ∃ y, E y f ∧ E x y := by
    constructor
    · intro hx
      obtain ⟨y,yf,xy⟩ := (hU ⟨x,tr _ _ hx U.property⟩).mp hx
      exact ⟨y.val,yf,xy⟩
    rintro ⟨y,yf,xy⟩
    have yp := tr _ _ yf fp
    exact (hU ⟨x,tr _ _ xy yp⟩).mpr ⟨⟨y,yp⟩,yf,xy⟩
  exact ⟨_,U.property,unionBelow bv fv (fun x => (law x).mp),law⟩

/-- A set in the parent and below the limit containing every element of
every value of f. Two unions expose the values of a Kuratowski graph. -/
theorem coverValues (bv : InternalIteration.Bound E v) (fv : E f v) (fp : f ∈ P) :
    ∃ A, A ∈ P ∧ E A v ∧ ∀ i y, graphValue E f i y → setIncl E y A := by
  obtain ⟨U,up,uv,hU⟩ := parentUnion pm bv fv fp
  obtain ⟨V,vp,vv,hV⟩ := parentUnion pm bv uv up
  obtain ⟨A,ap,av,hA⟩ := parentUnion pm bv vv vp
  refine ⟨A,ap,av,?_⟩
  rintro i y ⟨z,hz,s,_,q,hq,h⟩ x hx
  exact (hA x).mpr ⟨y,(hV y).mpr ⟨q,(hU q).mpr ⟨z,hz,(h q).mpr (.inr rfl)⟩,
    (hq y).mpr (.inr rfl)⟩,hx⟩

end Limit

namespace Syntax
omit Z [Nonempty M]
theorem modifyForm {α : Type} (f A e x y : α) : Express.{u} (fun W s =>
    ∃ z, graphValue W.rel (s f) (s x) z ∧
      ((W.rel z (s A) ∧ s y = z) ∨ (¬ W.rel z (s A) ∧ s y = s e))) := by
  repeat' first
    | apply value | apply member | apply equal | apply neg
    | apply either | apply both | apply someQ
end Syntax

namespace Limit
open Core.Absolute
omit Z [Nonempty M]

/-- Replace unsuccessful values by the empty set using Replacement inside P. -/
theorem modify {P : Set M} (pm : SetTheory.transitiveModel E P Core.ZFC)
    {v k A f : M} (bv : InternalIteration.Bound E v) (kv : E k v) (av : E A v)
    (kp : k ∈ P) (ap : A ∈ P) (fp : f ∈ P) (gf : graphOn E f k) :
    ∃ h, h ∈ P ∧ graphOn E h k ∧ E h v ∧
      ∀ i y, graphValue E f i y → E y A → graphValue E h i y := by
  let _ : Nonempty P := ⟨⟨k,kp⟩⟩
  have tr : Down E P := pm.2.1
  have zp : modelsZF (sub E P) := fun σ h => pm.2.2 σ (.inr h)
  let F : P := ⟨f,fp⟩
  let K : P := ⟨k,kp⟩
  let B : P := ⟨A,ap⟩
  have GF := (graphIff tr F K).mpr gf
  obtain ⟨e,he⟩ := (emptySetSemantics _).mp (zp _ ((memZF _).mpr (.inr (.inl rfl))))
  let R (i y : P) := ∃ z, graphValue (sub E P) F i z ∧
    ((sub E P z B ∧ y = z) ∨ (¬ sub E P z B ∧ y = e))
  have rel : Def₂ (sub E P) R := by
    intro α i y
    obtain ⟨p,hp⟩ := Syntax.modifyForm.{u} (0 : Fin 5) 1 2 3 4
    exact ⟨Fin 5,inferInstance,p,![.inr F,.inr B,.inr e,.inl i,.inl y],
      fun s => hp ⟨P,inferInstance,sub E P⟩ _⟩
  have total (i : P) (hi : sub E P i K) : ∃! y, R i y := by
    obtain ⟨z,hz,uniq⟩ := GF.1.2 i hi
    by_cases a : sub E P z B
    · refine ⟨z,⟨z,hz,.inl ⟨a,rfl⟩⟩,?_⟩
      rintro y ⟨w,hw,hy⟩
      rw [uniq w hw] at hy
      exact hy.elim And.right (fun h => (h.1 a).elim)
    refine ⟨e,⟨z,hz,.inr ⟨a,rfl⟩⟩,?_⟩
    rintro y ⟨w,hw,hy⟩
    rw [uniq w hw] at hy
    exact hy.elim (fun h => (a h.1).elim) And.right
  obtain ⟨h,gh,law⟩ := ExtenderTruth.Codes.restriction zp @rel K total
  have gh' := (graphIff tr h K).mp gh
  refine ⟨h.val,h.property,gh',graphBelow bv kv av gh' ?_,?_⟩
  · intro i y iy
    have ik := (gh'.1.1 i).mpr ⟨y,iy⟩
    let I : P := ⟨i,tr _ _ ik kp⟩
    obtain ⟨Y,hY⟩ := (gh.1.1 I).mp ik
    rw [graphUnique gh' iy ((valueIff tr h I Y).mp hY)]
    obtain ⟨_,z,_,⟨zy,rfl⟩|⟨_,rfl⟩⟩ := (law I Y).mp hY
    · exact .inl zy
    exact .inr (fun t ht => he ⟨t,tr _ _ ht Y.property⟩ ht)
  intro i y iy ya
  let I : P := ⟨i,tr _ _ ((gf.1.1 i).mpr ⟨y,iy⟩) kp⟩
  let Y : P := ⟨y,tr _ _ ya ap⟩
  exact (valueIff tr h I Y).mp ((law I Y).mpr
    ⟨(gf.1.1 i).mpr ⟨y,iy⟩,Y,(valueIff tr F I Y).mpr iy,.inl ⟨ya,rfl⟩⟩)
end Limit


omit Z [Nonempty M] in
theorem transferSentence {X Y : Type u} [Nonempty X] [Nonempty Y]
    {r : X → X → Prop} {s : Y → Y → Prop} {j : X → Y}
    (el : SetTheory.elementary r s j) (σ : L.Sentence) :
    Core.satisfies r σ default ↔ Core.satisfies s σ default := by
  have h := ChangeBase.elementaryFinite el σ default
  rwa [show j ∘ (default : Empty → X) = default from Subsingleton.elim _ _] at h

namespace ActiveStep
/-- Tests on the whole parent. The last clause expresses agreement on
the successful membership test, with no bound yet imposed on the functions. -/
structure FullTests (E : M → M → Prop) (P : M → Prop) (p k r g : M) : Prop where
  ext : ∀ f a h b, Valid E P k r f a → Valid E P k r h b →
    (Atom E p k g Eq f a h b ↔
      ∀ l e, Valid E P k r l e → (Atom E p k g E l e f a ↔ Atom E p k g E l e h b))
  subst : ∀ l e m d f a, Valid E P k r l e → Valid E P k r m d → Valid E P k r f a →
    Atom E p k g Eq l e m d → (Atom E p k g E l e f a ↔ Atom E p k g E m d f a)
  modify : ∀ f a h b l, Valid E P k r f a → Valid E P k r h b → Valid E P k r l b →
    Atom E p k g E h b f a →
    (∀ i j x y, graphValue E h i x → graphValue E f j y → E x y → graphValue E l i x) →
    Atom E p k g Eq h b l b

open ExtenderTruth (Fn value atWorld name edge)
open Core.Absolute

theorem fullTests {S P : Set M} {k r g p : M}
    (pm : SetTheory.transitiveModel E P Core.ZFC) (built : Built E S P k r g)
    (pk : Coding E p k) (pr : Coding E p r) : FullTests E P p k r g := by
  obtain ⟨_,_,B,H,F,q,e,rfl,rfl,rfl,_,_,graph,fr,_⟩ := built
  let rank : ExtenderTruth.Rep B → Ordinal.{u} := fun _ => 0
  have L := ExtenderTruth.laws fr F rank
  let R := ExtenderTruth.Rep B
  let U := ExtenderTruth.Ult F rank
  let _ : Nonempty P := ⟨B.cut⟩
  obtain ⟨_,j,_,_,el,_⟩ := L.embedding
  let _ : Nonempty U := ⟨j B.cut⟩
  have ext : ∀ x y : U, (∀ z, edge F rank z x ↔ edge F rank z y) → x = y := by
    apply (extensionalitySemantics (edge F rank)).mp
    apply (transferSentence el _).mp
    rw [e.ps]
    exact pm.2.2 _ (.inr ((memZF _).mpr (.inl rfl)))
  have me (x y : R) :
      edge F rank (name F rank x) (name F rank y) ↔
        Atom E p B.κ.val H.graph.val E x.1.val.val x.2.val.val y.1.val.val y.2.val.val :=
    (L.member x y).trans ((e.atomMem graph x.1 y.1 x.2 y.2).trans
      (atomSame Z e.pk pk e.pr pr (e.largeMem _) (e.largeMem _)))
  have eqn (x y : R) :
      name F rank x = name F rank y ↔
        Atom E p B.κ.val H.graph.val Eq x.1.val.val x.2.val.val y.1.val.val y.2.val.val :=
    (L.equal x y).trans ((e.atomEq graph x.1 y.1 x.2 y.2).trans
      (atomSame Z e.pk pk e.pr pr (e.largeMem _) (e.largeMem _)))
  let pack {f a : M} (vf : Valid E P B.κ.val B.support.val f a) : R :=
    (e.fn f vf.1 vf.2.1,e.seed a vf.2.2)
  constructor
  · intro f a h b vf vh
    refine (eqn (pack vf) (pack vh)).symm.trans ⟨?_,?_⟩
    · intro same m c vm
      exact (me (pack vm) (pack vf)).symm.trans
        ((iff_of_eq (congrArg (edge F rank (name F rank (pack vm))) same)).trans
          (me (pack vm) (pack vh)))
    intro same
    apply ext
    rintro ⟨_,w,rfl⟩
    exact (me w (pack vf)).trans ((same _ _ ⟨w.1.val.property,e.functionGraph w.1,
      e.largeMem w.2⟩).trans (me w (pack vh)).symm)
  · intro l c m d f a vl vm vf test
    have same := (eqn (pack vl) (pack vm)).mpr test
    exact (me (pack vl) (pack vf)).symm.trans
      ((iff_of_eq (congrArg (fun z => edge F rank z (name F rank (pack vf))) same)).trans
        (me (pack vm) (pack vf)))
  intro f a h b l vf vh vl test keep
  have hit := (ExtenderTruth.memIff fr F (pack vh) (pack vf)).mp
    ((L.member _ _).mp ((me _ _).mpr test))
  apply (eqn (pack vh) (pack vl)).mp
  apply (L.equal _ _).mpr
  apply (ExtenderTruth.eqIff fr F _ _).mpr
  refine hit.mono fun w hw => Subtype.ext ?_
  have xy : E (atWorld (pack vh) w).val (atWorld (pack vf) w).val :=
    (iff_of_eq (congrFun (congrFun e.ps _ ) _)).mp hw
  have hx := e.read (pack vh).1 (w (pack vh).2)
  have hy := e.read (pack vf).1 (w (pack vf).2)
  exact graphUnique vl.2.1 (keep _ _ _ _ hx hy xy) (e.read (pack vl).1 (w (pack vl).2))
end ActiveStep


namespace ActiveStep
variable {S P : Set M} {p k r g v A : M}
  (pm : SetTheory.transitiveModel E P Core.ZFC) (kp : k ∈ P)
  (tests : FullTests E P p k r g)

section
omit Z [Nonempty M]
theorem Part.valid (part : Part E P v A) {f a : M} (rep : Rep E A k r f a) :
    Valid E P k r f a := ⟨((part.2 f).mp rep.1).2,rep.2⟩

include pm kp tests

theorem FullTests.bounded {X f a h c : M} (bv : InternalIteration.Bound E v)
    (kv : E k v) (xv : E X v) (xp : X ∈ P)
    (vf : Valid E P k r f a) (vh : Valid E P k r h c)
    (hit : Atom E p k g E h c f a)
    (covers : ∀ i y, graphValue E f i y → setIncl E y X) :
    ∃ l, Valid E P k r l c ∧ E l v ∧ Atom E p k g Eq h c l c := by
  obtain ⟨l,lp,gl,lv,same⟩ := Limit.modify pm bv kv xv kp xp vh.1 vh.2.1
  have vl : Valid E P k r l c := ⟨lp,gl,vh.2.2⟩
  exact ⟨l,vl,lv,tests.modify f a h c l vf vh vl hit
    (fun i j x y hx hy xy => same i x hx (covers j y hy x xy))⟩

/-- A representative from anywhere in the parent can be replaced in the
cut when it passes the membership test against a representative in the cut. -/
theorem FullTests.below (part : Part E P v A) (kv : E k v)
    {f a h c : M} (rf : Rep E A k r f a) (vh : Valid E P k r h c)
    (hit : Atom E p k g E h c f a) :
    ∃ l, Rep E A k r l c ∧ Atom E p k g Eq h c l c := by
  obtain ⟨fv,fp⟩ := (part.2 f).mp rf.1
  obtain ⟨X,xp,xv,covers⟩ := Limit.coverValues pm part.1 fv fp
  obtain ⟨l,vl,lv,eqn⟩ := tests.bounded pm kp part.1 kv xv xp (part.valid rf) vh hit covers
  exact ⟨l,⟨(part.2 _).mpr ⟨lv,vl.1⟩,vl.2⟩,eqn⟩

theorem FullTests.restrict (part : Part E P v A) (kv : E k v) :
    Cut.Atomic E A p k r g := by
  constructor
  · intro f a h c rf rh
    have vf := part.valid rf
    have vh := part.valid rh
    rw [tests.ext _ _ _ _ vf vh]
    refine ⟨fun all l b rl => all l b (part.valid rl),?_⟩
    intro small l b vl
    have forward {x y z w : M} (rx : Rep E A k r x y) (rz : Rep E A k r z w)
        (agree : ∀ m e, Rep E A k r m e → (Atom E p k g E m e x y ↔ Atom E p k g E m e z w))
        (hit : Atom E p k g E l b x y) : Atom E p k g E l b z w := by
      obtain ⟨m,rm,eqn⟩ := tests.below pm kp part kv rx vl hit
      have subst (u t) (ru : Rep E A k r u t) :=
        tests.subst l b m b u t vl (part.valid rm) (part.valid ru) eqn
      exact (subst _ _ rz).mpr ((agree m b rm).mp ((subst _ _ rx).mp hit))
    exact ⟨forward rf rh small,forward rh rf (fun m e rm => (small m e rm).symm)⟩
  intro l b m e f a rl rm rf eqn hit
  exact (tests.subst l b m e f a (part.valid rl) (part.valid rm) (part.valid rf) eqn).mpr hit
end

include pm kp in
theorem localLaws (built : Built E S P k r g) : LocalLaws E P k r g := by
  constructor
  · intro v A part kv _ _ p pk pr
    exact (fullTests Z pm built pk pr).restrict pm kp part kv
  intro v A w D part part' kv _ _ _ p pk pr f a h c rf rh hit
  obtain ⟨l,rl,eqn⟩ := (fullTests Z pm built pk pr).below pm kp part kv rf (part'.valid rh) hit
  exact ⟨l,c,rl,eqn⟩

variable {i j b : M} (d : Data E o t i j b k r g)
  (law : LocalLaws E (Domain E o t b) k r g)
include d law

theorem quotientFacts (const : Constants E (Domain E o t b) k) :
    QuotientFacts E o t i j b k r g := by
  refine ⟨names Z d law,target Z d law,fun _ _ _ => legalNames Z d,?_,
    fun x y => (mapIff Z d law x y).trans (edgeIff Z d x y),edgeTotal Z d law const⟩
  intro p pk pr f a x h e y nx ny
  obtain ⟨_,_,col,hx,hy⟩ := together Z d law nx ny
  exact Cut.tests Z col pk pr hx hy

end ActiveStep


namespace ActiveStep
open Core.Absolute
variable {i j b k r g : M}
  (d : Data E o t i j b k r g)
  (law : LocalLaws E (Domain E o t b) k r g)

omit Z in
theorem mapDef (o t b j : M) : Def₂ E (Map E o t b j) := by
  intro α x y
  obtain ⟨p,hp⟩ := Syntax.MapForm.{u} (0 : Fin 6) 1 2 3 4 5
  exact ⟨Fin 6,inferInstance,p,![.inr o,.inr t,.inr b,.inr j,.inl x,.inl y],
    fun v => hp ⟨M,inferInstance,E⟩ _⟩

omit Z in
theorem embeddingDef (m : {x // Domain E o t b x} → {y // Domain E o t j y})
    (graph : ∀ x y, Map E o t b j x.val y.val ↔ m x = y) :
    Def₂ E (fun x y => ∃ z, z.val = x ∧ (m z).val = y) := by
  have eqn : Map E o t b j = fun x y => ∃ z, z.val = x ∧ (m z).val = y := by
    funext x y
    apply propext
    constructor
    · intro h
      obtain ⟨dx,dy⟩ := mapEnds h
      exact ⟨⟨x,dx⟩,rfl,congrArg Subtype.val ((graph ⟨x,dx⟩ ⟨y,dy⟩).mp h)⟩
    rintro ⟨z,rfl,rfl⟩
    exact (graph z (m z)).mpr rfl
  rw [← eqn]
  intro α x y
  exact mapDef (E := E) o t b j x y

include d law
theorem truncates (bound : ImageRankCut.Expected.bound.{u})
    (H : SetTheory.models E Core.ZFC)
    (pm : SetTheory.transitiveModel E (Domain E o t b) Core.ZFC)
    (built : Built E (Domain E o t i) (Domain E o t b) k r g) :
    Truncates E o t i k r g := by
  let P : Set M := Domain E o t b
  let Q : Set M := Domain E o t j
  have kp : k ∈ P := d.usable.1.2.2.2.1
  have const := constants Z (restrictTheory pm constantSubset) kp
  have facts := quotientFacts Z d law const
  obtain ⟨_,np,nq,A,_,_,_,_,_,_,_,graph,el⟩ := presentationOf built facts
  let _ : Nonempty P := ⟨⟨k,kp⟩⟩
  let _ : Nonempty Q := nq.to_subtype
  let m : P → Q := A.map
  have elementary : SetTheory.elementary (sub E P) (sub E Q) m := el
  have qm : SetTheory.transitiveModel E Q Core.ZFC := by
    refine ⟨nq,fun y x yx dx => trans Z d law x dx y yx,fun σ hσ => ?_⟩
    exact (transferSentence elementary σ).mp (pm.2.2 σ hσ)
  have jb := bound E H P Q pm qm m elementary (embeddingDef m graph)
  obtain ⟨p,pk,pr⟩ := pairExistsAt d
  have tests := fullTests Z pm built pk pr
  intro v bv kv _ _ f a x nx xv
  by_cases fv : E f v
  · exact ⟨f,a,fv,nx⟩
  have vf := facts.legalNames _ _ _ nx
  have dx : x ∈ Q := (facts.exactDomain x).mpr ⟨f,a,nx⟩
  obtain ⟨X,lx,hit⟩ := jb _ bv ⟨f,vf.1⟩ fv ⟨x,dx⟩ xv
  have mx : Map E o t b j X.val (m X).val := (graph X (m X)).mpr rfl
  obtain ⟨c,gc,hc,nc⟩ := (facts.constants _ _).mp mx
  have vc := facts.legalNames _ _ _ nc
  have atom := (facts.tests p pk pr _ _ _ _ _ _ nx nc).2.mp hit
  have covers (z y) (h : graphValue E c z y) : setIncl E y X.val := by
    have zk := (gc.1.1 z).mpr ⟨y,h⟩
    rw [graphUnique gc h (hc z zk)]
    exact fun _ => id
  obtain ⟨l,vl,lv,eqn⟩ := tests.bounded pm kp bv kv lx X.property vc vf atom covers
  obtain ⟨w,nw⟩ := (facts.names _ _ vl).exists
  have xw := (facts.tests p pk pr _ _ _ _ _ _ nx nw).1.mpr eqn
  exact ⟨l,a,lv,xw.symm ▸ nw⟩
end ActiveStep

omit Z [Nonempty M] in
theorem parentFragment (fragment : ParentFragment.Expected.fragment.{u}) :
    ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
    ∀ S P : Set V, SetTheory.transitiveModel r S Core.ZFC → SetTheory.transitiveModel r P Core.ZFC →
    ∀ (B : PreExtender.Base S P) (p : S), Frame r B p.val →
    ChangeBase.Agree B → ExtenderTruth.Fragment B := by
  intro V ne r H S P sm pm B p e
  exact fragment r H S P sm pm B p e.sr e.ps e.same e.identify e.pk e.pr e.small e.large

omit Z in
theorem fullStep (bound : ImageRankCut.Expected.bound.{u})
    (fragment : ParentFragment.Expected.fragment.{u})
    (H : SetTheory.models E Core.ZFC)
    {i j b k r g : M} (d : Data E o t i j b k r g)
    (sm : SetTheory.transitiveModel E (Domain E o t i) Core.ZFC)
    (pm : SetTheory.transitiveModel E (Domain E o t b) Core.ZFC) :
    LocalLaws E (Domain E o t b) k r g ∧ Truncates E o t i k r g := by
  have zf : modelsZF E := fun σ h => H σ (.inr h)
  have built := supplierOf zf d.last.omega sm pm d.usable.1
    (fun _ _ _ frame pres _ ag => Frame.preserves zf frame pres ag sm d.last.omega)
    (parentFragment fragment E H _ _ sm pm)
  have law := localLaws zf pm d.usable.1.2.2.2.1 built
  exact ⟨law,truncates zf d law bound H pm built⟩


namespace Syntax
omit Z [Nonempty M]
variable {α : Type}

-- Expose the first-order fields, including all quantifiers of the invariant.
mk_iff_of_inductive_prop PC2D1.FND06.InternalEvaluation.Evaluated
  PC2D1.FND06.InternalEvaluation.Syntax.evaluatedIff
mk_iff_of_inductive_prop PC2D1.FND06.InternalEvaluation.Last
  PC2D1.FND06.InternalEvaluation.Syntax.lastIff
mk_iff_of_inductive_prop PC2D1.FND06.InternalEvaluation.ActiveStep.Data
  PC2D1.FND06.InternalEvaluation.Syntax.dataIff
mk_iff_of_inductive_prop PC2D1.FND06.InternalEvaluation.Cut.Atomic
  PC2D1.FND06.InternalEvaluation.Syntax.atomicIff
mk_iff_of_inductive_prop PC2D1.FND06.InternalEvaluation.ActiveStep.LocalLaws
  PC2D1.FND06.InternalEvaluation.Syntax.localLawsIff

set_option maxHeartbeats 2000000

theorem omegaForm (o : α) : Express.{u} (fun W s => Omega.leastInductive W.rel (s o)) := by
  unfold Omega.leastInductive Omega.inductiveSet
  repeat' first
    | apply ZeroForm | apply NextForm | apply setInclForm | apply member
    | apply both | apply implies | apply someQ | apply allQ

theorem prefixForm (o t h : α) : Express.{u} (fun W s => Prefix W.rel (s o) (s t) (s h)) := by
  unfold Prefix ExistsUnique
  repeat' first
    | apply member | apply value | apply equal
    | apply both | apply implies | apply someQ | apply allQ

theorem coversForm (o t h A v D : α) : Express.{u} (fun W s =>
    Covers W.rel (s o) (s t) (s h) (s A) (s v) (s D)) := by
  unfold Covers
  repeat' first
    | apply DomainForm | apply LeForm | apply member | apply value
    | apply both | apply implies | apply allQ

theorem coherentForm (h v D U w F G : α) : Express.{u} (fun W s =>
    Coherent W.rel (s h) (s v) (s D) (s U) (s w) (s F) (s G)) := by
  unfold Coherent
  repeat' first
    | apply setInclForm | apply LeForm | apply NameForm
    | apply member | apply value | apply equal | apply both | apply implies | apply allQ

theorem evaluatedForm (o t h : α) : Express.{u} (fun W s =>
    Evaluated W.rel (s o) (s t) (s h)) := by
  simp only [evaluatedIff,ExistsUnique]
  repeat' first
    | apply prefixForm | apply coversForm | apply coherentForm
    | apply BoundForm | apply CalculationForm | apply DomainForm | apply NameForm
    | apply QuotientNameForm | apply AncestorForm | apply MapForm
    | apply setInclForm | apply LeForm | apply member | apply value | apply equal
    | apply both | apply implies | apply equiv | apply allQ | apply someQ

theorem lastForm (o t i j b : α) : Express.{u} (fun W s =>
    Last W.rel (s o) (s t) (s i) (s j) (s b)) := by
  simp only [lastIff]
  repeat' first
    | apply omegaForm | apply evaluatedForm | apply prefixForm
    | apply NextForm | apply ParentForm | apply LeForm | apply both

theorem intoForm (f d a : α) : Express.{u} (fun W s =>
    Into W.rel (s f) (s d) (s a)) := by
  unfold Into
  repeat' first
    | apply graph | apply value | apply member | apply implies | apply both | apply allQ

theorem foldForm (p a f n c : α) : Express.{u} (fun W s =>
    Fold W.rel (s p) (s a) (s f) (s n) (s c)) := by
  unfold Fold
  repeat' first
    | apply intoForm | apply ZeroForm | apply NextForm | apply PairForm
    | apply member | apply value | apply equal
    | apply both | apply implies | apply someQ | apply allQ

theorem tupleForm (p a n f y : α) : Express.{u} (fun W s =>
    Tuple W.rel (s p) (s a) (s n) (s f) (s y)) := by
  unfold Tuple
  repeat' first
    | apply intoForm | apply NextForm | apply foldForm | apply value | apply both | apply someQ

theorem completeForm (o t i p k r g : α) : Express.{u} (fun W s =>
    InternalIteration.Complete W.rel (Domain W.rel (s o) (s t) (s i))
      (s o) (s p) (s k) (s r) (s g)) := by
  unfold InternalIteration.Complete Meets
  repeat' first
    | apply DomainForm | apply intoForm | apply graph | apply setInclForm
    | apply foldForm | apply value | apply member
    | apply both | apply implies | apply someQ | apply allQ

theorem substitutionForm (o t i p a n m f X Y : α) : Express.{u} (fun W s =>
    Substitution W.rel (Domain W.rel (s o) (s t) (s i))
      (s p) (s a) (s n) (s m) (s f) (s X) (s Y)) := by
  unfold Substitution
  repeat' first
    | apply DomainForm | apply tupleForm | apply member | apply value
    | apply both | apply implies | apply equiv | apply allQ | apply someQ

theorem projectionForm (o t i p a n j X Y : α) : Express.{u} (fun W s =>
    Projection W.rel (Domain W.rel (s o) (s t) (s i))
      (s p) (s a) (s n) (s j) (s X) (s Y)) := by
  unfold Projection
  repeat' first
    | apply DomainForm | apply tupleForm | apply PairForm | apply member | apply value
    | apply both | apply implies | apply equiv | apply allQ | apply someQ

theorem preservesForm (o t i p k r g : α) : Express.{u} (fun W s =>
    Preserves W.rel (Domain W.rel (s o) (s t) (s i))
      (s o) (s p) (s k) (s r) (s g)) := by
  unfold Preserves Binary
  repeat' first
    | apply substitutionForm | apply projectionForm | apply DomainForm
    | apply setInclForm | apply intoForm | apply ZeroForm | apply PairForm
    | apply member | apply value | apply equal | apply graph
    | apply neg | apply both | apply implies | apply equiv | apply allQ | apply someQ

theorem inaccessibleForm (o t i r : α) : Express.{u} (fun W s =>
    Inaccessible W.rel (Domain W.rel (s o) (s t) (s i)) (s o) (s r)) := by
  unfold Inaccessible
  repeat' first
    | apply ordered | apply DomainForm | apply intoForm | apply setInclForm
    | apply member | apply value | apply equal | apply graph
    | apply neg | apply both | apply implies | apply allQ | apply someQ

theorem missingForm (o t i p k r g d : α) : Express.{u} (fun W s =>
    Missing W.rel (Domain W.rel (s o) (s t) (s i))
      (s p) (s k) (s r) (s g) (s d)) := by
  unfold Missing Present
  repeat' first
    | apply DomainForm | apply setInclForm | apply AtomMemForm | apply AtomEqForm
    | apply member | apply value | apply graph
    | apply neg | apply both | apply implies | apply equiv | apply allQ | apply someQ

theorem legalForm (o t i b k r g : α) : Express.{u} (fun W s =>
    Legal W.rel (Domain W.rel (s o) (s t) (s i)) (Domain W.rel (s o) (s t) (s b))
      (s o) (s k) (s r) (s g)) := by
  unfold Legal
  repeat' first
    | apply DomainForm | apply setInclForm | apply inaccessibleForm | apply CodingForm
    | apply preservesForm | apply completeForm | apply missingForm | apply member
    | apply neg | apply both | apply implies | apply equiv | apply allQ | apply someQ

theorem foundedForm (o t b p k r g : α) : Express.{u} (fun W s =>
    Founded W.rel (Domain W.rel (s o) (s t) (s b)) (s p) (s k) (s r) (s g)) := by
  unfold Founded Valid
  repeat' first
    | apply DomainForm | apply AtomMemForm | apply pairing | apply member | apply graph
    | apply neg | apply both | apply implies | apply allQ | apply someQ

theorem usableForm (o t i b k r g : α) : Express.{u} (fun W s =>
    Usable W.rel (Domain W.rel (s o) (s t) (s i)) (Domain W.rel (s o) (s t) (s b))
      (s o) (s k) (s r) (s g)) := by
  unfold Usable
  repeat' first
    | apply legalForm | apply CodingForm | apply foundedForm | apply both | apply implies | apply allQ

theorem dataForm (o t i j b k r g : α) : Express.{u} (fun W s =>
    Data W.rel (s o) (s t) (s i) (s j) (s b) (s k) (s r) (s g)) := by
  simp only [dataIff]
  repeat' first
    | apply lastForm | apply ActiveForm | apply usableForm | apply both

theorem partForm (o t b v A : α) : Express.{u} (fun W s =>
    ActiveStep.Part W.rel (Domain W.rel (s o) (s t) (s b)) (s v) (s A)) := by
  unfold ActiveStep.Part
  repeat' first
    | apply BoundForm | apply DomainForm | apply member | apply both | apply equiv | apply allQ

theorem atomicForm (A p k r g : α) : Express.{u} (fun W s =>
    Cut.Atomic W.rel (s A) (s p) (s k) (s r) (s g)) := by
  simp only [atomicIff]
  repeat' first
    | apply RepForm | apply AtomEqForm | apply AtomMemForm
    | apply both | apply implies | apply equiv | apply allQ

theorem downwardForm (A B k r g : α) : Express.{u} (fun W s =>
    Cut.Downward W.rel (s A) (s B) (s k) (s r) (s g)) := by
  unfold Cut.Downward
  repeat' first
    | apply CodingForm | apply RepForm | apply AtomEqForm | apply AtomMemForm
    | apply both | apply implies | apply someQ | apply allQ

theorem localLawsForm (o t b k r g : α) : Express.{u} (fun W s =>
    LocalLaws W.rel (Domain W.rel (s o) (s t) (s b)) (s k) (s r) (s g)) := by
  simp only [localLawsIff]
  repeat' first
    | apply partForm | apply CodingForm | apply atomicForm | apply downwardForm
    | apply setInclForm | apply member | apply both | apply implies | apply allQ

theorem truncatesForm (o t i k r g : α) : Express.{u} (fun W s =>
    Truncates W.rel (s o) (s t) (s i) (s k) (s r) (s g)) := by
  unfold Truncates
  repeat' first
    | apply BoundForm | apply QuotientNameForm | apply member
    | apply both | apply implies | apply allQ | apply someQ
end Syntax


section Assembly
omit Z [Nonempty M]

/-- The ambient theory stays fixed. Only the two definable stages have
their theories reduced. -/
def StepLaws (T : L.Theory) : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
    ∀ o t i j b k a g, Data r o t i j b k a g →
    SetTheory.transitiveModel r (Domain r o t i) T →
    SetTheory.transitiveModel r (Domain r o t b) T →
    LocalLaws r (Domain r o t b) k a g ∧ Truncates r o t i k a g

/-- The free variables in the three formulas have the common order
ω, tree, supplying stage, successor, parent, critical point, support, graph. -/
theorem stepFormulas :
    ∃ (s p : Form (Option (Fin 8))) (c : TupleForm 8),
      ∀ T, FiniteStageTransfer.Good.{u} s p c T ↔ StepLaws.{u} T := by
  obtain ⟨s,hs⟩ := Syntax.DomainForm.{u} (α := Option (Fin 8)) (some 0) (some 1) (some 2) none
  obtain ⟨p,hp⟩ := Syntax.DomainForm.{u} (α := Option (Fin 8)) (some 0) (some 1) (some 4) none
  obtain ⟨c,hc⟩ := Syntax.implies (Syntax.dataForm.{u} (0 : Fin 8) 1 2 3 4 5 6 7)
    (Syntax.both (Syntax.localLawsForm 0 1 4 5 6 7) (Syntax.truncatesForm 0 1 2 5 6 7))
  have supply {V : Type u} [ne : Nonempty V] (E : V → V → Prop) (a : Fin 8 → V) :
      {x | Core.satisfies E s (fun b => b.elim x a)} =
        (Domain E (a 0) (a 1) (a 2) : Set V) :=
    Set.ext fun x => hs ⟨V,ne,E⟩ (fun b => b.elim x a)
  have parent {V : Type u} [ne : Nonempty V] (E : V → V → Prop) (a : Fin 8 → V) :
      {x | Core.satisfies E p (fun b => b.elim x a)} =
        (Domain E (a 0) (a 1) (a 4) : Set V) :=
    Set.ext fun x => hp ⟨V,ne,E⟩ (fun b => b.elim x a)
  refine ⟨s,p,c,fun T => ⟨?_,?_⟩⟩
  · intro good V ne E H o t i j b k r g d sm pm
    let a : Fin 8 → V := ![o,t,i,j,b,k,r,g]
    have h := good E H a
    rw [supply,parent] at h
    exact (hc ⟨V,ne,E⟩ a).mp (h sm pm) d
  intro step V ne E H a sm pm
  rw [supply] at sm
  rw [parent] at pm
  exact (hc ⟨V,ne,E⟩ a).mpr (fun d => step E H _ _ _ _ _ _ _ _ d sm pm)

/-- Conditional assembly with the three pending results supplied explicitly. -/
theorem evaluate_conditional (transfer : FiniteStageTransfer.Expected.transfer.{u})
    (bound : ImageRankCut.Expected.bound.{u}) (fragment : ParentFragment.Expected.fragment.{u}) :
    Expected.evaluate.{u} := by
  obtain ⟨s,p,c,good⟩ := stepFormulas.{u}
  have full : StepLaws.{u} Core.ZFC := by
    intro V ne E H o t i j b k r g d sm pm
    exact fullStep bound fragment H d sm pm
  obtain ⟨T,sub,step⟩ := transfer s p c ((good _).mpr full)
  exact assemble T sub (parentFragment fragment) ((good _).mp step)

end Assembly

end PC2D1.FND06.InternalEvaluation

universe v8_closure_ce6250e4f908485c_u0
theorem _root_.«PC2D1».«FND06».«InternalEvaluation».«evaluate» : _root_.«PC2D1».«FND06».«InternalEvaluation».«Expected».«evaluate».{v8_closure_ce6250e4f908485c_u0} :=
  @_root_.«PC2D1».«FND06».«InternalEvaluation».«evaluate_conditional».{v8_closure_ce6250e4f908485c_u0} (@_root_.«PC2D1».«FND06».«FiniteStageTransfer».«transfer».{v8_closure_ce6250e4f908485c_u0}) (@_root_.«PC2D1».«FND06».«ImageRankCut».«bound».{v8_closure_ce6250e4f908485c_u0}) (@_root_.«PC2D1».«FND06».«ParentFragment».«fragment».{v8_closure_ce6250e4f908485c_u0})
