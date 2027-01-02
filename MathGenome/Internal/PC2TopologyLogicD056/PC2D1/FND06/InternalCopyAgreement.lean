import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCopyAgreement
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalDescentDiagram
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Codes
universe u
namespace PC2D1.FND06.InternalCopyAgreement
open InternalIteration InternalCuts InternalDescentDiagram Reflection ExtenderTruth.Codes
open InternalDescentCopy
open private minimal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
variable {M : Type u} {E : M → M → Prop}

private theorem unique {f d a x y : M} (h : graphOn E f d)
    (p : graphValue E f a x) (q : graphValue E f a y) : x = y :=
  (h.1.2 a ((h.1.1 a).mpr ⟨x,p⟩)).unique p q

variable {o : M} {I : Machine E o}
variable {N : M}
private abbrev RelN (E : M → M → Prop) (N : M) (x y : {x // E x N}) := E x.val y.val

private theorem coords (tr : Core.transSet E N) {x y z : M} (hz : E z N)
    (h : kuratowski E x y z) : E x N ∧ E y N := by
  obtain ⟨_,_,p,hp,hz'⟩ := h
  have pp := tr z hz p ((hz' p).mpr (.inr rfl))
  exact ⟨tr p pp x ((hp x).mpr (.inl rfl)),tr p pp y ((hp y).mpr (.inr rfl))⟩

private theorem inside (tr : Core.transSet E N) {x y f : M} (hf : E f N)
    (h : graphValue E f x y) : E x N ∧ E y N := by
  obtain ⟨z,hz,p⟩ := h
  exact coords tr (tr f hf z hz) p

private theorem twoAbs (tr : Core.transSet E N) (x y z : {x // E x N}) :
    twoSet (RelN E N) x y z ↔ twoSet E x.val y.val z.val := by
  constructor
  · intro h a
    constructor
    · intro ha
      exact ((h ⟨a,tr _ z.property _ ha⟩).mp ha).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact (h x).mpr (.inl rfl)
      · exact (h y).mpr (.inr rfl)
  · exact fun h a => (h a.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

private theorem pairAbs (tr : Core.transSet E N) (x y z : {x // E x N}) :
    kuratowski (RelN E N) x y z ↔ kuratowski E x.val y.val z.val := by
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨_,(twoAbs tr _ _ _).mp ha,_,(twoAbs tr _ _ _).mp hb,(twoAbs tr _ _ _).mp h⟩
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨⟨a,tr _ z.property _ ((h a).mpr (.inl rfl))⟩,(twoAbs tr _ _ _).mpr ha,
      ⟨b,tr _ z.property _ ((h b).mpr (.inr rfl))⟩,(twoAbs tr _ _ _).mpr hb,
      (twoAbs tr _ _ _).mpr h⟩

private theorem valueAbs (tr : Core.transSet E N) (f x y : {x // E x N}) :
    graphValue (RelN E N) f x y ↔ graphValue E f.val x.val y.val := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨_,hz,(pairAbs tr _ _ _).mp h⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨⟨z,tr _ f.property _ hz⟩,hz,(pairAbs tr _ _ _).mpr h⟩

/- A single first-order formula valid in every membership structure.
This uniformity allows transfer between two different set models. -/
namespace Uniform
open FirstOrder.Language
variable {α : Type}
def Express (P : ∀ X : Type u, (X → X → Prop) → (α → X) → Prop) :=
  ∃ p : Form α, ∀ (X : Type u) [Nonempty X] (r : X → X → Prop) (s : α → X),
    Core.truth r p s ↔ P X r s

variable {P Q : ∀ X : Type u, (X → X → Prop) → (α → X) → Prop}

theorem conj (h : Express P) (j : Express Q) :
    Express (fun X r s => P X r s ∧ Q X r s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  refine ⟨p ⊓ q, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  exact Formula.realize_inf.trans (and_congr (hp X r s) (hq X r s))

theorem neg (h : Express P) : Express (fun X r s => ¬ P X r s) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.not, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  exact Formula.realize_not.trans (not_congr (hp X r s))

theorem imp (h : Express P) (j : Express Q) :
    Express (fun X r s => P X r s → Q X r s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  refine ⟨p.imp q, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  exact Formula.realize_imp.trans (imp_congr (hp X r s) (hq X r s))

theorem equiv (h : Express P) (j : Express Q) :
    Express (fun X r s => P X r s ↔ Q X r s) := by
  obtain ⟨p,hp⟩ := conj (imp h j) (imp j h)
  exact ⟨p,fun X _ r s => (hp X r s).trans iff_iff_implies_and_implies.symm⟩

theorem disj (h : Express P) (j : Express Q) :
    Express (fun X r s => P X r s ∨ Q X r s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  refine ⟨p ⊔ q, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  exact Formula.realize_sup.trans (or_congr (hp X r s) (hq X r s))

variable {R : ∀ X : Type u, (X → X → Prop) → (α → X) → X → Prop}
theorem all (h : Express (fun X r (s : Option α → X) => R X r (s ∘ some) (s none))) :
    Express (fun X r s => ∀ x, R X r s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Core.univ p, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  unfold Core.truth; rw [univClause]; exact forall_congr' fun x => hp X r (fun j => j.elim x s)

theorem ex (h : Express (fun X r (s : Option α → X) => R X r (s ∘ some) (s none))) :
    Express (fun X r s => ∃ x, R X r s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Core.exist p, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  unfold Core.truth; rw [existClause]; exact exists_congr fun x => hp X r (fun j => j.elim x s)

theorem mem (x y : α) : Express.{u} (fun _ r s => r (s x) (s y)) :=
  ⟨Core.mem x y,fun _ _ _ _ => Iff.rfl⟩
theorem eqn (x y : α) : Express.{u} (fun _ _ s => s x = s y) :=
  ⟨Core.eq x y,fun _ _ _ _ => Iff.rfl⟩
theorem val (f x y : α) : Express.{u} (fun _ r s => graphValue r (s f) (s x) (s y)) :=
  ⟨Core.eval f x y,fun _ _ r s => (graphFormulas r s f x y).2.1⟩
theorem fn (f d : α) : Express.{u} (fun _ r s => graphOn r (s f) (s d)) :=
  ⟨Core.functionGraph f d,fun _ _ r s => (graphFormulas r s f d d).2.2.1⟩
theorem ord (a : α) : Express.{u} (fun _ r s => isOrdSet r (s a)) :=
  ⟨Core.ordinal a,fun _ _ r s => (ordinalRealize r s a).2.1⟩
end Uniform
variable {A N s : M}

private theorem down (tr : Core.transSet E A) :
    Absolute.Down E {x | E x A} := fun x y h hy => tr y hy x h

private theorem nextDown {x y : {a // E a A}} (h : Next E x.val y.val) :
    Next (RelN E A) x y :=
  fun z => (h z.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)
private theorem ordinalAbs [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E A)
    (a : {x // E x A}) : isOrdSet (RelN E A) a ↔ isOrdSet E a.val := by
  constructor
  · intro h
    have up (b : {x // E x A}) (t : Core.transSet (RelN E A) b) :
        Core.transSet E b.val := by
      intro x hx y hy
      have xa := tr _ b.property _ hx
      exact t ⟨x,xa⟩ hx ⟨y,tr _ xa _ hy⟩ hy
    apply ordOfTransitiveMembers Z (up a h.1)
    intro x hx
    exact up ⟨x,tr _ a.property _ hx⟩ (ordMember h hx).1
  · rintro ⟨t,wf,irr,total,trans⟩
    refine ⟨fun x hx y hy => t _ hx _ hy,?_,fun x => irr x.val,
      fun x hx y hy => (total _ hx _ hy).imp Subtype.ext id,
      fun x hx y hy z hz => trans _ hx _ hy _ hz⟩
    rintro b sub ⟨x,hx⟩
    obtain ⟨z,hz,min⟩ := wf b.val (fun y hy => sub ⟨y,tr _ b.property _ hy⟩ hy) ⟨x.val,hx⟩
    exact ⟨⟨z,tr _ b.property _ hz⟩,hz,fun y => min y.val⟩

private theorem subAbs (tr : Core.transSet E A) (x y : {x // E x A}) :
    setIncl (RelN E A) x y ↔ setIncl E x.val y.val :=
  ⟨fun h z hz => h ⟨z,tr _ x.property _ hz⟩ hz,fun h z => h z.val⟩

section CutTransfer
variable {A N s d δ Q R : M}

private def Hierarchy (E : M → M → Prop) (a T : M) :=
  isOrdSet E a ∧ ∃ d H, Next E a d ∧ graphOn E H d ∧ graphValue E H a T ∧
    ∀ i U, graphValue E H i U → ∀ x, E x U ↔
      ∃ j W, E j i ∧ graphValue E H j W ∧ setIncl E x W

private theorem hierarchyFormula : Uniform.Express.{u} (fun _ r (v : Fin 2 → _) =>
    Hierarchy r (v 0) (v 1)) := by
  unfold Hierarchy Next setIncl
  repeat' first | apply Uniform.ord | apply Uniform.fn | apply Uniform.val | apply Uniform.mem
                | apply Uniform.eqn | apply Uniform.equiv | apply Uniform.imp | apply Uniform.disj
                | apply Uniform.conj | apply Uniform.all | apply Uniform.ex

private theorem hierarchyAbs [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E A)
    (a T : {x // E x A}) :
    Hierarchy (RelN E A) a T ↔ Level E (fun x => E x A) a.val T.val := by
  constructor
  · rintro ⟨ord,d,H,next,tab,top,rule⟩
    refine ⟨a.property,T.property,(ordinalAbs Z tr a).mp ord,d.val,H.val,d.property,H.property,
      Absolute.nextUp (down tr) (i := a) (j := d) next,
      (Absolute.graphIff (down tr) H d).mp tab,(valueAbs tr H a T).mp top,?_⟩
    intro i U v x
    obtain ⟨hi,hu⟩ := inside tr H.property v
    let b : {x // E x A} := ⟨i,hi⟩
    let B : {x // E x A} := ⟨U,hu⟩
    have step := rule b B ((valueAbs tr H b B).mpr v)
    constructor
    · intro hx
      let y : {x // E x A} := ⟨x,tr _ hu _ hx⟩
      obtain ⟨j,W,hj,w,sub⟩ := (step y).mp hx
      exact ⟨y.property,j.val,W.val,hj,(valueAbs tr _ _ _).mp w,(subAbs tr y W).mp sub⟩
    · rintro ⟨xa,j,W,hj,w,sub⟩
      obtain ⟨ja,wa⟩ := inside tr H.property w
      exact (step ⟨x,xa⟩).mpr ⟨⟨j,ja⟩,⟨W,wa⟩,hj,(valueAbs tr _ _ _).mpr w,
        (subAbs tr _ _).mpr sub⟩
  · rintro ⟨_,_,ord,d,H,da,ha,next,tab,top,rule⟩
    let b : {x // E x A} := ⟨d,da⟩
    let h : {x // E x A} := ⟨H,ha⟩
    refine ⟨(ordinalAbs Z tr a).mpr ord,b,h,nextDown next,
      (Absolute.graphIff (down tr) h b).mpr tab,(valueAbs tr h a T).mpr top,?_⟩
    intro i U v x
    have step := rule _ _ ((valueAbs tr h i U).mp v) x.val
    constructor
    · intro hx
      obtain ⟨_,j,W,hj,w,sub⟩ := step.mp hx
      obtain ⟨ja,wa⟩ := inside tr ha w
      exact ⟨⟨j,ja⟩,⟨W,wa⟩,hj,(valueAbs tr _ _ _).mpr w,(subAbs tr _ _).mpr sub⟩
    · rintro ⟨j,W,hj,w,sub⟩
      exact step.mpr ⟨x.property,j.val,W.val,hj,(valueAbs tr _ _ _).mp w,(subAbs tr _ _).mp sub⟩

theorem moveLevel [Nonempty M] (Z : modelsZF E) (ta : Core.transSet E A)
    (tn : Core.transSet E N) (em : Embedding E I A N s) (el : Instances E A N s)
    (v : graphValue E s d δ) (w : graphValue E s Q R)
    (lev : Level E (fun x => E x A) d Q) : Level E (fun x => E x N) δ R := by
  let a : {x // E x A} := ⟨d,lev.1⟩
  let b : {x // E x A} := ⟨Q,lev.2.1⟩
  let c : {x // E x N} := ⟨δ,em.1.2 _ _ v⟩
  let e : {x // E x N} := ⟨R,em.1.2 _ _ w⟩
  let _ : Nonempty {x // E x A} := ⟨a⟩
  let _ : Nonempty {x // E x N} := ⟨c⟩
  obtain ⟨t,h⟩ := hierarchyFormula.{u}
  have mv := el 2 t ![a,b] ![c,e] (by intro i; fin_cases i; exact v; exact w)
  exact (hierarchyAbs Z tn c e).mp ((h _ (RelN E N) ![c,e]).mp
    (mv.mp ((h _ (RelN E A) ![a,b]).mpr ((hierarchyAbs Z ta a b).mpr lev))))
end CutTransfer


section Segment
variable {S δ R k φ : M}

private theorem levelTrans (lev : Level E (fun x => E x S) δ R) : Core.transSet E R := by
  obtain ⟨_,_,ord,_,_,_,_,_,_,top,rule⟩ := lev
  intro x hx y hy
  obtain ⟨_,i,W,hi,w,sub⟩ := (rule _ _ top x).mp hx
  obtain ⟨ys,j,V,hj,v,inc⟩ := (rule _ _ w y).mp (sub _ hy)
  exact (rule _ _ top y).mpr ⟨ys,j,V,ord.1 _ hi _ hj,v,inc⟩

private theorem levelSubset (lev : Level E (fun x => E x S) δ R)
    (a x : M) (ha : E a R) (hs : E x S) (sub : setIncl E x a) : E x R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,top,rule⟩ := lev
  obtain ⟨_,i,W,hi,w,h⟩ := (rule _ _ top a).mp ha
  exact (rule _ _ top x).mpr ⟨hs,i,W,hi,w,fun z hz => h z (sub z hz)⟩

/-- A hierarchy table in a rank segment remains correct in its ambient
transitive model. Subsets of each entry are still in the segment. -/
theorem liftLevel {r X : M} (ts : Core.transSet E S)
    (high : Level E (fun x => E x S) δ R)
    (low : Level E (fun x => E x R) r X) :
    Level E (fun x => E x S) r X := by
  have inc := ts R high.2.1
  obtain ⟨hr,hx,ord,d,H,hd,hh,next,tab,top,rule⟩ := low
  refine ⟨inc _ hr,inc _ hx,ord,d,H,inc _ hd,inc _ hh,next,tab,top,?_⟩
  intro i Y v x
  rw [rule i Y v x]
  constructor
  · exact fun h => ⟨inc _ h.1,h.2⟩
  · rintro ⟨hs,j,W,hj,w,sub⟩
    exact ⟨levelSubset high W x (inside (levelTrans high) hh w).2 hs sub,j,W,hj,w,sub⟩

variable {B r g β d Q C U J K : M}

theorem commonOfImages [Nonempty M] (Z : modelsZF E)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    (step : StepData E I k r g β A B d Q C U J)
    (sup : Target E I A N s) (ts : Core.transSet E S)
    (copy : Embedding E I U S K)
    (sr : graphValue E s r φ) (kr : graphValue E K r φ)
    {X Y : M} (common : Common E A Q r X)
    (sx : graphValue E s X Y) (kx : graphValue E K X Y) :
    Common E N S φ Y :=
  ⟨moveLevel Z step.supplier.1 sup.1 sup.2.2.1 (inst _ _ _ sup.2.2.1) sr sx common.1,
   moveLevel Z step.range.1 ts copy (inst _ _ _ copy) kr kx
     (liftLevel step.range.1 step.cut.2.2.2 common.2)⟩
end Segment

section Calculation
variable {D R H W S : M}

/-- W may also evaluate other names outside D. -/
def EvaluatesOn (E : M → M → Prop) (D R W : M) :=
  (∀ p, E p D → ∃ y, graphValue E W p y) ∧
  ∀ p, E p D → ∀ y, graphValue E W p y →
    ∀ z, E z y ↔ ∃ q, E q D ∧ graphValue E R q p ∧ graphValue E W q z

/-- Internal Foundation on values replaces external accessibility. -/
theorem identify [Nonempty M] (Z : modelsZF E)
    (h : CopyCut.Computes E D R H) (w : EvaluatesOn E D R W)
    (bound : ∀ p y, E p D → graphValue E W p y → E y S) :
    ∀ p y, E p D → graphValue E W p y → graphValue E H p y := by
  let bad := fun y => ∃ p, E p D ∧ graphValue E W p y ∧ ¬ graphValue E H p y
  have db : Reflection.D E (fun s : Unit → M => bad (s ())) := by
    unfold bad
    repeat' first | apply graphC | apply memC | apply Reflection.D.ex
                  | apply Reflection.D.and | apply Reflection.D.neg
  intro p y hp v
  by_contra no
  obtain ⟨x,_,⟨a,ha,vx,fail⟩,least⟩ :=
    minimal Z S bad db ⟨y,bound p y hp v,p,hp,v,no⟩
  have ih (q z) (hq : E q D) (edge : graphValue E R q a)
      (vz : graphValue E W q z) : graphValue E H q z :=
    Classical.byContradiction fun miss =>
      least z ((w.2 a ha x vx z).mpr ⟨q,hq,edge,vz⟩) (bound q z hq vz) ⟨q,hq,vz,miss⟩
  obtain ⟨u,vu⟩ := (h.1.1.2 _ ha).exists
  have eq : x = u := by
    apply (extensionalitySemantics _).mp (Z _ ((memZF _).mpr (by simp)))
    intro z
    rw [w.2 a ha x vx z,h.2 a ha u vu z]
    constructor
    · rintro ⟨q,hq,e,vz⟩
      exact ⟨q,hq,e,ih q z hq e vz⟩
    · rintro ⟨q,hq,e,vz⟩
      obtain ⟨b,vb⟩ := w.1 q hq
      exact ⟨q,hq,e,unique h.1 vz (ih q b hq e vb) ▸ vb⟩
  exact fail (eq.symm ▸ vu)

private theorem computesAbs (tr : Core.transSet E A) (d r h : {x // E x A}) :
    CopyCut.Computes (RelN E A) d r h ↔ CopyCut.Computes E d.val r.val h.val := by
  refine and_congr (Absolute.graphIff (down tr) h d) ?_
  constructor
  · intro rule x hx y v z
    let i : {x // E x A} := ⟨x,tr _ d.property _ hx⟩
    let j : {x // E x A} := ⟨y,(inside tr h.property v).2⟩
    have eq := rule i hx j ((valueAbs tr h i j).mpr v)
    constructor
    · intro hz
      let k : {x // E x A} := ⟨z,tr _ j.property _ hz⟩
      obtain ⟨p,hp,e,u⟩ := (eq k).mp hz
      exact ⟨p.val,hp,(valueAbs tr r p i).mp e,(valueAbs tr h p k).mp u⟩
    · rintro ⟨p,hp,e,u⟩
      let k : {x // E x A} := ⟨z,(inside tr h.property u).2⟩
      let b : {x // E x A} := ⟨p,tr _ d.property _ hp⟩
      exact (eq k).mpr ⟨b,hp,(valueAbs tr r b i).mpr e,(valueAbs tr h b k).mpr u⟩
  · intro rule i hi j v k
    rw [show RelN E A k j = E k.val j.val from rfl,
      rule _ hi _ ((valueAbs tr h i j).mp v) k.val]
    constructor
    · rintro ⟨p,hp,e,u⟩
      let b : {x // E x A} := ⟨p,tr _ d.property _ hp⟩
      exact ⟨b,hp,(valueAbs tr r b i).mpr e,(valueAbs tr h b k).mpr u⟩
    · rintro ⟨p,hp,e,u⟩
      exact ⟨p.val,hp,(valueAbs tr r p i).mp e,(valueAbs tr h p k).mp u⟩

private theorem transferThree
    (P : ∀ X : Type u, (X → X → Prop) → X → X → X → Prop)
    (form : Uniform.Express fun X r (v : Fin 3 → X) => P X r (v 0) (v 1) (v 2))
    (abs : ∀ B, Core.transSet E B → ∀ x y z : {a // E a B},
      P _ (RelN E B) x y z ↔ P M E x.val y.val z.val)
    (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    {x y z a b c : M} (hx : graphValue E s x a) (hy : graphValue E s y b)
    (hz : graphValue E s z c) (h : P _ E x y z) : P _ E a b c := by
  have dom := em.1.1.1.1
  let v : Fin 3 → {x // E x A} :=
    ![⟨x,(dom _).mpr ⟨_,hx⟩⟩,⟨y,(dom _).mpr ⟨_,hy⟩⟩,⟨z,(dom _).mpr ⟨_,hz⟩⟩]
  let w : Fin 3 → {x // E x N} :=
    ![⟨a,em.1.2 _ _ hx⟩,⟨b,em.1.2 _ _ hy⟩,⟨c,em.1.2 _ _ hz⟩]
  let _ : Nonempty {x // E x A} := ⟨v 0⟩
  let _ : Nonempty {x // E x N} := ⟨w 0⟩
  obtain ⟨p,hp⟩ := form
  have mv := el 3 p v w (by intro i; fin_cases i; exact hx; exact hy; exact hz)
  exact (abs N tn (w 0) (w 1) (w 2)).mp ((hp _ (RelN E N) w).mp
    (mv.mp ((hp _ (RelN E A) v).mpr ((abs A ta (v 0) (v 1) (v 2)).mpr h))))

private theorem computationFormula : Uniform.Express.{u} (fun _ r (v : Fin 3 → _) =>
    CopyCut.Computes r (v 0) (v 1) (v 2)) := by
  unfold CopyCut.Computes
  repeat' first | apply Uniform.fn | apply Uniform.val | apply Uniform.mem
                | apply Uniform.equiv | apply Uniform.imp
                | apply Uniform.conj | apply Uniform.all | apply Uniform.ex

variable {D' R' H' : M}

theorem moveCalculation (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    (d : graphValue E s D D') (r : graphValue E s R R') (h : graphValue E s H H')
    (computation : CopyCut.Computes E D R H) : CopyCut.Computes E D' R' H' :=
  transferThree (fun _ => CopyCut.Computes) computationFormula
    (fun _ => computesAbs) ta tn em el d r h computation

theorem moveName (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    {f a x f' a' x' : M} (h : graphValue E s H H') (hf : graphValue E s f f')
    (ha : graphValue E s a a') (hx : graphValue E s x x')
    (name : Name E H f a x) : Name E H' f' a' x' := by
  obtain ⟨z,p,v⟩ := name
  obtain ⟨z',hz⟩ := (em.1.1.1.1 z).mp
    (inside ta ((em.1.1.1.1 H).mpr ⟨_,h⟩) v).1
  refine ⟨z',?_,?_⟩
  · exact transferThree (fun _ => kuratowski)
      ⟨Core.pair 0 1 2,fun _ _ r s => (graphFormulas r s 0 1 2).1⟩
      (fun _ => pairAbs) ta tn em el hf ha hz p
  · exact transferThree (fun _ => graphValue) (Uniform.val 0 1 2)
      (fun _ => valueAbs) ta tn em el h hz hx v
end Calculation
theorem moveMembership {B P π x y a b : M} (h : Embedding E I B P π)
    (el : Instances E B P π) (hx : graphValue E π x a) (hy : graphValue E π y b) :
    E x y ↔ E a b := by
  have dom := h.1.1.1.1
  let s : Fin 2 → {z // E z B} := ![⟨x,(dom x).mpr ⟨a,hx⟩⟩,⟨y,(dom y).mpr ⟨b,hy⟩⟩]
  let t : Fin 2 → {z // E z P} := ![⟨a,h.1.2 _ _ hx⟩,⟨b,h.1.2 _ _ hy⟩]
  apply el 2 (Core.mem 0 1) s t
  intro i
  fin_cases i
  · exact hx
  · exact hy

section Index

/-- An extensional enumeration of collapsed values suffices for the
supplier's restricted Mostowski principle. The enumeration itself need
only exist in the ambient universe. -/
theorem computeInSupplier [Nonempty M] (Z : modelsZF E)
    {r R V U : M} (tr : Core.transSet E A) (room : CollapseRoom E A r)
    (ra : E R A) (ev : EvaluatesOn E r R V)
    (bd : ∀ p y, E p r → graphValue E V p y → E y U)
    (inj : ∀ p q y, E p r → E q r → graphValue E V p y → graphValue E V q y → p = q) :
    ∃ H, E H A ∧ CopyCut.Computes E r R H := by
  obtain ⟨hr,collapse⟩ := room
  let d : {x // E x A} := ⟨r,hr⟩
  let e : {x // E x A} := ⟨R,ra⟩
  have wf : Core.Recursion.minimalProperty (RelN E A) d e := by
    intro b sub ne
    let pred := fun y => ∃ p, E p b.val ∧ graphValue E V p y
    have defn : Reflection.D E (fun s : Unit → M => pred (s ())) := by
      unfold pred
      repeat' first | apply graphC | apply memC | apply Reflection.D.ex | apply Reflection.D.and
    obtain ⟨i,hi⟩ := ne
    obtain ⟨u,vu⟩ := ev.1 i.val (sub i hi)
    obtain ⟨x,_,⟨p,hp,vp⟩,least⟩ :=
      minimal Z U pred defn ⟨u,bd _ _ (sub i hi) vu,i.val,hi,vu⟩
    let a : {x // E x A} := ⟨p,tr _ b.property _ hp⟩
    refine ⟨a,hp,?_⟩
    intro j hj edge
    obtain ⟨y,vy⟩ := ev.1 j.val (sub j hj)
    exact least y ((ev.2 p (sub a hp) x vp y).mpr
      ⟨j.val,sub j hj,(valueAbs tr e j a).mp edge,vy⟩)
      (bd _ _ (sub j hj) vy) ⟨j.val,hj,vy⟩
  have ext : Core.Collapse.extensional (fun x => RelN E A x d) (graphValue (RelN E A) e) := by
    intro i hi j hj same
    obtain ⟨x,vx⟩ := ev.1 i.val hi
    obtain ⟨y,vy⟩ := ev.1 j.val hj
    have eq : x = y := by
      apply (extensionalitySemantics _).mp (Z _ ((memZF _).mpr (by simp)))
      intro z
      rw [ev.2 _ hi _ vx z,ev.2 _ hj _ vy z]
      apply exists_congr
      intro p
      apply and_congr_right
      intro hp
      let a : {x // E x A} := ⟨p,tr r hr p hp⟩
      exact and_congr ((valueAbs tr e a i).symm.trans
        ((same a hp).trans (valueAbs tr e a j))) Iff.rfl
    exact Subtype.ext (inj _ _ _ hi hj vx (eq.symm ▸ vy))
  obtain ⟨_,h,iso,rule⟩ := collapse e wf ext
  exact ⟨h.val,h.property,(computesAbs tr d e h).mp ⟨iso.1,fun x _ => rule x⟩⟩
end Index
section Small
variable {B P k r g β d Q C U J π l φ F W S L K X : M}

/-- A selector for one representative per equivalence class. Both
evaluations are in the ambient universe. Only the selector and its
edge relation have to be mapped by the supplier embedding. -/
def Small (E : M → M → Prop) (C W s π X r φ : M) :=
  ∃ T R T' R' V V', graphValue E s T T' ∧ graphValue E s R R' ∧
    (∀ i x, graphValue E V i x ↔ ∃ z, graphValue E T i z ∧ graphValue E C z x) ∧
    (∀ i x, graphValue E V' i x ↔ ∃ z, graphValue E T' i z ∧ graphValue E W z x) ∧
    EvaluatesOn E r R V ∧ EvaluatesOn E φ R' V' ∧
    (∀ i j x, E i r → E j r → graphValue E V i x → graphValue E V j x → i = j) ∧
    ∀ x, (E x X ∨ x = X ∨ x = r) →
      ∃ i f a z b, E i r ∧ graphValue E T i z ∧ kuratowski E f a z ∧
        graphValue E C z x ∧ graphValue E π f b ∧ graphValue E s f b

theorem composeValues [Nonempty M] (Z : modelsZF E) (T C : M) :
    ∃ V, ∀ i x, graphValue E V i x ↔ ∃ z, graphValue E T i z ∧ graphValue E C z x := by
  obtain ⟨V,hV,_⟩ := existsComposite E Z T C
  refine ⟨V,fun i x => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,code⟩
    obtain ⟨a,z,b,t,c,kp⟩ := (hV p).mp hp
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique code kp
    exact ⟨z,t,c⟩
  · rintro ⟨z,t,c⟩
    obtain ⟨p,kp,_⟩ := pairExists E Z i x
    exact ⟨p,(hV p).mpr ⟨i,z,x,t,c,kp⟩,kp⟩

private theorem valueBound {P k r g C U : M} (col : InternalIteration.Collapse E P k r g C)
    (cover : ∀ x, E x U ↔ ∃ f a, Name E C f a x)
    (p y : M) (v : graphValue E C p y) : E y U := by
  obtain ⟨_,_,_,_,dom,tab,_⟩ := col
  obtain ⟨f,a,_,code⟩ := (dom p).mp ((tab.1.1 p).mpr ⟨y,v⟩)
  exact (cover y).mpr ⟨f,a,p,code,v⟩

theorem agreeSmall [Nonempty M] (Z : modelsZF E)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    (step : StepData E I k r g β A B d Q C U J)
    (sup : Target E I A N s) (col : InternalIteration.Collapse E P l φ F W)
    (cover : ∀ x, E x S ↔ ∃ f a, Name E W f a x)
    (sq : Square E I B P C U J W S L π s K)
    (sd : graphValue E s r φ) (small : Small E C W s π X r φ) :
    ∀ x, (E x X ∨ x = X ∨ x = r) →
      ∃ y, graphValue E s x y ∧ graphValue E K x y := by
  obtain ⟨T,R,T',R',V,V',st,sr,c,c',src,tgt,inj,hit⟩ := small
  have em := sup.2.2.1
  have el := inst _ _ _ em
  have ta := step.supplier.1
  have bd (i y) (_ : E i r) (v : graphValue E V i y) : E y U := by
    obtain ⟨p,_,w⟩ := (c i y).mp v
    exact valueBound step.quotient step.range.2 p y w
  have bd' (i y) (_ : E i φ) (v : graphValue E V' i y) : E y S := by
    obtain ⟨p,_,w⟩ := (c' i y).mp v
    exact valueBound col cover p y w
  have dom := em.1.1.1.1
  obtain ⟨H,hA,comp⟩ := computeInSupplier Z ta step.room ((dom _).mpr ⟨_,sr⟩) src bd inj
  obtain ⟨H',sh⟩ := (dom H).mp hA
  have moved := moveCalculation ta sup.1 em el sd sr sh comp
  have before := identify Z comp src bd
  have after := identify Z moved tgt bd'
  intro x hx
  obtain ⟨i,f,a,z,b,hi,t,p,v,pf,sf⟩ := hit x hx
  have vx := before i x hi ((c i x).mpr ⟨z,t,v⟩)
  obtain ⟨ia,xa⟩ := inside ta hA vx
  have za := (inside ta ((dom _).mpr ⟨_,st⟩) t).2
  obtain ⟨a',sa⟩ := (dom a).mp (coords ta za p).2
  obtain ⟨y,sy⟩ := (dom x).mp xa
  obtain ⟨i',si⟩ := (dom i).mp ia
  obtain ⟨z',sz⟩ := (dom z).mp za
  have hi' := (moveMembership em el si sd).mp hi
  have pair' := transferThree (fun _ => kuratowski)
      ⟨Core.pair 0 1 2,fun _ _ r s => (graphFormulas r s 0 1 2).1⟩
      (fun _ => pairAbs) ta sup.1 em el sf sa sz p
  have val := @transferThree M E o I A N s (fun _ => graphValue) (Uniform.val 0 1 2)
      (fun _ => valueAbs) ta sup.1 em el
  have vy := val sh si sy vx
  obtain ⟨u,⟨w,pw,vu⟩,ku⟩ := sq.names f a x b a' ⟨z,p,v⟩ pf sa
  rw [(pairExists E Z b a').unique pw pair'] at vu
  obtain rfl := unique moved.1 vy (after i' u hi' ((c' i' u).mpr ⟨z',val st si sz t,vu⟩))
  exact ⟨_,sy,ku⟩

theorem conclusionOfSmall [Nonempty M] (Z : modelsZF E)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    (step : StepData E I k r g β A B d Q C U J)
    (sup : Target E I A N s) (col : InternalIteration.Collapse E P l φ F W)
    (rangeS : Core.transSet E S ∧ ∀ x, E x S ↔ ∃ f a, Name E W f a x)
    (sq : Square E I B P C U J W S L π s K)
    (sr : graphValue E s r φ) (common : Common E A Q r X)
    (small : Small E C W s π X r φ) :
    (∃ Y, Common E N S φ Y) ∧ (∃ Y, Common E A Q r Y ∧ Agree E s K Y) ∧
      graphValue E K r φ := by
  have eq := agreeSmall Z inst step sup col rangeS.2 sq sr small
  obtain ⟨u,su,ku⟩ := eq r (.inr (.inr rfl))
  obtain rfl := unique sup.2.2.1.1.1 sr su
  obtain ⟨Y,sy,ky⟩ := eq X (.inr (.inl rfl))
  refine ⟨⟨Y,commonOfImages Z inst step sup rangeS.1 sq.copy sr ku common sy ky⟩,
    ⟨X,common,?_⟩,ku⟩
  intro x hx y
  obtain ⟨z,sz,kz⟩ := eq x (.inl hx)
  exact ⟨fun h => (unique sup.2.2.1.1.1 sz h) ▸ kz,
    fun h => (unique sq.copy.1.1 kz h) ▸ sz⟩
end Small

section Select
variable {P k r g C p R T V : M}

def Tests (E : M → M → Prop) (P k r g C p : M) :=
  (∀ f a, Rep E P k r f a → ∃ x, Name E C f a x) ∧
  (∀ f a x, Name E C f a x → Rep E P k r f a) ∧
  ∀ f a x, Name E C f a x →
    (∀ h b y, Name E C h b y →
      (x = y ↔ Atom E p k g Eq f a h b) ∧ (E x y ↔ Atom E p k g E f a h b)) ∧
    ∀ y, E y x → ∃ h b, Name E C h b y

theorem testsOfCollapse [Nonempty M] (Z : modelsZF E)
    (col : InternalIteration.Collapse E P k r g C) :
    ∃ p, Coding E p k ∧ Coding E p r ∧ Tests E P k r g C p := by
  obtain ⟨p,d,hk,hr,dom,tab,tests⟩ := col
  refine ⟨p,hk,hr,?_,?_,tests⟩
  · intro f a rep
    obtain ⟨z,hz,_⟩ := pairExists E Z f a
    obtain ⟨x,v⟩ := (tab.1.1 z).mp ((dom z).mpr ⟨f,a,rep,hz⟩)
    exact ⟨x,z,hz,v⟩
  · rintro f a x ⟨z,hz,v⟩
    obtain ⟨h,b,rep,pair⟩ := (dom z).mp ((tab.1.1 z).mpr ⟨x,v⟩)
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique hz pair
    exact rep

def Chosen (E : M → M → Prop) (T i f a : M) :=
  ∃ z, graphValue E T i z ∧ kuratowski E f a z

/-- All conditions on the selector are stated without reference to
the collapsed values. The last condition allows changing a function
on the complement of a successful test. -/
structure Selector (E : M → M → Prop) (P k r g p T R : M) : Prop where
  total : ∀ i, E i r → ∃ f a, Chosen E T i f a
  valid : ∀ i f a, E i r → Chosen E T i f a → Rep E P k r f a
  coded : ∀ i z, E i r → graphValue E T i z → ∃ f a, kuratowski E f a z
  edges : ∀ i j f a h b, E i r → E j r → Chosen E T i f a → Chosen E T j h b →
    (graphValue E R i j ↔ Atom E p k g E f a h b)
  distinct : ∀ i j f a h b, E i r → E j r → Chosen E T i f a → Chosen E T j h b →
    Atom E p k g Eq f a h b → i = j
  closed : ∀ j h b f a, E j r → Chosen E T j h b → Rep E P k r f a →
    Atom E p k g E f a h b →
    ∃ i u c, E i r ∧ Chosen E T i u c ∧ Atom E p k g Eq f a u c

theorem evaluateSelector [Nonempty M] (Z : modelsZF E)
    (q : Tests E P k r g C p) (sel : Selector E P k r g p T R)
    (comp : ∀ i x, graphValue E V i x ↔ ∃ z, graphValue E T i z ∧ graphValue E C z x) :
    EvaluatesOn E r R V ∧
    ∀ i j x, E i r → E j r → graphValue E V i x → graphValue E V j x → i = j := by
  have read (i x) (hi : E i r) (v : graphValue E V i x) :
      ∃ f a, Chosen E T i f a ∧ Name E C f a x := by
    obtain ⟨z,t,w⟩ := (comp i x).mp v
    obtain ⟨f,a,h⟩ := sel.coded i z hi t
    exact ⟨f,a,⟨z,t,h⟩,z,h,w⟩
  have put (i f a x) (c : Chosen E T i f a) (n : Name E C f a x) :
      graphValue E V i x := by
    obtain ⟨z,t,h⟩ := c
    obtain ⟨w,b,v⟩ := n
    rw [(pairExists E Z f a).unique b h] at v
    exact (comp i x).mpr ⟨z,t,v⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨f,a,c⟩ := sel.total i hi
    obtain ⟨x,n⟩ := q.1 _ _ (sel.valid _ _ _ hi c)
    exact ⟨x,put i f a x c n⟩
  · intro j hj y v x
    obtain ⟨h,b,c,n⟩ := read _ _ hj v
    constructor
    · intro edge
      obtain ⟨f,a,m⟩ := (q.2.2 _ _ _ n).2 x edge
      obtain ⟨i,u,d,hi,t,eq⟩ := sel.closed j h b f a hj c (q.2.1 _ _ _ m)
        (((q.2.2 _ _ _ m).1 _ _ _ n).2.mp edge)
      obtain ⟨z,l⟩ := q.1 _ _ (sel.valid _ _ _ hi t)
      obtain rfl := ((q.2.2 _ _ _ m).1 _ _ _ l).1.mpr eq
      exact ⟨i,hi,(sel.edges _ _ _ _ _ _ hi hj t c).mpr
        (((q.2.2 _ _ _ l).1 _ _ _ n).2.mp edge),put _ _ _ _ t l⟩
    · rintro ⟨i,hi,e,w⟩
      obtain ⟨f,a,t,m⟩ := read _ _ hi w
      exact ((q.2.2 _ _ _ m).1 _ _ _ n).2.mpr ((sel.edges _ _ _ _ _ _ hi hj t c).mp e)
  · intro i j x hi hj v w
    obtain ⟨f,a,t,m⟩ := read _ _ hi v
    obtain ⟨h,b,c,n⟩ := read _ _ hj w
    exact sel.distinct _ _ _ _ _ _ hi hj t c (((q.2.2 _ _ _ m).1 _ _ _ n).1.mp rfl)
end Select

section Coverage
variable {B P k r g β d Q C U J π l φ F W S L K X p p' T T' R R' : M}

/-- Covering the two top names suffices. No enumeration of the
elements of X in the supplier is required as a separate premise. -/
theorem smallOfSelectors [Nonempty M] (Z : modelsZF E)
    (q : Tests E B k r g C p) (q' : Tests E P l φ F W p')
    (sel : Selector E B k r g p T R) (sel' : Selector E P l φ F p' T' R')
    (st : graphValue E s T T') (sr : graphValue E s R R')
    (maps : ∀ i f a, E i r → Chosen E T i f a →
      ∃ b, graphValue E π f b ∧ graphValue E s f b)
    (top : ∀ x, x = X ∨ x = r → ∃ i f a, E i r ∧ Chosen E T i f a ∧ Name E C f a x) :
    Small E C W s π X r φ := by
  obtain ⟨V,h⟩ := composeValues Z T C
  obtain ⟨V',h'⟩ := composeValues Z T' W
  obtain ⟨ev,inj⟩ := evaluateSelector Z q sel h
  refine ⟨T,R,T',R',V,V',st,sr,h,h',ev,(evaluateSelector Z q' sel' h').1,inj,?_⟩
  have atTop (x) (hx : x = X ∨ x = r) : ∃ i, E i r ∧ graphValue E V i x := by
    obtain ⟨i,f,a,hi,⟨z,t,b⟩,w,c,v⟩ := top x hx
    rw [(pairExists E Z f a).unique c b] at v
    exact ⟨i,hi,(h _ _).mpr ⟨z,t,v⟩⟩
  intro x hx
  have below : ∃ i, E i r ∧ graphValue E V i x := by
    rcases hx with hx | hx
    · obtain ⟨j,hj,v⟩ := atTop X (.inl rfl)
      obtain ⟨i,hi,_,w⟩ := (ev.2 j hj X v x).mp hx
      exact ⟨i,hi,w⟩
    · exact atTop x hx
  obtain ⟨i,hi,v⟩ := below
  obtain ⟨z,t,w⟩ := (h i x).mp v
  obtain ⟨f,a,b⟩ := sel.coded i z hi t
  obtain ⟨u,m,n⟩ := maps i f a hi ⟨z,t,b⟩
  exact ⟨i,f,a,z,u,hi,t,b,w,m,n⟩

theorem conclusionOfSelectors [Nonempty M] (Z : modelsZF E)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    (step : StepData E I k r g β A B d Q C U J)
    (sup : Target E I A N s) (col : InternalIteration.Collapse E P l φ F W)
    (rangeS : Core.transSet E S ∧ ∀ x, E x S ↔ ∃ f a, Name E W f a x)
    (sq : Square E I B P C U J W S L π s K)
    (sr : graphValue E s r φ) (common : Common E A Q r X)
    (build : ∀ p p', Coding E p k → Coding E p r → Coding E p' l → Coding E p' φ →
      Tests E B k r g C p → Tests E P l φ F W p' →
      ∃ T R T' R', Selector E B k r g p T R ∧ Selector E P l φ F p' T' R' ∧
        graphValue E s T T' ∧ graphValue E s R R' ∧
        (∀ i f a, E i r → Chosen E T i f a →
          ∃ b, graphValue E π f b ∧ graphValue E s f b) ∧
        ∀ x, x = X ∨ x = r → ∃ i f a, E i r ∧ Chosen E T i f a ∧ Name E C f a x) :
    (∃ Y, Common E N S φ Y) ∧ (∃ Y, Common E A Q r Y ∧ Agree E s K Y) ∧
      graphValue E K r φ := by
  obtain ⟨p,hk,hr,q⟩ := testsOfCollapse Z step.quotient
  obtain ⟨p',hl,hφ,q'⟩ := testsOfCollapse Z col
  obtain ⟨_,_,_,_,a,b,c,d,e,f⟩ := build p p' hk hr hl hφ q q'
  exact conclusionOfSmall Z inst step sup col rangeS sq sr common
    (smallOfSelectors Z q q' a b c d e f)
end Coverage

section Evaluation
variable {B P k r g β d Q C U J π l φ F W S L K X p : M}

def Reads (E : M → M → Prop) (P k r C J : M) :=
  ∀ f a v, Rep E P k r f a → graphValue E J f v →
    ∀ x, Name E C f a x → graphValue E v a x

private theorem mapGraph {f h : M}
    (tb : Core.transSet E B) (tp : Core.transSet E P)
    (em : Embedding E I B P π) (el : Instances E B P π)
    (pf : graphValue E π f h) (pk : graphValue E π k l) (tab : graphOn E f k) :
    graphOn E h l :=
  transferThree (fun _ e a b _ => graphOn e a b) (Uniform.fn 0 1)
    (fun _ tr a b _ => Absolute.graphIff (down tr) a b) tb tp em el pf pk pk tab

private theorem reflectValue {f x y h a b : M}
    (tb : Core.transSet E B) (tp : Core.transSet E P)
    (em : Embedding E I B P π) (el : Instances E B P π)
    (pf : graphValue E π f h) (px : graphValue E π x a) (py : graphValue E π y b)
    (v : graphValue E h a b) : graphValue E f x y := by
  have dom := em.1.1.1.1
  let t : Fin 3 → {z // E z B} :=
    ![⟨f,(dom _).mpr ⟨_,pf⟩⟩,⟨x,(dom _).mpr ⟨_,px⟩⟩,⟨y,(dom _).mpr ⟨_,py⟩⟩]
  let w : Fin 3 → {z // E z P} :=
    ![⟨h,em.1.2 _ _ pf⟩,⟨a,em.1.2 _ _ px⟩,⟨b,em.1.2 _ _ py⟩]
  let _ : Nonempty {z // E z B} := ⟨t 0⟩
  let _ : Nonempty {z // E z P} := ⟨w 0⟩
  have mv := el 3 (Core.eval 0 1 2) t w (by intro i; fin_cases i; exact pf; exact px; exact py)
  exact (valueAbs tb (t 0) (t 1) (t 2)).mp
    ((graphFormulas (RelN E B) t 0 1 2).2.1.mp (mv.mpr
      ((graphFormulas (RelN E P) w 0 1 2).2.1.mpr ((valueAbs tp _ _ _).mpr v))))

/-- Reflect evaluation through the copy square. Only individual seeds
are used here, with no assumption on the image of the support. -/
theorem sourceReads
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    (step : StepData E I k r g β A B d Q C U J)
    (sup : Target E I A N s) (par : Target E I B P π)
    (pk : graphValue E π k l) (sr : graphValue E s r φ)
    (ts : Core.transSet E S) (sq : Square E I B P C U J W S L π s K)
    (seeds : ∀ a b, E a r → graphValue E s a b → graphValue E K a b)
    (ev : Reads E P l φ W L) : Reads E B k r C J := by
  intro f a v rep jv x name
  have ep := par.2.2.1
  have es := sup.2.2.1
  obtain ⟨h,ph⟩ := (ep.1.1.1.1 f).mp rep.1
  obtain ⟨b,sb⟩ := (es.1.1.1.1 a).mp (step.supplier.1 r step.margin.2.1 a rep.2.2)
  have rep' : Rep E P l φ h b := ⟨ep.1.2 _ _ ph,
    mapGraph step.parent.1 par.1 ep (inst _ _ _ ep) ph pk rep.2.1,
    (moveMembership es (inst _ _ _ es) sb sr).mp rep.2.2⟩
  obtain ⟨w,kw,lw⟩ := sq.commutes _ _ _ rep.1 jv ph
  obtain ⟨y,ny,ky⟩ := sq.names _ _ _ _ _ name ph sb
  exact reflectValue step.range.1 ts sq.copy (inst _ _ _ sq.copy)
    kw (seeds _ _ rep.2.2 sb) ky (ev _ _ _ rep' lw y ny)

/-- The identity name at every seed witnesses the support bound. -/
theorem supportBound
    (step : StepData E I k r g β A B d Q C U J)
    (el : Instances E B U J) (ev : Reads E B k r C J)
    {j : M} (jk : graphValue E J k j) : setIncl E r j := by
  obtain ⟨f,hf,tab,_,names⟩ := step.seeds
  obtain ⟨v,jv⟩ := (step.elementary.1.1.1.1 f).mp hf
  have gv := mapGraph step.parent.1 step.range.1 step.elementary el jv jk tab
  intro a ha
  exact (gv.1.1 a).mpr ⟨a,ev f a v ⟨hf,tab,ha⟩ jv a (names a ha)⟩
end Evaluation

section Normalize
variable {P k r C J U V Y g p : M}

private def Mask (E : M → M → Prop) (V f h : M) :=
  ∀ i y, graphValue E h i y → E y V ∧ ∀ x, graphValue E f i x → E x V → x = y

private theorem maskFormula : Uniform.Express.{u} (fun _ e (s : Fin 3 → _) =>
    Mask e (s 0) (s 1) (s 2)) := by
  unfold Mask
  repeat' first | apply Uniform.val | apply Uniform.mem | apply Uniform.eqn
                | apply Uniform.imp | apply Uniform.conj | apply Uniform.all

private theorem maskFunction (frag : Fragment E (fun x => E x P) P k)
    (a f v z : {x // E x P}) (ak : a.val = k) (hz : E z.val v.val)
    (tab : graphOn (RelN E P) f a) :
    ∃ h, graphOn (RelN E P) h a ∧ Mask (RelN E P) v f h := by
  obtain ⟨_,_,_,hk,ins,_⟩ := frag
  let X := {x // E x P}
  let _ : Nonempty X := ⟨a⟩
  let e := RelN E P
  let T := fun (i y : X) => e y v ∧ ∀ x, graphValue e f i x → e x v → x = y
  have defn : Def₂ e T := by
    intro α i y
    unfold T
    repeat' first | apply graphC | apply memC | apply ExtenderTruth.Ambient.eqD
                  | apply D.imp | apply D.and | apply D.all
  have total (i : X) (hi : e i a) : ∃ y, T i y := by
    obtain ⟨x,hx⟩ := (tab.1.1 _).mp hi
    by_cases h : e x v
    · exact ⟨x,h,fun u hu _ => unique tab hu hx⟩
    · exact ⟨z,hz,fun u hu hv => (h (unique tab hu hx ▸ hv)).elim⟩
  obtain ⟨n,b,w,eq⟩ := Reflection.D.binary (R := T) (defn true false)
  have inst : CopyCut.Instances e a := (show (⟨k,hk⟩ : X) = a from Subtype.ext ak.symm) ▸ ins
  obtain ⟨h,gh,val⟩ := (inst n b w).2 (fun i hi => by
    obtain ⟨y,hy⟩ := total i hi
    exact ⟨y,(eq i y).mpr hy⟩)
  refine ⟨h,gh,?_⟩
  intro i y vy
  obtain ⟨u,vu,hu⟩ := val i ((gh.1.1 i).mpr ⟨y,vy⟩)
  rw [unique gh vy vu]
  exact (eq i u).mp hu

/-- Restrict a name to a nonempty codomain using the parent choice
instance at k. Evaluation at the original seed is preserved. -/
theorem normalizeName (frag : Fragment E (fun x => E x P) P k)
    (tr : Core.transSet E U) (em : Embedding E I P U J) (el : Instances E P U J)
    (ev : Reads E P k r C J) (q : Tests E P k r g C p)
    (jv : graphValue E J V Y) (kv : E k V)
    {f a x : M} (name : Name E C f a x) (small : E x Y) :
    ∃ h, E h P ∧ Into E h k V ∧ Name E C h a x := by
  obtain ⟨hf,tab,ha⟩ := q.2.1 _ _ _ name
  have dom := em.1.1.1.1
  obtain ⟨u,ju⟩ := (dom f).mp hf
  let k' : {x // E x P} := ⟨k,frag.2.2.2.choose⟩
  let f' : {x // E x P} := ⟨f,hf⟩
  let v' : {x // E x P} := ⟨V,(dom _).mpr ⟨_,jv⟩⟩
  let y' : {x // E x U} := ⟨Y,em.1.2 _ _ jv⟩
  let u' : {x // E x U} := ⟨u,em.1.2 _ _ ju⟩
  let _ : Nonempty {x // E x P} := ⟨k'⟩
  let _ : Nonempty {x // E x U} := ⟨u'⟩
  obtain ⟨h,gh,mask⟩ := maskFunction frag k' f' v' k' rfl kv
    ((Absolute.graphIff (down frag.1) f' k').mpr tab)
  have rh : Rep E P k r h.val a :=
    ⟨h.property,(Absolute.graphIff (down frag.1) h k').mp gh,ha⟩
  obtain ⟨w,jw⟩ := (dom h.val).mp h.property
  let w' : {x // E x U} := ⟨w,em.1.2 _ _ jw⟩
  obtain ⟨b,hb⟩ := maskFormula.{u}
  have move := el 3 b ![v',f',h] ![y',u',w'] (by
    intro i; fin_cases i; exact jv; exact ju; exact jw)
  have moved : Mask (RelN E U) y' u' w' := (hb _ (RelN E U) ![y',u',w']).mp
    (move.mp ((hb _ (RelN E P) ![v',f',h]).mpr mask))
  obtain ⟨z,nz⟩ := q.1 _ _ rh
  have vz := ev _ _ _ rh jw z nz
  have vx := ev f a u ⟨hf,tab,ha⟩ ju x name
  obtain ⟨au,zu⟩ := inside tr w'.property vz
  let aa : {x // E x U} := ⟨a,au⟩
  let zz : {x // E x U} := ⟨z,zu⟩
  let xx : {x // E x U} := ⟨x,tr _ y'.property _ small⟩
  have same := (moved aa zz ((valueAbs tr w' aa zz).mpr vz)).2 xx
    ((valueAbs tr u' aa xx).mpr vx) small
  refine ⟨h.val,h.property,⟨rh.2.1,?_⟩,(show x = z from congrArg Subtype.val same).symm ▸ nz⟩
  intro i y vy
  obtain ⟨ip,yp⟩ := inside frag.1 h.property vy
  exact (mask ⟨i,ip⟩ ⟨y,yp⟩ ((valueAbs frag.1 _ _ _).mpr vy)).1

theorem mapInto {f h l : M}
    (tp : Core.transSet E P) (tu : Core.transSet E U)
    (em : Embedding E I P U J) (el : Instances E P U J)
    (jf : graphValue E J f h) (jk : graphValue E J k l) (jv : graphValue E J V Y)
    (v : Into E f k V) : Into E h l Y :=
  transferThree (fun _ => Into)
    ⟨Absolute.seqForm 2 1 0,fun _ _ _ s => Absolute.seqSpec s 2 1 0⟩
    (fun _ tr a b c => Absolute.finiteIff (down tr) c b a) tp tu em el jf jk jv v

private theorem transAbs {B : M} (tr : Core.transSet E B) (x : {z // E z B}) :
    Core.transSet (RelN E B) x ↔ Core.transSet E x.val := by
  constructor
  · intro h y hy z hz
    have yb := tr _ x.property _ hy
    exact h ⟨y,yb⟩ hy ⟨z,tr y yb z hz⟩ hz
  · exact fun h y hy z hz => h _ hy _ hz

theorem mapTrans
    (tp : Core.transSet E P) (tu : Core.transSet E U)
    (em : Embedding E I P U J) (el : Instances E P U J)
    (jv : graphValue E J V Y) (v : Core.transSet E V) : Core.transSet E Y := by
  refine transferThree (fun _ e a _ _ => Core.transSet e a) ?_
    (fun _ tr a _ _ => transAbs tr a) tp tu em el jv jv jv v
  unfold Core.transSet
  repeat' first | apply Uniform.mem | apply Uniform.imp | apply Uniform.all

/-- The exact function set in the parent, used to bound quantification
over the representatives separately from the seeds. -/
def Functions (E : M → M → Prop) (P k V D : M) :=
  ∀ f, E f D ↔ E f P ∧ Into E f k V

def Index (E : M → M → Prop) (D k r g p T R : M) :=
  (∀ i, E i r → ∃ f a, Chosen E T i f a) ∧
  (∀ i z, E i r → graphValue E T i z → ∃ f a, kuratowski E f a z) ∧
  (∀ i f a, E i r → Chosen E T i f a → E f D ∧ E a r) ∧
  (∀ i j f a h b, E i r → E j r → Chosen E T i f a → Chosen E T j h b →
    (graphValue E R i j ↔ Atom E p k g E f a h b) ∧
    (Atom E p k g Eq f a h b → i = j)) ∧
  ∀ f a, E f D → E a r → ∃ i u b, E i r ∧ Chosen E T i u b ∧ Atom E p k g Eq f a u b

variable {D T R : M}

theorem hitIndex (frag : Fragment E (fun x => E x P) P k)
    (tr : Core.transSet E U) (em : Embedding E I P U J) (el : Instances E P U J)
    (ev : Reads E P k r C J) (q : Tests E P k r g C p)
    (jv : graphValue E J V Y) (kv : E k V)
    (fn : Functions E P k V D) (idx : Index E D k r g p T R)
    {f a x : M} (name : Name E C f a x) (small : E x Y) :
    ∃ i u b, E i r ∧ Chosen E T i u b ∧ Name E C u b x := by
  obtain ⟨h,hp,ih,n⟩ := normalizeName frag tr em el ev q jv kv name small
  obtain ⟨i,u,b,hi,c,eq⟩ := idx.2.2.2.2 h a ((fn h).mpr ⟨hp,ih⟩) (q.2.1 _ _ _ n).2.2
  obtain ⟨ud,br⟩ := idx.2.2.1 i u b hi c
  obtain ⟨up,gu,_⟩ := (fn u).mp ud
  obtain ⟨y,m⟩ := q.1 u b ⟨up,gu,br⟩
  obtain rfl := ((q.2.2 _ _ _ n).1 _ _ _ m).1.mpr eq
  exact ⟨i,u,b,hi,c,m⟩

theorem selectorOfIndex (frag : Fragment E (fun x => E x P) P k)
    (tr : Core.transSet E U) (em : Embedding E I P U J) (el : Instances E P U J)
    (ev : Reads E P k r C J) (q : Tests E P k r g C p)
    (vp : E V P) (kv : E k V) (tv : Core.transSet E V)
    (fn : Functions E P k V D) (idx : Index E D k r g p T R) :
    Selector E P k r g p T R := by
  have good (i f a) (hi : E i r) (c : Chosen E T i f a) :
      Rep E P k r f a ∧ Into E f k V := by
    obtain ⟨fd,ar⟩ := idx.2.2.1 _ _ _ hi c
    obtain ⟨fp,fg⟩ := (fn f).mp fd
    exact ⟨⟨fp,fg.1,ar⟩,fg⟩
  refine ⟨idx.1,fun i f a hi c => (good i f a hi c).1,idx.2.1,
    fun i j f a h b hi hj c d => (idx.2.2.2.1 i j f a h b hi hj c d).1,
    fun i j f a h b hi hj c d => (idx.2.2.2.1 i j f a h b hi hj c d).2,?_⟩
  intro j h b f a hj c rep edge
  obtain ⟨rh,ih⟩ := good j h b hj c
  obtain ⟨y,ny⟩ := q.1 h b rh
  obtain ⟨x,nx⟩ := q.1 f a rep
  have xy := ((q.2.2 _ _ _ nx).1 _ _ _ ny).2.mpr edge
  have dom := em.1.1.1.1
  obtain ⟨Y,jv⟩ := (dom V).mp vp
  obtain ⟨l,jk⟩ := (dom k).mp (frag.1 _ vp _ kv)
  obtain ⟨w,jh⟩ := (dom h).mp rh.1
  have yy := (mapInto frag.1 tr em el jh jk jv ih).2 b y (ev _ _ _ rh jh y ny)
  have small := mapTrans frag.1 tr em el jv tv y yy x xy
  obtain ⟨i,u,d,hi,sel,m⟩ := hitIndex frag tr em el ev q jv kv fn idx nx small
  exact ⟨i,u,d,hi,sel,((q.2.2 _ _ _ nx).1 _ _ _ m).1.mp rfl⟩
end Normalize

section Bounds
variable {B k r g β d Q C U J X V H j Y : M}

/-- A table through k whose last entry has all its internal subsets in V. -/
def Buffer (E : M → M → Prop) (k V H : M) :=
  (∀ i, E i k → ∃ W, graphValue E H i W) ∧
  (∃ W, graphValue E H k W) ∧
  (∀ i T a W x, graphValue E H i T → E a i → graphValue E H a W →
    setIncl E x W → E x T) ∧
  ∀ T x, graphValue E H k T → setIncl E x T → E x V

private theorem bufferFormula : Uniform.Express.{u} (fun _ e (s : Fin 3 → _) =>
    Buffer e (s 0) (s 1) (s 2)) := by
  unfold Buffer setIncl
  repeat' first | apply Uniform.val | apply Uniform.mem | apply Uniform.imp
                | apply Uniform.conj | apply Uniform.all | apply Uniform.ex

def BoundedBy (E : M → M → Prop) (B k V : M) :=
  ∃ H, E H B ∧ ∀ (hk : E k B) (hv : E V B) (hh : E H B),
    Buffer (RelN E B) ⟨k,hk⟩ ⟨V,hv⟩ ⟨H,hh⟩

theorem moveBound (em : Embedding E I B U J) (el : Instances E B U J)
    (jk : graphValue E J k j) (jv : graphValue E J V Y)
    (b : BoundedBy E B k V) : BoundedBy E U j Y := by
  obtain ⟨H,hH,h⟩ := b
  have dom := em.1.1.1.1
  obtain ⟨G,jg⟩ := (dom _).mp hH
  refine ⟨G,em.1.2 _ _ jg,?_⟩
  intro hj hy hg
  let a : Fin 3 → {x // E x B} :=
    ![⟨k,(dom _).mpr ⟨_,jk⟩⟩,⟨V,(dom _).mpr ⟨_,jv⟩⟩,⟨H,hH⟩]
  let c : Fin 3 → {x // E x U} := ![⟨j,hj⟩,⟨Y,hy⟩,⟨G,hg⟩]
  let _ : Nonempty {x // E x B} := ⟨a 0⟩
  let _ : Nonempty {x // E x U} := ⟨c 0⟩
  obtain ⟨p,hp⟩ := bufferFormula.{u}
  have mv := el 3 p a c (by intro i; fin_cases i; exact jk; exact jv; exact jg)
  exact (hp _ (RelN E U) c).mp (mv.mp ((hp _ (RelN E B) a).mpr (h _ _ _)))

private theorem containsOrd [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E B)
    (hk : E k B) (hv : E V B) (ord : isOrdSet E k)
    (b : BoundedBy E B k V) (hr : E r B) (subr : setIncl E r k) : E r V := by
  obtain ⟨H,hh,h⟩ := b
  obtain ⟨total,⟨T,top⟩,step,last⟩ := h hk hv hh
  let bad := fun i => ∃ W, graphValue E H i W ∧ ¬ setIncl E i W
  have db : D E (fun s : Unit → M => bad (s ())) := by
    unfold bad setIncl
    repeat' first | apply graphC | apply D.mem | apply D.neg | apply D.imp
                  | apply D.all | apply D.and | apply D.ex
  have good (i) (hi : E i k) : ¬ bad i := by
    intro fail
    obtain ⟨a,ha,⟨W,w,no⟩,least⟩ := minimal Z k bad db ⟨i,hi,fail⟩
    apply no
    intro x hx
    have xk := ord.1 _ ha _ hx
    let z : {x // E x B} := ⟨x,tr _ hk _ xk⟩
    obtain ⟨L,v⟩ := total z xk
    have sub : setIncl E x L.val := Classical.byContradiction fun miss =>
      least x hx xk ⟨_,(valueAbs tr _ _ _).mp v,miss⟩
    exact step ⟨a,tr _ hk _ ha⟩ ⟨W,(inside tr hh w).2⟩ z L z
      ((valueAbs tr _ _ _).mpr w) hx v ((subAbs tr _ _).mpr sub)
  apply last T ⟨r,hr⟩ top
  intro x hxr
  have hx := subr x.val hxr
  obtain ⟨L,v⟩ := total x hx
  have sub : setIncl E x.val L.val := Classical.byContradiction fun miss =>
    good _ hx ⟨_,(valueAbs tr _ _ _).mp v,miss⟩
  exact step _ _ x L x top hx v ((subAbs tr _ _).mpr sub)

theorem containsLevel [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E B)
    (hk : E k B) (hv : E V B) (b : BoundedBy E B k V)
    (lev : Level E (fun x => E x B) r X) (sub : setIncl E r k) : E X V := by
  obtain ⟨H,hh,h⟩ := b
  obtain ⟨total,⟨T,top⟩,step,last⟩ := h hk hv hh
  obtain ⟨_,xb,ord,_,G,_,gb,_,_,gx,rule⟩ := lev
  let bad := fun i => ∃ W L, graphValue E G i W ∧ graphValue E H i L ∧ ¬ setIncl E W L
  have db : D E (fun s : Unit → M => bad (s ())) := by
    unfold bad setIncl
    repeat' first | apply graphC | apply D.mem | apply D.neg | apply D.imp
                  | apply D.all | apply D.and | apply D.ex
  have good (i) (hi : E i r) : ¬ bad i := by
    intro fail
    obtain ⟨a,ha,⟨W,L,w,l,no⟩,least⟩ := minimal Z r bad db ⟨i,hi,fail⟩
    apply no
    intro x hx
    obtain ⟨xb',c,R,ca,v,inc⟩ := (rule _ _ w x).mp hx
    have cr := ord.1 _ ha _ ca
    let z : {x // E x B} := ⟨c,tr _ hk _ (sub _ cr)⟩
    obtain ⟨Y,u⟩ := total z (sub _ cr)
    have ry : setIncl E R Y.val := Classical.byContradiction fun miss =>
      least c ca cr ⟨_,_,v,(valueAbs tr _ _ _).mp u,miss⟩
    exact step ⟨a,tr _ hk _ (sub _ ha)⟩ ⟨L,(inside tr hh l).2⟩ z Y ⟨x,xb'⟩
      ((valueAbs tr _ _ _).mpr l) ca u (fun y hy => ry _ (inc y.val hy))
  apply last T ⟨X,xb⟩ top
  intro x hx
  obtain ⟨_,c,R,cr,v,inc⟩ := (rule _ _ gx x.val).mp hx
  let z : {x // E x B} := ⟨c,tr _ hk _ (sub _ cr)⟩
  obtain ⟨Y,u⟩ := total z (sub _ cr)
  have ry : setIncl E R Y.val := Classical.byContradiction fun miss =>
    good c cr ⟨_,_,v,(valueAbs tr _ _ _).mp u,miss⟩
  exact step _ _ z Y x top (sub _ cr) u (fun y hy => ry _ (inc y.val hy))

theorem bufferOfTable {l i d' : M}
    (tr : Core.transSet E B) (ord : isOrdSet E l) (il : E i l) (ki : E k i)
    (hb : E H B) (next : Next E l d') (tab : graphOn E H d')
    (v : graphValue E H i V)
    (rule : ∀ a W, graphValue E H a W → ∀ x, E x W ↔
      E x B ∧ ∃ c T, E c a ∧ graphValue E H c T ∧ setIncl E x T) :
    BoundedBy E B k V ∧ Core.transSet E V := by
  have oi := ordMember ord il
  have kl := ord.1 _ il _ ki
  constructor
  · refine ⟨H,hb,?_⟩
    intro hk hv hh
    have get (a : {x // E x B}) (ha : E a.val l) :
        ∃ W, graphValue (RelN E B) ⟨H,hh⟩ a W := by
      obtain ⟨W,w⟩ := (tab.1.1 _).mp ((next _).mpr (.inl ha))
      exact ⟨⟨W,(inside tr hb w).2⟩,(valueAbs tr _ _ _).mpr w⟩
    refine ⟨fun a ha => get a (ord.1 _ kl _ ha),get ⟨k,hk⟩ kl,?_,?_⟩
    · intro a T c W x t ca w sub
      exact (rule _ _ ((valueAbs tr _ _ _).mp t) _).mpr
        ⟨x.property,c.val,W.val,ca,(valueAbs tr _ _ _).mp w,(subAbs tr _ _).mp sub⟩
    · intro W x w sub
      exact (rule _ _ v _).mpr
        ⟨x.property,k,W.val,ki,(valueAbs tr _ _ _).mp w,(subAbs tr _ _).mp sub⟩
  · intro x hx y hy
    obtain ⟨_,a,W,ai,w,sub⟩ := (rule _ _ v x).mp hx
    obtain ⟨yb,c,T,ca,t,inc⟩ := (rule _ _ w y).mp (sub _ hy)
    exact (rule _ _ v y).mpr ⟨yb,c,T,oi.1 _ ai _ ca,t,inc⟩

theorem smallBuffer [Nonempty M] (Z : modelsZF E)
    (step : StepData E I k r g β A B d Q C U J) :
    ∃ V, E V B ∧ E k V ∧ Core.transSet E V ∧ BoundedBy E B k V := by
  obtain ⟨l,_,ord,kl,lim,_,_,_,_,D,G,_,gb,next,tab,_,rule⟩ := step.small
  obtain ⟨i,il,ki⟩ := lim k kl
  obtain ⟨Y,y⟩ := (tab.1.1 _).mp ((next i).mpr (.inl il))
  have yb := (inside step.parent.1 gb y).2
  obtain ⟨b,tr⟩ := bufferOfTable step.parent.1 ord il ki gb next tab y rule
  have kb := step.legal.2.2.2.1
  exact ⟨Y,yb,containsOrd Z step.parent.1 kb yb (ordMember ord kl) b kb
    (fun _ h => h),tr,b⟩

variable {p D T R : M}
theorem topCoverage [Nonempty M] (Z : modelsZF E)
    (step : StepData E I k r g β A B d Q C U J)
    (el : Instances E B U J) (ev : Reads E B k r C J)
    (q : Tests E B k r g C p) (common : Common E A Q r X)
    (vb : E V B) (kv : E k V) (bound : BoundedBy E B k V)
    (fn : Functions E B k V D) (idx : Index E D k r g p T R) :
    ∀ x, x = X ∨ x = r → ∃ i f a, E i r ∧ Chosen E T i f a ∧ Name E C f a x := by
  have em := step.elementary
  obtain ⟨j',jk⟩ := (em.1.1.1.1 k).mp step.legal.2.2.2.1
  obtain ⟨Y',jv⟩ := (em.1.1.1.1 V).mp vb
  have tr := step.range.1
  have sub := supportBound step el ev jk
  have b := moveBound em el jk jv bound
  have lev := liftLevel tr step.cut.2.2.2 common.2
  have ju := em.1.2 _ _ jk
  have yu := em.1.2 _ _ jv
  have ok := (testsOfCollapse Z step.quotient).choose_spec.1.1
  have oj : isOrdSet E j' := transferThree (fun _ e a _ _ => isOrdSet e a)
    (Uniform.ord 0) (fun _ t a _ _ => ordinalAbs Z t a)
    step.parent.1 tr em el jk jk jk ok
  intro x hx
  have small : E x Y' := by
    rcases hx with rfl | rfl
    · exact containsLevel Z tr ju yu b lev sub
    · exact containsOrd Z tr ju yu oj b lev.1 sub
  obtain ⟨f,a,n⟩ := (step.range.2 _).mp (tr _ yu _ small)
  exact hitIndex step.parent tr em el ev q jv kv fn idx n small
end Bounds

section Shared
open Core.Omega
variable [Nonempty M]
variable {B P k r g β d Q C U J π l φ F W S L K X V t D i b γ Y Z' O σ R : M}

omit [Nonempty M] in
theorem hasIndex (step : StepData E I k r g β A B d Q C U J)
    (el : Instances E B U J) (ev : Reads E B k r C J) : ∃ x, E x k := by
  obtain ⟨j,jk⟩ := (step.elementary.1.1.1.1 k).mp step.legal.2.2.2.1
  have kj := supportBound step el ev jk k step.legal.2.2.2.2.1
  by_contra no
  have empty : ∀ x, ¬ E x j := by
    refine transferThree (fun _ e a _ _ => ∀ x, ¬ e x a) ?_ ?_ step.parent.1
      step.range.1 step.elementary el jk jk jk (fun x hx => no ⟨x,hx⟩)
    · apply Uniform.all
      apply Uniform.neg
      apply Uniform.mem
    · intro T tr a _ _
      exact ⟨fun h x hx => h ⟨x,tr _ a.property _ hx⟩ hx,fun h x => h x.val⟩
  exact empty k kj

omit [Nonempty M] in
theorem limitFromCritical (fr : Fragment E (fun x => E x B) B k)
    (rb : E r B) (kr : E k r) (non : ∃ x, E x k)
    (inc : Inaccessible E (fun x => E x B) o r) :
    ∀ x, E x r → ∃ y, E y r ∧ E x y := by
  obtain ⟨z,hz⟩ := non
  intro x hx
  obtain ⟨f,fb,gf,h⟩ := constantInParent fr (fr.1 _ rb _ hx)
  have into : Into E f k r := by
    refine ⟨gf,fun a y v => ?_⟩
    obtain rfl := unique gf v (h a ((gf.1.1 _).mpr ⟨_,v⟩))
    exact hx
  obtain ⟨y,hy,w⟩ := inc.2.2.1 k f kr fb into
  exact ⟨y,hy,w.2 z x (h z hz)⟩

omit [Nonempty M] in
theorem intoLevel {f : M} (tr : Core.transSet E B)
    (lev : Level E (fun x => E x B) r X)
    (lim : ∀ x, E x r → ∃ y, E y r ∧ E x y)
    (kx : E k X) (vx : E V X) (fb : E f B) (into : Into E f k V) : E f X := by
  obtain ⟨_,_,_,_,tab⟩ := Ladder.tableOf lev
  refine tab.pairRoom lim ?_ kx vx fb ?_
  · intro x y h j
    exact tr _ j _ h
  · intro z hz
    obtain ⟨a,ha,y,p⟩ := into.1.2 z hz
    exact ⟨a,ha,y,into.2 a y ⟨z,hz,p⟩,p⟩

open private successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

def LimitAt (E : M → M → Prop) (r : M) := ∀ x, E x r → ∃ y, E y r ∧ E x y

private theorem nextInside {a : M} (Z : modelsZF E) (ord : isOrdSet E r)
    (lim : LimitAt E r) (kr : E k r) (na : Next E k a) (oa : isOrdSet E a) : E a r := by
  refine (ordinalComparison E Z a r oa ord).2.2.2.2.mpr ⟨?_,?_⟩
  · intro x hx
    exact ((na x).mp hx).elim (ord.1 _ kr _) (fun e => e.symm ▸ kr)
  · intro e
    obtain ⟨x,hx,kx⟩ := lim k kr
    have xa : E x a := e.symm ▸ hx
    rcases (na x).mp xa with xk | rfl
    · exact ord.2.2.1 _ hx ((ordMember ord hx).1 _ kx _ xk)
    · exact ord.2.2.1 _ kr kx

theorem bufferAtLimit (Z : modelsZF E) (fr : Fragment E (fun x => E x B) B k)
    (lev : Level E (fun x => E x B) r X)
    (lim : ∀ x, E x r → ∃ y, E y r ∧ E x y) (kr : E k r) :
    ∃ V, E V X ∧ E k V ∧ Core.transSet E V ∧ BoundedBy E B k V ∧
      ∃ a, Next E k a ∧ E a r ∧ Level E (fun x => E x B) a V := by
  have tr := fr.1
  obtain ⟨_,H,_,hb,tab⟩ := Ladder.tableOf lev
  obtain ⟨a,oa,na⟩ := successorOrd Z (ordMember tab.ord kr)
  have ka := (na k).mpr (.inr rfl)
  have ar := nextInside Z tab.ord lim kr na oa
  obtain ⟨V,v,_⟩ := tab.atIndex ar
  have vb := (inside tr hb v).2
  obtain ⟨bound,tv⟩ := bufferOfTable tr tab.ord ar ka hb tab.next tab.graph v tab.rule
  have kb := tr _ lev.1 _ kr
  obtain ⟨W,lv⟩ := lowerLevel Z fr ar lev
  obtain ⟨_,G,_,_,tw⟩ := Ladder.tableOf lv
  have a₁ : HierarchyGraph E B r X _ H := ⟨tab.ord,tab.next,tab.graph,tab.top,tab.rule⟩
  have a₂ : HierarchyGraph E B a W _ G := ⟨tw.ord,tw.next,tw.graph,tw.top,tw.rule⟩
  have eq := a₁.compare Z a₂ (tr _ lev.2.1) (tr _ lv.2.1) v tw.top
  exact ⟨V,(tab.rule _ _ tab.top V).mpr ⟨vb,a,V,ar,v,fun _ h => h⟩,
    containsOrd Z tr kb vb (ordMember tab.ord kr) bound kb (fun _ h => h),tv,bound,a,na,ar,eq.symm ▸ lv⟩

theorem earlierLimit (Z : modelsZF E) (ho : leastInductive E o)
    (data : Data E I t D) (hi : E i o) (bi : E b i)
    (act : Active E t i b k r g) (rb : Row E D b γ B Y Z' O)
    (fr : Fragment E (fun x => E x B) B k) (non : ∃ x, E x k) :
    ∃ a u z h, Active E t b a u z h ∧ E k z ∧ E z B ∧
      ∀ x, E x z → ∃ y, E y z ∧ E x y := by
  have tr := (omegaOrder E Z o ho).1
  have bo := tr _ hi _ bi
  obtain ⟨a,u,z,h,_,_,_,_,_,ab,le,_⟩ := data.rows b bo
  have ao := le.elim (tr _ bo _) (fun e => e.symm ▸ bo)
  obtain ⟨j,hj,nj⟩ := ho.1.2 b bo
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ra,_⟩ := data.rows a ao
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rj,_⟩ := data.rows j hj
  have st := data.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bo nj ab rb ra rj
  have kz := data.jumps _ _ _ _ _ _ _ _ _ hi bi act ab
  exact ⟨a,u,z,h,ab,kz,st.margin.2.1,
    limitFromCritical fr st.margin.2.1 kz non st.legal.2.2.2.2.2.2.1⟩

theorem sameLevel (Z : modelsZF E) (tr : Core.transSet E B)
    (x : Level E (fun a => E a B) r X) (y : Level E (fun a => E a B) r Y) : X = Y := by
  obtain ⟨_,xb,ord,d',H,_,_,n,g,v,w⟩ := x
  obtain ⟨_,yb,_,e,G,_,_,m,f,u,t'⟩ := y
  have a : HierarchyGraph E B r X d' H := ⟨ord,n,g,v,w⟩
  have b' : HierarchyGraph E B r Y e G := ⟨ord,m,f,u,t'⟩
  exact a.compare Z b' (tr _ xb) (tr _ yb) v u

omit [Nonempty M] in
theorem moveLimit (tb : Core.transSet E B) (tp : Core.transSet E P)
    (em : Embedding E I B P π) (el : Instances E B P π)
    (v : graphValue E π r R) (lim : LimitAt E r) : LimitAt E R := by
  refine transferThree (fun _ e a _ _ => LimitAt e a) ?_ ?_ tb tp em el v v v lim
  · unfold LimitAt
    repeat' first | apply Uniform.mem | apply Uniform.imp | apply Uniform.conj
                  | apply Uniform.all | apply Uniform.ex
  · intro T tr a _ _
    constructor
    · intro h x hx
      obtain ⟨y,hy,xy⟩ := h ⟨x,tr _ a.property _ hx⟩ hx
      exact ⟨y.val,hy,xy⟩
    · intro h x hx
      obtain ⟨y,hy,xy⟩ := h x.val hx
      exact ⟨⟨y,tr _ a.property _ hy⟩,hy,xy⟩

theorem sharedLimit (Z : modelsZF E) (ho : leastInductive E o)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    (data : Data E I t D) (hi : E i o) (hist : History E I t D i R σ)
    (act : Active E t i b k r g) (ri : Row E D i β A C U J) (rb : Row E D b γ B Y Z' O)
    (ni : graphValue E R i N) (pb : graphValue E R b P)
    (si : graphValue E σ i s) (pp : graphValue E σ b π)
    (step : StepData E I k r g β A B d Q C U J)
    (par : Target E I B P π) (ev : Reads E B k r C J) :
    ∃ z T z' T', E k z ∧ LimitAt E z ∧ Common E B A z T ∧ Agree E π s T ∧
      graphValue E π z z' ∧ graphValue E π T T' ∧ Common E P N z' T' := by
  obtain ⟨b',_,_,_,_,_,_,_,_,ai,le,_⟩ := data.rows i hi
  obtain rfl := (InternalDescentDiagram.activeUnique Z data.tree hi act ai).1
  have ep := par.2.2.1
  have dom := ep.1.1.1.1
  rcases le with bi | rfl
  · obtain ⟨a,u,z,h,ab,kz,zb,lim⟩ := earlierLimit Z ho data hi bi act rb step.parent
      (hasIndex step (inst _ _ _ step.elementary) ev)
    obtain ⟨_,_,T,tb,ta⟩ := data.earlier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi bi ab act rb ri
    obtain ⟨z',pz⟩ := (dom _).mp zb
    obtain ⟨T',pt⟩ := (dom _).mp tb.2.1
    obtain ⟨_,⟨W',wp,wn⟩,V',vb,ag⟩ :=
      hist.coherence _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bi (.inr rfl) ab rb pb ni pp si pz
    obtain rfl := sameLevel Z step.parent.1 tb vb
    obtain rfl := sameLevel Z par.1 (moveLevel Z step.parent.1 par.1 ep (inst _ _ _ ep) pz pt tb) wp
    exact ⟨z,T,z',T',kz,lim,⟨tb,ta⟩,ag,pz,pt,wp,wn⟩
  · obtain ⟨_,hA,_⟩ := InternalDescentDiagram.rowUnique Z data.graph ri rb
    subst A
    obtain ⟨_,_,gr,gs⟩ := hist.tables
    obtain rfl := unique gr ni pb
    obtain rfl := unique gs si pp
    obtain ⟨z,T,_,kz,lim,ta,tb⟩ := step.small
    obtain ⟨z',pz⟩ := (dom _).mp tb.1
    obtain ⟨T',pt⟩ := (dom _).mp tb.2.1
    have w := moveLevel Z step.parent.1 par.1 ep (inst _ _ _ ep) pz pt tb
    exact ⟨z,T,z',T',kz,lim,⟨tb,ta⟩,fun _ _ _ => Iff.rfl,pz,pt,w,w⟩

omit [Nonempty M] in
theorem collectFunctions (fr : Fragment E (fun x => E x A) A k)
    (lev : Level E (fun x => E x A) r X) (lim : LimitAt E r)
    (kx : E k X) (vx : E V X) :
    ∃ D, E D A ∧ Functions E A k V D := by
  have tr := fr.1
  obtain ⟨_,_,_,ka,_,sep⟩ := fr
  let a := {x // E x A}
  let _ : Nonempty a := ⟨⟨k,ka⟩⟩
  let v : a := ⟨V,tr _ lev.2.1 _ vx⟩
  let c : a := ⟨k,ka⟩
  let t : a := ⟨X,lev.2.1⟩
  let p : Form (Option (Fin 2)) := Absolute.seqForm (some 0) (some 1) none
  obtain ⟨d',rule⟩ := (separationSemantics _ p).mp (sep 2 p) t ![v,c]
  have h (f : a) : E f.val d'.val ↔ E f.val X ∧ Into E f.val k V := by
    have eq := rule f
    simp only [p,Absolute.seqSpec,Option.elim] at eq
    exact eq.trans (and_congr_right fun _ => Absolute.finiteIff (down tr) v c f)
  refine ⟨d'.val,d'.property,fun f => ?_⟩
  constructor
  · intro hf
    have fa := tr _ d'.property _ hf
    exact ⟨fa,((h ⟨f,fa⟩).mp hf).2⟩
  · rintro ⟨fa,into⟩
    exact (h ⟨f,fa⟩).mpr ⟨intoLevel tr lev lim kx vx fa into,into⟩

omit [Nonempty M] in
theorem shareFunctions (ta : Core.transSet E A) (tb : Core.transSet E B)
    (lev : Common E A B r X) (lim : LimitAt E r)
    (kx : E k X) (vx : E V X) (fn : Functions E A k V D) : Functions E B k V D := by
  intro f
  rw [fn]
  exact ⟨fun h => ⟨tb _ lev.2.2.1 _ (intoLevel ta lev.1 lim kx vx h.1 h.2),h.2⟩,
    fun h => ⟨ta _ lev.1.2.1 _ (intoLevel tb lev.2 lim kx vx h.1 h.2),h.2⟩⟩

private def Full (E : M → M → Prop) (k V D : M) := ∀ f, E f D ↔ Into E f k V

omit [Nonempty M] in
private theorem fullAbs (ta : Core.transSet E A) (k v d : {x // E x A}) :
    Full (RelN E A) k v d ↔ Functions E A k.val v.val d.val := by
  constructor
  · intro h f
    constructor
    · intro fd
      have fa := ta _ d.property _ fd
      exact ⟨fa,(Absolute.finiteIff (down ta) v k ⟨f,fa⟩).mp ((h _).mp fd)⟩
    · rintro ⟨fa,into⟩
      exact (h ⟨f,fa⟩).mpr ((Absolute.finiteIff (down ta) _ _ _).mpr into)
  · intro h f
    exact ⟨fun fd => (Absolute.finiteIff (down ta) _ _ _).mpr (((h _).mp fd).2),
      fun into => (h _).mpr ⟨f.property,(Absolute.finiteIff (down ta) _ _ _).mp into⟩⟩

omit [Nonempty M] in
theorem moveFunctions (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    (sk : graphValue E s k l) (sv : graphValue E s V Y)
    (sd : graphValue E s D R) (fn : Functions E A k V D) : Functions E N l Y R := by
  have form : Uniform.Express.{u} (fun _ e (v : Fin 3 → _) => Full e (v 0) (v 1) (v 2)) := by
    unfold Full Into
    repeat' first | apply Uniform.mem | apply Uniform.fn | apply Uniform.val
                  | apply Uniform.imp | apply Uniform.conj | apply Uniform.all | apply Uniform.equiv
  have dom := em.1.1.1.1
  let a : Fin 3 → {x // E x A} :=
    ![⟨k,(dom _).mpr ⟨_,sk⟩⟩,⟨V,(dom _).mpr ⟨_,sv⟩⟩,⟨D,(dom _).mpr ⟨_,sd⟩⟩]
  let c : Fin 3 → {x // E x N} :=
    ![⟨l,em.1.2 _ _ sk⟩,⟨Y,em.1.2 _ _ sv⟩,⟨R,em.1.2 _ _ sd⟩]
  let _ : Nonempty {x // E x A} := ⟨a 0⟩
  let _ : Nonempty {x // E x N} := ⟨c 0⟩
  obtain ⟨p,hp⟩ := form
  have mv := el 3 p a c (by intro i; fin_cases i; exact sk; exact sv; exact sd)
  exact (fullAbs tn (c 0) (c 1) (c 2)).mp ((hp _ (RelN E N) c).mp
    (mv.mp ((hp _ (RelN E A) a).mpr ((fullAbs ta (a 0) (a 1) (a 2)).mpr fn))))

/-- The residual construction only concerns internal indices for a
specified set of functions and the images of their two tables. -/
def Indexing (E : M → M → Prop) (A N s k r g l φ F p p' : M) :=
  ∀ D D' V V', E D A → graphValue E s D D' → graphValue E s V V' →
    Functions E A k V D → Functions E N l V' D' →
    Core.transSet E V → E k V → E V A →
    (∃ a, Next E k a ∧ Level E (fun x => E x A) a V) →
    ∃ T R T' R', Index E D k r g p T R ∧ Index E D' l φ F p' T' R' ∧
      graphValue E s T T' ∧ graphValue E s R R'

theorem conclusionOfIndexing (Z : modelsZF E) (ho : leastInductive E o)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    (data : Data E I t D) (hi : E i o) (hist : History E I t D i R σ)
    (act : Active E t i b k r g) (ri : Row E D i β A C U J) (rb : Row E D b γ B Y Z' O)
    (ni : graphValue E R i N) (pb : graphValue E R b P)
    (si : graphValue E σ i s) (pp : graphValue E σ b π)
    (step : StepData E I k r g β A B d Q C U J)
    (sup : Target E I A N s) (par : Target E I B P π)
    (sk : graphValue E s k l) (pk : graphValue E π k l) (sr : graphValue E s r φ)
    (fr : Fragment E (fun x => E x P) P l)
    (col : InternalIteration.Collapse E P l φ F W)
    (rangeS : Core.transSet E S ∧ ∀ x, E x S ↔ ∃ f a, Name E W f a x)
    (sq : Square E I B P C U J W S L π s K)
    (seeds : ∀ a b, E a r → graphValue E s a b → graphValue E K a b)
    (ev : Reads E P l φ W L)
    (build : ∀ p p', Coding E p k → Coding E p r → Coding E p' l → Coding E p' φ →
      Tests E B k r g C p → Tests E P l φ F W p' →
      Indexing E A N s k r g l φ F p p') :
    (∃ X, Common E N S φ X) ∧ (∃ X, Common E A Q r X ∧ Agree E s K X) ∧
      graphValue E K r φ := by
  have read := sourceReads inst step sup par pk sr rangeS.1 sq seeds ev
  obtain ⟨z,T,z',T',kz,lim,c,ag,pz,pt,c'⟩ :=
    sharedLimit Z ho inst data hi hist act ri rb ni pb si pp step par read
  have ta := step.supplier.1
  have tb := step.parent.1
  have ep := par.2.2.1
  have es := sup.2.2.1
  have el := inst _ _ _ ep
  have els := inst _ _ _ es
  obtain ⟨V,vt,kv,tv,bound,a,na,az,lev⟩ := bufferAtLimit Z step.parent c.1 lim kz
  have va' := commonLower Z step.supplier az ⟨T,c⟩ lev
  have vb := tb _ c.1.2.1 _ vt
  have va := ta _ c.2.2.1 _ vt
  have kT := (levelTrans c.1) _ vt _ kv
  obtain ⟨D₀,da,fn⟩ := collectFunctions step.supplier c.2 lim kT vt
  obtain ⟨D₁,sd⟩ := (es.1.1.1.1 _).mp da
  obtain ⟨V',pv⟩ := (ep.1.1.1.1 _).mp vb
  have sv := (ag _ vt _).mp pv
  have fn' := moveFunctions ta sup.1 es els sk sv sd fn
  have fnB := shareFunctions ta tb ⟨c.2,c.1⟩ lim kT vt fn
  have lim' := moveLimit tb par.1 ep el pz lim
  have vt' := (moveMembership ep el pv pt).mp vt
  have fnP := shareFunctions sup.1 par.1 ⟨c'.2,c'.1⟩ lim'
    ((moveMembership ep el pk pt).mp kT) vt' fn'
  obtain ⟨X,hX⟩ := step.common
  apply conclusionOfSelectors Z inst step sup col rangeS sq sr (X := X) hX
  intro p p' ck cr cl cf q q'
  obtain ⟨H,G,H',G',idx,idx',sh,sg⟩ := build p p' ck cr cl cf q q' D₀ D₁ V V'
    da sd sv fn fn' tv kv va ⟨a,na,va'⟩
  have ej := inst _ _ _ step.elementary
  refine ⟨H,G,H',G',selectorOfIndex step.parent step.range.1 step.elementary ej
    read q vb kv tv fnB idx,
    selectorOfIndex fr rangeS.1 sq.lower (inst _ _ _ sq.lower) ev q' (ep.1.2 _ _ pv)
      ((moveMembership ep el pk pv).mp kv) (mapTrans tb par.1 ep el pv tv) fnP idx',
    sh,sg,?_,topCoverage Z step ej read q hX vb kv bound fnB idx⟩
  intro a f u ha chosen
  obtain ⟨fb,into⟩ := (fnB _).mp (idx.2.2.1 _ _ _ ha chosen).1
  obtain ⟨y,py⟩ := (ep.1.1.1.1 _).mp fb
  exact ⟨y,py,(ag _ (intoLevel tb c.1 lim kT vt fb into) _).mp py⟩
end Shared

section TransferIndex
open InternalEvaluation.Syntax
variable {D k r g p T R : M}
private theorem chosenAbs {S : Set M} (tr : Absolute.Down E S) (T i f a : S) :
    Chosen (Absolute.sub E S) T i f a ↔ Chosen E T.val i.val f.val a.val := by
  constructor
  · rintro ⟨z,v,w⟩
    exact ⟨z.val,(Absolute.valueIff tr _ _ _).mp v,Absolute.pairUp tr w⟩
  · rintro ⟨z,v,w⟩
    exact ⟨⟨z,(Absolute.valueMem tr (f := T) v).2⟩,(Absolute.valueIff tr _ _ _).mpr v,Absolute.pairDown tr w⟩

private theorem chosenMem {S : Set M} (tr : Absolute.Down E S) {i f a : M} (ht : S T)
    (h : Chosen E T i f a) : S f ∧ S a := by
  obtain ⟨z,v,w⟩ := h
  exact Absolute.components tr (Absolute.valueMem tr (f := ⟨T,ht⟩) v).2 w

private theorem indexClass {S : Set M} (tr : Absolute.Down E S) (D k r g p T R : S) :
    Index (Absolute.sub E S) D k r g p T R ↔ Index E D.val k.val r.val g.val p.val T.val R.val := by
  let U := ↥S
  let lift (i) (hi : E i r.val) : U := ⟨i,tr _ _ hi r.property⟩
  have eq (f a h b : U) : Atom (Absolute.sub E S) p k g Eq f a h b ↔
      Atom E p.val k.val g.val Eq f.val a.val h.val b.val :=
    atomAbsolute tr p k g f a h b Eq Eq (fun _ _ => Subtype.ext_iff)
  have mem (f a h b : U) : Atom (Absolute.sub E S) p k g (Absolute.sub E S) f a h b ↔
      Atom E p.val k.val g.val E f.val a.val h.val b.val :=
    atomAbsolute tr p k g f a h b E (Absolute.sub E S) (fun _ _ => Iff.rfl)
  constructor
  · rintro ⟨tot,coded,good,test,onto⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨f,a,c⟩ := tot (lift i hi) hi
      exact ⟨_,_,(chosenAbs tr _ _ _ _).mp c⟩
    · intro i z hi v
      let z' : U := ⟨z,(Absolute.valueMem tr (f := T) v).2⟩
      obtain ⟨f,a,c⟩ := coded (lift i hi) z' hi ((Absolute.valueIff tr _ _ _).mpr v)
      exact ⟨_,_,Absolute.pairUp tr c⟩
    · intro i f a hi c
      obtain ⟨hf,ha⟩ := chosenMem tr T.property c
      exact good (lift i hi) ⟨f,hf⟩ ⟨a,ha⟩ hi ((chosenAbs tr _ _ _ _).mpr c)
    · intro i j f a h b hi hj c d
      obtain ⟨hf,ha⟩ := chosenMem tr T.property c
      obtain ⟨hh,hb⟩ := chosenMem tr T.property d
      obtain ⟨edge,inj⟩ := test (lift i hi) (lift j hj) ⟨f,hf⟩ ⟨a,ha⟩ ⟨h,hh⟩ ⟨b,hb⟩
        hi hj ((chosenAbs tr _ _ _ _).mpr c) ((chosenAbs tr _ _ _ _).mpr d)
      exact ⟨(Absolute.valueIff tr _ _ _).symm.trans (edge.trans (mem _ _ _ _)),
        fun e => congrArg Subtype.val (inj ((eq _ _ _ _).mpr e))⟩
    · intro f a hf ha
      obtain ⟨i,u,b,hi,c,e⟩ := onto ⟨f,tr _ _ hf D.property⟩ (lift a ha) hf ha
      exact ⟨_,_,_,hi,(chosenAbs tr _ _ _ _).mp c,(eq _ _ _ _).mp e⟩
  · rintro ⟨tot,coded,good,test,onto⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨f,a,c⟩ := tot i.val hi
      obtain ⟨hf,ha⟩ := chosenMem tr T.property c
      exact ⟨⟨f,hf⟩,⟨a,ha⟩,(chosenAbs tr _ _ _ _).mpr c⟩
    · intro i z hi v
      obtain ⟨f,a,w⟩ := coded i.val z.val hi ((Absolute.valueIff tr _ _ _).mp v)
      obtain ⟨hf,ha⟩ := Absolute.components tr z.property w
      exact ⟨⟨f,hf⟩,⟨a,ha⟩,Absolute.pairDown tr w⟩
    · intro i f a hi c
      exact good _ _ _ hi ((chosenAbs tr _ _ _ _).mp c)
    · intro i j f a h b hi hj c d
      obtain ⟨edge,inj⟩ := test _ _ _ _ _ _ hi hj ((chosenAbs tr _ _ _ _).mp c)
        ((chosenAbs tr _ _ _ _).mp d)
      exact ⟨(Absolute.valueIff tr _ _ _).trans (edge.trans (mem f a h b).symm),
        fun e => Subtype.ext (inj ((eq _ _ _ _).mp e))⟩
    · intro f a hf ha
      obtain ⟨i,u,b,hi,c,e⟩ := onto f.val a.val hf ha
      obtain ⟨hu,hb⟩ := chosenMem tr T.property c
      exact ⟨lift i hi,⟨u,hu⟩,⟨b,hb⟩,hi,(chosenAbs tr _ _ _ _).mpr c,(eq _ _ _ _).mpr e⟩

private theorem indexAbs (tr : Core.transSet E A) (D k r g p T R : {x // E x A}) :
    Index (RelN E A) D k r g p T R ↔ Index E D.val k.val r.val g.val p.val T.val R.val :=
  indexClass (down tr) D k r g p T R

private theorem chosenForm {α : Type} (T i f a : α) :
    Express.{u} (fun W s => Chosen W.rel (s T) (s i) (s f) (s a)) := by
  unfold Chosen
  repeat' first | apply value | apply pairing | apply both | apply someQ

set_option maxHeartbeats 1600000 in
private theorem indexForm : Express.{u} (fun W (s : Fin 7 → W.carrier) =>
    Index W.rel (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)) := by
  unfold Index
  repeat' first | apply chosenForm | apply AtomEqForm | apply AtomMemForm | apply value
                | apply pairing | apply member | apply equal | apply implies | apply both
                | apply equiv | apply allQ | apply someQ

variable [Nonempty M] {D' l φ F q T' R' : M}

theorem changeIndex (Z : modelsZF E) (pk : Coding E p k) (pr : Coding E p r)
    (qk : Coding E q k) (qr : Coding E q r) (idx : Index E D k r g p T R) :
    Index E D k r g q T R := by
  obtain ⟨tot,coded,good,test,onto⟩ := idx
  refine ⟨tot,coded,good,?_,?_⟩
  · intro i j f a h b hi hj c d
    obtain ⟨edge,inj⟩ := test i j f a h b hi hj c d
    have ha := (good _ _ _ hi c).2
    have hb := (good _ _ _ hj d).2
    exact ⟨edge.trans (InternalEvaluation.atomSame Z pk qk pr qr ha hb),
      fun e => inj ((InternalEvaluation.atomSame Z pk qk pr qr ha hb).mpr e)⟩
  · intro f a hf ha
    obtain ⟨i,u,b,hi,c,e⟩ := onto _ _ hf ha
    exact ⟨i,u,b,hi,c,(InternalEvaluation.atomSame Z pk qk pr qr ha (good _ _ _ hi c).2).mp e⟩

theorem moveCode (Z : modelsZF E) (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    (sp : graphValue E s p q) (sk : graphValue E s k l) (pk : Coding E p k) :
    Coding E q l := by
  refine transferThree (fun _ e a b _ => Coding e a b) ?_
    (fun _ tr a b _ => codingAbsolute Z (down tr) a b) ta tn em el sp sk sk pk
  obtain ⟨f,h⟩ := CodingForm.{u} (0 : Fin 3) 1
  exact ⟨f,fun X ne e v => h ⟨X,ne,e⟩ v⟩

omit [Nonempty M] in
theorem moveIndex (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    (sd : graphValue E s D D') (sk : graphValue E s k l) (sr : graphValue E s r φ)
    (sg : graphValue E s g F) (sp : graphValue E s p q)
    (st : graphValue E s T T') (sw : graphValue E s R R')
    (idx : Index E D k r g p T R) : Index E D' l φ F q T' R' := by
  have dom := em.1.1.1.1
  let a : Fin 7 → {x // E x A} :=
    ![⟨D,(dom _).mpr ⟨_,sd⟩⟩,⟨k,(dom _).mpr ⟨_,sk⟩⟩,⟨r,(dom _).mpr ⟨_,sr⟩⟩,
      ⟨g,(dom _).mpr ⟨_,sg⟩⟩,⟨p,(dom _).mpr ⟨_,sp⟩⟩,⟨T,(dom _).mpr ⟨_,st⟩⟩,
      ⟨R,(dom _).mpr ⟨_,sw⟩⟩]
  let c : Fin 7 → {x // E x N} :=
    ![⟨D',em.1.2 _ _ sd⟩,⟨l,em.1.2 _ _ sk⟩,⟨φ,em.1.2 _ _ sr⟩,⟨F,em.1.2 _ _ sg⟩,
      ⟨q,em.1.2 _ _ sp⟩,⟨T',em.1.2 _ _ st⟩,⟨R',em.1.2 _ _ sw⟩]
  let _ : Nonempty {x // E x A} := ⟨a 0⟩
  let _ : Nonempty {x // E x N} := ⟨c 0⟩
  obtain ⟨f,h⟩ := indexForm.{u}
  have mv := el 7 f a c (by
    intro i
    fin_cases i
    · exact sd
    · exact sk
    · exact sr
    · exact sg
    · exact sp
    · exact st
    · exact sw)
  exact (indexAbs tn (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)).mp
    ((h ⟨_,inferInstance,RelN E N⟩ c).mp (mv.mp ((h ⟨_,inferInstance,RelN E A⟩ a).mpr
      ((indexAbs ta (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)).mpr idx))))

def LocalIndices (E : M → M → Prop) (A k r g : M) :=
  ∀ D V p, E D A → Functions E A k V D → Core.transSet E V → E k V → E V A →
    (∃ a, Next E k a ∧ Level E (fun x => E x A) a V) →
    E p A → Coding E p k → Coding E p r →
    ∃ T R, E T A ∧ E R A ∧ Index E D k r g p T R

theorem indexingOfLocal (Z : modelsZF E) (ta : Core.transSet E A)
    (sup : Target E I A N s) (el : Instances E A N s)
    (sk : graphValue E s k l) (sr : graphValue E s r φ) (sg : graphValue E s g F)
    (leg : ∃ c, E c A ∧ Coding E c k ∧ Coding E c r)
    (pk : Coding E p k) (pr : Coding E p r) (ql : Coding E q l) (qφ : Coding E q φ)
    (build : LocalIndices E A k r g) : Indexing E A N s k r g l φ F p q := by
  intro D D' V V' da sd _ fn _ tv kv va lim
  obtain ⟨c,ca,ck,cr⟩ := leg
  obtain ⟨T,R,ht,hr,idx⟩ := build D V c da fn tv kv va lim ca ck cr
  have em := sup.2.2.1
  have dom := em.1.1.1.1
  obtain ⟨c',sc⟩ := (dom _).mp ca
  obtain ⟨T',st⟩ := (dom _).mp ht
  obtain ⟨R',sw⟩ := (dom _).mp hr
  have cl := moveCode Z ta sup.1 em el sc sk ck
  have cφ := moveCode Z ta sup.1 em el sc sr cr
  exact ⟨T,R,T',R',changeIndex Z ck cr pk pr idx,
    changeIndex Z cl cφ ql qφ (moveIndex ta sup.1 em el sd sk sr sg sc st sw idx),st,sw⟩
end TransferIndex

section Reflect
open InternalEvaluation.Syntax
variable [Nonempty M] {k r g D p B l φ F D' p' f : M}

set_option maxHeartbeats 1600000 in
private theorem existenceForm : Express.{u} (fun W (s : Fin 5 → W.carrier) =>
    ∃ T R, Index W.rel (s 0) (s 1) (s 2) (s 3) (s 4) T R) := by
  unfold Index
  repeat' first | apply chosenForm | apply AtomEqForm | apply AtomMemForm | apply value
                | apply pairing | apply member | apply equal | apply implies | apply both
                | apply equiv | apply allQ | apply someQ

omit [Nonempty M] in
theorem reflectIndex (ta : Core.transSet E A) (tb : Core.transSet E B)
    (em : Embedding E I A B f) (el : Instances E A B f)
    (sd : graphValue E f D D') (sk : graphValue E f k l) (sr : graphValue E f r φ)
    (sg : graphValue E f g F) (sp : graphValue E f p p')
    (ex : ∃ T R, E T B ∧ E R B ∧ Index E D' l φ F p' T R) :
    ∃ T R, E T A ∧ E R A ∧ Index E D k r g p T R := by
  have dom := em.1.1.1.1
  let a : Fin 5 → {x // E x A} :=
    ![⟨D,(dom _).mpr ⟨_,sd⟩⟩,⟨k,(dom _).mpr ⟨_,sk⟩⟩,⟨r,(dom _).mpr ⟨_,sr⟩⟩,
      ⟨g,(dom _).mpr ⟨_,sg⟩⟩,⟨p,(dom _).mpr ⟨_,sp⟩⟩]
  let c : Fin 5 → {x // E x B} :=
    ![⟨D',em.1.2 _ _ sd⟩,⟨l,em.1.2 _ _ sk⟩,⟨φ,em.1.2 _ _ sr⟩,⟨F,em.1.2 _ _ sg⟩,
      ⟨p',em.1.2 _ _ sp⟩]
  let _ : Nonempty {x // E x A} := ⟨a 0⟩
  let _ : Nonempty {x // E x B} := ⟨c 0⟩
  obtain ⟨t,h⟩ := existenceForm.{u}
  have mv := el 5 t a c (by
    intro i
    fin_cases i
    · exact sd
    · exact sk
    · exact sr
    · exact sg
    · exact sp)
  obtain ⟨T,R,ht,hr,idx⟩ := ex
  obtain ⟨U,V,iv⟩ := (h ⟨_,inferInstance,RelN E A⟩ a).mp (mv.mpr
    ((h ⟨_,inferInstance,RelN E B⟩ c).mpr ⟨⟨T,ht⟩,⟨R,hr⟩,
      (indexAbs tb (c 0) (c 1) (c 2) (c 3) (c 4) _ _).mpr idx⟩))
  exact ⟨U.val,V.val,U.property,V.property,
    (indexAbs ta (a 0) (a 1) (a 2) (a 3) (a 4) _ _).mp iv⟩

theorem reflectLocal (Z : modelsZF E) (ta : Core.transSet E A) (tb : Core.transSet E B)
    (em : Embedding E I A B f) (el : Instances E A B f)
    (sk : graphValue E f k l) (sr : graphValue E f r φ) (sg : graphValue E f g F)
    (large : LocalIndices E B l φ F) : LocalIndices E A k r g := by
  rintro D V p da fn tv kv va ⟨a,na,lev⟩ pa pk pr
  have dom := em.1.1.1.1
  obtain ⟨D',sd⟩ := (dom _).mp da
  obtain ⟨V',sv⟩ := (dom _).mp va
  obtain ⟨p',sp⟩ := (dom _).mp pa
  obtain ⟨a',sa⟩ := (dom _).mp lev.1
  have next : Next E l a' := by
    refine transferThree (fun _ e x y _ => Next e x y) ?_ ?_ ta tb em el sk sa sa na
    · unfold Next
      repeat' first | apply Uniform.mem | apply Uniform.eqn | apply Uniform.disj
                    | apply Uniform.equiv | apply Uniform.all
    · intro U tr x y _
      exact ⟨Absolute.nextUp (down tr),nextDown⟩
  exact reflectIndex ta tb em el sd sk sr sg sp (large D' V' p' (em.1.2 _ _ sd)
    (moveFunctions ta tb em el sk sv sd fn) (mapTrans ta tb em el sv tv)
    ((moveMembership em el sk sv).mp kv) (em.1.2 _ _ sv)
    ⟨a',next,moveLevel Z ta tb em el sa sv lev⟩ (em.1.2 _ _ sp)
    (moveCode Z ta tb em el sp sk pk) (moveCode Z ta tb em el sp sr pr))
end Reflect

section Rows
open Core.Omega
variable [Nonempty M] {p : Programs} {tree rows v H T q t D i b k r g β C U J : M}

theorem indicesFromRows (ctx : Context I p) (treeOK : OmegaTree E o tree)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    (red : Reduction E I p tree rows v H T q t D)
    (hi : E i o) (act : Active E t i b k r g) (row : Row E D i β A C U J)
    (ta : Core.transSet E A) (ka : E k A) (ra : E r A) (ga : E g A)
    (large : ∀ l φ F γ B Y Z O, Active E tree i b l φ F → Row E rows i γ B Y Z O →
      Core.transSet E B ∧ LocalIndices E B l φ F) : LocalIndices E A k r g := by
  have h : HullPart E I p tree rows v H T q t D :=
    ⟨red.rank,red.hull,red.size,red.contains,red.collapse,red.fixed,red.images⟩
  have np : ¬ Pad E tree i := by
    rintro ⟨w,vw,empty⟩
    obtain ⟨z,vz,qz⟩ := h.readValue ctx h.images.1 hi treeOK.2.1 vw
    apply InternalDescentDiagram.noPad red.diagram.tree hi act
    refine ⟨z,vz,?_⟩
    intro x xz
    obtain ⟨y,qy⟩ := h.liftMem (h.down _ _ xz (h.bounds qz).1)
    exact empty y ((h.mem qy qz).mp xz)
  obtain ⟨b',l,φ,F,a,le,_⟩ := (treeOK.2.2 _ hi).resolve_left np
  have bo := le.elim ((omegaOrder E ctx.H o ctx.ho).1 i hi _) (fun e => e.symm ▸ hi)
  obtain ⟨_,_,_,a',lk,φr,Fg⟩ := h.readActive ctx treeOK hi bo a
  obtain ⟨rfl,rfl,rfl,rfl⟩ := InternalDescentDiagram.activeUnique ctx.H red.diagram.tree hi act a'
  obtain ⟨γ,B,Y,Z,O,f,w,_,_,_,_,_,em,inv,_⟩ := red.lifts _ _ _ _ _ _ row
  obtain ⟨tb,build⟩ := large _ _ _ _ _ _ _ _ a w
  exact reflectLocal ctx.H ta tb em (inst _ _ _ em) ((inv _ _).mpr ⟨ka,lk⟩)
    ((inv _ _).mpr ⟨ra,φr⟩) ((inv _ _).mpr ⟨ga,Fg⟩) build
end Rows

/-- The remaining combinatorial assertion is confined to the original,
uncollapsed rank segments. -/
def RowIndices : Prop :=
  ∀ {V : Type u} [Nonempty V] (e : V → V → Prop), SetTheory.models e Core.ZFC →
  ∀ o, Core.Omega.leastInductive e o → ∀ tree rows, OmegaTree e o tree → Diagram e o tree rows →
  ∀ i b k r g β A C U J, e i o → Active e tree i b k r g → Row e rows i β A C U J →
    LocalIndices e A k r g

theorem agreementOfRows (build : RowIndices.{u}) : Expected.agreement.{u} := by
  intro V ne e zfc o ho tree rows treeOK diag I p laws rep inst v H T q t D red
    i j P σ hi nj hist b k r g β A C U J γ B Y Z O d Q G X M' N P' s π
    act ri rb _ ni pb si pp l φ F images step sup par _ fr _ _ _ _ _
    W S L K col rangeS _ _ _ _ _ _ ev sq _ seeds
  have zf : modelsZF e := fun _ h => zfc _ (.inr h)
  have ctx : Context I p := ⟨zf,ho,laws,rep⟩
  have loc := indicesFromRows ctx treeOK inst red hi act ri step.supplier.1
    step.legal.1 step.margin.2.1 step.margin.1 (by
      intro a u h δ R E' Y' J' ac row
      exact ⟨Level.transitive (diag.levels _ _ _ _ _ _ row).2,
        build e zfc o ho tree rows treeOK diag _ _ _ _ _ _ _ _ _ _ hi ac row⟩)
  obtain ⟨sk,pk,sr,sg⟩ := images
  refine conclusionOfIndexing zf ho inst red.diagram hi hist act ri rb ni pb si pp
    step sup par sk pk sr fr col rangeS sq seeds (fun _ _ _ a jv x => (ev _ _ _ a jv x).mp) ?_
  intro p₀ p₁ ck cr cl cf _ _
  obtain ⟨c,ca,hk,hr,_⟩ := step.legal.2.2.2.2.2.2.2
  exact indexingOfLocal zf step.supplier.1 sup (inst _ _ _ sup.2.2.1) sk sr sg
    ⟨c,ca,hk,hr⟩ ck cr cl cf loc

section Enumeration
open InternalCuts.Definability
open D01_09b1.Internal (selectGraph)
variable [Nonempty M] {d k r g p m : M} {α : Type}

private theorem eqTestD (p k g : M) (f a h b : α) :
    D E (fun s => Atom E p k g Eq (s f) (s a) (s h) (s b)) :=
  (atomEqD E (0 : Fin 7) 1 2 3 4 5 6).sub ![.inr p,.inr k,.inr g,.inl f,.inl a,.inl h,.inl b]

private theorem edgeTestD (p k g : M) (f a h b : α) :
    D E (fun s => Atom E p k g E (s f) (s a) (s h) (s b)) :=
  (atomED E (0 : Fin 7) 1 2 3 4 5 6).sub ![.inr p,.inr k,.inr g,.inl f,.inl a,.inl h,.inl b]

private theorem codeD (p : M) (a b c : α) :
    D E (fun s => Pair E p (s a) (s b) (s c)) :=
  (pairCodeD E (0 : Fin 4) 1 2 3).sub ![.inr p,.inl a,.inl b,.inl c]

private def Candidate (E : M → M → Prop) (d k r g p m f a z : M) :=
  ∃ h b i, E h d ∧ E b r ∧ graphValue E m h i ∧ Pair E p i b z ∧ Atom E p k g Eq f a h b

private def Key (E : M → M → Prop) (d k r g p m f a z : M) :=
  E z r ∧ Candidate E d k r g p m f a z ∧
    ∀ y, E y z → ¬ Candidate E d k r g p m f a y

private theorem candidateD (d k r g p m : M) (f a z : α) :
    D E (fun s => Candidate E d k r g p m (s f) (s a) (s z)) := by
  unfold Candidate
  repeat' first | apply eqTestD | apply codeD | apply memC | apply graphC | apply D.and | apply D.ex

private theorem keyD (d k r g p m : M) (f a z : α) :
    D E (fun s => Key E d k r g p m (s f) (s a) (s z)) := by
  unfold Key
  repeat' first | apply candidateD | apply memC | apply D.mem | apply D.neg | apply D.and
                | apply D.imp | apply D.all

structure Values (E : M → M → Prop) (d k r g p : M) {X : Type u} (v : M → M → X) : Prop where
  test : ∀ f a h b, E f d → E a r → E h d → E b r → (Atom E p k g Eq f a h b ↔ v f a = v h b)
  separate : ∃ f, E f d ∧ ∀ a b, E a r → E b r → v f a = v f b → a = b

variable {X : Type u} {v : M → M → X}

private theorem keyExists (Z : modelsZF E) (pr : Coding E p r) (val : Values E d k r g p v)
    (gm : graphOn E m d) (ran : ∀ x y, graphValue E m x y → E y r)
    (f a : M) (hf : E f d) (ha : E a r) : ∃ z, Key E d k r g p m f a z := by
  obtain ⟨i,w⟩ := (gm.1.1 f).mp hf
  obtain ⟨z,c,_⟩ := pr.2.1 i a (ran _ _ w) ha
  have df : D E (fun s : Unit → M => Candidate E d k r g p m f a (s ())) :=
    (candidateD d k r g p m (0 : Fin 3) 1 2).sub ![.inr f,.inr a,.inl ()]
  obtain ⟨u,hu,b,least⟩ := minimal Z r (Candidate E d k r g p m f a) df
    ⟨z,pr.2.2.2.1 _ _ _ (ran _ _ w) ha c,f,a,i,hf,ha,w,c,(val.test _ _ _ _ hf ha hf ha).mpr rfl⟩
  exact ⟨u,hu,b,fun y hy => least _ hy (pr.1.1 _ hu _ hy)⟩

omit [Nonempty M] in
private theorem keyEq (pr : Coding E p r) (val : Values E d k r g p v)
    (ran : ∀ x y, graphValue E m x y → E y r)
    (inj : ∀ x y z, graphValue E m x z → graphValue E m y z → x = y)
    {f a h b x y : M} (hf : E f d) (ha : E a r) (hh : E h d) (hb : E b r)
    (kx : Key E d k r g p m f a x) (ky : Key E d k r g p m h b y) :
    x = y ↔ v f a = v h b := by
  constructor
  · intro e
    obtain ⟨u,c,i,hu,hc,w,p₁,t⟩ := kx.2.1
    obtain ⟨l,j,o,hl,hj,z,p₂,s⟩ := ky.2.1
    obtain ⟨rfl,rfl⟩ := (pr.2.2.2.2 _ _ _ _ _ _ (ran _ _ w) hc (ran _ _ z) hj p₁ p₂).1.mp e
    obtain rfl := inj _ _ _ w z
    exact ((val.test _ _ _ _ hf ha hu hc).mp t).trans ((val.test _ _ _ _ hh hb hl hc).mp s).symm
  · intro e
    rcases pr.1.2.2.2.1 x kx.1 y ky.1 with eq|lt|gt
    · exact eq
    · obtain ⟨u,c,i,hu,hc,w,p₁,t⟩ := kx.2.1
      exact (ky.2.2 _ lt ⟨u,c,i,hu,hc,w,p₁,(val.test _ _ _ _ hh hb hu hc).mpr
        (e.symm.trans ((val.test _ _ _ _ hf ha hu hc).mp t))⟩).elim
    · obtain ⟨u,c,i,hu,hc,w,p₁,t⟩ := ky.2.1
      exact (kx.2.2 _ gt ⟨u,c,i,hu,hc,w,p₁,(val.test _ _ _ _ hf ha hu hc).mpr
        (e.trans ((val.test _ _ _ _ hh hb hu hc).mp t))⟩).elim

private theorem keyList (Z : SetTheory.models E Core.ZFC) (pr : Coding E p r)
    (val : Values E d k r g p v) (gm : graphOn E m d)
    (ran : ∀ x y, graphValue E m x y → E y r)
    (inj : ∀ x y z, graphValue E m x z → graphValue E m y z → x = y) :
    ∃ L, graphOn E L r ∧ (∀ x y z, graphValue E L x z → graphValue E L y z → x = y) ∧
      ∀ z, (∃ i, graphValue E L i z) ↔ ∃ f a, E f d ∧ E a r ∧ Key E d k r g p m f a z := by
  have H : modelsZF E := fun _ h => Z _ (.inr h)
  let P := fun z => ∃ f a, E f d ∧ E a r ∧ Key E d k r g p m f a z
  have dp : D E (fun s : Unit → M => P (s ())) := by
    unfold P
    repeat' first | apply keyD | apply memC | apply D.and | apply D.ex
  obtain ⟨Y,hY⟩ := InternalStages.Cofinal.subsetOfD H r (P := P) dp
  have h (z) : E z Y ↔ P z := (hY z).trans ⟨And.right,by
    rintro w
    obtain ⟨f,a,hf,ha,t⟩ := w
    exact ⟨t.1,f,a,hf,ha,t⟩⟩
  obtain ⟨f,hf,sep⟩ := val.separate
  have dk : Def₂ E (Key E d k r g p m f) := by
    intro α a z
    exact (keyD d k r g p m (0 : Fin 3) 1 2).sub ![.inr f,.inl a,.inl z]
  obtain ⟨w,gw,hw⟩ := selectGraph Z r _ dk (fun a ha => keyExists H pr val gm ran f a hf ha)
  have spec (a z) (v : graphValue E w a z) : E a r ∧ Key E d k r g p m f a z := by
    have ha := (gw.1.1 _).mpr ⟨_,v⟩
    obtain ⟨y,u,t⟩ := hw _ ha
    exact ⟨ha,unique gw u v ▸ t⟩
  have low : injectsInto E r Y := by
    refine ⟨w,gw,fun a z v => (h z).mpr ⟨f,a,hf,spec a z v⟩,?_⟩
    intro a b z u v'
    obtain ⟨ha,s⟩ := spec _ _ u
    obtain ⟨hb,t⟩ := spec _ _ v'
    exact sep _ _ ha hb ((keyEq pr val ran inj hf ha hf hb s t).mp rfl)
  obtain ⟨L,gl,rangeL,il⟩ := cantorBernstein E H r Y low
    (inclusionInjection H (fun z hz => ((hY z).mp hz).1))
  exact ⟨L,gl,il,fun z => (rangeL z).symm.trans (h z)⟩

private theorem selectedD (T : M) (i f a : α) :
    D E (fun s => Chosen E T (s i) (s f) (s a)) := by
  unfold Chosen
  repeat' first | apply graphC | apply pairD | apply D.ex | apply D.and

theorem enumerateClasses (Z : SetTheory.models E Core.ZFC) (pr : Coding E p r)
    (val : Values E d k r g p v) (small : injectsInto E d r) {P : M}
    (prod : isProduct E d r P) :
    ∃ T R, Into E T r P ∧ CopyCut.RelationOn E r r R ∧ Index E d k r g p T R := by
  have H : modelsZF E := fun _ h => Z _ (.inr h)
  obtain ⟨m,gm,ran,inj⟩ := small
  obtain ⟨L,gl,il,rangeL⟩ := keyList Z pr val gm ran inj
  let pick := fun i w => ∃ z f a, graphValue E L i z ∧ E f d ∧ E a r ∧
    Key E d k r g p m f a z ∧ kuratowski E f a w
  have dp : Def₂ E pick := by
    intro α i w
    unfold pick
    repeat' first | apply graphC | apply memC | apply keyD | apply pairD | apply D.ex | apply D.and
  have total (i) (hi : E i r) : ∃ w, pick i w := by
    obtain ⟨z,u⟩ := (gl.1.1 i).mp hi
    obtain ⟨f,a,hf,ha,t⟩ := (rangeL z).mp ⟨_,u⟩
    obtain ⟨w,b,_⟩ := pairExists E H f a
    exact ⟨w,z,f,a,u,hf,ha,t,b⟩
  obtain ⟨T,gt,ht⟩ := selectGraph Z r pick dp total
  have sel (i w) (u : graphValue E T i w) : pick i w := by
    obtain ⟨_,v,t⟩ := ht _ ((gt.1.1 _).mpr ⟨_,u⟩)
    exact unique gt v u ▸ t
  have spec (i f a) (c : Chosen E T i f a) :
      E f d ∧ E a r ∧ ∃ z, graphValue E L i z ∧ Key E d k r g p m f a z := by
    obtain ⟨w,u,b⟩ := c
    obtain ⟨z,h,l,v,hf,ha,t,j⟩ := sel i w u
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique b j
    exact ⟨hf,ha,z,v,t⟩
  have tot (i) (hi : E i r) : ∃ f a, Chosen E T i f a := by
    obtain ⟨w,u,_,f,a,_,_,_,_,j⟩ := ht i hi
    exact ⟨f,a,w,u,j⟩
  let edge := fun i j => ∃ f a h b, Chosen E T i f a ∧ Chosen E T j h b ∧ Atom E p k g E f a h b
  have de : Def₂ E edge := by
    intro α i j
    unfold edge
    repeat' first | apply selectedD | apply edgeTestD | apply D.and | apply D.ex
  obtain ⟨R₀,er⟩ := InternalStages.Agreement.relationSet H r edge de
  obtain ⟨B,hB,_⟩ := existsProduct E H r r
  obtain ⟨R,hr⟩ := InternalStages.Cofinal.subsetOfD H B (P := fun x => E x R₀) (memC E () R₀)
  have eqsel {i f a h b} (c : Chosen E T i f a) (c' : Chosen E T i h b) : f = h ∧ a = b := by
    obtain ⟨x,u,e⟩ := c
    obtain ⟨y,v,w⟩ := c'
    obtain rfl := unique gt u v
    exact ChangeBase.pairUnique e w
  refine ⟨T,R,⟨gt,?_⟩,?_,tot,?_,?_,?_,?_⟩
  · intro i x u
    obtain ⟨_,f,a,_,hf,ha,_,w⟩ := sel _ _ u
    exact (prod _).mpr ⟨f,hf,a,ha,w⟩
  · intro x hx
    exact (hB _).mp ((hr _).mp hx).1
  · intro i w _ u
    obtain ⟨_,f,a,_,_,_,_,b⟩ := sel _ _ u
    exact ⟨f,a,b⟩
  · intro i f a _ c
    exact ⟨(spec _ _ _ c).1,(spec _ _ _ c).2.1⟩
  · intro i j f a h b hi hj c c'
    constructor
    · constructor
      · rintro ⟨w,hw,pw⟩
        obtain ⟨_,_,_,_,u,v,e⟩ := (er i j hi hj).mp ⟨w,((hr _).mp hw).2,pw⟩
        obtain ⟨rfl,rfl⟩ := eqsel c u
        obtain ⟨rfl,rfl⟩ := eqsel c' v
        exact e
      · intro t
        obtain ⟨w,hw,pw⟩ := (er i j hi hj).mpr ⟨f,a,h,b,c,c',t⟩
        exact ⟨w,(hr _).mpr ⟨(hB _).mpr ⟨i,hi,j,hj,pw⟩,hw⟩,pw⟩
    · intro e
      obtain ⟨hf,ha,x,u,t⟩ := spec _ _ _ c
      obtain ⟨hh,hb,y,w,t'⟩ := spec _ _ _ c'
      obtain rfl := (keyEq pr val ran inj hf ha hh hb t t').mpr ((val.test _ _ _ _ hf ha hh hb).mp e)
      exact il _ _ _ u w
  · intro f a hf ha
    obtain ⟨z,t⟩ := keyExists H pr val gm ran f a hf ha
    obtain ⟨i,vi⟩ := (rangeL _).mpr ⟨_,_,hf,ha,t⟩
    have hi := (gl.1.1 _).mpr ⟨_,vi⟩
    obtain ⟨h,b,c⟩ := tot i hi
    obtain ⟨hh,hb,y,v',t'⟩ := spec _ _ _ c
    exact ⟨i,h,b,hi,c,(val.test _ _ _ _ hf ha hh hb).mpr
      ((keyEq pr val ran inj hf ha hh hb t t').mp (unique gl vi v'))⟩
end Enumeration

section Size
open Core.Absolute
open InternalEvaluation (stage)
variable [Nonempty M] {S : Set M} {a V H r k d p : M}

/-- The lower table need only calculate in the cut. Its levels are
contained in the corresponding levels computed by the whole stage. -/
private theorem levelIncluded (Z : modelsZF E)
    (lev : Level E (fun x => E x A) a V) (ar : E a r) (ord : isOrdSet E r)
    (inc : ∀ x, E x A → S x) (tab : graphOn E H r)
    (rule : ∀ i U, graphValue E H i U → ∀ j W, E j i → graphValue E H j W →
      ∀ x, S x → setIncl E x W → E x U)
    {U} (hu : graphValue E H a U) : setIncl E V U := by
  obtain ⟨_,_,_,_,L⟩ := Ladder.tableOf lev
  let P := fun i T => ∀ Y, graphValue E H i Y → setIncl E T Y
  have dp : Def₂ E P := by
    intro α i T
    unfold P
    apply D.all
    exact (graphC E H (some i) none).imp (Definability.setInclD E (some T) none)
  suffices P a V from this U hu
  refine L.induction Z P dp ?_ a V L.top
  intro i T w ih Y y x hx
  obtain ⟨xa,j,W,ji,v,sub⟩ := (L.rule _ _ w x).mp hx
  obtain ⟨B,b⟩ := (tab.1.1 j).mp (ord.1 _ ar _ (L.subIndex w ji))
  exact rule _ _ y _ _ ji b x (inc _ xa) (fun z hz => ih _ _ ji v _ b z (sub _ hz))

private theorem functionBound (Z : modelsZF E)
    (lev : Level E (fun x => E x A) a V) (ar : E a r) (ord : isOrdSet E r)
    (lim : LimitAt E r) (inc : ∀ x, E x A → S x) (tr : Down E S)
    (tab : graphOn E H r)
    (rule : ∀ i U, graphValue E H i U → ∀ j W, E j i → graphValue E H j W →
      ∀ x, S x → setIncl E x W → E x U)
    (kv : E k V) (tv : Core.transSet E V) (fn : Functions E A k V d) :
    ∃ i Y, E i r ∧ graphValue E H i Y ∧ setIncl E d Y := by
  obtain ⟨b,br,ab⟩ := lim _ ar
  obtain ⟨c,cr,bc⟩ := lim _ br
  obtain ⟨i,ir,ci⟩ := lim _ cr
  obtain ⟨U,u⟩ := (tab.1.1 _).mp ar
  obtain ⟨B,w⟩ := (tab.1.1 _).mp br
  obtain ⟨C,v⟩ := (tab.1.1 _).mp cr
  obtain ⟨Y,y⟩ := (tab.1.1 _).mp ir
  have vu := levelIncluded Z lev ar ord inc tab rule u
  refine ⟨i,Y,ir,y,?_⟩
  intro f hf
  obtain ⟨fa,gf,vals⟩ := (fn f).mp hf
  have sf := inc _ fa
  refine rule _ _ y _ _ ci v f sf ?_
  intro z hz
  obtain ⟨x,hx,l,pair⟩ := gf.2 z hz
  have xu := vu _ (tv _ kv _ hx)
  have lu := vu _ (vals x l ⟨z,hz,pair⟩)
  have sz := tr _ _ hz sf
  refine rule _ _ v _ _ bc w z sz ?_
  intro t ht
  refine rule _ _ w _ _ ab u t (tr _ _ ht sz) ?_
  obtain ⟨_,h₁,_,h₂,hz'⟩ := pair
  intro q hq
  rcases (hz' t).mp ht with rfl|rfl
  · rcases (h₁ q).mp hq with rfl|rfl <;> exact xu
  · rcases (h₂ q).mp hq with rfl|rfl
    · exact xu
    · exact lu

theorem functionsSmall (Z : modelsZF E) (ho : Core.Omega.leastInductive E o)
    (sm : SetTheory.transitiveModel E S Core.ZFC)
    (inc : ∀ x, E x A → S x) (pr : Coding E p r) (pa : E p A)
    (ina : Inaccessible E S o r) (lim : LimitAt E r) (ar : E a r)
    (lev : Level E (fun x => E x A) a V)
    (kv : E k V) (tv : Core.transSet E V) (fn : Functions E A k V d)
    (D₀ R : S) (ed : D₀.val = d) (er : R.val = r) :
    injectsInto (sub E S) D₀ R := by
  subst d r
  let _ : Nonempty S := ⟨R⟩
  have tr : Down E S := sm.2.1
  let B := stage E S sm.1
  have zs : SetTheory.models (sub E S) Core.ZFC := fun _ h => sm.2.2 _ h
  have hs : modelsZF (sub E S) := fun _ h => zs _ (.inr h)
  have inac := InternalEvaluation.SupplierModel.inaccessible Z tr sm.1 ho hs R ina
  obtain ⟨C,c⟩ := InternalEvaluation.SupplierModel.coding Z tr R pr
  have code := InternalEvaluation.SupplierModel.coded Z tr hs (p := ⟨p,inc _ pa⟩) pr C c
  obtain ⟨G,hg,_⟩ := InternalStages.Agreement.levels (S := B) zs ((ordIff Z tr R).mpr pr.1)
  have tab := (graphIff tr G R).mp hg.1
  have rule (i U) (u : graphValue E G.val i U) (j W) (ji : E j i)
      (w : graphValue E G.val j W) (x) (sx : S x) (incl : setIncl E x W) : E x U := by
    obtain ⟨si,su⟩ := valueMem tr (f := G) u
    obtain ⟨sj,sw⟩ := valueMem tr (f := G) w
    exact (hg.2 ⟨i,si⟩ ⟨U,su⟩ ((valueIff tr _ _ _).mpr u) ⟨x,sx⟩).mpr
      ⟨⟨j,sj⟩,⟨W,sw⟩,ji,(valueIff tr _ _ _).mpr w,fun z hz => incl z.val hz⟩
  obtain ⟨i,Y,ir,y,subY⟩ := functionBound Z lev ar pr.1 lim inc tr tab rule kv tv fn
  obtain ⟨si,sy⟩ := valueMem tr (f := G) y
  obtain ⟨b,f,br,gf,ls⟩ := InternalStages.Agreement.smallLevelsInternal (S := B)
    zs inac C code hg ⟨i,si⟩ ir ⟨Y,sy⟩ ((valueIff tr _ _ _).mpr y)
  let P := fun x j : S => graphValue (sub E S) f j x
  have defn : Def₂ (sub E S) P := fun x j => graphC _ f j x
  obtain ⟨L,gl,out⟩ := D01_09b1.Internal.selectGraph zs D₀ P defn
    (fun x hx => (ls x).mp (subY _ hx))
  have read (x j) (w : graphValue (sub E S) L x j) : graphValue (sub E S) f j x := by
    obtain ⟨_,v,h⟩ := out _ ((gl.1.1 _).mpr ⟨_,w⟩)
    exact unique gl v w ▸ h
  refine ⟨L,gl,fun x j w => ?_,fun x y j v w => unique gf (read _ _ v) (read _ _ w)⟩
  exact pr.1.1 _ br _ ((gf.1.1 j).mpr ⟨x,read x j w⟩)
end Size

section Original
open Core.Absolute
variable [Nonempty M] {S : Set M} {k r g p d a V B C : M}

private theorem relationInCut (fr : Fragment E S A k) (tr : Down E S)
    {x y R : S} (hx : E x.val A) (hy : E y.val A)
    (rel : CopyCut.RelationOn (sub E S) x y R) : E R.val A := by
  refine fr.2.2.1 _ _ _ hx hy R.property ?_
  intro z hz
  obtain ⟨u,hu,v,hv,w⟩ := rel ⟨z,tr _ _ hz R.property⟩ hz
  exact ⟨_,hu,_,hv,pairUp tr w⟩

private theorem codeValues (Z : modelsZF E) (tr : Down E S)
    (D K R G P : S) (col : InternalIteration.Collapse E B K.val R.val G.val C)
    (pk : Coding E P.val K.val) (pr : Coding E P.val R.val)
    (reps : ∀ f, E f D.val → E f B ∧ graphOn E f K.val)
    (seed : ∃ f, E f D.val ∧ ∀ a, E a R.val → Name E C f a a) :
    ∃ v : S → S → M, Values (sub E S) D K R G P v := by
  classical
  obtain ⟨q,qk,qr,t⟩ := testsOfCollapse Z col
  have total (f a : S) : ∃ x, E f.val D.val → E a.val R.val → Name E C f.val a.val x := by
    by_cases h : E f.val D.val ∧ E a.val R.val
    · obtain ⟨b,gf⟩ := reps _ h.1
      obtain ⟨x,n⟩ := t.1 f.val a.val ⟨b,gf,h.2⟩
      exact ⟨x,fun _ _ => n⟩
    exact ⟨f.val,fun u w => (h ⟨u,w⟩).elim⟩
  choose v hv using total
  refine ⟨v,?_,?_⟩
  · intro f a h b hf ha hh hb
    exact (atomAbsolute tr P K G f a h b Eq Eq (fun _ _ => Subtype.ext_iff)).trans
      ((InternalEvaluation.atomSame Z pk qk pr qr ha hb).trans
        (((t.2.2 _ _ _ (hv f a hf ha)).1 _ _ _ (hv h b hh hb)).1.symm))
  · obtain ⟨f,hf,n⟩ := seed
    let F : S := ⟨f,tr _ _ hf D.property⟩
    have id (a : S) (ha : E a.val R.val) : v F a = a.val := by
      obtain ⟨x,y,z⟩ := hv F a hf ha
      obtain ⟨w,u,b⟩ := n _ ha
      obtain rfl := (pairExists E Z f a.val).unique y u
      exact unique col.choose_spec.choose_spec.2.2.2.1 z b
    exact ⟨F,hf,fun a b ha hb e => Subtype.ext ((id a ha).symm.trans (e.trans (id b hb)))⟩

theorem indexInCut (Z : modelsZF E) (ho : Core.Omega.leastInductive E o)
    (sm : SetTheory.transitiveModel E S Core.ZFC)
    (inc : ∀ x, E x A → S x) (fr : Fragment E S A k)
    (ina : Inaccessible E S o r) (lim : LimitAt E r)
    (ra : E r A) (ga : E g A) (da : E d A) (pa : E p A)
    (pk : Coding E p k) (pr : Coding E p r)
    (ar : E a r) (lev : Level E (fun x => E x A) a V)
    (kv : E k V) (tv : Core.transSet E V) (fn : Functions E A k V d)
    (col : InternalIteration.Collapse E B k r g C)
    (reps : ∀ f, E f d → E f B ∧ graphOn E f k)
    (seed : ∃ f, E f d ∧ ∀ a, E a r → Name E C f a a) :
    ∃ T R, E T A ∧ E R A ∧ Index E d k r g p T R := by
  let D : S := ⟨d,inc _ da⟩
  let K : S := ⟨k,inc _ fr.2.2.2.choose⟩
  let R : S := ⟨r,inc _ ra⟩
  let G : S := ⟨g,inc _ ga⟩
  let P : S := ⟨p,inc _ pa⟩
  let _ : Nonempty S := ⟨R⟩
  have tr : Down E S := sm.2.1
  have zs : SetTheory.models (sub E S) Core.ZFC := fun _ h => sm.2.2 _ h
  have hs : modelsZF (sub E S) := fun _ h => zs _ (.inr h)
  have small := functionsSmall Z ho sm inc pr pa ina lim ar lev kv tv fn D R rfl rfl
  obtain ⟨v,vals⟩ := codeValues Z tr D K R G P col pk pr reps seed
  obtain ⟨U,prod,_⟩ := existsProduct _ hs D R
  have ua := relationInCut fr tr (x := D) (y := R) (R := U) da ra (fun z h => (prod z).mp h)
  obtain ⟨T,L,into,rel,idx⟩ := enumerateClasses zs ((codingAbsolute Z tr P R).mpr pr) vals small prod
  refine ⟨T.val,L.val,?_,relationInCut fr tr (x := R) (y := R) ra ra rel,
    (indexClass tr _ _ _ _ _ _ _).mp idx⟩
  apply relationInCut fr tr (x := R) (y := U) (R := T) ra ua
  intro z hz
  obtain ⟨x,hx,y,w⟩ := into.1.2 z hz
  exact ⟨x,hx,y,into.2 x y ⟨z,hz,w⟩,w⟩

private theorem levelMember (Z : modelsZF E) {l X : M}
    (lev : Level E (fun x => E x A) a V) (al : E a l)
    (high : Level E (fun x => E x A) l X) : E V X := by
  obtain ⟨_,_,_,_,L⟩ := Ladder.tableOf lev
  obtain ⟨_,_,_,_,K⟩ := Ladder.tableOf high
  obtain ⟨Y,y,_⟩ := K.atIndex al
  exact (K.rule _ _ K.top V).mpr
    ⟨lev.2.1,a,Y,al,y,L.compare Z K lev.members a V L.top Y y⟩

theorem originalIndices : RowIndices.{u} := by
  intro M ne E zfc o ho t D tree diag i b k r g β A C U J hi act ri
  have Z : modelsZF E := fun _ h => zfc _ (.inr h)
  have stages := InternalStages.stages E zfc o ho t o (.inr rfl) tree
  obtain ⟨_,_,_,_,act',le,leg,_⟩ := (tree.2.2 _ hi).resolve_left
    (InternalDescentDiagram.noPad tree.2.1 hi act)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := InternalDescentDiagram.activeUnique Z tree.2.1 hi act act'
  have bo := le.elim ((omegaOrder E Z o ho).1 _ hi _) (fun e => e.symm ▸ hi)
  obtain ⟨j,hj,nj⟩ := ho.1.2 i hi
  obtain ⟨γ,B,Y,W,L,rb⟩ := diag.rows b bo
  obtain ⟨δ,Q,_,_,_,rj⟩ := diag.rows j hj
  have step := diag.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi nj act ri rb rj
  have la := (diag.levels _ _ _ _ _ _ ri).2
  have lb := (diag.levels _ _ _ _ _ _ rb).2
  have sm := stages.models i la.2.1.1
  have success := stages.active _ _ _ _ _ _ hi nj act
  obtain ⟨ord,lim⟩ := InternalStages.supportLimit Z ho leg
  obtain ⟨l,X,ol,kl,liml,xa,xb⟩ := step.shared
  rintro d V p da fn tv kv _ ⟨a,na,lev⟩ pa pk pr
  have al := nextInside Z ol liml kl na lev.2.2.1
  have ar := nextInside Z ord lim leg.2.2.2.2.1 na lev.2.2.1
  have vx := levelMember Z lev al xa
  have kx := xa.transitive _ vx _ kv
  have reps (f) (hf : E f d) : E f B ∧ graphOn E f k := by
    obtain ⟨fa,into⟩ := (fn f).mp hf
    exact ⟨xb.members _ (intoLevel step.supplier.1 xa liml kx vx fa into),into.1⟩
  refine indexInCut Z ho sm la.members step.supplier leg.2.2.2.2.2.2.1 lim
    step.room.2.1 step.room.1 da pa pk pr ar lev kv tv fn step.quotient reps ?_
  obtain ⟨f,fa,gf,ident⟩ := identityInParent step.supplier
  have fd : E f d := by
    refine (fn _).mpr ⟨fa,gf,?_⟩
    intro x y v
    have hx := (gf.1.1 x).mpr ⟨_,v⟩
    obtain rfl := unique gf v (ident x hx)
    exact tv _ kv _ hx
  have fb := (reps f fd).1
  exact ⟨f,fd,fun x hx => (step.agrees _ _ _).mpr
    ⟨⟨fb,gf,hx⟩,success.seeds f (lb.members _ fb) gf ident x hx⟩⟩
end Original

theorem agreement : Expected.agreement.{u} :=
  agreementOfRows originalIndices

end PC2D1.FND06.InternalCopyAgreement
