import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCopyTruth
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalMatrixChoice
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalTruthTransfer
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalMatrixChoice
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalTruthTransfer
/-!
# Internal truth for copied ultrapowers

The input contains the two collapse graphs. We identify the identity names
by bounded projection, then derive evaluation from the constant embedding.
For elementarity, `PointTest` compares truth at a tuple of seeds with
truth on all decoded parent inputs. `Stack.forAllCodes` proves this
comparison by induction on internal formula depth, allowing a variable
bound stack. `Stack.codedLos` starts with an empty stack.

The conditional theorem at the end takes the matrix choice and truth set
transfer results as parameters. All lists, tuples and satisfaction graphs
in the comparison are sets of the interpreting universe.
-/

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Codes
universe u
namespace PC2D1.FND06.InternalCopyTruth
open InternalIteration InternalCuts InternalDescentDiagram Reflection ExtenderTruth.Codes
open private minimal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
variable {M : Type u} {E : M → M → Prop}

private theorem unique {f d a x y : M} (h : graphOn E f d)
    (p : graphValue E f a x) (q : graphValue E f a y) : x = y :=
  (h.1.2 a ((h.1.1 a).mpr ⟨x,p⟩)).unique p q

variable {o N P k φ F W f n A B : M}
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

private theorem codeAbs (tr : Core.transSet E N) (p x y z : {x // E x N}) :
    Pair (RelN E N) p x y z ↔ Pair E p.val x.val y.val z.val := by
  constructor
  · rintro ⟨w,h,h'⟩
    exact ⟨_,(pairAbs tr _ _ _).mp h,(valueAbs tr _ _ _).mp h'⟩
  · rintro ⟨w,h,h'⟩
    exact ⟨⟨w,(inside tr p.property h').1⟩,(pairAbs tr _ _ _).mpr h,
      (valueAbs tr _ _ _).mpr h'⟩

private theorem down (tr : Core.transSet E A) :
    Absolute.Down E {x | E x A} := fun x y h hy => tr y hy x h
private theorem codeInside (tr : Core.transSet E A) {p x y z : M}
    (hp : E p A) (h : Pair E p x y z) : E z A := by
  obtain ⟨_,_,v⟩ := h
  exact (inside tr hp v).2

/-- Separation in a transitive fragment computes the external restriction. -/
theorem restrictionIn
    (frag : Fragment E (fun x => E x N) N k) (hf : E f N) (hn : E n N) :
    ∃ g, E g N ∧ isRestriction E f n g := by
  obtain ⟨tr,_,_,hk,_,sep⟩ := frag
  let X := {x // E x N}
  let _ : Nonempty X := ⟨⟨k,hk⟩⟩
  let a : X := ⟨n,hn⟩
  let b : X := ⟨f,hf⟩
  let pred := fun z : X => ∃ x, RelN E N x a ∧ ∃ y, kuratowski (RelN E N) x y z
  have defn : D (RelN E N) (fun s : Unit → X => pred (s ())) := by
    unfold pred
    repeat' first | apply pairD | apply memC | apply D.and | apply D.ex
  obtain ⟨m,p,v,hp⟩ := one (P := pred) defn
  obtain ⟨d,hd⟩ := (separationSemantics (RelN E N) p).mp (sep m p) b v
  have eq (z : X) : E z.val d.val ↔ E z.val f ∧ pred z :=
    (hd z).trans (and_congr_right fun _ => hp z)
  refine ⟨d.val,d.property,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨h,x,hx,y,hy⟩ := (eq ⟨z,tr _ d.property _ hz⟩).mp hz
    exact ⟨h,x.val,hx,y.val,(pairAbs tr _ _ _).mp hy⟩
  · rintro ⟨hz,x,hx,y,hy⟩
    have zn := tr _ hf _ hz
    obtain ⟨xa,ya⟩ := coords tr zn hy
    exact (eq ⟨z,zn⟩).mpr ⟨hz,⟨x,xa⟩,hx,⟨y,ya⟩,(pairAbs tr _ _ _).mpr hy⟩

theorem shortGraph [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (frag : Fragment E (fun x => E x N) N k) (cl : Closed E o N) (on' : E o N)
    (hn : setIncl E n o) (mem : E n N) (hf : Into E f n N) : E f N := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  let R := fun i y => E y N ∧ (E i n → graphValue E f i y)
  have d : Def₂ E R := by
    intro α i y
    exact (memC E y N).and ((memC E i n).imp (graphC E f i y))
  obtain ⟨g,hg,values⟩ := D01_09b1.Internal.selectGraph Z o R d (by
    intro i _
    by_cases h : E i n
    · obtain ⟨y,v⟩ := (hf.1.1.1 i).mp h
      exact ⟨y,hf.2 i y v,fun _ => v⟩
    · exact ⟨o,on',fun h' => (h h').elim⟩)
  have gn : E g N := cl g ⟨hg,by
    intro i y v
    obtain ⟨u,w,h,_⟩ := values i ((hg.1.1 i).mpr ⟨_,v⟩)
    rwa [unique hg v w]⟩
  obtain ⟨t,ht,rest⟩ := restrictionIn frag gn mem
  have same : f = t := by
    apply (extensionalitySemantics E).mp (zf _ ((memZF _).mpr (.inl rfl)))
    intro z
    rw [rest]
    constructor
    · intro hz
      obtain ⟨i,hi,y,pair⟩ := hf.1.2 z hz
      obtain ⟨u,⟨w,hw,q⟩,_,v⟩ := values i (hn i hi)
      have e : y = u := unique hf.1 ⟨z,hz,pair⟩ (v hi)
      subst u
      exact ⟨(pairExists E zf i y).unique q pair ▸ hw,i,hi,y,pair⟩
    · rintro ⟨hz,i,hi,y,pair⟩
      obtain ⟨u,v,_,w⟩ := values i (hn i hi)
      have e : y = u := unique hg ⟨z,hz,pair⟩ v
      subst u
      obtain ⟨t',ht',q⟩ := w hi
      exact (pairExists E zf i y).unique q pair ▸ ht'
  rwa [same]

theorem identityGraph (frag : Fragment E (fun x => E x P) P k) :
    ∃ f, E f P ∧ graphOn E f k ∧ ∀ i, E i k → graphValue E f i i := by
  obtain ⟨tr,_,_,hk,ins,_⟩ := frag
  let a : {x // E x P} := ⟨k,hk⟩
  let _ : Nonempty {x // E x P} := ⟨a⟩
  let p : BinaryForm (Fin 0) := Core.eq none (some none)
  obtain ⟨f,g,h⟩ := (ins 0 p Fin.elim0).2 (fun i _ => ⟨i,rfl⟩)
  refine ⟨f.val,f.property,(Absolute.graphIff (down tr) f a).mp g,?_⟩
  intro i hi
  let x : {x // E x P} := ⟨i,tr _ hk _ hi⟩
  obtain ⟨y,v,e⟩ := h x hi
  change y = x at e
  subst y
  exact (valueAbs tr f x x).mp v

theorem nameFacts [Nonempty M] (Z : modelsZF E)
    (col : InternalIteration.Collapse E P k φ F W) :
    (∀ f a, Rep E P k φ f a → ∃ x, Name E W f a x) ∧
    (∀ f a x, Name E W f a x → Rep E P k φ f a) := by
  obtain ⟨_,_,_,_,dom,tab,_⟩ := col
  constructor
  · intro f a h
    obtain ⟨z,hz⟩ := (pairExists E Z f a).exists
    obtain ⟨x,v⟩ := (tab.1.1 z).mp ((dom z).mpr ⟨f,a,h,hz⟩)
    exact ⟨x,z,hz,v⟩
  · rintro f a x ⟨z,p,v⟩
    obtain ⟨u,b,h,q⟩ := (dom z).mp ((tab.1.1 z).mpr ⟨x,v⟩)
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique p q
    exact h

/-- The chosen graph need not be unique outside the square of the
support. On that square, order and surjectivity determine the codes. -/
private theorem beforeBelow {a x y b c : M} (tr : Core.transSet E a)
    (hx : E x a) (hy : E y a) (before : PreExtender.PairBefore E b c x y) :
    E b a ∧ E c a := by
  obtain ⟨s,t,hs,ht,h⟩ := before
  have ta : E t a := ht.elim (fun e => e.1.symm ▸ hx) (fun e => e.1.symm ▸ hy)
  have sa : E s a := h.elim (tr _ ta _) (fun e => e.1.symm ▸ ta)
  rcases hs with ⟨rfl,rfl|lt⟩|⟨rfl,lt⟩
  · exact ⟨sa,sa⟩
  · exact ⟨sa,tr _ sa _ lt⟩
  · exact ⟨tr _ sa _ lt,sa⟩

theorem codingExtension [Nonempty M] (Z : modelsZF E) {p q a A : M}
    (hp : Coding E p a) (hq : Coding E q A) (sub : setIncl E a A) :
    ∀ x y z, E x a → E y a → Pair E p x y z → Pair E q x y z := by
  let bad := fun z => ∃ x y, E x a ∧ E y a ∧ Pair E p x y z ∧ ¬ Pair E q x y z
  have defn : D E (fun s : Unit → M => bad (s ())) := by
    unfold bad
    have pair {α : Type} (b : M) (x y z : α) :
        D E (fun s => Pair E b (s x) (s y) (s z)) := joinD E b x y z
    repeat' first | apply pair | apply memC | apply D.ex | apply D.and | apply D.neg
  intro i j m hi hj hm
  by_contra ne
  obtain ⟨z,hz,⟨x,y,hx,hy,u,no⟩,least⟩ :=
    minimal Z a bad defn ⟨m,hp.2.2.2.1 _ _ _ hi hj hm,i,j,hi,hj,hm,ne⟩
  obtain ⟨w,v⟩ := (hq.2.1 x y (sub _ hx) (sub _ hy)).exists
  have hw := hq.2.2.2.1 _ _ _ (sub _ hx) (sub _ hy) v
  have prev (b c d) (hb : E b a) (hc : E c a) (hd : E d z) (h : Pair E p b c d) :
      Pair E q b c d := Classical.byContradiction fun fail =>
    least d hd (hp.1.1 z hz d hd) ⟨b,c,hb,hc,h,fail⟩
  rcases hq.1.2.2.2.1 z (sub _ hz) w hw with rfl|lt|lt
  · exact no v
  · obtain ⟨b,c,hB,hC,qz⟩ := hq.2.2.1 z (sub _ hz)
    have before := (hq.2.2.2.2 _ _ _ _ _ _ hB hC (sub _ hx) (sub _ hy) qz v).2.mp lt
    have ⟨hb,hc⟩ := beforeBelow hp.1.1 hx hy before
    obtain ⟨d,pd⟩ := (hp.2.1 _ _ hb hc).exists
    have dz := (hp.2.2.2.2 _ _ _ _ _ _ hb hc hx hy pd u).2.mpr
      before
    have eq := (hq.2.1 b c hB hC).unique (prev b c d hb hc dz pd) qz
    exact hp.1.2.2.1 z hz (eq ▸ dz)
  · obtain ⟨b,c,hb,hc,pw⟩ := hp.2.2.1 w (hp.1.1 _ hz _ lt)
    have qw := prev b c w hb hc lt pw
    have ww := (hq.2.2.2.2 _ _ _ _ _ _ (sub _ hb) (sub _ hc) (sub _ hx) (sub _ hy) qw v).2.mpr
      ((hp.2.2.2.2 _ _ _ _ _ _ hb hc hx hy pw u).2.mp lt)
    exact hq.1.2.2.1 w hw ww

theorem codingAgreement [Nonempty M] (Z : modelsZF E) {p q a : M}
    (hp : Coding E p a) (hq : Coding E q a) :
    ∀ x y z, E x a → E y a → Pair E p x y z → Pair E q x y z :=
  codingExtension Z hp hq (fun _ => id)

theorem codingInitial [Nonempty M] (Z : modelsZF E) {p q a A : M}
    (hp : Coding E p a) (hq : Coding E q A) (sub : setIncl E a A) :
    Coding E q a := by
  have ext := codingExtension Z hp hq sub
  refine ⟨hp.1,fun x y hx hy => hq.2.1 _ _ (sub _ hx) (sub _ hy),?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,v⟩ := hp.2.2.1 _ hz
    exact ⟨x,y,hx,hy,ext _ _ _ hx hy v⟩
  · intro x y z hx hy vz
    obtain ⟨w,vw⟩ := (hp.2.1 _ _ hx hy).exists
    rw [(hq.2.1 _ _ (sub _ hx) (sub _ hy)).unique vz (ext _ _ _ hx hy vw)]
    exact hp.2.2.2.1 _ _ _ hx hy vw
  · exact fun _ _ _ _ _ _ hx hy hb hc => hq.2.2.2.2 _ _ _ _ _ _
      (sub _ hx) (sub _ hy) (sub _ hb) (sub _ hc)

private theorem atomChange [Nonempty M] (Z : modelsZF E) {p q k r g f a h b : M}
    (hp : Coding E p k) (hp' : Coding E p r) (hq : Coding E q k) (hq' : Coding E q r)
    (ha : E a r) (hb : E b r) (R : M → M → Prop) :
    Atom E p k g R f a h b → Atom E q k g R f a h b := by
  rintro ⟨X,Y,z,v,pair,m,bin⟩
  exact ⟨X,Y,z,v,codingAgreement Z hp' hq' _ _ _ ha hb pair,m,
    fun i j w hi hj hw => bin i j w hi hj (codingAgreement Z hq hp _ _ _ hi hj hw)⟩

theorem collapseTests [Nonempty M] (Z : modelsZF E) {P k r g W p : M}
    (col : InternalIteration.Collapse E P k r g W)
    (hpk : Coding E p k) (hpr : Coding E p r) :
    ∀ f a x, Name E W f a x → ∀ h b y, Name E W h b y →
      (x = y ↔ Atom E p k g Eq f a h b) ∧ (E x y ↔ Atom E p k g E f a h b) := by
  have valid := (nameFacts Z col).2
  obtain ⟨q,_,hqk,hqr,_,_,tests⟩ := col
  intro f a x fx h b y hy
  have ha := (valid _ _ _ fx).2.2
  have hb := (valid _ _ _ hy).2.2
  have e (R : M → M → Prop) : Atom E q k g R f a h b ↔ Atom E p k g R f a h b :=
    ⟨atomChange Z hqk hqr hpk hpr ha hb R,atomChange Z hpk hpr hqk hqr ha hb R⟩
  obtain ⟨eq,mem⟩ := (tests _ _ _ fx).1 _ _ _ hy
  exact ⟨eq.trans (e Eq),mem.trans (e E)⟩

private def atomicRel (E : M → M → Prop) (m : Bool) : M → M → Prop :=
  if m then E else Eq

private def testRel (E : M → M → Prop) (m : Bool) (f h i j : M) :=
  ∃ x y, graphValue E f i x ∧ graphValue E h j y ∧ atomicRel E m x y

private theorem testAbs (tr : Core.transSet E A) (m : Bool) (f h i j : {x // E x A}) :
    testRel (RelN E A) m f h i j ↔ testRel E m f.val h.val i.val j.val := by
  have rel (x y : {x // E x A}) : atomicRel (RelN E A) m x y ↔ atomicRel E m x.val y.val := by
    cases m
    · exact Subtype.ext_iff
    · exact Iff.rfl
  constructor
  · rintro ⟨x,y,hx,hy,r⟩
    exact ⟨_,_,(valueAbs tr _ _ _).mp hx,(valueAbs tr _ _ _).mp hy,(rel x y).mp r⟩
  · rintro ⟨x,y,hx,hy,r⟩
    exact ⟨⟨x,(inside tr f.property hx).2⟩,⟨y,(inside tr h.property hy).2⟩,
      (valueAbs tr _ _ _).mpr hx,(valueAbs tr _ _ _).mpr hy,(rel _ _).mpr r⟩

private theorem makeTest (frag : Fragment E (fun x => E x B) B k)
    {p f h : M} (m : Bool) (pb : E p B) (pk : Coding E p k)
    (fb : E f B) (hb : E h B) :
    ∃ X, E X B ∧ setIncl E X k ∧ Binary E p k X (testRel E m f h) := by
  obtain ⟨tr,_,_,kb,_,sep⟩ := frag
  let T := {x // E x B}
  let a : T := ⟨k,kb⟩
  let _ : Nonempty T := ⟨a⟩
  let r := RelN E B
  let q : T := ⟨p,pb⟩
  let u : T := ⟨f,fb⟩
  let v : T := ⟨h,hb⟩
  let pred := fun z : T => ∃ i j, r i a ∧ r j a ∧ Pair r q i j z ∧ testRel r m u v i j
  have dp : D r (fun s : Unit → T => pred (s ())) := by
    have pair {α : Type} (i j z : α) : D r (fun s => Pair r q (s i) (s j) (s z)) :=
      joinD r q i j z
    have rel {α : Type} (x y : α) : D r (fun s => atomicRel r m (s x) (s y)) := by
      cases m
      · exact ExtenderTruth.Ambient.eqD r x y
      · exact D.mem r x y
    unfold pred testRel
    repeat' first | apply pair | apply rel | apply graphC | apply memC | apply D.and | apply D.ex
  obtain ⟨n,t,w,eq⟩ := one (P := pred) dp
  obtain ⟨X,hX⟩ := (separationSemantics r t).mp (sep n t) a w
  have spec (z : T) : E z.val X.val ↔ E z.val k ∧ pred z :=
    (hX z).trans (and_congr_right fun _ => eq z)
  refine ⟨X.val,X.property,fun z hz => ((spec ⟨z,tr _ X.property _ hz⟩).mp hz).1,?_⟩
  intro i j z hi hj hz
  let b : T := ⟨i,tr _ kb _ hi⟩
  let c : T := ⟨j,tr _ kb _ hj⟩
  let d : T := ⟨z,codeInside tr pb hz⟩
  constructor
  · intro zx
    obtain ⟨_,x,y,hx,hy,pair,test⟩ := (spec d).mp zx
    have ⟨ex,ey⟩ := (pk.2.2.2.2 _ _ _ _ _ _ hx hy hi hj
      ((codeAbs tr q x y d).mp pair) hz).1.mp rfl
    rw [← ex,← ey]
    exact (testAbs tr m u v x y).mp test
  · intro test
    exact (spec d).mpr ⟨pk.2.2.2.1 _ _ _ hi hj hz,b,c,hi,hj,
      (codeAbs tr q b c d).mpr hz,(testAbs tr m u v b c).mpr test⟩

/-- Replace all values outside the critical point by the critical point
itself. The resulting graph is shared, and agrees for every equality
test against an ordinal strictly below the critical point. -/
theorem smallValues (ord : isOrdSet E k) (frag : Fragment E (fun x => E x P) P k)
    (hf : E f P) (gf : graphOn E f k) :
    ∃ h, E h P ∧ graphOn E h k ∧ (∀ i y, graphValue E h i y → setIncl E y k) ∧
      ∀ i y, E y k → (graphValue E h i y ↔ graphValue E f i y) := by
  obtain ⟨tr,_,_,hk,ins,_⟩ := frag
  let T := {x // E x P}
  let a : T := ⟨k,hk⟩
  let _ : Nonempty T := ⟨a⟩
  let r := RelN E P
  let b : T := ⟨f,hf⟩
  let R := fun i y => ∃ x, graphValue r b i x ∧ (r x a → y = x) ∧ (¬ r x a → y = a)
  have defn : Def₂ r R := by
    intro α i y
    have ea {β : Type} (j : β) : D r (fun s => s j = a) :=
      (ExtenderTruth.Ambient.eqD r true false).sub (fun t => if t then .inl j else .inr a)
    unfold R
    repeat' first | apply graphC | apply memC | apply ea | apply ExtenderTruth.Ambient.eqD
                  | apply D.neg | apply D.imp | apply D.and | apply D.ex
  obtain ⟨n,p,v,eq⟩ := Reflection.D.binary (R := R) (defn true false)
  have g := (Absolute.graphIff (down tr) b a).mpr gf
  obtain ⟨h,gh,val⟩ := (ins n p v).2 (by
    intro i hi
    obtain ⟨x,vx⟩ := (g.1.1 i).mp hi
    by_cases m : r x a
    · exact ⟨x,(eq _ _).mpr ⟨x,vx,fun _ => rfl,fun u => (u m).elim⟩⟩
    · exact ⟨a,(eq _ _).mpr ⟨x,vx,fun u => (m u).elim,fun _ => rfl⟩⟩)
  have tab := (Absolute.graphIff (down tr) h a).mp gh
  have rule (i y) (hy : graphValue E h.val i y) :
      ∃ x, graphValue E f i x ∧ (E x k → y = x) ∧ (¬ E x k → y = k) := by
    have hi := (tab.1.1 i).mpr ⟨y,hy⟩
    let j : T := ⟨i,tr _ hk _ hi⟩
    obtain ⟨z,vz,hz⟩ := val j hi
    obtain ⟨x,vx,u,w⟩ := (eq _ _).mp hz
    rw [unique tab hy ((valueAbs tr h j z).mp vz)]
    exact ⟨x.val,(valueAbs tr _ _ _).mp vx,fun m => congrArg Subtype.val (u m),
      fun m => congrArg Subtype.val (w m)⟩
  refine ⟨h.val,h.property,tab,?_,?_⟩
  · intro i y hy
    obtain ⟨x,_,u,w⟩ := rule i y hy
    by_cases m : E x k
    · rw [u m]
      exact ord.1 x m
    · rw [w m]
      exact fun _ => id
  intro i y hy
  constructor
  · intro vy
    obtain ⟨x,vx,u,w⟩ := rule i y vy
    by_cases m : E x k
    · rwa [u m]
    · rw [w m] at hy
      exact (ord.2.2.1 k hy hy).elim
  · intro vy
    obtain ⟨z,vz⟩ := (tab.1.1 i).mp ((gf.1.1 i).mpr ⟨y,vy⟩)
    obtain ⟨x,vx,u,_⟩ := rule i z vz
    obtain rfl := unique gf vy vx
    rwa [u hy] at vz

section Coordinates
variable {z u d t p a x y b c : M}
structure Axes (E : M → M → Prop) (o z u d t : M) : Prop where
  zero : Zero E z
  one : Next E z u
  two : Next E u d
  three : Next E d t
  dz : E d o
  tz : E t o
  pred : ∀ i j n, E n o → Next E i n → Next E j n → i = j

theorem axes [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o) :
    ∃ z u d t, Axes E o z u d t := by
  obtain ⟨z,hz,h⟩ := ho.1.1
  obtain ⟨u,hu,s⟩ := ho.1.2 z hz
  obtain ⟨d,hd,q⟩ := ho.1.2 u hu
  obtain ⟨t,ht,r⟩ := ho.1.2 d hd
  refine ⟨z,u,d,t,h,s,q,r,hd,ht,?_⟩
  intro i j n hn hi hj
  have ord := omegaOrder E Z o ho
  have im := (hi i).mpr (.inr rfl)
  have jm := (hj j).mpr (.inr rfl)
  rcases (hi j).mp jm with lt|eq
  · rcases (hj i).mp im with gt|eq
    · have w := ord.2 i (ord.1 _ hn _ im)
      exact (w.2.1 (w.1 j lt i gt)).elim
    · exact eq
  · exact eq.symm

theorem Axes.indices (s : Axes E o z u d t) (i) : E i d ↔ i = z ∨ i = u := by
  rw [s.two, s.one]
  simp only [s.zero i, false_or]

private theorem extend [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    {h n m v : M} (hn : E n o) (step : Next E n m) (seq : Into E h n a) (hv : E v a) :
    ∃ g, Into E g m a ∧ graphValue E g n v ∧
      ∀ i x, graphValue E h i x → graphValue E g i x := by
  obtain ⟨g,⟨app,tab⟩,_⟩ := ((finiteSequences E Z o ho a).2 n hn).2 h seq |>.2.2 v hv m step
  obtain ⟨w,hw⟩ := (pairExists E Z n v).exists
  refine ⟨g,tab,⟨w,(app w).mpr (.inr hw),hw⟩,?_⟩
  rintro i x ⟨r,hr,pair⟩
  exact ⟨r,(app r).mpr (.inl hr),pair⟩

theorem vectorTwo [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (s : Axes E o z u d t) (hx : E x a) (hy : E y a) :
    ∃ g, Into E g d a ∧ graphValue E g z x ∧ graphValue E g u y := by
  have hu := (omegaOrder E Z o ho).1 _ s.dz _ ((s.two u).mpr (.inr rfl))
  have hz := (omegaOrder E Z o ho).1 _ hu _ ((s.one z).mpr (.inr rfl))
  have none (i v) : ¬ graphValue E z i v := fun ⟨w,hw,_⟩ => s.zero w hw
  have e : Into E z z a :=
    ⟨⟨⟨fun i => iff_of_false (s.zero i) (fun ⟨v,h⟩ => none i v h),
      fun i hi => (s.zero i hi).elim⟩,fun w hw => (s.zero w hw).elim⟩,fun i v h => (none i v h).elim⟩
  obtain ⟨h,gh,v,_⟩ := extend Z ho hz s.one e hx
  obtain ⟨g,gg,w,lift⟩ := extend Z ho hu s.two gh hy
  exact ⟨g,gg,lift _ _ v,w⟩

theorem tupleTwo [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (s : Axes E o z u d t) (code : Coding E p a) (hx : E x a) (hy : E y a)
    (hb : Pair E p x y b) :
    ∃ g h, Tuple E p a d g b ∧ graphValue E g z x ∧ graphValue E g u y ∧
      Fold E p a g d h ∧ graphValue E h u b := by
  obtain ⟨g,gg,v,w⟩ := vectorTwo Z ho s hx hy
  obtain ⟨h,gh,q,r⟩ := vectorTwo Z ho s hx (code.2.2.2.1 _ _ _ hx hy hb)
  have fold : Fold E p a g d h := by
    refine ⟨gh,?_⟩
    intro i hi
    rcases (s.indices i).mp hi with rfl|rfl
    · exact ⟨_,_,v,q,fun _ => rfl,fun j hj => (s.zero j ((hj j).mpr (.inr rfl))).elim⟩
    · refine ⟨_,_,w,r,fun no => (no _ ((s.one z).mpr (.inr rfl))).elim,?_⟩
      intro j hj
      rw [s.pred j z _ ((omegaOrder E Z o ho).1 _ s.dz _ ((s.two _).mpr (.inr rfl))) hj s.one]
      exact ⟨x,q,hb⟩
  exact ⟨g,h,⟨gg,h,u,s.two,fold,r⟩,v,w,fold,r⟩

theorem tupleThree [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (s : Axes E o z u d t) (code : Coding E p a) (hx : E x a) (hy : E y a)
    (hb : Pair E p x y b) {v : M} (hv : E v a) (hc : Pair E p b v c) :
    ∃ g, Tuple E p a t g c ∧ graphValue E g z x ∧ graphValue E g u y ∧ graphValue E g d v := by
  obtain ⟨f,h,gf,vx,vy,fold,r⟩ := tupleTwo Z ho s code hx hy hb
  obtain ⟨g,gg,w,lift⟩ := extend Z ho s.dz s.three gf.1 hv
  obtain ⟨l,gl,q,up⟩ := extend Z ho s.dz s.three fold.1
    (code.2.2.2.1 _ _ _ (code.2.2.2.1 _ _ _ hx hy hb) hv hc)
  refine ⟨g,⟨gg,l,d,s.three,⟨gl,?_⟩,q⟩,lift _ _ vx,lift _ _ vy,w⟩
  intro i hi
  rcases (s.three i).mp hi with lt|rfl
  · obtain ⟨i',j',vi,vj,e,a'⟩ := fold.2 i lt
    refine ⟨_,_,lift _ _ vi,up _ _ vj,e,?_⟩
    intro j hj
    obtain ⟨m,vm,pair⟩ := a' j hj
    exact ⟨m,up _ _ vm,pair⟩
  · refine ⟨_,_,w,q,fun no => (no _ ((s.two u).mpr (.inr rfl))).elim,?_⟩
    intro j hj
    rw [s.pred j u _ s.dz hj s.two]
    exact ⟨b,up _ _ r,hc⟩

theorem readTwo
    (s : Axes E o z u d t) {g : M} (tup : Tuple E p a d g b)
    (vx : graphValue E g z x) (vy : graphValue E g u y) : Pair E p x y b := by
  obtain ⟨gg,h,i,hi,fold,r⟩ := tup
  rw [s.pred i u _ s.dz hi s.two] at r
  obtain ⟨l,m,vl,vm,eq,_⟩ := fold.2 z ((s.indices z).mpr (.inl rfl))
  obtain ⟨j,n,vj,vn,_,q⟩ := fold.2 u ((s.indices u).mpr (.inr rfl))
  obtain ⟨w,vw,pair⟩ := q z s.one
  rw [unique fold.1.1 vw vm,eq s.zero,unique gg.1 vl vx,
      unique gg.1 vj vy,unique fold.1.1 vn r] at pair
  exact pair

/-- Substitution by (0,2) followed by projection below coordinate 1. -/
theorem projectTest [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) (s : Axes E o z u d t)
    (frag : Fragment E (fun x => E x N) N k) (cl : Closed E o N) (on' : E o N)
    (ha : E a N) (code : Coding E p a)
    {m X Y R : M} (gm : Into E m d t) (mz : graphValue E m z z) (mu : graphValue E m u d)
    (sub : Substitution E (fun x => E x N) p a d t m X Y)
    (proj : Projection E (fun x => E x N) p a d u Y R)
    (hx : E x a) (hy : E y a) (hb : Pair E p x y b) :
    E b R ↔ ∃ v w, E v y ∧ Pair E p x v w ∧ E w X := by
  have zf : modelsZF E := fun q h => Z q (.inr h)
  have small {n g} (hn : E n o) (tab : Into E g n a) :=
    shortGraph Z frag cl on' ((omegaOrder E zf o ho).1 _ hn) (frag.1 o on' _ hn)
      (f := g) ⟨tab.1,fun i j h => frag.1 a ha j (tab.2 _ _ h)⟩
  obtain ⟨g,_,tg,gx,gy,_⟩ := tupleTwo zf ho s code hx hy hb
  rw [proj g b (small s.dz tg.1) tg]
  constructor
  · rintro ⟨y',v,c,vy,hv,pair,hit⟩
    rw [unique tg.1.1 vy gy] at hv
    obtain ⟨j,tj,jx,_,jv⟩ := tupleThree zf ho s code hx hy hb (code.1.1 y hy _ hv) pair
    obtain ⟨h,w,_,th,hw,rule⟩ := (sub j c (small s.tz tj.1) tj).mp hit
    exact ⟨v,w,hv,readTwo s th (rule _ _ _ mz jx) (rule _ _ _ mu jv),hw⟩
  · rintro ⟨v,w,hv,pair,hw⟩
    have va := code.1.1 y hy _ hv
    obtain ⟨c,pc⟩ := (code.2.1 _ _ (code.2.2.2.1 _ _ _ hx hy hb) va).exists
    obtain ⟨j,tj,jx,_,jv⟩ := tupleThree zf ho s code hx hy hb va pc
    obtain ⟨h,_,th,hx',hv',_⟩ := tupleTwo zf ho s code hx va pair
    refine ⟨y,v,c,gy,hv,pc,(sub j c (small s.tz tj.1) tj).mpr
      ⟨h,w,small s.dz th.1,th,hw,?_⟩⟩
    intro i r l mr jl
    rcases (s.indices i).mp ((gm.1.1.1 i).mpr ⟨r,mr⟩) with rfl|rfl
    · rw [unique gm.1 mr mz] at jl
      rwa [unique tj.1.1 jl jx]
    · rw [unique gm.1 mr mu] at jl
      rwa [unique tj.1.1 jl jv]
end Coordinates

section Seeds
variable {p I : M}
private theorem sameTest [Nonempty M] (Z : modelsZF E)
    (pk : Coding E p k) (pres : Preserves E (fun x => E x N) o p k φ F)
    {X Y A B : M} (v : graphValue E F X Y) (w : graphValue E F A B)
    (eq : ∀ i j z, E i k → E j k → Pair E p i j z → (E z X ↔ E z A)) : Y = B := by
  obtain ⟨d,dom,tab⟩ := pres.1
  have small {U V} (h : graphValue E F U V) := ((dom U).mp ((tab.1.1 U).mpr ⟨V,h⟩)).2
  have e : X = A := by
    apply (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl)))
    intro z
    by_cases hz : E z k
    · obtain ⟨i,j,hi,hj,pair⟩ := pk.2.2.1 z hz
      exact eq i j z hi hj pair
    exact iff_of_false (fun u => hz (small v _ u)) (fun u => hz (small w _ u))
  subst A
  exact unique tab v w

theorem boundedTest [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) (frag : Fragment E (fun x => E x N) N k)
    (cl : Closed E o N) (on' : E o N) (kn : E k N) (pn : E φ N)
    (pk : Coding E p k) (pp : Coding E p φ)
    (pres : Preserves E (fun x => E x N) o p k φ F)
    {X Y : M} (v : graphValue E F X Y) :
    ∃ A B, graphValue E F A B ∧
      Binary E p k A (fun x y => ∃ v w, E v y ∧ Pair E p x v w ∧ E w X) ∧
      Binary E p φ B (fun x y => ∃ v w, E v y ∧ Pair E p x v w ∧ E w Y) := by
  have zf : modelsZF E := fun q h => Z q (.inr h)
  obtain ⟨z,u,d,t,s⟩ := axes zf ho
  have zd := (s.indices z).mpr (.inl rfl)
  have ud := (s.indices u).mpr (.inr rfl)
  obtain ⟨m,gm,mz,mu⟩ := vectorTwo zf ho s ((s.three z).mpr (.inl zd)) ((s.three d).mpr (.inr rfl))
  have tr := (omegaOrder E zf o ho).1
  have mn := shortGraph Z frag cl on' (tr _ s.dz) (frag.1 _ on' _ s.dz)
    (f := m) ⟨gm.1,fun i j h => frag.1 _ (frag.1 _ on' _ s.tz) _ (gm.2 i j h)⟩
  have laws := pres.2.2.2.2.2.2
  have nz : ¬ Zero E d := fun no => no _ zd
  obtain ⟨U,V,w,sk,sp⟩ := ((laws X Y v).2.2 d s.dz nz).1 t m s.tz mn gm
  obtain ⟨A,B,h,hk,hp⟩ := ((laws U V w).2.2 d s.dz nz).2 u ud
  exact ⟨A,B,h,fun _ _ _ => projectTest Z ho s frag cl on' kn pk gm mz mu sk hk,
    fun _ _ _ => projectTest Z ho s frag cl on' pn pp gm mz mu sp hp⟩

theorem projectName [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) (frag : Fragment E (fun x => E x N) N k)
    (parent : Fragment E (fun x => E x P) P k)
    (cl : Closed E o N) (on' : E o N) (kn : E k N) (pn : E φ N)
    (hp : E p N) (pk : Coding E p k) (pp : Coding E p φ)
    (pres : Preserves E (fun x => E x N) o p k φ F)
    (share : ∀ f, graphOn E f k → (∀ i y, graphValue E f i y → setIncl E y k) → (E f P ↔ E f N))
    (gi : graphOn E I k) (idv : ∀ i, E i k → graphValue E I i i)
    {a b : M} (hf : E f P) (gf : graphOn E f k) (ha : E a φ) (hb : E b φ)
    (hit : Atom E p k F E f a I b) : ∃ c, E c b ∧ Atom E p k F Eq f a I c := by
  have zf : modelsZF E := fun q h => Z q (.inr h)
  obtain ⟨h,hh,gh,sm,match'⟩ := smallValues pk.1 parent hf gf
  have hn := (share _ gh sm).mp hh
  obtain ⟨J,hj,gj,read⟩ := identityGraph frag
  obtain ⟨X,nx,sx,eq⟩ := makeTest frag false hp pk hn hj
  have bin (i j w) (hi : E i k) (hj' : E j k) (pw : Pair E p i j w) :
      E w X ↔ graphValue E f i j := by
    rw [eq i j w hi hj' pw, ← match' _ _ hj']
    constructor
    · rintro ⟨x,y,vx,vy,e⟩
      change x = y at e
      rwa [e,unique gj vy (read j hj')] at vx
    · exact fun v => ⟨j,j,v,read j hj',rfl⟩
  obtain ⟨D,dom,tab⟩ := pres.1
  obtain ⟨Y,v⟩ := (tab.1.1 X).mp ((dom X).mpr ⟨nx,sx⟩)
  obtain ⟨A,B,w,left,right⟩ := boundedTest Z ho frag cl on' kn pn pk pp pres v
  obtain ⟨U,V,z,r,pair,mem,test⟩ := hit
  have e : V = B := by
    apply sameTest zf pk pres r w
    intro i j q hi hj' pq
    rw [test i j q hi hj' pq,left i j q hi hj' pq]
    constructor
    · rintro ⟨x,y,vx,vy,m⟩
      rw [unique gi vy (idv _ hj')] at m
      have xk := pk.1.1 _ hj' _ m
      obtain ⟨l,pl⟩ := (pk.2.1 _ _ hi xk).exists
      exact ⟨x,l,m,pl,(bin _ _ _ hi xk pl).mpr vx⟩
    · rintro ⟨x,l,m,pl,hl⟩
      exact ⟨x,j,(bin _ _ _ hi (pk.1.1 _ hj' _ m) pl).mp hl,idv _ hj',m⟩
  obtain ⟨c,l,lt,pl,hl⟩ := (right _ _ _ ha hb pair).mp (e ▸ mem)
  refine ⟨c,lt,X,Y,l,v,pl,hl,?_⟩
  intro i j q hi hj' pq
  rw [bin _ _ _ hi hj' pq]
  constructor
  · exact fun h => ⟨j,j,h,idv _ hj',rfl⟩
  · rintro ⟨x,y,vx,vy,rfl⟩
    rwa [unique gi vy (idv _ hj')] at vx

/-- Identity names collapse to the actual ordinals of the support.
The minimal disagreement is taken in V, without an external induction
on the well-founded part of the interpreting universe. -/
theorem identityNames [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) (frag : Fragment E (fun x => E x N) N k)
    (parent : Fragment E (fun x => E x P) P k)
    (cl : Closed E o N) (legal : Legal E (fun x => E x N) (fun x => E x P) o k φ F)
    (share : ∀ f, graphOn E f k → (∀ i y, graphValue E f i y → setIncl E y k) → (E f P ↔ E f N))
    (col : InternalIteration.Collapse E P k φ F W)
    (hI : E I P) (gi : graphOn E I k) (idv : ∀ i, E i k → graphValue E I i i) :
    ∀ b, E b φ → Name E W I b b := by
  have zf : modelsZF E := fun q h => Z q (.inr h)
  obtain ⟨kn,pn,_,_,_,_,inac,p,hp,pk,pp,pres,_⟩ := legal
  have on' := frag.1 _ pn _ inac.2.1
  have tests := collapseTests zf col pk pp
  obtain ⟨total,valid⟩ := nameFacts zf col
  obtain ⟨_,_,_,_,_,_,rule⟩ := col
  let bad := fun b => ¬ Name E W I b b
  have db : D E (fun s : Unit → M => bad (s ())) := by
    have coord {α : Type} (i j : α) : D E (fun s => kuratowski E I (s i) (s j)) :=
      (pairD E (0 : Fin 3) 1 2).sub ![.inr I,.inl i,.inl j]
    unfold bad Name
    repeat' first | apply coord | apply graphC | apply D.and | apply D.ex | apply D.neg
  intro a ha
  by_contra no
  obtain ⟨b,hb,miss,least⟩ := minimal zf φ bad db ⟨a,ha,no⟩
  have prev (c) (h : E c b) : Name E W I c c :=
    Classical.byContradiction (least c h (pp.1.1 _ hb _ h))
  obtain ⟨x,nx⟩ := total I b ⟨hI,gi,hb⟩
  apply miss
  suffices x = b by rwa [this] at nx
  apply (extensionalitySemantics E).mp (zf _ ((memZF _).mpr (.inl rfl)))
  intro y
  constructor
  · intro hy
    obtain ⟨f,d,ny⟩ := (rule _ _ _ nx).2 _ hy
    obtain ⟨hf,gf,hd⟩ := valid _ _ _ ny
    obtain ⟨c,lt,atom⟩ := projectName Z ho frag parent cl on' kn pn hp pk pp pres share
      gi idv hf gf hd hb ((tests _ _ _ ny _ _ _ nx).2.mp hy)
    rwa [(tests _ _ _ ny _ _ _ (prev c lt)).1.mpr atom]
  · intro hy
    obtain ⟨X,Y,v,left,right⟩ := pres.2.2.2.2.2.1
    have h := pp.1.1 _ hb _ hy
    obtain ⟨w,pw⟩ := (pp.2.1 _ _ h hb).exists
    apply (tests _ _ _ (prev y hy) _ _ _ nx).2.mpr
    refine ⟨X,Y,w,v,pw,(right _ _ _ h hb pw).mpr hy,?_⟩
    intro i j z hi hj q
    rw [left _ _ _ hi hj q]
    constructor
    · exact fun ij => ⟨i,j,idv _ hi,idv _ hj,ij⟩
    · rintro ⟨l,m,vl,vm,lt⟩
      rwa [unique gi vl (idv _ hi),unique gi vm (idv _ hj)] at lt
end Seeds
variable {I : Machine E o}
theorem parentLe {t D i b k r g : M} (data : Data E I t D)
    (hi : E i o) (act : Active E t i b k r g) : Le E b i := by
  obtain ⟨a,l,s,h,_,_,_,_,_,⟨x,y,z,hx,hp,_⟩,le,_⟩ := data.rows i hi
  obtain ⟨w,u,v,hw,hq,_⟩ := act
  obtain rfl := unique data.tree hx hw
  exact (ChangeBase.pairUnique hp hq).1 ▸ le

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
theorem pair (p x y z : α) : Express.{u} (fun _ r s => Pair r (s p) (s x) (s y) (s z)) := by
  unfold Pair
  apply ex
  apply conj
  · exact ⟨Core.pair (some x) (some y) none,
      fun _ _ r s => (graphFormulas r s (some x) (some y) none).1⟩
  · apply val

theorem before (x y b c : α) :
    Express.{u} (fun _ r s => PreExtender.PairBefore r (s x) (s y) (s b) (s c)) := by
  unfold PreExtender.PairBefore PreExtender.Maximum
  repeat' first | apply mem | apply eqn | apply disj | apply conj | apply ex

theorem coding (p a : α) : Express.{u} (fun _ r s => Coding r (s p) (s a)) := by
  unfold Coding ExistsUnique
  repeat' first | apply ord | apply pair | apply before | apply mem | apply eqn
                | apply conj | apply equiv | apply imp | apply ex | apply all
end Uniform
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

private theorem maxAbs (x y z : {t // E t A}) :
    PreExtender.Maximum (RelN E A) x y z ↔ PreExtender.Maximum E x.val y.val z.val := by
  simp only [PreExtender.Maximum,Subtype.ext_iff,RelN]

private theorem maxInside (x y : {t // E t A}) (z : M)
    (h : PreExtender.Maximum E x.val y.val z) : E z A := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact x.property
  · exact y.property

private theorem beforeAbs (x y b c : {t // E t A}) :
    PreExtender.PairBefore (RelN E A) x y b c ↔
      PreExtender.PairBefore E x.val y.val b.val c.val := by
  unfold PreExtender.PairBefore
  simp only [maxAbs,Subtype.ext_iff,RelN]
  constructor
  · rintro ⟨s,t,h⟩
    exact ⟨s.val,t.val,h⟩
  · rintro ⟨s,t,hs,ht,h⟩
    exact ⟨⟨s,maxInside x y _ hs⟩,⟨t,maxInside b c _ ht⟩,hs,ht,h⟩

private theorem codingAbs [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E A)
    (p a : {x // E x A}) :
    Coding (RelN E A) p a ↔ Coding E p.val a.val := by
  let lift (x : M) (hx : E x a.val) : {x // E x A} := ⟨x,tr _ a.property _ hx⟩
  constructor
  · rintro ⟨ord,total,onto,below,compare⟩
    refine ⟨(ordinalAbs Z tr a).mp ord,?_,?_,?_,?_⟩
    · intro x y hx hy
      obtain ⟨z,hz,u⟩ := total (lift x hx) (lift y hy) hx hy
      refine ⟨z.val,(codeAbs tr _ _ _ _).mp hz,fun d hd => ?_⟩
      exact congrArg Subtype.val (u ⟨d,codeInside tr p.property hd⟩
        ((codeAbs tr _ _ _ _).mpr hd))
    · intro z hz
      obtain ⟨x,y,hx,hy,h⟩ := onto (lift z hz) hz
      exact ⟨x.val,y.val,hx,hy,(codeAbs tr _ _ _ _).mp h⟩
    · intro x y z hx hy h
      exact below (lift x hx) (lift y hy) ⟨z,codeInside tr p.property h⟩ hx hy
        ((codeAbs tr _ _ _ _).mpr h)
    · intro x y z b c d hx hy hb hc h g
      let z' := lift z (below (lift x hx) (lift y hy) ⟨z,codeInside tr p.property h⟩ hx hy
        ((codeAbs tr _ _ _ _).mpr h))
      let d' := lift d (below (lift b hb) (lift c hc) ⟨d,codeInside tr p.property g⟩ hb hc
        ((codeAbs tr _ _ _ _).mpr g))
      obtain ⟨e,m⟩ := compare (lift x hx) (lift y hy) z' (lift b hb) (lift c hc) d' hx hy hb hc
        ((codeAbs tr _ _ _ _).mpr h) ((codeAbs tr _ _ _ _).mpr g)
      exact ⟨Subtype.ext_iff.symm.trans (e.trans (and_congr Subtype.ext_iff Subtype.ext_iff)),
        m.trans (beforeAbs _ _ _ _)⟩
  · rintro ⟨ord,total,onto,below,compare⟩
    refine ⟨(ordinalAbs Z tr a).mpr ord,?_,?_,?_,?_⟩
    · intro x y hx hy
      obtain ⟨z,hz,u⟩ := total _ _ hx hy
      exact ⟨lift z (below _ _ _ hx hy hz),(codeAbs tr _ _ _ _).mpr hz,
        fun d hd => Subtype.ext (u _ ((codeAbs tr _ _ _ _).mp hd))⟩
    · intro z hz
      obtain ⟨x,y,hx,hy,h⟩ := onto _ hz
      exact ⟨lift x hx,lift y hy,hx,hy,(codeAbs tr _ _ _ _).mpr h⟩
    · exact fun x y z hx hy h => below _ _ _ hx hy ((codeAbs tr _ _ _ _).mp h)
    · intro x y z b c d hx hy hb hc h g
      obtain ⟨e,m⟩ := compare _ _ _ _ _ _ hx hy hb hc
        ((codeAbs tr _ _ _ _).mp h) ((codeAbs tr _ _ _ _).mp g)
      exact ⟨Subtype.ext_iff.trans (e.trans (and_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)),
        m.trans (beforeAbs _ _ _ _).symm⟩

section ParentCode
variable {r g s π l : M}
theorem parentCoding [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    {t D i b β C U J : M} (data : Data E I t D)
    (hi : E i o) (active : Active E t i b k r g) (row : Row E D b β B C U J)
    {p : M} (pk : Coding E p k) (kr : E k r) :
    ∃ q, E q B ∧ Coding E q k := by
  have hb := (parentLe data hi active).elim
    ((omegaOrder E Z o ho).1 i hi b) (fun h => h.symm ▸ hi)
  obtain ⟨a,m,u,e,act,ku⟩ : ∃ a m u e, Active E t b a m u e ∧ E k u := by
    rcases parentLe data hi active with lt | eq
    · obtain ⟨a,m,u,e,_,_,_,_,_,act,_⟩ := data.rows b hb
      exact ⟨a,m,u,e,act,data.jumps _ _ _ _ _ _ _ _ _ hi lt active act⟩
    · subst b
      exact ⟨i,k,r,g,active,kr⟩
  have ha := (parentLe data hb act).elim
    ((omegaOrder E Z o ho).1 b hb a) (fun h => h.symm ▸ hb)
  obtain ⟨j,hj,next⟩ := ho.1.2 b hb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ra,_⟩ := data.rows a ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rj,_⟩ := data.rows j hj
  have step := data.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb next act row ra rj
  obtain ⟨q,hq,_,qu,_⟩ := step.legal.2.2.2.2.2.2.2
  exact ⟨q,hq,codingInitial Z pk qu (qu.1.1 k ku)⟩

private theorem moveCoding [Nonempty M] (Z : modelsZF E) (ta : Core.transSet E A)
    (tn : Core.transSet E N) (em : Embedding E I A N s) (el : Instances E A N s)
    {p q : M} (v : graphValue E s p q) (w : graphValue E s k l) (pk : Coding E p k) :
    Coding E q l := by
  let a : {x // E x A} := ⟨p,(em.1.1.1.1 _).mpr ⟨_,v⟩⟩
  let b : {x // E x A} := ⟨k,(em.1.1.1.1 _).mpr ⟨_,w⟩⟩
  let c : {x // E x N} := ⟨q,em.1.2 _ _ v⟩
  let d : {x // E x N} := ⟨l,em.1.2 _ _ w⟩
  let _ : Nonempty {x // E x A} := ⟨a⟩
  let _ : Nonempty {x // E x N} := ⟨c⟩
  obtain ⟨t,h⟩ := Uniform.coding.{u} (0 : Fin 2) 1
  have mv := el 2 t ![a,b] ![c,d] (by intro i; fin_cases i; exact v; exact w)
  exact (codingAbs Z tn c d).mp ((h _ (RelN E N) ![c,d]).mp
    (mv.mp ((h _ (RelN E A) ![a,b]).mpr ((codingAbs Z ta a b).mpr pk))))
end ParentCode
private theorem moveGraph {P S L k j f h : M} (tp : Core.transSet E P)
    (ts : Core.transSet E S) (em : Embedding E I P S L) (el : Instances E P S L)
    (hk : graphValue E L k j) (hf : graphValue E L f h) (tab : graphOn E f k) :
    graphOn E h j ∧ ((∀ i, E i k → graphValue E f i i) → ∀ i, E i j → graphValue E h i i) := by
  let a : {x // E x P} := ⟨k,(em.1.1.1.1 _).mpr ⟨j,hk⟩⟩
  let b : {x // E x P} := ⟨f,(em.1.1.1.1 _).mpr ⟨h,hf⟩⟩
  let c : {x // E x S} := ⟨j,em.1.2 _ _ hk⟩
  let d : {x // E x S} := ⟨h,em.1.2 _ _ hf⟩
  let _ : Nonempty {x // E x P} := ⟨a⟩
  let _ : Nonempty {x // E x S} := ⟨c⟩
  have move (q : TupleForm 2) := el 2 q ![a,b] ![c,d] (by
    intro i
    fin_cases i
    · exact hk
    · exact hf)
  obtain ⟨q,hq⟩ := Uniform.fn.{u} (1 : Fin 2) 0
  refine ⟨(Absolute.graphIff (down ts) d c).mp ((hq _ (RelN E S) ![c,d]).mp
    ((move q).mp ((hq _ (RelN E P) ![a,b]).mpr ((Absolute.graphIff (down tp) b a).mpr tab)))),?_⟩
  have form : Uniform.Express.{u} (fun _ r (v : Fin 2 → _) =>
      ∀ i, r i (v 0) → graphValue r (v 1) i i) := by
    apply Uniform.all
    apply Uniform.imp
    · apply Uniform.mem
    · apply Uniform.val
  obtain ⟨u,hu⟩ := form
  intro id i hi
  have before := (hu _ (RelN E P) ![a,b]).mpr
    (fun x hx => (valueAbs tp b x x).mpr (id _ hx))
  have after := (hu _ (RelN E S) ![c,d]).mp ((move u).mp before)
  let x : {x // E x S} := ⟨i,ts _ c.property _ hi⟩
  exact (valueAbs ts d x x).mp (after x hi)


section Tests
variable {p a b : M} {R T : M → M → Prop}

/-- A binary test true at a specified pair of seeds. -/
def Hit (E : M → M → Prop) (p k F a b : M) (R : M → M → Prop) :=
  ∃ X Y z, graphValue E F X Y ∧ Pair E p a b z ∧ E z Y ∧ Binary E p k X R

theorem Hit.and (pp : Coding E p φ) (ha : E a φ) (hb : E b φ)
    (pres : Preserves E (fun x => E x N) o p k φ F)
    (h : Hit E p k F a b R) (g : Hit E p k F a b T) :
    Hit E p k F a b (fun i j => R i j ∧ T i j) := by
  obtain ⟨X,Y,z,v,q,m,l⟩ := h
  obtain ⟨U,V,w,r,s,n,t⟩ := g
  obtain rfl := (pp.2.1 _ _ ha hb).unique q s
  obtain ⟨C,D,e,c,d⟩ := (pres.2.2.2.2.2.2 X Y v).2.1 U V r
  exact ⟨C,D,z,e,q,(d z).mpr ⟨m,n⟩,fun i j x hi hj hx =>
    (c x).trans (and_congr (l i j x hi hj hx) (t i j x hi hj hx))⟩

theorem Hit.possible [Nonempty M] (Z : modelsZF E) (pk : Coding E p k)
    (pres : Preserves E (fun x => E x N) o p k φ F)
    (h : Hit E p k F a b R) : ∃ i j, E i k ∧ E j k ∧ R i j := by
  obtain ⟨X,Y,z,v,_,m,l⟩ := h
  obtain ⟨U,V,w,c,d⟩ := (pres.2.2.2.2.2.2 k φ pres.2.2.1).1
  by_contra no
  have eq : Y = V := by
    apply sameTest Z pk pres v w
    intro i j x hi hj hx
    rw [l _ _ _ hi hj hx,c]
    exact iff_of_false (fun e => no ⟨i,j,hi,hj,e⟩) (fun e => e.2 e.1)
  rw [eq,d] at m
  exact m.2 m.1

theorem hitOrNeg (pp : Coding E p φ) (ha : E a φ) (hb : E b φ)
    (pk : Coding E p k) (pres : Preserves E (fun x => E x N) o p k φ F)
    {X : M} (nx : E X N) (sx : setIncl E X k) (bin : Binary E p k X R) :
    Hit E p k F a b R ∨ Hit E p k F a b (fun i j => ¬ R i j) := by
  obtain ⟨D,dom,tab⟩ := pres.1
  obtain ⟨Y,v⟩ := (tab.1.1 X).mp ((dom X).mpr ⟨nx,sx⟩)
  obtain ⟨z,q⟩ := (pp.2.1 _ _ ha hb).exists
  by_cases m : E z Y
  · exact .inl ⟨X,Y,z,v,q,m,bin⟩
  obtain ⟨U,V,w,c,d⟩ := (pres.2.2.2.2.2.2 X Y v).1
  exact .inr ⟨U,V,z,w,q,(d z).mpr ⟨pp.2.2.2.1 _ _ _ ha hb q,m⟩,fun i j x hi hj hx =>
    (c x).trans ((and_iff_right (pk.2.2.2.1 _ _ _ hi hj hx)).trans
      (not_congr (bin _ _ _ hi hj hx)))⟩

/-- Inputs for the atomic calculation on the realized range. -/
structure Tests (E : M → M → Prop) (N P o p k φ F W : M) : Prop where
  frag : Fragment E (fun x => E x P) P k
  shared : ∀ X, setIncl E X k → (E X N ↔ E X P)
  code : ∃ q, E q P ∧ Coding E q k
  small : Coding E p k
  large : Coding E p φ
  laws : Preserves E (fun x => E x N) o p k φ F
  quotient : InternalIteration.Collapse E P k φ F W

namespace Tests
variable [Nonempty M] (Z : modelsZF E) (D : Tests E N P o p k φ F W)
variable {g h H x y w : M}
include Z D

private theorem decideAtom (m : Bool) (nx : Name E W f a x) (ny : Name E W g b y) :
    Hit E p k F a b (testRel E m f g) ∨ Hit E p k F a b (fun i j => ¬ testRel E m f g i j) := by
  obtain ⟨q,hq,qk⟩ := D.code
  have valid := (nameFacts Z D.quotient).2
  obtain ⟨fp,_,ha⟩ := valid _ _ _ nx
  obtain ⟨gp,_,hb⟩ := valid _ _ _ ny
  obtain ⟨X,xp,sub,bin⟩ := makeTest D.frag m hq qk fp gp
  exact hitOrNeg D.large ha hb D.small D.laws ((D.shared _ sub).mpr xp) sub
    (fun i j z hi hj hz => bin _ _ _ hi hj (codingAgreement Z D.small qk _ _ _ hi hj hz))

theorem pointwise (m : Bool) (nx : Name E W f a x) (ny : Name E W g a y)
    (rel : ∀ i, E i k → ∀ l r, graphValue E f i l → graphValue E g i r → atomicRel E m l r) :
    atomicRel E m x y := by
  have valid := (nameFacts Z D.quotient).2
  obtain ⟨_,gf,ha⟩ := valid _ _ _ nx
  obtain ⟨_,gg,_⟩ := valid _ _ _ ny
  rcases decideAtom Z D m nx ny with yes|no
  · have pair := collapseTests Z D.quotient D.small D.large _ _ _ nx _ _ _ ny
    cases m
    · exact pair.1.mpr yes
    · exact pair.2.mpr yes
  obtain ⟨X,Y,v,l,r⟩ := D.laws.2.2.2.2.1
  obtain ⟨z,q⟩ := (D.large.2.1 _ _ ha ha).exists
  have diag : Hit E p k F a a Eq := ⟨X,Y,z,v,q,(r _ _ _ ha ha q).mpr rfl,l⟩
  obtain ⟨i,j,hi,_,eq,fail⟩ := Hit.possible Z D.small D.laws (diag.and D.large ha ha D.laws no)
  subst j
  obtain ⟨l,vl⟩ := (gf.1.1 i).mp hi
  obtain ⟨r,vr⟩ := (gg.1.1 i).mp hi
  exact (fail ⟨l,r,vl,vr,rel _ hi l r vl vr⟩).elim

theorem doubleton (nx : Name E W f a x) (ny : Name E W g a y) (nw : Name E W h a w)
    (rel : ∀ i, E i k → ∀ l r v, graphValue E f i l → graphValue E g i r →
      graphValue E h i v → twoSet E l r v) : twoSet E x y w := by
  have valid := (nameFacts Z D.quotient).2
  obtain ⟨_,gf,ha⟩ := valid _ _ _ nx
  obtain ⟨_,gg,_⟩ := valid _ _ _ ny
  have tests := collapseTests Z D.quotient D.small D.large
  intro z
  constructor
  · intro hz
    obtain ⟨_,_,_,_,_,_,rule⟩ := D.quotient
    obtain ⟨j,b,nz⟩ := (rule _ _ _ nw).2 _ hz
    have hb := (valid _ _ _ nz).2.2
    have hit : Hit E p k F b a (testRel E true j h) := (tests _ _ _ nz _ _ _ nw).2.mp hz
    rcases decideAtom Z D false nz nx with yes|no
    · exact .inl ((tests _ _ _ nz _ _ _ nx).1.mpr yes)
    rcases decideAtom Z D false nz ny with yes|no'
    · exact .inr ((tests _ _ _ nz _ _ _ ny).1.mpr yes)
    obtain ⟨i,t,_,ht,⟨⟨u,v,vu,vv,m⟩,ne⟩,ne'⟩ :=
      Hit.possible Z D.small D.laws ((hit.and D.large hb ha D.laws no).and D.large hb ha D.laws no')
    obtain ⟨l,vl⟩ := (gf.1.1 t).mp ht
    obtain ⟨r,vr⟩ := (gg.1.1 t).mp ht
    rcases (rel t ht l r v vl vr vv u).mp m with e|e
    · exact (ne ⟨u,l,vu,vl,e⟩).elim
    · exact (ne' ⟨u,r,vu,vr,e⟩).elim
  · rintro (rfl|rfl)
    · apply pointwise Z D true nx nw
      intro i hi l v vl vv
      obtain ⟨r,vr⟩ := (gg.1.1 i).mp hi
      exact (rel i hi _ _ _ vl vr vv l).mpr (.inl rfl)
    · apply pointwise Z D true ny nw
      intro i hi r v vr vv
      obtain ⟨l,vl⟩ := (gf.1.1 i).mp hi
      exact (rel i hi _ _ _ vl vr vv r).mpr (.inr rfl)
end Tests
end Tests

section Evaluation
variable {p a g h x y v S L : M}

private theorem twoD {α : Type} [Nonempty M] (i j w : α) :
    D E (fun s => twoSet E (s i) (s j) (s w)) := by
  unfold twoSet
  apply D.all
  apply iffD
  · apply D.mem
  · have l := ExtenderTruth.Ambient.eqD E (none : Option α) (some i)
    have r := ExtenderTruth.Ambient.eqD E (none : Option α) (some j)
    simp only [or_iff_not_imp_left]
    exact l.neg.imp r

private theorem chooseDouble (frag : Fragment E (fun x => E x P) P k)
    (hf : E f P) (gf : graphOn E f k) (hg : E g P) (gg : graphOn E g k)
    (ex : ∀ i, E i k → ∀ x y, graphValue E f i x → graphValue E g i y →
      ∃ w, E w P ∧ twoSet E x y w) :
    ∃ h, E h P ∧ graphOn E h k ∧
      ∀ i, E i k → ∀ x y w, graphValue E f i x → graphValue E g i y →
        graphValue E h i w → twoSet E x y w := by
  obtain ⟨tr,_,_,hk,ins,_⟩ := frag
  let T := {x // E x P}
  let a : T := ⟨k,hk⟩
  let _ : Nonempty T := ⟨a⟩
  let r := RelN E P
  let b : T := ⟨f,hf⟩
  let c : T := ⟨g,hg⟩
  let R := fun i w => ∃ x y, graphValue r b i x ∧ graphValue r c i y ∧ twoSet r x y w
  have defn : Def₂ r R := by
    intro α i w
    unfold R
    repeat' first | apply graphC | apply twoD | apply D.and | apply D.ex
  obtain ⟨n,p,v,eq⟩ := Reflection.D.binary (R := R) (defn true false)
  obtain ⟨h,gh,val⟩ := (ins n p v).2 (by
    intro i hi
    obtain ⟨x,vx⟩ := (gf.1.1 i.val).mp hi
    obtain ⟨y,vy⟩ := (gg.1.1 i.val).mp hi
    obtain ⟨w,hw,t⟩ := ex _ hi x y vx vy
    exact ⟨⟨w,hw⟩,(eq _ _).mpr ⟨⟨x,(inside tr hf vx).2⟩,⟨y,(inside tr hg vy).2⟩,
      (valueAbs tr _ _ _).mpr vx,(valueAbs tr _ _ _).mpr vy,(twoAbs tr _ _ _).mpr t⟩⟩)
  have tab := (Absolute.graphIff (down tr) h a).mp gh
  refine ⟨h.val,h.property,tab,?_⟩
  intro i hi x y w vx vy vw
  let j : T := ⟨i,tr _ hk _ hi⟩
  obtain ⟨z,vz,hz⟩ := val j hi
  obtain ⟨l,u,vl,vu,t⟩ := (eq _ _).mp hz
  rw [unique tab vw ((valueAbs tr h j z).mp vz),unique gf vx ((valueAbs tr b j l).mp vl),
    unique gg vy ((valueAbs tr c j u).mp vu)]
  exact (twoAbs tr l u z).mp t

private theorem sameTwo [Nonempty M] (Z : modelsZF E) {l r s t : M}
    (h : twoSet E l r s) (g : twoSet E l r t) : s = t :=
  (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl))) s t fun i =>
    (h i).trans (g i).symm

theorem pairFunctions [Nonempty M] (Z : modelsZF E)
    (frag : Fragment E (fun x => E x P) P k)
    (hf : E f P) (gf : graphOn E f k)
    (hg : E g P) (gg : graphOn E g k) (idv : ∀ i, E i k → graphValue E g i i) :
    ∃ l r h, E l P ∧ graphOn E l k ∧ E r P ∧ graphOn E r k ∧ E h P ∧ graphOn E h k ∧
      (∀ i, E i k → ∀ x y w, graphValue E g i x → graphValue E g i y →
        graphValue E l i w → twoSet E x y w) ∧
      (∀ i, E i k → ∀ x y w, graphValue E g i x → graphValue E f i y →
        graphValue E r i w → twoSet E x y w) ∧
      (∀ i, E i k → ∀ x y w, graphValue E l i x → graphValue E r i y →
        graphValue E h i w → twoSet E x y w) ∧
      ∀ i, E i k → ∀ w, graphValue E h i w → E w f := by
  have parts (i) (hi : E i k) : ∃ x w l r, graphValue E f i x ∧ E w f ∧
      twoSet E i i l ∧ twoSet E i x r ∧ twoSet E l r w := by
    obtain ⟨x,w,hw,l,hl,r,hr,pair⟩ := (gf.1.1 i).mp hi
    exact ⟨x,w,l,r,⟨w,hw,l,hl,r,hr,pair⟩,hw,hl,hr,pair⟩
  obtain ⟨l,hl,gl,left⟩ := chooseDouble frag hg gg hg gg (by
    intro i hi x y vx vy
    obtain ⟨_,w,l,_,_,hw,t,_,q⟩ := parts i hi
    rw [unique gg vx (idv i hi),unique gg vy (idv i hi)]
    exact ⟨l,frag.1 _ (frag.1 _ hf _ hw) _ ((q l).mpr (.inl rfl)),t⟩)
  obtain ⟨r,hr,gr,right⟩ := chooseDouble frag hg gg hf gf (by
    intro i hi x y vx vy
    obtain ⟨m,w,_,r,vm,hw,_,t,q⟩ := parts i hi
    rw [unique gg vx (idv i hi),unique gf vy vm]
    exact ⟨r,frag.1 _ (frag.1 _ hf _ hw) _ ((q r).mpr (.inr rfl)),t⟩)
  have combine (i) (hi : E i k) (x y) (vx : graphValue E l i x) (vy : graphValue E r i y) :
      ∃ w, E w f ∧ twoSet E x y w := by
    obtain ⟨m,w,s,t,vm,hw,hs,ht,q⟩ := parts i hi
    rw [sameTwo Z (left _ hi _ _ _ (idv i hi) (idv i hi) vx) hs,
        sameTwo Z (right _ hi _ _ _ (idv i hi) vm vy) ht]
    exact ⟨w,hw,q⟩
  obtain ⟨h,hh,gh,pair⟩ := chooseDouble frag hl gl hr gr (by
    intro i hi x y vx vy
    obtain ⟨w,hw,q⟩ := combine i hi x y vx vy
    exact ⟨w,frag.1 _ hf _ hw,q⟩)
  refine ⟨l,r,h,hl,gl,hr,gr,hh,gh,left,right,pair,?_⟩
  intro i hi w vw
  obtain ⟨x,vx⟩ := (gl.1.1 _).mp hi
  obtain ⟨y,vy⟩ := (gr.1.1 _).mp hi
  obtain ⟨z,hz,q⟩ := combine i hi x y vx vy
  rwa [sameTwo Z (pair _ hi _ _ _ vx vy vw) q]

theorem Tests.entry [Nonempty M] (Z : modelsZF E) (D : Tests E N P o p k φ F W)
    (lt : E k φ) (hg : E g P) (gg : graphOn E g k) (idv : ∀ i, E i k → graphValue E g i i)
    (seed : Name E W g a a) (nx : Name E W f a x)
    (nv : Name E W h k v) (const : ∀ i, E i k → graphValue E h i f) :
    graphValue E v a x := by
  obtain ⟨total,valid⟩ := nameFacts Z D.quotient
  obtain ⟨fp,gf,ha⟩ := valid _ _ _ nx
  obtain ⟨l,r,b,hl,gl,hr,gr,hb,gb,left,right,pair,mem⟩ :=
    pairFunctions Z D.frag fp gf hg gg idv
  obtain ⟨s,ns⟩ := total l a ⟨hl,gl,ha⟩
  obtain ⟨t,nt⟩ := total r a ⟨hr,gr,ha⟩
  obtain ⟨w,nw⟩ := total b a ⟨hb,gb,ha⟩
  refine ⟨w,?_,s,D.doubleton Z seed seed ns left,t,D.doubleton Z seed nx nt right,
    D.doubleton Z ns nt nw pair⟩
  apply (collapseTests Z D.quotient D.small D.large _ _ _ nw _ _ _ nv).2.mpr
  obtain ⟨z,q⟩ := (D.large.2.1 _ _ ha lt).exists
  refine ⟨k,φ,z,D.laws.2.2.1,q,D.large.2.2.2.1 _ _ _ ha lt q,?_⟩
  intro i j u hi hj hu
  obtain ⟨y,vy⟩ := (gb.1.1 _).mp hi
  exact iff_of_true (D.small.2.2.2.1 _ _ _ hi hj hu) ⟨y,f,vy,const _ hj,mem _ hi _ vy⟩

/-- The forward implication uses only the atomic collapse. The reverse
uses functionality of the image graph, transferred by elementarity. -/
theorem evaluation [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) (frag : Fragment E (fun x => E x N) N k)
    (parent : Fragment E (fun x => E x P) P k)
    (cl : Closed E o N) (legal : Legal E (fun x => E x N) (fun x => E x P) o k φ F)
    (share : ∀ f, graphOn E f k → (∀ i y, graphValue E f i y → setIncl E y k) → (E f P ↔ E f N))
    (code : ∃ q, E q P ∧ Coding E q k)
    (col : InternalIteration.Collapse E P k φ F W)
    (tr : Core.transSet E S)
    (constants : ∀ x y, graphValue E L x y ↔ E x P ∧
      ∃ f, Name E W f k y ∧ ∀ i, E i k → graphValue E f i x)
    (em : Embedding E I P S L) (el : Instances E P S L) :
    ∀ f a v, Rep E P k φ f a → graphValue E L f v →
      ∀ x, Name E W f a x ↔ graphValue E v a x := by
  have zf : modelsZF E := fun q h => Z q (.inr h)
  obtain ⟨g,hg,gg,idv⟩ := identityGraph parent
  have seeds := identityNames Z ho frag parent cl legal share col hg gg idv
  obtain ⟨_,_,_,kp,lt,shared,_,p,_,pk,pp,pres,_⟩ := legal
  have D : Tests E N P o p k φ F W := ⟨parent,shared,code,pk,pp,pres,col⟩
  obtain ⟨j,vj⟩ := (em.1.1.1.1 k).mp kp
  intro f a v rep vf
  obtain ⟨_,h,nv,const⟩ := (constants _ _).mp vf
  have tab := (moveGraph parent.1 tr em el vj vf rep.2.1).1
  have forward (x) (nx : Name E W f a x) := D.entry zf lt hg gg idv (seeds a rep.2.2) nx nv const
  intro x
  refine ⟨forward x,?_⟩
  intro vx
  obtain ⟨y,ny⟩ := (nameFacts zf col).1 _ _ rep
  rwa [unique tab vx (forward y ny)]
end Evaluation

section Coded
variable [Nonempty M] {s d : M}

theorem membershipExists (Z : modelsZF E) (h : ∃ x, E x A) :
    ∃ a, Membership E A a := by
  obtain ⟨d,hd⟩ := (existsProduct E Z A A).exists
  let P := fun z => ∃ x y, E x y ∧ kuratowski E x y z
  have dp : D E (fun s : Unit → M => P (s ())) := by
    unfold P
    repeat' first | apply pairD | apply D.mem | apply D.and | apply D.ex
  obtain ⟨n,q,v,eq⟩ := one (P := P) dp
  obtain ⟨a,ha⟩ := (exactSubset E Z q v d).exists
  have rule (z) : E z a ↔ E z d ∧ P z := (ha z).trans (and_congr_right fun _ => eq z)
  obtain ⟨x,hx⟩ := h
  refine ⟨a,⟨fun no => no _ hx,fun z hz => (hd z).mp ((rule z).mp hz).1,by simp⟩,?_⟩
  intro i j
  constructor
  · rintro ⟨z,hz,q⟩
    obtain ⟨zd,l,r,e,w⟩ := (rule z).mp hz
    obtain ⟨b,hb,c,hc,u⟩ := (hd z).mp zd
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique u q
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique w q
    exact ⟨hb,hc,e⟩
  · rintro ⟨hi,hj,hij⟩
    obtain ⟨z,q⟩ := (pairExists E Z i j).exists
    exact ⟨z,(rule z).mpr ⟨(hd z).mpr ⟨i,hi,j,hj,q⟩,i,j,hij,q⟩,q⟩

theorem pushSequence (Z : SetTheory.models E Core.ZFC)
    (map : Into E f A B) (seq : Into E s d A) :
    ∃ t, Into E t d B ∧ Related E f s t := by
  let R := fun i y => ∃ x, graphValue E s i x ∧ graphValue E f x y
  have dr : Def₂ E R := by
    intro α i y
    unfold R
    repeat' first | apply graphC | apply D.ex | apply D.and
  obtain ⟨t,gt,val⟩ := D01_09b1.Internal.selectGraph Z d R dr (by
    intro i hi
    obtain ⟨x,vx⟩ := (seq.1.1.1 _).mp hi
    obtain ⟨y,vy⟩ := (map.1.1.1 _).mp (seq.2 _ _ vx)
    exact ⟨y,x,vx,vy⟩)
  refine ⟨t,⟨gt,?_⟩,?_⟩
  · intro i y vy
    obtain ⟨z,vz,_,_,v⟩ := val _ ((gt.1.1 _).mpr ⟨_,vy⟩)
    rw [unique gt vy vz]
    exact map.2 _ _ v
  · intro i x y vx vy
    obtain ⟨z,vz,b,vb,v⟩ := val _ ((seq.1.1.1 _).mpr ⟨_,vx⟩)
    rw [unique seq.1 vb vx] at v
    rwa [unique map.1 vy v]
end Coded

theorem representativeLists [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    {u S o : M} (hu : Into E u o S) (col : InternalIteration.Collapse E P k φ F W)
    (cover : ∀ x, E x S ↔ ∃ f a, Name E W f a x) :
    ∃ g h, Into E g o P ∧ Into E h o φ ∧
      ∀ i, E i o → ∃ f a x, graphValue E g i f ∧ graphValue E h i a ∧
        graphValue E u i x ∧ Name E W f a x := by
  have valid := (nameFacts (E := E) (fun p h => Z p (.inr h)) col).2
  let R := fun i f => ∃ a x, graphValue E u i x ∧ Name E W f a x
  have dr : Def₂ E R := by
    intro α i y
    unfold R Name
    repeat' first | apply pairD | apply graphC | apply D.ex | apply D.and
  obtain ⟨g,gg,gsel⟩ := D01_09b1.Internal.selectGraph Z o R dr (by
    intro i hi
    obtain ⟨x,hx⟩ := (hu.1.1.1 i).mp hi
    obtain ⟨f,a,v⟩ := (cover x).mp (hu.2 i x hx)
    exact ⟨f,a,x,hx,v⟩)
  let T := fun i a => ∃ f x, graphValue E g i f ∧ graphValue E u i x ∧ Name E W f a x
  have dt : Def₂ E T := by
    intro α i y
    unfold T Name
    repeat' first | apply pairD | apply graphC | apply D.ex | apply D.and
  obtain ⟨h,gh,hsel⟩ := D01_09b1.Internal.selectGraph Z o T dt (by
    intro i hi
    obtain ⟨f,v,a,x,w,q⟩ := gsel i hi
    exact ⟨a,f,x,v,w,q⟩)
  refine ⟨g,h,⟨gg,?_⟩,⟨gh,?_⟩,?_⟩
  · intro i f v
    obtain ⟨f',v',a,x,_,q⟩ := gsel i ((gg.1.1 i).mpr ⟨_,v⟩)
    rw [unique gg v v']
    exact (valid _ _ _ q).1
  · intro i a v
    obtain ⟨a',v',f,x,_,_,q⟩ := hsel i ((gh.1.1 i).mpr ⟨_,v⟩)
    rw [unique gh v v']
    exact (valid _ _ _ q).2.2
  · intro i hi
    obtain ⟨a,v,f,x,w,z,q⟩ := hsel i hi
    exact ⟨f,a,x,w,v,z,q⟩

section Cylinder
variable [Nonempty M] {p a b z u d t X Y : M}

theorem vectorOne (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (s : Axes E o z u d t) (ha : E a X) :
    ∃ g, Into E g u X ∧ graphValue E g z a := by
  have hu := (omegaOrder E Z o ho).1 _ s.dz _ ((s.two u).mpr (.inr rfl))
  have hz := (omegaOrder E Z o ho).1 _ hu _ ((s.one z).mpr (.inr rfl))
  have none (i v) : ¬ graphValue E z i v := fun ⟨w,hw,_⟩ => s.zero w hw
  have e : Into E z z X :=
    ⟨⟨⟨fun i => iff_of_false (s.zero i) (fun ⟨v,h⟩ => none i v h),
      fun i hi => (s.zero i hi).elim⟩,fun w hw => (s.zero w hw).elim⟩,fun i v h => (none i v h).elim⟩
  obtain ⟨g,h,v,_⟩ := extend Z ho hz s.one e ha
  exact ⟨g,h,v⟩

def FiniteLists (E : M → M → Prop) (o N a : M) :=
  ∀ d, E d o → ∀ f, Into E f d a → E f N

theorem listsOfClosed (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (frag : Fragment E (fun x => E x N) N k) (cl : Closed E o N) (on' : E o N)
    (ha : E a N) : FiniteLists E o N a := by
  intro d hd f gf
  exact shortGraph Z frag cl on' ((omegaOrder E (fun q h => Z q (.inr h)) o ho).1 _ hd)
    (frag.1 _ on' _ hd) ⟨gf.1,fun i j v => frag.1 _ ha _ (gf.2 i j v)⟩

theorem firstCylinder (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (s : Axes E o z u d t) (cl : FiniteLists E o N a) (code : Coding E p a)
    {m : M} (gm : Into E m u d) (mz : graphValue E m z z)
    (sub : Substitution E (fun x => E x N) p a u d m X Y) :
    Binary E p a Y (fun x _ => E x X) := by
  have zf : modelsZF E := fun q h => Z q (.inr h)
  have tr := (omegaOrder E zf o ho).1
  have hu := tr _ s.dz _ ((s.two u).mpr (.inr rfl))
  have small {n g} (hn : E n o) (tab : Into E g n a) :=
    cl n hn g tab
  intro x y w hx hy hw
  obtain ⟨g,_,tg,gx,gy,_⟩ := tupleTwo zf ho s code hx hy hw
  rw [sub _ _ (small s.dz tg.1) tg]
  have zu := (s.one z).mpr (.inr rfl)
  constructor
  · rintro ⟨h,v,_,⟨gh,c,i,ni,fold,cv⟩,hv,rule⟩
    have iz := s.pred i z u hu ni s.one
    subst i
    obtain ⟨l,r,hl,hr,eq,_⟩ := fold.2 z zu
    rw [← unique fold.1.1 hr cv,eq s.zero,unique gh.1 hl (rule _ _ _ mz gx)] at hv
    exact hv
  · intro hit
    obtain ⟨h,gh,v⟩ := vectorOne zf ho s hx
    have fold : Fold E p a h u h := by
      refine ⟨gh,?_⟩
      intro i hi
      obtain rfl := ((s.one i).mp hi).resolve_left (s.zero i)
      exact ⟨x,x,v,v,fun _ => rfl,fun j hj => (s.zero j ((hj j).mpr (.inr rfl))).elim⟩
    refine ⟨h,x,small hu gh,⟨gh,h,z,s.one,fold,v⟩,hit,?_⟩
    intro i j l vi vl
    obtain rfl := ((s.one i).mp ((gm.1.1.1 i).mpr ⟨_,vi⟩)).resolve_left (s.zero i)
    rw [unique gm.1 vi mz] at vl
    rwa [unique tg.1.1 vl gx]

theorem cylinder (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (ck : FiniteLists E o N k) (cp : FiniteLists E o N φ)
    (cn : ∀ n, E n o → FiniteLists E o N n)
    (pk : Coding E p k) (pp : Coding E p φ)
    (pres : Preserves E (fun x => E x N) o p k φ F) (v : graphValue E F X Y) :
    ∃ A B, graphValue E F A B ∧ Binary E p k A (fun x _ => E x X) ∧
      Binary E p φ B (fun x _ => E x Y) := by
  have zf : modelsZF E := fun q h => Z q (.inr h)
  obtain ⟨z,u,d,t,s⟩ := axes zf ho
  have tr := (omegaOrder E zf o ho).1
  have hu := tr _ s.dz _ ((s.two u).mpr (.inr rfl))
  obtain ⟨m,gm,mz⟩ := vectorOne zf ho s ((s.indices z).mpr (.inl rfl))
  have mn := cn d s.dz u hu m gm
  have nz : ¬ Zero E u := fun no => no _ ((s.one z).mpr (.inr rfl))
  obtain ⟨A,B,w,sk,sp⟩ := ((pres.2.2.2.2.2.2 X Y v).2.2 u hu nz).1 d m s.dz mn gm
  exact ⟨A,B,w,firstCylinder Z ho s ck pk gm mz sk,
    firstCylinder Z ho s cp pp gm mz sp⟩

structure TestSystem (E : M → M → Prop) (N o p k φ F : M) : Prop where
  omega : Omega.leastInductive E o
  listsK : FiniteLists E o N k
  listsSupport : FiniteLists E o N φ
  indices : ∀ n, E n o → FiniteLists E o N n
  small : Coding E p k
  large : Coding E p φ
  laws : Preserves E (fun x => E x N) o p k φ F

namespace TestSystem
variable (Z : SetTheory.models E Core.ZFC) (D : TestSystem E N o p k φ F)
include Z D

theorem liftLeft (ha : E a φ) (hb : E b φ)
    (v : graphValue E F X Y) (hit : E a Y) :
    Hit E p k F a b (fun i _ => E i X) := by
  obtain ⟨U,V,w,l,r⟩ := cylinder Z D.omega D.listsK D.listsSupport D.indices D.small D.large D.laws v
  obtain ⟨c,q⟩ := (D.large.2.1 _ _ ha hb).exists
  exact ⟨U,V,c,w,q,(r _ _ _ ha hb q).mpr hit,l⟩

theorem forceLeft (ha : E a φ) (hb : E b φ)
    (v : graphValue E F X Y) {R : M → M → Prop} (hit : Hit E p k F a b R)
    (rule : ∀ i j, E i k → E j k → R i j → E i X) : E a Y := by
  by_contra no
  obtain ⟨U,V,w,l,r⟩ := (D.laws.2.2.2.2.2.2 X Y v).1
  have neg := liftLeft Z D ha hb w ((r _).mpr ⟨ha,no⟩)
  obtain ⟨i,j,hi,hj,h,n⟩ := Hit.possible (fun q h => Z q (.inr h)) D.small D.laws
    (hit.and D.large ha hb D.laws neg)
  exact ((l i).mp n).2 (rule i j hi hj h)

theorem diagonal (ha : E a φ) {R : M → M → Prop} (hit : Hit E p k F a a R) :
    ∃ i, E i k ∧ R i i := by
  obtain ⟨U,V,w,l,r⟩ := D.laws.2.2.2.2.1
  obtain ⟨z,q⟩ := (D.large.2.1 _ _ ha ha).exists
  have diag : Hit E p k F a a Eq := ⟨U,V,z,w,q,(r _ _ _ ha ha q).mpr rfl,l⟩
  obtain ⟨i,j,hi,_,eq,h⟩ := Hit.possible (fun q h => Z q (.inr h)) D.small D.laws
    (diag.and D.large ha ha D.laws hit)
  subst j
  exact ⟨i,hi,h⟩
end TestSystem
end Cylinder

section Unary
variable [Nonempty M] {p a X Y : M}

/-- A test is successful when some represented subset agrees with the
predicate on the whole critical point and its image contains the seed. -/
def Success (E : M → M → Prop) (k F a : M) (R : M → Prop) :=
  ∃ X Y, graphValue E F X Y ∧ E a Y ∧ ∀ i, E i k → (E i X ↔ R i)

namespace TestSystem
variable (Z : SetTheory.models E Core.ZFC) (D : TestSystem E N o p k φ F)
variable {R : M → Prop}
include Z D

theorem successIff (ha : E a φ) (v : graphValue E F X Y)
    (test : ∀ i, E i k → (E i X ↔ R i)) : Success E k F a R ↔ E a Y := by
  refine ⟨?_,fun h => ⟨_,_,v,h,test⟩⟩
  rintro ⟨U,V,w,h,t⟩
  exact D.forceLeft Z ha ha v (D.liftLeft Z ha ha w h)
    (fun i _ hi _ e => (test i hi).mpr ((t i hi).mp e))
end TestSystem
end Unary

section Transport
variable {a b x y g s : M}

theorem moveMembership (em : Embedding E I A N s) (el : Instances E A N s)
    (vx : graphValue E s x a) (vy : graphValue E s y b) : E x y ↔ E a b := by
  let u : {x // E x A} := ⟨x,(em.1.1.1.1 _).mpr ⟨_,vx⟩⟩
  let v : {x // E x A} := ⟨y,(em.1.1.1.1 _).mpr ⟨_,vy⟩⟩
  let w : {x // E x N} := ⟨a,em.1.2 _ _ vx⟩
  let z : {x // E x N} := ⟨b,em.1.2 _ _ vy⟩
  let _ : Nonempty {x // E x A} := ⟨u⟩
  let _ : Nonempty {x // E x N} := ⟨w⟩
  obtain ⟨q,h⟩ := Uniform.mem.{u} (0 : Fin 2) 1
  have mv := el 2 q ![u,v] ![w,z] (by intro i; fin_cases i; exact vx; exact vy)
  exact (h _ (RelN E A) ![u,v]).symm.trans (mv.trans (h _ (RelN E N) ![w,z]))

theorem moveValue (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    (vf : graphValue E s g F) (vx : graphValue E s x a) (vy : graphValue E s y b) :
    graphValue E g x y ↔ graphValue E F a b := by
  let u : {x // E x A} := ⟨x,(em.1.1.1.1 _).mpr ⟨_,vx⟩⟩
  let v : {x // E x A} := ⟨y,(em.1.1.1.1 _).mpr ⟨_,vy⟩⟩
  let w : {x // E x N} := ⟨a,em.1.2 _ _ vx⟩
  let z : {x // E x N} := ⟨b,em.1.2 _ _ vy⟩
  let d : {x // E x A} := ⟨g,(em.1.1.1.1 _).mpr ⟨_,vf⟩⟩
  let e : {x // E x N} := ⟨F,em.1.2 _ _ vf⟩
  let _ : Nonempty {x // E x A} := ⟨u⟩
  let _ : Nonempty {x // E x N} := ⟨w⟩
  obtain ⟨q,h⟩ := Uniform.val.{u} (2 : Fin 3) 0 1
  have mv := el 3 q ![u,v,d] ![w,z,e] (by intro i; fin_cases i; exact vx; exact vy; exact vf)
  exact (valueAbs ta d u v).symm.trans ((h _ (RelN E A) ![u,v,d]).symm.trans
    (mv.trans ((h _ (RelN E N) ![w,z,e]).trans (valueAbs tn e w z))))
end Transport

section Lists
variable [Nonempty M] {C U S K s π g r l h w d z : M}

/-- Functions and seeds are separate internal lists. There is no
external enumeration of the coordinates of the tuple. -/
def TupleNames (E : M → M → Prop) (C d g h w : M) :=
  ∀ i, E i d → ∃ f a x, graphValue E g i f ∧ graphValue E h i a ∧
    graphValue E w i x ∧ Name E C f a x

theorem pairedLists (Z : SetTheory.models E Core.ZFC)
    (ta : Core.transSet E A) (ra : E r A)
    (par : Into E π B P) (sup : Into E s A N)
    (col : InternalIteration.Collapse E B k r g C)
    (target : InternalIteration.Collapse E P l φ F W)
    (cover : ∀ x, E x U ↔ ∃ f a, Name E C f a x)
    (names : ∀ f a x h b, Name E C f a x → graphValue E π f h → graphValue E s a b →
      ∃ y, Name E W h b y ∧ graphValue E K x y)
    (gw : Into E w d U) (_gz : Into E z d S) (rel : Related E K w z) :
    ∃ fs as' hs bs,
      Into E fs d B ∧ Into E as' d r ∧ Into E hs d P ∧ Into E bs d φ ∧
      Related E π fs hs ∧ Related E s as' bs ∧
      TupleNames E C d fs as' w ∧ TupleNames E W d hs bs z := by
  obtain ⟨fs,as',gf,ga,source⟩ := representativeLists Z gw col cover
  obtain ⟨hs,gh,rf⟩ := pushSequence Z par gf
  obtain ⟨bs,gb,rb⟩ := pushSequence Z sup (A := A) (s := as')
    ⟨ga.1,fun _ _ v => ta _ ra _ (ga.2 _ _ v)⟩
  have dest : TupleNames E W d hs bs z := by
    intro i hi
    obtain ⟨f,a,x,vf,va,vx,nx⟩ := source i hi
    obtain ⟨h,vh⟩ := (par.1.1.1 f).mp (gf.2 _ _ vf)
    obtain ⟨b,vb⟩ := (sup.1.1.1 a).mp (ta _ ra _ (ga.2 _ _ va))
    obtain ⟨y,ny,vy⟩ := names _ _ _ _ _ nx vh vb
    exact ⟨h,b,y,rf _ _ _ vf vh,rb _ _ _ va vb,rel _ _ _ vx vy,ny⟩
  refine ⟨fs,as',hs,bs,gf,ga,gh,⟨gb.1,?_⟩,rf,rb,source,dest⟩
  intro i b vb
  obtain ⟨h,c,y,_,vc,_,ny⟩ := dest i ((gb.1.1.1 _).mpr ⟨_,vb⟩)
  rw [unique gb.1 vb vc]
  exact ((nameFacts (fun p h => Z p (.inr h)) target).2 _ _ _ ny).2.2
end Lists

section Fold
variable [Nonempty M] {p a c d i j x y : M}

private theorem foldDef {α : Type} (i j : α) :
    D E (fun s => Fold E p a f (s i) (s j)) := by
  have fn {β : Type} (x y : β) : D E (fun s => graphOn E (s x) (s y)) :=
    ⟨Bool,inferInstance,Core.functionGraph true false,fun b => .inl (if b then x else y),fun _ => (graphFormulas E _ true false true).2.2.1⟩
  have join {β : Type} (x y z : β) : D E (fun s => Pair E p (s x) (s y) (s z)) :=
    joinD E p x y z
  have zero {β : Type} (x : β) : D E (fun s => Zero E (s x)) := by
    unfold InternalIteration.Zero
    repeat' first | apply D.mem | apply D.all | apply D.neg
  have next {β : Type} (x y : β) : D E (fun s => Next E (s x) (s y)) := by
    unfold Next
    repeat' first | apply D.mem | apply ExtenderTruth.Ambient.eqD | apply ExtenderTruth.Ambient.orD | apply iffD | apply D.all
  unfold Fold Into
  repeat' first | apply fn | apply graphD | apply graphC | apply join | apply zero | apply next | apply D.mem | apply memC | apply ExtenderTruth.Ambient.eqD | apply D.and | apply D.imp | apply D.all | apply D.ex

theorem foldExists (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (pk : Coding E p a) (hd : E d o) (gf : Into E f d a) :
    ∃ c, Fold E p a f d c := by
  let Bad := fun n => setIncl E n d ∧ ¬ ∃ c, Fold E p a f n c
  have db : D E (fun s : Unit → M => Bad (s ())) := by
    unfold Bad setIncl
    apply D.and
    · apply D.all
      exact (D.mem E none (some ())).imp (memC E none d)
    · exact ((foldDef (E := E) (p := p) (a := a) (f := f) (some ()) none).ex).neg
  by_contra no
  obtain ⟨n,hn,⟨sub,miss⟩,least⟩ := minimal Z o Bad db ⟨d,hd,fun _ h => h,no⟩
  apply miss
  have ord := omegaOrder E Z o ho
  rcases (ord.2 n hn).2.2.1 with zero|⟨m,hm,next⟩
  · have none (i v) : ¬ graphValue E n i v := fun ⟨w,hw,_⟩ => zero w hw
    exact ⟨n,⟨⟨⟨fun i => iff_of_false (zero i) (fun ⟨v,h⟩ => none i v h),
      fun i h => (zero i h).elim⟩,fun w h => (zero w h).elim⟩,
      fun i v h => (none i v h).elim⟩,fun i h => (zero i h).elim⟩
  have mn := (next m).mpr (.inr rfl)
  obtain ⟨c,fold⟩ : ∃ c, Fold E p a f m c := by
    by_contra bad
    exact least _ mn hm ⟨fun i hi => sub i ((next i).mpr (.inl hi)),bad⟩
  obtain ⟨x,vx⟩ := (gf.1.1.1 m).mp (sub m mn)
  have xa := gf.2 _ _ vx
  obtain ⟨y,ya,init,step⟩ : ∃ y, E y a ∧ (Zero E m → y = x) ∧
      ∀ j, Next E j m → ∃ z, graphValue E c j z ∧ Pair E p z x y := by
    rcases (ord.2 m hm).2.2.1 with z|⟨j,_,q⟩
    · exact ⟨x,xa,fun _ => rfl,fun j h => (z j ((h j).mpr (.inr rfl))).elim⟩
    have jm := (q j).mpr (.inr rfl)
    obtain ⟨z,vz⟩ := (fold.1.1.1.1 j).mp jm
    have za := fold.1.2 _ _ vz
    obtain ⟨y,py⟩ := (pk.2.1 _ _ za xa).exists
    refine ⟨y,pk.2.2.2.1 _ _ _ za xa py,fun e => (e _ jm).elim,?_⟩
    intro l hl
    obtain ⟨_,_,_,_,ax⟩ := axes Z ho
    rw [ax.pred l j m hm hl q]
    exact ⟨z,vz,py⟩
  obtain ⟨b,gb,vy,keep⟩ := extend Z ho hm next fold.1 ya
  refine ⟨b,gb,?_⟩
  intro i hi
  rcases (next i).mp hi with h|rfl
  · obtain ⟨u,v,vu,vv,r,l⟩ := fold.2 _ h
    refine ⟨u,v,vu,keep _ _ vv,r,?_⟩
    intro j hj
    obtain ⟨w,vw,q⟩ := l _ hj
    exact ⟨w,keep _ _ vw,q⟩
  · refine ⟨x,y,vx,vy,init,?_⟩
    intro j hj
    obtain ⟨w,vw,q⟩ := step _ hj
    exact ⟨w,keep _ _ vw,q⟩

theorem tupleExists (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (pk : Coding E p a) (hd : E d o) (pos : ¬ Zero E d) (gf : Into E f d a) :
    ∃ x, E x a ∧ Tuple E p a d f x := by
  obtain ⟨c,hc⟩ := foldExists Z ho pk hd gf
  obtain ⟨j,_,nj⟩ := ((omegaOrder E Z o ho).2 _ hd).2.2.1.resolve_left pos
  obtain ⟨x,vx⟩ := (hc.1.1.1.1 j).mp ((nj j).mpr (.inr rfl))
  exact ⟨x,hc.1.2 _ _ vx,gf,c,j,nj,hc,vx⟩

variable {s q b g h : M}

omit [Nonempty M] in
theorem movePair (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    {x y z u v w : M}
    (vp : graphValue E s p q) (vx : graphValue E s x u)
    (vy : graphValue E s y v) (vz : graphValue E s z w) :
    Pair E p x y z ↔ Pair E q u v w := by
  let src (a b) (v : graphValue E s a b) : {x // E x A} := ⟨a,(em.1.1.1.1 _).mpr ⟨_,v⟩⟩
  let dst (a b) (v : graphValue E s a b) : {x // E x N} := ⟨b,em.1.2 _ _ v⟩
  let _ : Nonempty {x // E x A} := ⟨src _ _ vp⟩
  let _ : Nonempty {x // E x N} := ⟨dst _ _ vp⟩
  obtain ⟨r,hr⟩ := Uniform.pair.{u} (0 : Fin 4) 1 2 3
  let l := ![src _ _ vp,src _ _ vx,src _ _ vy,src _ _ vz]
  let t := ![dst _ _ vp,dst _ _ vx,dst _ _ vy,dst _ _ vz]
  have tr := el 4 r l t (by intro i; fin_cases i; exact vp; exact vx; exact vy; exact vz)
  exact (codeAbs ta (l 0) (l 1) (l 2) (l 3)).symm.trans ((hr _ (RelN E A) l).symm.trans
    (tr.trans ((hr _ (RelN E N) t).trans (codeAbs tn (t 0) (t 1) (t 2) (t 3)))))

/-- Compare left-associated codes by a least internal disagreement. -/
theorem compareFold (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (hd : E d o) (src : Fold E p a f d c) (dst : Fold E q b g d h)
    (funct : ∀ x y z, graphValue E s x y → graphValue E s x z → y = z) (rel : Related E s f g)
    (step : ∀ i j x y z u, E i a → E j a → E x a → E y b → E z b → E u b →
      Pair E p i j x → Pair E q y z u → graphValue E s i y → graphValue E s j z →
      graphValue E s x u)
    (map : ∀ i, E i a → ∃ y, graphValue E s i y)
    (fa : Into E f d a) (gb : Into E g d b) :
    Related E s c h := by
  let Bad := fun i => ∃ x y, graphValue E c i x ∧ graphValue E h i y ∧ ¬ graphValue E s x y
  have db : D E (fun v : Unit → M => Bad (v ())) := by
    unfold Bad
    repeat' first | apply graphC | apply D.and | apply D.ex | apply D.neg
  intro i x y vx vy
  obtain ⟨w,vw⟩ := (dst.1.1.1.1 i).mp ((src.1.1.1.1 i).mpr ⟨_,vx⟩)
  suffices eq : graphValue E s x w by rwa [funct _ _ _ vy eq]
  by_contra no
  obtain ⟨l,hl,⟨r,t,vr,vt,bad⟩,least⟩ := minimal Z d Bad db
    ⟨i,(src.1.1.1.1 i).mpr ⟨_,vx⟩,x,w,vx,vw,no⟩
  obtain ⟨m,m',vm,vm',zero,next⟩ := src.2 l hl
  obtain ⟨n,n',vn,vn',zero',next'⟩ := dst.2 l hl
  obtain rfl := unique src.1.1 vr vm'
  obtain rfl := unique dst.1.1 vt vn'
  obtain ⟨u,vu⟩ := map _ (fa.2 _ _ vm)
  rw [unique gb.1 (rel _ _ _ vm vu) vn] at vu
  apply bad
  have ord := omegaOrder E Z o ho
  rcases (ord.2 _ (ord.1 _ hd _ hl)).2.2.1 with z|⟨j,_,nj⟩
  · rwa [zero z,zero' z]
  obtain ⟨e,ve,pe⟩ := next _ nj
  obtain ⟨k,vk,pk⟩ := next' _ nj
  have jl := (nj j).mpr (.inr rfl)
  have prev : graphValue E s e k := Classical.byContradiction
    (fun fail => least j jl ((ord.2 _ hd).1 _ hl _ jl) ⟨e,k,ve,vk,fail⟩)
  exact step _ _ _ _ _ _ (src.1.2 _ _ ve) (fa.2 _ _ vm) (src.1.2 _ _ vr)
    (dst.1.2 _ _ vk) (gb.2 _ _ vn) (dst.1.2 _ _ vt) pe pk prev vu

theorem moveTuple (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    (vp : graphValue E s p q) (va : graphValue E s a b)
    (code : Coding E p a) (hd : E d o)
    (src : Tuple E p a d f x) (dst : Tuple E q b d g y)
    (rel : Related E s f g) : graphValue E s x y := by
  obtain ⟨fa,c,i,ni,fc,vx⟩ := src
  obtain ⟨gb,h,j,nj,fh,vy⟩ := dst
  obtain ⟨_,_,_,_,axes'⟩ := axes Z ho
  obtain rfl := axes'.pred i j d hd ni nj
  have aa := (em.1.1.1.1 _).mpr ⟨_,va⟩
  have map (l) (hl : E l a) := (em.1.1.1.1 _).mp (ta _ aa _ hl)
  have code' := moveCoding Z ta tn em el vp va code
  have lift : Related E s c h := by
    refine compareFold Z ho hd fc fh (fun _ _ _ => unique em.1.1) rel ?_ map fa gb
    intro l m n u v w _ _ hn hu hv _ pair pair' vl vm
    obtain ⟨w',vw⟩ := map n hn
    have p' := (movePair ta tn em el vp vl vm vw).mp pair
    rwa [(code'.2.1 _ _ hu hv).unique pair' p']
  obtain ⟨v,vv⟩ := map _ (fc.1.2 _ _ vx)
  rwa [unique fh.1.1 vy (lift _ _ _ vx vv)]

theorem pairedCodes (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    (vp : graphValue E s p q) (va : graphValue E s a b)
    (code : Coding E p a) (code' : Coding E h b) (hd : E d o) (pos : ¬ Zero E d)
    (fa : Into E f d a) (gb : Into E g d b) (rel : Related E s f g) :
    ∃ x y, E x a ∧ E y b ∧ Tuple E p a d f x ∧ Tuple E h b d g y ∧ graphValue E s x y := by
  obtain ⟨x,hx,tx⟩ := tupleExists Z ho code hd pos fa
  obtain ⟨y,hy,ty⟩ := tupleExists Z ho code' hd pos gb
  refine ⟨x,y,hx,hy,tx,ty,moveTuple Z ho ta tn em el vp va code hd tx ?_ rel⟩
  obtain ⟨_,c,i,ni,hc,vy⟩ := ty
  have cq := moveCoding Z ta tn em el vp va code
  refine ⟨gb,c,i,ni,⟨hc.1,?_⟩,vy⟩
  intro j hj
  obtain ⟨l,r,vl,vr,z,next⟩ := hc.2 j hj
  refine ⟨l,r,vl,vr,z,?_⟩
  intro m hm
  obtain ⟨t,vt,pair⟩ := next _ hm
  exact ⟨_,vt,codingAgreement Z code' cq _ _ _ (hc.1.2 _ _ vt) (gb.2 _ _ vl) pair⟩
end Fold

section CodedTests
variable [Nonempty M] {p : Programs} {q S L a b u v t w fs seeds X : M}

theorem arityPositive (ctx : Context I p) (c : Num E o) : ¬ Zero E (arity I c).val :=
  fun h => h _ ((ctx.Lw.next _ _).mpr (.inr rfl))

/-- The truth calculation established by internal code induction in `Stack.codedLos`.
The clause only asks about a given test and its actual extender image. -/
def CodedLos (I : Machine E o) (p : Programs) (P k φ F W S q : M) :=
  ∀ a b, Membership E P a → Membership E S b →
    ∀ c, I.accepts false I.ops.zero c →
    let d := (arity I c).val
    ∀ fs seeds w z X Y, Into E fs d P → Tuple E q φ d seeds z →
      Into E w o S → TupleNames E W d fs seeds w →
      TruthSet I p P a k q c fs X → graphValue E F X Y →
      (TrueAt E p false S b S c.val w ↔ E z Y)

theorem fullTransfer (Z : SetTheory.models E Core.ZFC) (ctx : Context I p)
    (ne : ∃ x, E x A) (map : Into E f A B)
    (law : ∀ a b, Membership E A a → Membership E B b →
      ∀ c, I.accepts false I.ops.zero c → ∀ s t, Into E s o A → Into E t o B →
      Related E f s t → (TrueAt E p false A a A c.val s ↔ TrueAt E p false B b B c.val t)) :
    Embedding E I A B f := by
  obtain ⟨a,ma⟩ := membershipExists ctx.H ne
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,vy⟩ := (map.1.1.1 x).mp hx
  obtain ⟨b,mb⟩ := membershipExists ctx.H (A := B) ⟨y,map.2 _ _ vy⟩
  obtain ⟨R,hr⟩ := (graphExists ctx false A a A).exists
  obtain ⟨T,ht⟩ := (graphExists ctx false B b B).exists
  refine ⟨map,a,b,R,T,ma,mb,hr,ht,?_⟩
  intro s gs
  obtain ⟨t,gt,rel⟩ := pushSequence Z map gs
  refine ⟨t,gt,rel,?_⟩
  intro c hc
  rw [← trueSpec ctx ma.1 hr,← trueSpec ctx mb.1 ht]
  exact law a b ma mb c hc s t gs gt rel

theorem constantsList (Z : SetTheory.models E Core.ZFC) (ctx : Context I p)
    (col : InternalIteration.Collapse E P k φ F W)
    (constants : ∀ x y, graphValue E L x y ↔ E x P ∧
      ∃ f, Name E W f k y ∧ ∀ i, E i k → graphValue E f i x)
    (lower : Into E L P S) (lt : E k φ)
    (c : Num E o) (gu : Into E u o P) (rel : Related E L u w) :
    let d := (arity I c).val
    ∃ fs seeds, Into E fs d P ∧ Into E seeds d φ ∧ TupleNames E W d fs seeds w ∧
      ∀ i, E i d → ∀ f x, graphValue E fs i f → graphValue E u i x →
        graphOn E f k ∧ ∀ j, E j k → graphValue E f j x := by
  let d := (arity I c).val
  have sub := (omegaOrder E ctx.H o ctx.ho).1 _ (arity I c).property
  let R := fun i f => ∃ x y, graphValue E u i x ∧ graphValue E L x y ∧
    Name E W f k y ∧ ∀ j, E j k → graphValue E f j x
  have dr : Def₂ E R := by
    intro α i z
    have pair {β : Type} (l r : β) : D E (fun s => kuratowski E (s l) k (s r)) :=
      (pairD E (0 : Fin 3) 1 2).sub ![.inl l,.inr k,.inl r]
    unfold R Name
    repeat' first | apply pair | apply memC | apply graphC | apply graphD | apply D.ex | apply D.and | apply D.all | apply D.imp
  obtain ⟨fs,gf,sel⟩ := D01_09b1.Internal.selectGraph Z d R dr (by
    intro i hi
    obtain ⟨x,vx⟩ := (gu.1.1.1 i).mp (sub _ hi)
    obtain ⟨y,vy⟩ := (lower.1.1.1 x).mp (gu.2 _ _ vx)
    obtain ⟨_,f,n,v⟩ := (constants _ _).mp vy
    exact ⟨f,x,y,vx,vy,n,v⟩)
  have dc : Def₂ E (fun _ x => x = k) := by
    intro α _ j
    exact (ExtenderTruth.Ambient.eqD E true false).sub (fun b => if b then .inl j else .inr k)
  obtain ⟨seeds,gs,sc⟩ := D01_09b1.Internal.selectGraph Z d (fun _ x => x = k) dc (fun _ _ => ⟨k,rfl⟩)
  have valid := (nameFacts ctx.H col).2
  refine ⟨fs,seeds,⟨gf,?_⟩,⟨gs,?_⟩,?_,?_⟩
  · intro i f v
    obtain ⟨g,vg,x,y,_,_,n,_⟩ := sel i ((gf.1.1 _).mpr ⟨_,v⟩)
    rw [unique gf v vg]
    exact (valid _ _ _ n).1
  · intro i a va
    obtain ⟨b,vb,hb⟩ := sc i ((gs.1.1 _).mpr ⟨_,va⟩)
    rwa [unique gs va vb,hb]
  · intro i hi
    obtain ⟨f,vf,x,y,vx,vy,n,_⟩ := sel i hi
    obtain ⟨b,vb,hb⟩ := sc i hi
    rw [hb] at vb
    exact ⟨_,_,_,vf,vb,rel _ _ _ vx vy,n⟩
  · intro i hi f x vf vx
    obtain ⟨g,vg,l,y,vl,_,n,r⟩ := sel i hi
    rw [unique gf vf vg,unique gu.1 vx vl]
    exact ⟨(valid _ _ _ n).2.1,r⟩

theorem lowerOfLos (Z : SetTheory.models E Core.ZFC) (ctx : Context I p)
    (col : InternalIteration.Collapse E P k φ F W)
    (constants : ∀ x y, graphValue E L x y ↔ E x P ∧
      ∃ f, Name E W f k y ∧ ∀ i, E i k → graphValue E f i x)
    (lower : Into E L P S) (kp : E k P) (lt : E k φ)
    (pp : Coding E q φ)
    (pres : Preserves E (fun x => E x N) o q k φ F)
    (los : CodedLos I p P k φ F W S q) :
    Embedding E I P S L := by
  apply fullTransfer Z ctx ⟨k,kp⟩ lower
  intro a b ma mb c hc u w gu gw rel
  obtain ⟨fs,seeds,gf,gs,names,const⟩ := constantsList Z ctx col constants lower lt c gu rel
  obtain ⟨z,hz,tz⟩ := tupleExists ctx.H ctx.ho pp (arity I c).property (arityPositive ctx c) gs
  let T := TrueAt E p false P a P c.val u
  have constant (t v s) (tv : Tuple E q k (arity I c).val t v)
      (hs : Into E s o P) (read : Reads E (arity I c).val fs t s) :
      E v k ∧ (T ↔ TrueAt E p false P a P c.val s) := by
    obtain ⟨gt,h,i,_,fold,value⟩ := tv
    refine ⟨fold.1.2 _ _ value,truthCongr ctx ma.1 gu hs (c := c) ?_⟩
    intro j hj _ l
    have jd := (ctx.Lw.next (width I c) j.val).mpr (.inl hj)
    obtain ⟨f,m,x,vf,vm,vx,vs⟩ := read j.val jd
    obtain ⟨r,vr⟩ := (gu.1.1.1 _).mp j.property
    obtain ⟨tab,co⟩ := const _ jd _ _ vf vr
    rw [unique tab vx (co _ (gt.2 _ _ vm))] at vs
    exact ⟨fun h => unique gu.1 vr h ▸ vs,fun h => unique hs.1 vs h ▸ vr⟩
  by_cases h : T
  · have test : TruthSet I p P a k q c fs k := by
      refine ⟨fun _ r => r,?_⟩
      intro t v s tv hs read
      obtain ⟨m,r⟩ := constant t v s tv hs read
      exact iff_of_true m (r.mp h)
    exact iff_of_true h ((los a b ma mb c hc fs seeds w z k φ gf tz gw names test pres.2.2.1).mpr hz)
  obtain ⟨X,Y,v,l,r⟩ := (pres.2.2.2.2.2.2 k φ pres.2.2.1).1
  have test : TruthSet I p P a k q c fs X := by
    refine ⟨fun i hi => ((l i).mp hi).1,?_⟩
    intro t y s tv hs read
    exact iff_of_false (fun m => ((l y).mp m).2 ((l y).mp m).1)
      (mt (constant t y s tv hs read).2.mpr h)
  exact iff_of_false h (fun m => ((r z).mp
    ((los a b ma mb c hc fs seeds w z X Y gf tz gw names test v).mp m)).2 hz)

theorem TupleNames.extend {d : Num E o} {C : M}
    (ho : Omega.leastInductive E o) (Z : modelsZF E)
    (names : TupleNames E C d.val fs seeds w) (rw : isRestriction E u d.val w) :
    TupleNames E C d.val fs seeds u := by
  intro i hi
  obtain ⟨f,a,x,vf,va,vx,n⟩ := names i hi
  let j : Num E o := ⟨i,(omegaOrder E Z o ho).1 _ d.property _ hi⟩
  exact ⟨_,_,_,vf,va,(restrictRead (i := j) rw hi x).mpr vx,n⟩

theorem TupleNames.functions {C g r d : M} (Z : modelsZF E)
    (col : InternalIteration.Collapse E P k r g C)
    (names : TupleNames E C d fs seeds w) (gf : Into E fs d P) :
    ∀ i f, graphValue E fs i f → graphOn E f k := by
  intro i f vf
  obtain ⟨h,a,x,vh,_,_,n⟩ := names _ ((gf.1.1.1 _).mpr ⟨_,vf⟩)
  rw [unique gf.1 vf vh]
  exact ((nameFacts Z col).2 _ _ _ n).2.1

theorem copyOfLos (Z : SetTheory.models E Core.ZFC) (ctx : Context I p)
    {s π g r C U K l h : M}
    (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    (par : Into E π B P) (vg : graphValue E s g F) (vr : graphValue E s r φ)
    (legal : Legal E (fun x => E x A) (fun x => E x B) o k r g)
    (agree : ∀ x, E x B → setIncl E x k → ∀ y, graphValue E π x y ↔ graphValue E s x y)
    (col : InternalIteration.Collapse E B k r g C)
    (target : InternalIteration.Collapse E P l φ F W)
    (cover : ∀ x, E x U ↔ ∃ f a, Name E C f a x)
    (names : ∀ f a x h b, Name E C f a x → graphValue E π f h → graphValue E s a b →
      ∃ y, Name E W h b y ∧ graphValue E K x y)
    (ne : ∃ x, E x U) (copy : Into E K U S)
    (qa : E q A) (qr : Coding E q r) (hp : Coding E h φ)
    (source : CodedLos I p B k r g C U q) (dest : CodedLos I p P l φ F W S h)
    (sets : CorrespondingSets I p B k q P l h π) :
    Embedding E I U S K := by
  have kb := legal.2.2.2.1
  obtain ⟨l',vl⟩ := (par.1.1.1 k).mp kb
  obtain ⟨a,ma⟩ := membershipExists ctx.H (A := B) ⟨k,kb⟩
  obtain ⟨b,mb⟩ := membershipExists ctx.H (A := P) ⟨l',par.2 _ _ vl⟩
  obtain ⟨q',vq⟩ := (em.1.1.1.1 q).mp qa
  apply fullTransfer Z ctx ne copy
  intro u v mu mv c hc w z gw gz rel
  let d := arity I c
  obtain ⟨w',gw',rw⟩ := restrictTuple ctx (s := w) (m := U) gw d
  obtain ⟨z',gz',rz⟩ := restrictTuple ctx (s := z) (m := S) gz d
  have small : Related E K w' z' := by
    intro i x y vx vy
    have hi := (gw'.1.1.1 _).mpr ⟨_,vx⟩
    let j : Num E o := ⟨i,(omegaOrder E ctx.H o ctx.ho).1 _ d.property _ hi⟩
    exact (restrictRead (i := j) rz hi y).mp (rel i x y ((restrictRead (i := j) rw hi x).mpr vx) vy)
  obtain ⟨fs,as',hs,bs,gf,ga,gh,gb,rf,ra,nx,ny⟩ :=
    pairedLists Z ta legal.2.1 par em.1 col target cover names gw' gz' small
  obtain ⟨x,y,hx,hy,tx,ty,va⟩ := pairedCodes ctx.H ctx.ho ta tn em el vq vr qr hp
    d.property (arityPositive ctx c) ga gb ra
  obtain ⟨X,X',vx,test,test'⟩ := sets a b ma mb c hc fs hs gf gh rf
    (nx.functions ctx.H col gf) (ny.functions ctx.H target gh)
  have xb := (par.1.1.1 _).mpr ⟨_,vx⟩
  obtain ⟨_,_,_,_,_,shared,_,_,_,_,_,laws,_⟩ := legal
  obtain ⟨dom,rule,tab⟩ := laws.1
  obtain ⟨Y,vy⟩ := (tab.1.1 _).mp ((rule X).mpr ⟨(shared X test.1).mpr xb,test.1⟩)
  have sx := (agree X xb test.1 X').mp vx
  obtain ⟨Y',sy⟩ := (em.1.1.1.1 Y).mp ((laws.2.1 _ _ vy).1)
  have vy' := (moveValue ta tn em el vg sx sy).mp vy
  have src := source a u ma mu c hc fs as' w x X Y gf tx gw
    (nx.extend ctx.ho ctx.H rw) test vy
  have dst := dest b v mb mv c hc hs bs z y X' Y' gh ty gz
    (ny.extend ctx.ho ctx.H rz) test' vy'
  exact src.trans ((moveMembership em el va sy).trans dst.symm)
end CodedTests

/-- Apply the two truth tests to constant and copied representatives.
Evaluation uses the lower embedding only after its elementarity has been proved. -/
theorem assembleCoded [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    {p : Programs} (ctx : Context I p)
    (inst : ∀ X Y f, Embedding E I X Y f → Instances E X Y f)
    {r g β C U J d Q s π l S L K : M}
    (code : ∃ a, E a P ∧ Coding E a l)
    (images : graphValue E s k l ∧ graphValue E π k l ∧ graphValue E s r φ ∧ graphValue E s g F)
    (step : StepData E I k r g β A B d Q C U J)
    (sup : Target E I A N s) (par : Target E I B P π)
    (frag : Fragment E (fun x => E x N) N l)
    (parent : Fragment E (fun x => E x P) P l)
    (legal : Legal E (fun x => E x N) (fun x => E x P) o l φ F)
    (agree : ∀ x, E x B → setIncl E x k → ∀ y, graphValue E π x y ↔ graphValue E s x y)
    (share : ∀ f, graphOn E f l → (∀ i y, graphValue E f i y → setIncl E y l) → (E f P ↔ E f N))
    (col : InternalIteration.Collapse E P l φ F W) (tr : Core.transSet E S)
    (constants : ∀ x y, graphValue E L x y ↔ E x P ∧
      ∃ f, Name E W f l y ∧ ∀ i, E i l → graphValue E f i x)
    (lower : Into E L P S) (copy : Into E K U S)
    (names : ∀ f a x h b, Name E C f a x → graphValue E π f h → graphValue E s a b →
      ∃ y, Name E W h b y ∧ graphValue E K x y)
    (src : ∀ q, E q A → Coding E q k → Coding E q r →
      Preserves E (fun x => E x A) o q k r g → CodedLos I p B k r g C U q)
    (dst : ∀ h, E h N → Coding E h l → Coding E h φ →
      Preserves E (fun x => E x N) o h l φ F → CodedLos I p P l φ F W S h)
    (sets : ∀ q h, E q A → E h N → Coding E q k → Coding E q r →
      Coding E h l → Coding E h φ → CorrespondingSets I p B k q P l h π) :
    Embedding E I P S L ∧
      (∀ f a v, Rep E P l φ f a → graphValue E L f v →
        ∀ x, Name E W f a x ↔ graphValue E v a x) ∧
      Embedding E I U S K := by
  obtain ⟨q,qa,qk,qr,laws,_⟩ := step.legal.2.2.2.2.2.2.2
  obtain ⟨h,hn,hl,hp,pres,_⟩ := legal.2.2.2.2.2.2.2
  have lt := dst h hn hl hp pres
  have em := lowerOfLos Z ctx col constants lower legal.2.2.2.1 legal.2.2.2.2.1 hp pres lt
  have es := sup.2.2.1
  have ec := copyOfLos Z ctx step.supplier.1 sup.1 es (inst _ _ _ es) par.2.2.1.1
    images.2.2.2 images.2.2.1 step.legal agree step.quotient col step.range.2 names
    ⟨d,step.cut.1⟩ copy qa qr hp (src q qa qk qr laws) lt (sets q h qa hn qk qr hl hp)
  exact ⟨em,evaluation Z ctx.ho frag parent sup.2.1 legal share code col tr constants em
    (inst _ _ _ em),ec⟩

section Decoding
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable [Nonempty M] {p a d g c h x y z : M}

private theorem tupleDef {α : Type} (i j l : α) :
    D E (fun s => Tuple E p a (s i) (s j) (s l)) := by
  have fn {β : Type} (x y : β) : D E (fun s => graphOn E (s x) (s y)) :=
    ⟨Bool,inferInstance,Core.functionGraph true false,fun b => .inl (if b then x else y),
      fun _ => (graphFormulas E _ true false true).2.2.1⟩
  have pair {β : Type} (x y z : β) : D E (fun s => Pair E p (s x) (s y) (s z)) :=
    joinD E p x y z
  have zero {β : Type} (x : β) : D E (fun s => Zero E (s x)) := by
    unfold InternalIteration.Zero
    repeat' first | apply D.mem | apply D.all | apply D.neg
  have next {β : Type} (x y : β) : D E (fun s => Next E (s x) (s y)) := by
    unfold Next
    repeat' first | apply D.mem | apply ExtenderTruth.Ambient.eqD | apply ExtenderTruth.Ambient.orD | apply iffD | apply D.all
  unfold Tuple Fold Into
  repeat' first | apply fn | apply graphD | apply pair | apply zero | apply next | apply D.mem | apply memC | apply ExtenderTruth.Ambient.eqD | apply D.and | apply D.imp | apply D.all | apply D.ex

theorem tupleAppend (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (pk : Coding E p a) (hd : E d o) (t : Tuple E p a d f x)
    (hy : E y a) (pair : Pair E p x y z) (next : Next E d n) :
    ∃ g, Tuple E p a n g z ∧ graphValue E g d y ∧
      ∀ i u, graphValue E f i u → graphValue E g i u := by
  obtain ⟨gf,c,i,ni,fc,vx⟩ := t
  obtain ⟨g,gg,vy,keep⟩ := extend Z ho hd next gf hy
  have hz := pk.2.2.2.1 _ _ _ (fc.1.2 _ _ vx) hy pair
  obtain ⟨h,gh,vz,lift⟩ := extend Z ho hd next fc.1 hz
  refine ⟨g,⟨gg,h,d,next,⟨gh,?_⟩,vz⟩,vy,keep⟩
  intro j hj
  rcases (next j).mp hj with l|rfl
  · obtain ⟨u,v,vu,vv,r,w⟩ := fc.2 _ l
    refine ⟨u,v,keep _ _ vu,lift _ _ vv,r,?_⟩
    intro m hm
    obtain ⟨b,vb,q⟩ := w m hm
    exact ⟨_,lift _ _ vb,q⟩
  · refine ⟨_,_,vy,vz,fun no => (no _ ((ni i).mpr (.inr rfl))).elim,?_⟩
    intro m hm
    obtain ⟨_,_,_,_,ax⟩ := axes Z ho
    rw [ax.pred m i _ hd hm ni]
    exact ⟨x,lift _ _ vx,pair⟩

theorem tupleSurjective (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (pk : Coding E p a) (hd : E d o) (pos : ¬ Zero E d) (hx : E x a) :
    ∃ f, Tuple E p a d f x := by
  let Bad := fun n => (¬ Zero E n) ∧ ∃ z, E z a ∧ ¬ ∃ f, Tuple E p a n f z
  have db : D E (fun s : Unit → M => Bad (s ())) := by
    unfold Bad InternalIteration.Zero
    repeat' first | apply tupleDef | apply D.mem | apply memC | apply D.and | apply D.neg | apply D.all | apply D.ex
  by_contra no
  obtain ⟨m,hm,⟨nz,z,hz,miss⟩,least⟩ := minimal Z o Bad db ⟨d,hd,pos,x,hx,no⟩
  have ord := omegaOrder E Z o ho
  obtain ⟨i,hi,q⟩ := ((ord.2 _ hm).2.2.1.resolve_left nz)
  apply miss
  by_cases emp : Zero E i
  · have none (j v) : ¬ graphValue E i j v := fun ⟨w,hw,_⟩ => emp w hw
    have empty : Into E i i a :=
      ⟨⟨⟨fun j => iff_of_false (emp j) (fun ⟨v,h⟩ => none j v h),
        fun j h => (emp j h).elim⟩,fun w h => (emp w h).elim⟩,fun j v h => (none j v h).elim⟩
    obtain ⟨g,gg,vz,_⟩ := extend Z ho hi q empty hz
    refine ⟨g,gg,g,i,q,⟨gg,?_⟩,vz⟩
    intro j hj
    obtain rfl := ((q j).mp hj).resolve_left (emp j)
    exact ⟨z,z,vz,vz,fun _ => rfl,fun l hl => (emp _ ((hl l).mpr (.inr rfl))).elim⟩
  obtain ⟨u,v,hu,hv,pair⟩ := pk.2.2.1 _ hz
  obtain ⟨f,tf⟩ : ∃ f, Tuple E p a i f u := by
    by_contra bad
    exact least i ((q i).mpr (.inr rfl)) hi ⟨emp,u,hu,bad⟩
  obtain ⟨g,tg,_⟩ := tupleAppend Z ho pk hi tf hv pair q
  exact ⟨_,tg⟩

theorem tupleInjective (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (pk : Coding E p a) (hd : E d o) (t : Tuple E p a d f x)
    (u : Tuple E p a d g x) : f = g := by
  obtain ⟨gf,c,m,nm,fc,vx⟩ := t
  obtain ⟨gg,h,n,nn,fh,wx⟩ := u
  obtain ⟨_,_,_,_,ax⟩ := axes Z ho
  have mn := ax.pred m n d hd nm nn
  subst n
  have ord := omegaOrder E Z o ho
  have step (l v) (hl : E l d) (vc : graphValue E c l v) (vh : graphValue E h l v) :
      (∀ j, Next E j l → ∃ w, graphValue E c j w ∧ graphValue E h j w) ∧
      ∃ w, graphValue E f l w ∧ graphValue E g l w := by
    obtain ⟨y,b,vy,vb,zy,sy⟩ := fc.2 l hl
    obtain ⟨z,e,vz,ve,zz,sz⟩ := fh.2 l hl
    obtain rfl := unique fc.1.1 vb vc
    obtain rfl := unique fh.1.1 ve vh
    have prev (j) (nj : Next E j l) :
        (∃ w, graphValue E c j w ∧ graphValue E h j w) ∧ y = z := by
      obtain ⟨r,vr,pr⟩ := sy _ nj
      obtain ⟨s,vs,ps⟩ := sz _ nj
      have eq := (pk.2.2.2.2 _ _ _ _ _ _ (fc.1.2 _ _ vr) (gf.2 _ _ vy)
        (fh.1.2 _ _ vs) (gg.2 _ _ vz) pr ps).1.mp rfl
      exact ⟨⟨r,vr,eq.1.symm ▸ vs⟩,eq.2⟩
    refine ⟨fun j nj => (prev j nj).1,y,vy,?_⟩
    rcases (ord.2 l (ord.1 _ hd _ hl)).2.2.1 with zero|⟨j,_,nj⟩
    · rwa [(zy zero).symm,zz zero]
    rwa [(prev j nj).2]
  apply graphExt Z gf.1 gg.1
  intro i y
  by_cases hi : E i d
  · let Good := fun l => ¬ E l i ∧ ∃ v, graphValue E c l v ∧ graphValue E h l v
    have dg : D E (fun s : Unit → M => Good (s ())) := by
      unfold Good
      repeat' first | apply memC | apply graphC | apply D.and | apply D.neg | apply D.ex
    have im : ¬ E m i := by
      intro mi
      rcases (nm i).mp hi with h|h
      · exact (ord.2 _ (ord.1 _ hd _ hi)).2.1 ((ord.2 _ (ord.1 _ hd _ hi)).1 _ mi _ h)
      · subst m
        exact (ord.2 _ (ord.1 _ hd _ hi)).2.1 mi
    obtain ⟨l,hl,⟨lo,v,vc,vh⟩,least⟩ := minimal Z d Good dg
      ⟨m,(nm m).mpr (.inr rfl),im,_,vx,wx⟩
    have p := step l v hl vc vh
    have eq : i = l := by
      rcases ((ord.2 _ (ord.1 _ hd _ hi)).2.2.2.1 _ (ord.1 _ hd _ hl)) with lt|eq|lt
      · exact (lo lt).elim
      · exact eq.symm
      obtain ⟨j,_,nj⟩ := ((ord.2 _ (ord.1 _ hd _ hl)).2.2.1.resolve_left (fun z => z i lt))
      have jl := (nj j).mpr (.inr rfl)
      apply False.elim
      apply least j jl ((ord.2 _ hd).1 _ hl _ jl)
      refine ⟨?_,p.1 j nj⟩
      intro ji
      rcases (nj i).mp lt with ij|ij
      · exact (ord.2 _ (ord.1 _ hd _ hi)).2.1 ((ord.2 _ (ord.1 _ hd _ hi)).1 _ ji _ ij)
      · subst j
        exact (ord.2 _ (ord.1 _ hd _ hi)).2.1 ji
    rw [eq]
    obtain ⟨w,vw,ww⟩ := p.2
    exact ⟨fun h => unique gf.1 vw h ▸ ww,fun h => unique gg.1 ww h ▸ vw⟩
  exact iff_of_false (fun v => hi ((gf.1.1.1 _).mpr ⟨_,v⟩)) (fun v => hi ((gg.1.1.1 _).mpr ⟨_,v⟩))
end Decoding

section AmbientTest
variable [Nonempty M] {p : Programs} {a fs t d : M}

theorem readsExist (Z : SetTheory.models E Core.ZFC) (ctx : Context I p)
    (tr : Core.transSet E P) (ma : Membership E P a) (hd : E d o)
    (gf : Into E fs d P) (func : ∀ i f, graphValue E fs i f → graphOn E f k)
    (gt : Into E t d k) : ∃ s, Into E s o P ∧ Reads E d fs t s := by
  let R := fun i y => ∃ f j, graphValue E fs i f ∧ graphValue E t i j ∧ graphValue E f j y
  have dr : Def₂ E R := by
    intro α i y
    unfold R
    repeat' first | apply graphC | apply graphD | apply D.ex | apply D.and
  obtain ⟨b,gb,val⟩ := D01_09b1.Internal.selectGraph Z d R dr (by
    intro i hi
    obtain ⟨f,vf⟩ := (gf.1.1.1 _).mp hi
    obtain ⟨j,vj⟩ := (gt.1.1.1 _).mp hi
    obtain ⟨x,vx⟩ := ((func _ _ vf).1.1 j).mp (gt.2 _ _ vj)
    exact ⟨x,f,j,vf,vj,vx⟩)
  have bp : Into E b d P := by
    refine ⟨gb,?_⟩
    intro i y vy
    obtain ⟨x,vx,f,j,vf,_,h⟩ := val _ ((gb.1.1 i).mpr ⟨_,vy⟩)
    rw [unique gb vy vx]
    exact (inside tr (gf.2 _ _ vf) h).2
  obtain ⟨s,gs,rs⟩ := padTuple ctx ma.1.1 ⟨d,hd⟩ b bp
  refine ⟨s,gs,?_⟩
  intro i hi
  obtain ⟨x,vx,f,j,vf,vj,h⟩ := val _ hi
  let l : Num E o := ⟨i,(omegaOrder E ctx.H o ctx.ho).1 _ hd _ hi⟩
  exact ⟨_,_,_,vf,vj,h,(restrictRead (i := l) rs hi x).mpr vx⟩
end AmbientTest

section Projection
variable [Nonempty M] {p a b z u d t i j m X Y x y g w : M}

theorem binarySubstitution (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (ax : Axes E o z u d t) (code : Coding E p a) (closed : FiniteLists E o N a)
    (gm : Into E m d n) (mz : graphValue E m z i) (mu : graphValue E m u j)
    (sub : Substitution E (fun x => E x N) p a d n m X Y)
    (hn : E n o) (tw : Tuple E p a n w b)
    (vx : graphValue E w i x) (vy : graphValue E w j y) :
    E b Y ↔ ∃ l, Pair E p x y l ∧ E l X := by
  rw [sub w b (closed n hn _ tw.1) tw]
  constructor
  · rintro ⟨r,l,_,tr,hit,read⟩
    exact ⟨l,readTwo ax tr (read _ _ _ mz vx) (read _ _ _ mu vy),hit⟩
  · rintro ⟨l,pair,hit⟩
    obtain ⟨g,_,tg,gx,gy,_⟩ := tupleTwo Z ho ax code (tw.1.2 _ _ vx) (tw.1.2 _ _ vy) pair
    refine ⟨g,l,closed _ ax.dz _ tg.1,tg,hit,?_⟩
    intro e r v ve vr
    rcases (ax.indices e).mp ((gm.1.1.1 e).mpr ⟨_,ve⟩) with rfl|rfl
    · rw [unique gm.1 ve mz] at vr
      rwa [unique tw.1.1 vr vx]
    · rw [unique gm.1 ve mu] at vr
      rwa [unique tw.1.1 vr vy]

def AtTwo (E : M → M → Prop) (p a n i j X : M) (R : M → M → Prop) :=
  ∀ w b x y, Tuple E p a n w b → graphValue E w i x → graphValue E w j y →
    (E b X ↔ R x y)

/-- Pull back a binary test to two arbitrary coordinates of an internally
finite tuple. The coordinates may be equal. -/
theorem liftBinary (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (pk : Coding E p k) (pp : Coding E p φ)
    (pres : Preserves E (fun x => E x N) o p k φ F)
    (ck : FiniteLists E o N k) (cp : FiniteLists E o N φ) (cn : FiniteLists E o N n)
    (hn : E n o) (hi : E i n) (hj : E j n)
    (v : graphValue E F X Y) {R : M → M → Prop} (bin : Binary E p k X R) :
    ∃ A B, graphValue E F A B ∧ AtTwo E p k n i j A R ∧
      AtTwo E p φ n i j B (fun x y => ∃ l, Pair E p x y l ∧ E l Y) := by
  obtain ⟨z,u,d,t,ax⟩ := axes Z ho
  obtain ⟨m,gm,mz,mu⟩ := vectorTwo Z ho ax hi hj
  have nz : ¬ Zero E d := fun h => h z ((ax.indices _).mpr (.inl rfl))
  obtain ⟨U,V,w,l,r⟩ := ((pres.2.2.2.2.2.2 X Y v).2.2 d ax.dz nz).1 n m hn (cn _ ax.dz _ gm) gm
  refine ⟨U,V,w,?_,fun _ _ _ _ => binarySubstitution Z ho ax pp cp gm mz mu r hn⟩
  intro s b x y ts vx vy
  rw [binarySubstitution Z ho ax pk ck gm mz mu l hn ts vx vy]
  have xk := ts.1.2 _ _ vx
  have yk := ts.1.2 _ _ vy
  constructor
  · rintro ⟨z,pz,hz⟩
    exact (bin _ _ _ xk yk pz).mp hz
  · intro h
    obtain ⟨z,pz⟩ := (pk.2.1 _ _ xk yk).exists
    exact ⟨_,pz,(bin _ _ _ xk yk pz).mpr h⟩

theorem Tests.atomicCoordinates (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (D : Tests E N P o p k φ F W)
    (ck : FiniteLists E o N k) (cp : FiniteLists E o N φ) (cn : FiniteLists E o N n)
    (hn : E n o) (hi : E i n) (hj : E j n)
    (tw : Tuple E p φ n w z) (va : graphValue E w i a) (vb : graphValue E w j b)
    (nx : Name E W f a x) (ny : Name E W g b y) (R : M → M → Prop) (kind : R = Eq ∨ R = E) :
    ∃ A B, graphValue E F A B ∧
      AtTwo E p k n i j A (fun l r => ∃ u v, graphValue E f l u ∧ graphValue E g r v ∧ R u v) ∧
      (R x y ↔ E z B) := by
  obtain ⟨q,qp,qk⟩ := D.code
  obtain ⟨fp,_,ha⟩ := (nameFacts Z D.quotient).2 _ _ _ nx
  obtain ⟨gp,_,hb⟩ := (nameFacts Z D.quotient).2 _ _ _ ny
  classical
  let m := decide (R = E)
  have eq : atomicRel E m = R := by
    classical
    by_cases h : R = E
    · simp [m,atomicRel,h]
    simp only [m,atomicRel,decide_eq_true_eq,ite_eq_right h]
    exact (kind.resolve_right h).symm
  obtain ⟨X,xp,sub,bin⟩ := makeTest D.frag m qp qk fp gp
  have test : Binary E p k X (fun l r => ∃ u v, graphValue E f l u ∧ graphValue E g r v ∧ R u v) := by
    intro l r c hl hr pc
    have law := bin _ _ _ hl hr (codingAgreement Z D.small qk _ _ _ hl hr pc)
    unfold testRel at law
    rwa [eq] at law
  obtain ⟨d,dom,tab⟩ := D.laws.1
  obtain ⟨Y,v⟩ := (tab.1.1 X).mp ((dom X).mpr ⟨(D.shared _ sub).mpr xp,sub⟩)
  obtain ⟨A,B,e,l,r⟩ := liftBinary Z ho D.small D.large D.laws ck cp cn hn hi hj v test
  refine ⟨A,B,e,l,?_⟩
  have law := collapseTests Z D.quotient D.small D.large _ _ _ nx _ _ _ ny
  have truth : R x y ↔ Atom E p k F R f a g b := by
    rcases kind with h|h
    · rw [h]; exact law.1
    · rw [h]; exact law.2
  rw [truth,r _ _ _ _ tw va vb]
  constructor
  · rintro ⟨U,V,c,u,pc,hc,bin'⟩
    have same := sameTest Z D.small D.laws u v (fun i j z hi hj hz =>
      (bin' i j z hi hj hz).trans (test i j z hi hj hz).symm)
    exact ⟨c,pc,same ▸ hc⟩
  · rintro ⟨c,pc,hc⟩
    exact ⟨X,Y,c,v,pc,hc,test⟩
end Projection

section Witness
variable [Nonempty M] {p a b X Y S : M}

/-- A test for a matrix with one extra bound variable. The first
coordinate codes the previous free and bound assignments together. -/
def MatrixTest (E : M → M → Prop) (p k F a b g : M) (R : M → M → Prop) (T : Prop) :=
  ∃ U V, graphValue E F U V ∧
    Binary E p k U (fun i j => ∃ y, graphValue E g j y ∧ R i y) ∧
    (T ↔ ∃ c, Pair E p a b c ∧ E c V)

/-- Łoś's existential step. A single choice graph in the parent works
with the code of the entire previous assignment as its seed. -/
theorem TestSystem.existsName (Z : SetTheory.models E Core.ZFC)
    (D : TestSystem E N o p k φ F)
    (tr : Core.transSet E P) (col : InternalIteration.Collapse E P k φ F W)
    (cover : ∀ x, E x S ↔ ∃ f b, Name E W f b x)
    (ha : E a φ) (v : graphValue E F X Y)
    {R : M → M → Prop} {T : M → Prop}
    (test : ∀ i, E i k → (E i X ↔ ∃ y, E y P ∧ R i y))
    (choose : ∃ g, E g P ∧ graphOn E g k ∧
      ∀ i, E i k → E i X → ∀ y, graphValue E g i y → R i y)
    (matrix : ∀ g b x, Name E W g b x → MatrixTest E p k F a b g R (T x)) :
    (∃ x, E x S ∧ T x) ↔ E a Y := by
  have zf : modelsZF E := fun q h => Z q (.inr h)
  obtain ⟨total,valid⟩ := nameFacts zf col
  constructor
  · rintro ⟨x,hx,t⟩
    obtain ⟨g,b,nx⟩ := (cover x).mp hx
    obtain ⟨gp,_,hb⟩ := valid _ _ _ nx
    obtain ⟨U,V,w,bin,eq⟩ := matrix g b x nx
    obtain ⟨c,q,hc⟩ := eq.mp t
    have hit : Hit E p k F a b (fun i j => ∃ y, graphValue E g j y ∧ R i y) :=
      ⟨U,V,c,w,q,hc,bin⟩
    apply D.forceLeft Z ha hb v hit
    rintro i j hi _ ⟨y,vy,r⟩
    exact (test i hi).mpr ⟨y,(inside tr gp vy).2,r⟩
  · intro hit
    obtain ⟨g,gp,gg,sel⟩ := choose
    obtain ⟨x,nx⟩ := total g a ⟨gp,gg,ha⟩
    obtain ⟨U,V,w,bin,eq⟩ := matrix g a x nx
    obtain ⟨c,q⟩ := (D.large.2.1 _ _ ha ha).exists
    refine ⟨x,(cover x).mpr ⟨_,_,nx⟩,eq.mpr ⟨c,q,?_⟩⟩
    by_contra fail
    obtain ⟨A,B,e,l,r⟩ := (D.laws.2.2.2.2.2.2 _ _ w).1
    have neg : Hit E p k F a a (fun i j => ¬ ∃ y, graphValue E g j y ∧ R i y) := by
      refine ⟨A,B,c,e,q,(r c).mpr ⟨D.large.2.2.2.1 _ _ _ ha ha q,fail⟩,?_⟩
      intro i j u hi hj hu
      exact (l u).trans ((and_iff_right (D.small.2.2.2.1 _ _ _ hi hj hu)).trans
        (not_congr (bin _ _ _ hi hj hu)))
    obtain ⟨i,hi,bad,m⟩ := D.diagonal Z ha
      (neg.and D.large ha ha D.laws (D.liftLeft Z ha ha v hit))
    obtain ⟨y,vy⟩ := (gg.1.1 i).mp hi
    exact bad ⟨y,vy,sel _ hi m y vy⟩
end Witness

section Finite
variable {s : M}
namespace Uniform
variable {α : Type}
theorem into (f d a : α) : Express.{u} (fun _ r s => Into r (s f) (s d) (s a)) :=
  ⟨Absolute.seqForm a d f,fun _ _ _ s => Absolute.seqSpec s a d f⟩
end Uniform
private theorem nextDown {x y : {a // E a A}} (h : Next E x.val y.val) :
    Next (RelN E A) x y :=
  fun z => (h z.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)

private def NaturalDomain (E : M → M → Prop) (o : M) :=
  Omega.leastInductive E o ∧
  ∀ n, E n o → Zero E n ∨ ∃ i, E i o ∧ Next E i n

private theorem naturalFormula (a : Fin 1) :
    Uniform.Express.{u} (fun _ r v => NaturalDomain r (v a)) := by
  unfold NaturalDomain InternalIteration.Zero Next
  apply Uniform.conj
  · exact ⟨omegaForm a,fun _ _ _ v => Absolute.omegaReal v a⟩
  repeat' first | apply Uniform.mem | apply Uniform.eqn | apply Uniform.neg | apply Uniform.imp
                | apply Uniform.conj | apply Uniform.disj | apply Uniform.equiv
                | apply Uniform.all | apply Uniform.ex

private theorem naturalDown [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E A)
    (ho : Omega.leastInductive E o) (ha : E o A) :
    NaturalDomain (RelN E A) ⟨o,ha⟩ := by
  obtain ⟨z,hz,empty⟩ := ho.1.1
  refine ⟨⟨⟨⟨⟨z,tr o ha z hz⟩,hz,fun t => empty t.val⟩,?_⟩,?_⟩,?_⟩
  · intro n hn
    obtain ⟨i,hi,h⟩ := ho.1.2 n.val hn
    exact ⟨⟨i,tr _ ha _ hi⟩,hi,nextDown h⟩
  · rintro b ⟨⟨y,hy,h⟩,step⟩
    have ind : Omega.inductiveSet E b.val := by
      refine ⟨⟨y.val,hy,Absolute.voidUp (down tr) (z := y) h⟩,?_⟩
      intro x hx
      let t : {x // E x A} := ⟨x,tr _ b.property _ hx⟩
      obtain ⟨w,hw,hs⟩ := step t hx
      exact ⟨w.val,hw,Absolute.nextUp (down tr) (i := t) (j := w) hs⟩
    exact fun n hn => ho.2 _ ind n.val hn
  · intro n hn
    rcases ((omegaOrder E Z o ho).2 n.val hn).2.2.1 with h|⟨i,hi,h⟩
    · exact .inl (fun t => h t.val)
    · exact .inr ⟨⟨i,tr _ ha _ hi⟩,hi,nextDown h⟩

theorem fixesOmega [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (ta : Core.transSet E A) (tn : Core.transSet E N) (ha : E o A)
    (em : Embedding E I A N s) (el : Instances E A N s) : graphValue E s o o := by
  obtain ⟨w,hw⟩ := (em.1.1.1.1 _).mp ha
  let a : {x // E x A} := ⟨o,ha⟩
  let b : {x // E x N} := ⟨w,em.1.2 _ _ hw⟩
  let _ : Nonempty {x // E x A} := ⟨a⟩
  let _ : Nonempty {x // E x N} := ⟨b⟩
  obtain ⟨p,hp⟩ := naturalFormula.{u} 0
  have h := el 1 p (fun _ => a) (fun _ => b) (fun _ => hw)
  have nat : NaturalDomain (RelN E N) b :=
    (hp _ (RelN E N) (fun _ => b)).mp
      (h.mp ((hp _ (RelN E A) (fun _ => a)).mpr (naturalDown Z ta ho ha)))
  have least : Omega.leastInductive E w :=
    Absolute.omegaUp Z (down tn) (o := b) nat.1 nat.2
  have e : w = o := (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl))) w o
    (fun i => ⟨least.2 o ho.1 i,ho.2 w least.1 i⟩)
  rwa [e] at hw
private def ExtendsFinite (E : M → M → Prop) (o a : M) :=
  ∀ n d f y, E n o → E d o → Next E n d → Into E f n a → E y a →
    ∃ g, Into E g d a ∧ graphValue E g n y ∧
      ∀ i z, graphValue E f i z → graphValue E g i z

private theorem extendsFormula :
    Uniform.Express.{u} (fun _ r (v : Fin 2 → _) => ExtendsFinite r (v 0) (v 1)) := by
  unfold ExtendsFinite Next
  repeat' first | apply Uniform.mem | apply Uniform.eqn | apply Uniform.val | apply Uniform.into
                | apply Uniform.conj | apply Uniform.disj | apply Uniform.equiv
                | apply Uniform.imp | apply Uniform.all | apply Uniform.ex

private theorem extendsOfClosed [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) (frag : Fragment E (fun x => E x N) N k)
    (cl : Closed E o N) (on' : E o N) {a : M} (ha : E a N) :
    ExtendsFinite (RelN E N) ⟨o,on'⟩ ⟨a,ha⟩ := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  have tr := frag.1
  intro i j t y hi hj step it hy
  have s := Absolute.nextUp (down tr) (i := i) (j := j) step
  obtain ⟨g,⟨app,seq⟩,_⟩ := ((finiteSequences E zf o ho a).2 i.val hi).2 t.val
    ((Absolute.finiteIff (down tr) ⟨a,ha⟩ i t).mp it) |>.2.2 y.val hy j.val s
  have mem := shortGraph Z frag cl on' ((omegaOrder E zf o ho).1 _ hj) j.property
    (f := g) ⟨seq.1,fun u v h => tr a ha v (seq.2 u v h)⟩
  let g' : {x // E x N} := ⟨g,mem⟩
  refine ⟨g',(Absolute.finiteIff (down tr) ⟨a,ha⟩ j g').mpr seq,?_,?_⟩
  · obtain ⟨z,hz⟩ := (pairExists E zf i.val y.val).exists
    exact (valueAbs tr _ _ _).mpr ⟨z,(app z).mpr (.inr hz),hz⟩
  · intro u v h
    obtain ⟨z,hz,pair⟩ := (valueAbs tr _ _ _).mp h
    exact (valueAbs tr _ _ _).mpr ⟨z,(app z).mpr (.inl hz),pair⟩

open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

/-- The induction quantifies over graphs in V, including graphs whose
length is a nonstandard natural of the interpreting structure. -/
private theorem finiteOfExtends [Nonempty M] (Z : modelsZF E)
    (ho : Omega.leastInductive E o) (tr : Core.transSet E A)
    {a : M} (oa : E o A) (ha : E a A)
    (ext : ExtendsFinite (RelN E A) ⟨o,oa⟩ ⟨a,ha⟩) :
    ∀ d, E d o → ∀ g, Into E g d a → E g A := by
  let bad := fun d => ∃ g, Into E g d a ∧ ¬ E g A
  have form : D E (fun s : Unit → M => bad (s ())) := by
    unfold bad Into
    have gr {α : Type} (x y : α) : D E (fun s => graphOn E (s x) (s y)) :=
      ⟨Bool,inferInstance,Core.functionGraph true false,
        fun b => if b then .inl x else .inl y,fun _ => (graphFormulas E _ true false true).2.2.1⟩
    repeat' first | apply gr | apply graphD | apply memC | apply D.neg | apply D.and
                  | apply D.imp | apply D.ex | apply D.all
  intro d hd g hg
  by_contra fail
  obtain ⟨j,hj,⟨h,seq,no⟩,least⟩ := minimal Z o bad form ⟨d,hd,g,hg,fail⟩
  rcases ((omegaOrder E Z o ho).2 j hj).2.2.1 with zero|⟨i,hi,s⟩
  · have e : h = j := by
      apply (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl)))
      intro z
      exact iff_of_false (fun hz => by
        obtain ⟨x,hx,_⟩ := seq.1.2 z hz
        exact zero x hx) (zero z)
    exact no (e.symm ▸ tr _ oa _ hj)
  obtain ⟨r,y,hr,hy,app⟩ := Absolute.splitLast Z ho hi s (a := a) (f := h) seq
  have ij := (s i).mpr (.inr rfl)
  have ra : E r A := Classical.byContradiction (fun n => least i ij hi ⟨r,hr,n⟩)
  let i' : {x // E x A} := ⟨i,tr _ oa _ hi⟩
  let j' : {x // E x A} := ⟨j,tr _ oa _ hj⟩
  let r' : {x // E x A} := ⟨r,ra⟩
  let y' : {x // E x A} := ⟨y,tr _ ha _ hy⟩
  obtain ⟨u,gu,v,lift⟩ := ext i' j' r' y' hi hj (nextDown s)
    ((Absolute.finiteIff (down tr) ⟨a,ha⟩ i' r').mpr hr) hy
  have graph := (Absolute.graphIff (down tr) u j').mp gu.1
  have sub (x z) (vz : graphValue E h x z) : graphValue E u.val x z := by
    obtain ⟨b,hb,q⟩ := vz
    rcases (app b).mp hb with hb|hp
    · have hv : graphValue E r x z := ⟨b,hb,q⟩
      obtain ⟨hx,hz⟩ := inside tr ra hv
      exact (valueAbs tr _ _ _).mp
        (lift ⟨x,hx⟩ ⟨z,hz⟩ ((valueAbs tr _ _ _).mpr hv))
    · obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique q hp
      exact (valueAbs tr _ _ _).mp v
  have e : h = u.val := by
    apply graphExt Z seq.1 graph
    intro x z
    refine ⟨sub x z,fun vz => ?_⟩
    obtain ⟨w,hw⟩ := (seq.1.1.1 x).mp ((graph.1.1 x).mpr ⟨z,vz⟩)
    exact unique graph (sub x w hw) vz ▸ hw
  exact no (e.symm ▸ u.property)

theorem finiteGraphs [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o)
    (frag : Fragment E (fun x => E x N) N k)
    {s : M} (t : Target E I A N s) (tr : Core.transSet E A)
    (el : Instances E A N s) (oa : E o A) :
    ∀ a, E a A → ∀ d, E d o → ∀ g, Into E g d a → E g A := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  have em := t.2.2.1
  have fix := fixesOmega zf ho tr t.1 oa em el
  intro a ha
  obtain ⟨b,hb⟩ := (em.1.1.1.1 a).mp ha
  let w : {x // E x A} := ⟨o,oa⟩
  let x : {x // E x A} := ⟨a,ha⟩
  let v : {x // E x N} := ⟨o,em.1.2 _ _ fix⟩
  let y : {x // E x N} := ⟨b,em.1.2 _ _ hb⟩
  let _ : Nonempty {x // E x A} := ⟨w⟩
  let _ : Nonempty {x // E x N} := ⟨v⟩
  obtain ⟨p,hp⟩ := extendsFormula.{u}
  have e := el 2 p ![w,x] ![v,y] (by intro i; fin_cases i; exact fix; exact hb)
  apply finiteOfExtends zf ho tr oa ha
  exact (hp _ (RelN E A) ![w,x]).mp (e.mpr ((hp _ (RelN E N) ![v,y]).mpr
    (extendsOfClosed Z ho frag t.2.1 v.property y.property)))
end Finite

theorem testSystemOfLists {p : M} (ho : Omega.leastInductive E o)
    (tr : Core.transSet E N)
    (legal : Legal E (fun x => E x N) (fun x => E x P) o k φ F)
    (lists : ∀ a, E a N → FiniteLists E o N a)
    (pk : Coding E p k) (pp : Coding E p φ)
    (pres : Preserves E (fun x => E x N) o p k φ F) :
    TestSystem E N o p k φ F := by
  have on' := tr _ legal.2.1 _ legal.2.2.2.2.2.2.1.2.1
  exact ⟨ho,lists _ legal.1,lists _ legal.2.1,fun n hn => lists _ (tr _ on' _ hn),pk,pp,pres⟩

theorem sourceSystem [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) {s l p : M}
    (sup : Target E I A N s) (el : Instances E A N s) (tr : Core.transSet E A)
    (frag : Fragment E (fun x => E x N) N l)
    (legal : Legal E (fun x => E x A) (fun x => E x B) o k φ F)
    (pk : Coding E p k) (pp : Coding E p φ)
    (pres : Preserves E (fun x => E x A) o p k φ F) :
    TestSystem E A o p k φ F := by
  have oa := tr _ legal.2.1 _ legal.2.2.2.2.2.2.1.2.1
  exact testSystemOfLists ho tr legal (finiteGraphs Z ho frag sup tr el oa) pk pp pres

theorem targetSystem [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) {p : M}
    (frag : Fragment E (fun x => E x N) N k) (cl : Closed E o N)
    (legal : Legal E (fun x => E x N) (fun x => E x P) o k φ F)
    (pk : Coding E p k) (pp : Coding E p φ)
    (pres : Preserves E (fun x => E x N) o p k φ F) :
    TestSystem E N o p k φ F := by
  have on' := frag.1 _ legal.2.1 _ legal.2.2.2.2.2.2.1.2.1
  exact testSystemOfLists ho frag.1 legal (fun _ => listsOfClosed Z ho frag cl on') pk pp pres

/-- One test simultaneously describes the formula at all parent inputs
and at the specified seed in the quotient. -/
def PointTest (E : M → M → Prop) (k F a : M) (R : M → Prop) (T : Prop) :=
  ∃ X Y, graphValue E F X Y ∧ (∀ i, E i k → (E i X ↔ R i)) ∧ (E a Y ↔ T)

namespace PointTest
variable {p a b X Y : M} {R T : M → Prop} {U V : Prop}

theorem congr (h : PointTest E k F a R U) (small : ∀ i, E i k → (R i ↔ T i)) (big : U ↔ V) :
    PointTest E k F a T V := by
  obtain ⟨X,Y,w,l,r⟩ := h
  exact ⟨X,Y,w,fun i hi => (l _ hi).trans (small i hi),r.trans big⟩

theorem top (D : TestSystem E N o p k φ F) (ha : E a φ) :
    PointTest E k F a (fun _ => True) True :=
  ⟨k,φ,D.laws.2.2.1,fun _ hi => iff_true_intro hi,iff_true_intro ha⟩

theorem neg (D : TestSystem E N o p k φ F) (ha : E a φ)
    (h : PointTest E k F a R U) : PointTest E k F a (fun i => ¬ R i) (¬ U) := by
  obtain ⟨X,Y,v,l,r⟩ := h
  obtain ⟨A,B,w,c,d⟩ := (D.laws.2.2.2.2.2.2 X Y v).1
  exact ⟨A,B,w,fun i hi => (c i).trans ((and_iff_right hi).trans (not_congr (l i hi))),
    (d a).trans ((and_iff_right ha).trans (not_congr r))⟩

theorem conj (D : TestSystem E N o p k φ F)
    (h : PointTest E k F a R U) (j : PointTest E k F a T V) :
    PointTest E k F a (fun i => R i ∧ T i) (U ∧ V) := by
  obtain ⟨X,Y,v,l,r⟩ := h
  obtain ⟨A,B,w,c,d⟩ := j
  obtain ⟨H,J,e,s,t⟩ := (D.laws.2.2.2.2.2.2 X Y v).2.1 A B w
  exact ⟨H,J,e,fun i hi => (s i).trans (and_congr (l i hi) (c i hi)),
    (t a).trans (and_congr r d)⟩

theorem imp (D : TestSystem E N o p k φ F) (ha : E a φ)
    (h : PointTest E k F a R U) (j : PointTest E k F a T V) :
    PointTest E k F a (fun i => R i → T i) (U → V) :=
  ((h.conj D (j.neg D ha)).neg D ha).congr (fun _ _ => by tauto) (by tauto)

variable [Nonempty M]

theorem read (Z : SetTheory.models E Core.ZFC) (D : TestSystem E N o p k φ F)
    (ha : E a φ) (h : PointTest E k F a R U) (v : graphValue E F X Y)
    (l : ∀ i, E i k → (E i X ↔ R i)) : U ↔ E a Y := by
  obtain ⟨A,B,w,c,d⟩ := h
  exact d.symm.trans ((D.successIff Z ha w c).symm.trans (D.successIff Z ha v l))

theorem atomic (Z : modelsZF E) (D : TestSystem E N o p k φ F)
    (tests : Tests E N P o p k φ F W)
    {i j g x y w z : M} (hn : E n o) (hi : E i n) (hj : E j n)
    (tw : Tuple E p φ n w z) (va : graphValue E w i a) (vb : graphValue E w j b)
    (nx : Name E W f a x) (ny : Name E W g b y)
    (R : M → M → Prop) (kind : R = Eq ∨ R = E)
    (T : M → Prop)
    (test : ∀ t c l r, Tuple E p k n t c → graphValue E t i l → graphValue E t j r →
      (T c ↔ ∃ u v, graphValue E f l u ∧ graphValue E g r v ∧ R u v)) :
    PointTest E k F z T (R x y) := by
  obtain ⟨X,Y,v,rule,h⟩ := tests.atomicCoordinates Z D.omega D.listsK D.listsSupport
    (D.indices _ hn) hn hi hj tw va vb nx ny R kind
  refine ⟨X,Y,v,?_,h.symm⟩
  intro c hc
  obtain ⟨t,tc⟩ := tupleSurjective Z D.omega D.small hn (fun e => e i hi) hc
  obtain ⟨l,vl⟩ := (tc.1.1.1.1 i).mp hi
  obtain ⟨r,vr⟩ := (tc.1.1.1.1 j).mp hj
  exact (rule _ _ _ _ tc vl vr).trans (test _ _ _ _ tc vl vr).symm

theorem existential (Z : SetTheory.models E Core.ZFC) (D : TestSystem E N o p k φ F)
    (tr : Core.transSet E P) (col : InternalIteration.Collapse E P k φ F W)
    {S : M} (cover : ∀ x, E x S ↔ ∃ f b, Name E W f b x)
    (ha : E a φ) (R : M → M → Prop) (T : M → Prop)
    (sep : ∃ X, E X N ∧ ∀ i, E i X ↔ E i k ∧ ∃ y, E y P ∧ R i y)
    (choose : ∃ g, E g P ∧ graphOn E g k ∧ ∀ i, E i k →
      (∃ y, E y P ∧ R i y) → ∀ y, graphValue E g i y → R i y)
    (ih : ∀ g b x c, Name E W g b x → Pair E p a b c →
      ∃ Q, PointTest E k F c Q (T x) ∧
        ∀ i j z, E i k → E j k → Pair E p i j z →
          (Q z ↔ ∃ y, graphValue E g j y ∧ R i y)) :
    PointTest E k F a (fun i => ∃ y, E y P ∧ R i y) (∃ x, E x S ∧ T x) := by
  obtain ⟨X,hX,eq⟩ := sep
  obtain ⟨d,dom,tab⟩ := D.laws.1
  obtain ⟨Y,v⟩ := (tab.1.1 X).mp ((dom X).mpr ⟨hX,fun i h => ((eq i).mp h).1⟩)
  have l (i) (hi : E i k) := (eq i).trans (and_iff_right hi)
  refine ⟨X,Y,v,l,(D.existsName Z tr col cover ha v l ?_ ?_).symm⟩
  · obtain ⟨g,hg,gg,t⟩ := choose
    exact ⟨g,hg,gg,fun i hi m => t i hi ((l i hi).mp m)⟩
  · intro g b x nx
    have hb := ((nameFacts (fun q h => Z q (.inr h)) col).2 _ _ _ nx).2.2
    obtain ⟨c,pc⟩ := (D.large.2.1 _ _ ha hb).exists
    obtain ⟨Q,⟨A,B,w,r,s⟩,rule⟩ := ih g b x c nx pc
    refine ⟨A,B,w,fun i j z hi hj pz =>
      (r _ (D.small.2.2.2.1 _ _ _ hi hj pz)).trans (rule i j z hi hj pz),?_⟩
    constructor
    · exact fun t => ⟨c,pc,s.mpr t⟩
    · rintro ⟨z,pz,m⟩
      exact s.mp ((D.large.2.1 _ _ ha hb).unique pz pc ▸ m)
end PointTest

section CodeInduction
variable [Nonempty M] {p : Programs}

/-- Internal well-founded induction on formula depth. The invariant may
quantify over stacks, tests and assignments, with parameters from V. -/
theorem depthInduction (ctx : Context I p) (Good : M → Prop)
    (defn : D E (fun s : Unit → M => Good (s ())))
    (step : ∀ c : Num E o, (∀ x : Num E o, E (depth I x).val (depth I c).val → Good x.val) →
      Good c.val) (c : Num E o) : Good c.val := by
  let test := fun x y => Core.satisfies E (p (.test .depth))
    ![o,I.ops.zero.val,I.ops.zero.val,x,y]
  have td {α : Type} (x y : α) : D E (fun s => test (s x) (s y)) := by
    refine ⟨Fin 5,inferInstance,p (.test .depth),
      ![.inr o,.inr I.ops.zero.val,.inr I.ops.zero.val,.inl x,.inl y],?_⟩
    intro s
    unfold test
    apply iff_of_eq
    congr 1
    funext j
    fin_cases j <;> rfl
  have law (x : Num E o) (y : M) : test x.val y ↔ y = (depth I x).val :=
    ctx.R _ I.ops.zero I.ops.zero x y
  let Bad := fun y => ∃ x, E x o ∧ test x y ∧ ¬ Good x
  have db : D E (fun s : Unit → M => Bad (s ())) := by
    unfold Bad
    exact ((memC E none o).and ((td none (some ())).and
      (defn.sub (fun _ => .inl none)).neg)).ex
  by_contra no
  obtain ⟨d,_,⟨x,hx,h,fail⟩,least⟩ := minimal ctx.H o Bad db
    ⟨_,(depth I c).property,_,c.property,(law c _).mpr rfl,no⟩
  obtain rfl := (law ⟨x,hx⟩ d).mp h
  apply fail
  apply step ⟨x,hx⟩
  intro y hy
  exact Classical.byContradiction fun bad =>
    least _ hy (depth I y).property ⟨_,y.property,(law y _).mpr rfl,bad⟩

theorem codeInduction (ctx : Context I p) (Good : M → Prop)
    (defn : D E (fun s : Unit → M => Good (s ())))
    (baseCase : ∀ c : Num E o,
      (∀ x y, I.ops.mkNode (I.ops.num 3) x y ≠ c) →
      (∀ x y, I.ops.mkNode (I.ops.num 4) x y ≠ c) → Good c.val)
    (imp : ∀ x y, Good x.val → Good y.val → Good (I.ops.mkNode (I.ops.num 3) x y).val)
    (all : ∀ x y, Good x.val → Good (I.ops.mkNode (I.ops.num 4) x y).val) :
    ∀ c : Num E o, Good c.val := by
  apply depthInduction ctx Good defn
  intro c ih
  by_cases h : ∃ x y, I.ops.mkNode (I.ops.num 3) x y = c
  · obtain ⟨x,y,rfl⟩ := h
    rw [(node3 ctx x y).1] at ih
    have both (i j : Num E o) :
        E i.val (I.ops.succ (I.ops.max i j)).val ∧ E j.val (I.ops.succ (I.ops.max i j)).val := by
      by_cases lt : E i.val j.val
      · rw [(ctx.Lw.maximum i j).1 lt]
        exact ⟨(ctx.Lw.next _ _).mpr (.inl lt),(base ctx).self _⟩
      rw [(ctx.Lw.maximum i j).2 lt]
      exact ⟨(base ctx).self _,((base ctx).ltS _ _).mpr (leCases ctx lt)⟩
    have t := both (depth I x) (depth I y)
    exact imp x y (ih x t.1) (ih y t.2)
  by_cases j : ∃ x y, I.ops.mkNode (I.ops.num 4) x y = c
  · obtain ⟨x,y,rfl⟩ := j
    rw [(node4 ctx x y).1] at ih
    exact all x y (ih x ((base ctx).self _))
  exact baseCase c (fun x y e => h ⟨x,y,e⟩) (fun x y e => j ⟨x,y,e⟩)
end CodeInduction

namespace Stack
open Core.Omega
variable {p : M} {S d m a b z w h r t u v x y i j g l : M} {pr : Programs}

def Eval (E : M → M → Prop) (L r t c i : M) :=
  AtRow E r t i (Holds E L c)

theorem atRowIff {R : M → M → Prop} (gr : graphOn E r k) (gt : graphOn E t k)
    (vs : graphValue E r i u) (vh : graphValue E t i v) :
    AtRow E r t i R ↔ R u v := by
  constructor
  · rintro ⟨s,h,hs,hh,q⟩
    rwa [unique gr vs hs,unique gt vh hh]
  · exact fun q => ⟨_,_,vs,vh,q⟩

theorem Table.get (gr : Table E P k m r) (hi : E i k) :
    ∃ u, graphValue E r i u ∧ Into E u m P := by
  obtain ⟨s,vs⟩ := (gr.1.1.1 i).mp hi
  exact ⟨_,vs,gr.2 _ _ vs⟩

variable [Nonempty M]

theorem select (Z : SetTheory.models E Core.ZFC) (R : M → M → Prop)
    (dr : Def₂ E R) (total : ∀ i, E i k → ∃ s, R i s)
    (range : ∀ i s, E i k → R i s → Into E s m P) :
    ∃ r, Table E P k m r ∧ ∀ i s, graphValue E r i s → R i s := by
  obtain ⟨r,gr,vr⟩ := D01_09b1.Internal.selectGraph Z k R dr total
  have rule (i s) (h : graphValue E r i s) : R i s := by
    obtain ⟨a,va,ha⟩ := vr i ((gr.1.1 _).mpr ⟨_,h⟩)
    rwa [unique gr h va]
  exact ⟨r,⟨gr,fun i s h => range i s ((gr.1.1 _).mpr ⟨_,h⟩) (rule _ _ h)⟩,rule⟩

theorem reindex (Z : SetTheory.models E Core.ZFC) (pk : Coding E p k)
    (gr : Table E P k m r) :
    ∃ r', Table E P k m r' ∧ ∀ i j z s, E i k → E j k → Pair E p i j z →
      graphValue E r i s → graphValue E r' z s := by
  let R := fun z s => ∃ i j, E i k ∧ E j k ∧ Pair E p i j z ∧ graphValue E r i s
  have dr : Def₂ E R := by
    intro α z s
    unfold R Pair
    repeat' first | apply graphC | apply pairD | apply memC | apply D.and | apply D.ex
  obtain ⟨r',gr',rule⟩ := select Z R dr (k := k) (P := P) (m := m) (by
    intro z hz
    obtain ⟨i,j,hi,hj,q⟩ := pk.2.2.1 z hz
    obtain ⟨s,vs,_⟩ := gr.get hi
    exact ⟨s,i,j,hi,hj,q,vs⟩) (by
    rintro z s _ ⟨i,j,_,_,_,vs⟩
    exact gr.2 _ _ vs)
  refine ⟨r',gr',?_⟩
  intro i j z s hi hj q vs
  obtain ⟨a,va,_⟩ := gr'.get (pk.2.2.2.1 _ _ _ hi hj q)
  obtain ⟨i',j',hi',hj',q',v⟩ := rule _ _ va
  obtain ⟨rfl,rfl⟩ := (pk.2.2.2.2 _ _ _ _ _ _ hi hj hi' hj' q q').1.mp rfl
  rwa [unique gr.1 vs v]

private theorem appD {α : Type} (m : M) (h y u : α) :
    D E (fun s => appended E (s h) m (s y) (s u)) := by
  unfold appended
  apply D.all
  apply iffD
  · apply D.mem
  apply ExtenderTruth.Ambient.orD
  · apply D.mem
  exact (pairD E (0 : Fin 3) 1 2).sub ![.inr m,.inl (some y),.inl none]

theorem pushTable (Z : SetTheory.models E Core.ZFC) (ctx : Context I pr)
    (pk : Coding E p k) (tr : Core.transSet E P) {n : Num E o}
    (gt : Table E P k n.val t) (gp : E g P) (gg : graphOn E g k) :
    ∃ t', Table E P k (I.ops.succ n).val t' ∧
      ∀ i j z h y h', E i k → E j k → Pair E p i j z → graphValue E t i h →
      graphValue E g j y → graphValue E t' z h' → appended E h n.val y h' := by
  let R := fun z b => ∃ i j h y, E i k ∧ E j k ∧ Pair E p i j z ∧ graphValue E t i h ∧
    graphValue E g j y ∧ appended E h n.val y b
  have dr : Def₂ E R := by
    intro α z b
    unfold R Pair
    repeat' first | apply graphC | apply pairD | apply memC | apply appD | apply D.and | apply D.ex
  obtain ⟨t',gt',rule⟩ := select Z R dr (k := k) (P := P) (m := (I.ops.succ n).val) (by
    intro z hz
    obtain ⟨i,j,hi,hj,q⟩ := pk.2.2.1 z hz
    obtain ⟨h,vh,hh⟩ := gt.get hi
    obtain ⟨y,vy⟩ := (gg.1.1 _).mp hj
    obtain ⟨b,⟨ap,_⟩,_⟩ := (((finiteSequences E ctx.H o ctx.ho P).2 _ n.property).2 h hh).2.2
      y (inside tr gp vy).2 _ (ctx.Lw.next n)
    exact ⟨b,i,j,h,y,hi,hj,q,vh,vy,ap⟩) (by
    rintro z b _ ⟨i,j,h,y,_,_,_,vh,vy,ap⟩
    exact Hull.appendSeq ctx (n := n) (gt.2 _ _ vh) (inside tr gp vy).2 ap)
  refine ⟨t',gt',?_⟩
  intro i j z h y h' hi hj q vh vy vh'
  obtain ⟨i',j',l,a,hi',hj',q',vl,va,ap⟩ := rule _ _ vh'
  obtain ⟨rfl,rfl⟩ := (pk.2.2.2.2 _ _ _ _ _ _ hi hj hi' hj' q q').1.mp rfl
  rwa [unique gt.1 vh vl,unique gg vy va]

theorem decodeLast (Z : modelsZF E) (ho : leastInductive E o) (pk : Coding E p k)
    (hd : E d o) (pos : ¬ Zero E d) (hm : E m o) (next : Next E d m)
    (tu : Tuple E p k m u z) :
    ∃ i j f, E i k ∧ E j k ∧ Pair E p i j z ∧ Tuple E p k d f i ∧
      graphValue E u d j ∧ ∀ l x, graphValue E f l x → graphValue E u l x := by
  have zk : E z k := by
    obtain ⟨_,_,_,_,fold,vz⟩ := tu
    exact fold.1.2 _ _ vz
  obtain ⟨i,j,hi,hj,q⟩ := pk.2.2.1 z zk
  obtain ⟨f,tf⟩ := tupleSurjective Z ho pk hd pos hi
  obtain ⟨g,tg,vj,keep⟩ := tupleAppend Z ho pk hd tf hj q next
  rw [tupleInjective Z ho pk hm tu tg]
  exact ⟨i,j,f,hi,hj,q,tf,vj,keep⟩

theorem keepSlot (Z : modelsZF E) (ho : leastInductive E o) (pk : Coding E p k)
    (hd : E d o) (pos : ¬ Zero E d) (hm : E m o) (next : Next E d m)
    {w' r' : M} (keep : ∀ i x, graphValue E w i x → graphValue E w' i x)
    (gr : graphOn E r k)
    (incl : ∀ i j z s s', E i k → E j k → Pair E p i j z →
      graphValue E r i s → graphValue E r' z s' →
      ∀ l x, graphValue E s l x → graphValue E s' l x)
    (slot : Slot E p k W d w r l x) : Slot E p k W m w' r' l x := by
  obtain ⟨c,f,a,hc,va,nx,law⟩ := slot
  refine ⟨c,f,a,(next c).mpr (.inl hc),keep _ _ va,nx,?_⟩
  intro u z s' b tu vs' vb
  obtain ⟨i,j,t,hi,hj,q,tt,_,lift⟩ := decodeLast Z ho pk hd pos hm next tu
  obtain ⟨s,vs⟩ := (gr.1.1 i).mp hi
  obtain ⟨b',vb'⟩ := (tt.1.1.1.1 c).mp hc
  rw [unique tu.1.1 vb (lift _ _ vb')]
  obtain ⟨y,vy,h⟩ := law _ _ _ _ tt vs vb'
  exact ⟨_,vy,incl _ _ _ _ _ hi hj q vs vs' _ _ h⟩

private theorem appendedValue (Z : modelsZF E) (ap : appended E h m y v) (i x : M) :
    graphValue E v i x ↔ graphValue E h i x ∨ i = m ∧ x = y := by
  constructor
  · rintro ⟨a,ha,q⟩
    exact ((ap a).mp ha).imp (fun u => ⟨a,u,q⟩)
      (fun w => (pairEquality E Z _ _ _ _ _ _ q w).mp rfl)
  · rintro (⟨a,ha,q⟩ | ⟨rfl,rfl⟩)
    · exact ⟨a,(ap a).mpr (.inl ha),q⟩
    obtain ⟨a,q⟩ := (pairExists E Z i x).exists
    exact ⟨a,(ap a).mpr (.inr q),q⟩

theorem extendAligned (Z : SetTheory.models E Core.ZFC) (ctx : Context I pr)
    (D : TestSystem E N o p k φ F) (T : Tests E N P o p k φ F W)
    {n : Num E o} (al : Aligned E o P S p k φ W d w z l n.val r t u v)
    (nx : Name E W g b x) (xs : E x S) (pair : Pair E p z b a)
    {v' : M} (app : appended E v n.val x v') :
    ∃ d' w' r' t', Aligned E o P S p k φ W d' w' a l (I.ops.succ n).val r' t' u v' ∧
      ∀ i j c s h y, E i k → E j k → Pair E p i j c → graphValue E r i s →
        graphValue E t i h → graphValue E g j y →
        graphValue E r' c s ∧ ∃ h', graphValue E t' c h' ∧ appended E h n.val y h' := by
  obtain ⟨hd,tw,gr,gt,gu,gv,fr,ft⟩ := al
  have pos : ¬ Zero E d := by
    obtain ⟨_,_,i,ni,_⟩ := tw
    exact fun h => h i ((ni i).mpr (.inr rfl))
  obtain ⟨gp,gg,hb⟩ := (nameFacts ctx.H T.quotient).2 _ _ _ nx
  obtain ⟨m,hm,next⟩ := ctx.ho.1.2 d hd
  obtain ⟨w',tw',vb,keep⟩ := tupleAppend ctx.H ctx.ho D.large hd tw hb pair next
  obtain ⟨r',gr',vr⟩ := reindex Z D.small gr
  obtain ⟨t',gt',vt⟩ := pushTable Z ctx D.small T.frag.1 gt gp gg
  refine ⟨m,w',r',t',⟨hm,tw',gr',gt',gu,Hull.appendSeq ctx (n := n) gv xs app,?_,?_⟩,?_⟩
  · intro i hi y vy
    refine keepSlot ctx.H ctx.ho D.small hd pos hm next keep gr.1 ?_ (fr _ hi _ vy)
    intro i j c s s' hi hj pc vs vs'
    rw [unique gr'.1 vs' (vr _ _ _ _ hi hj pc vs)]
    exact fun _ _ e => e
  · intro i hi y vy
    rcases (appendedValue ctx.H app i y).mp vy with old|⟨rfl,rfl⟩
    · have hn := (gv.1.1.1 i).mpr ⟨_,old⟩
      refine keepSlot ctx.H ctx.ho D.small hd pos hm next keep gt.1 ?_ (ft _ hn _ old)
      intro j l c h h' hj hl pc vh vh' e b ve
      obtain ⟨y,vy⟩ := (gg.1.1 _).mp hl
      exact (appendedValue ctx.H (vt _ _ _ _ _ _ hj hl pc vh vy vh') _ _).mpr (.inl ve)
    · refine ⟨d,g,b,(next _).mpr (.inr rfl),vb,nx,?_⟩
      intro s c h' j ts vh' vj
      obtain ⟨i,j',f,hi,hj,q,_,vj',_⟩ := decodeLast ctx.H ctx.ho D.small hd pos hm next ts
      rw [unique ts.1.1 vj vj']
      obtain ⟨h,vh,_⟩ := gt.get hi
      obtain ⟨y,vy⟩ := (gg.1.1 _).mp hj
      exact ⟨y,vy,(appendedValue ctx.H (vt _ _ _ _ _ _ hi hj q vh vy vh') _ _).mpr
        (.inr ⟨rfl,rfl⟩)⟩
  · intro i j c s h y hi hj pc vs vh vy
    obtain ⟨h',vh',_⟩ := gt'.get (D.small.2.2.2.1 _ _ _ hi hj pc)
    exact ⟨vr _ _ _ _ hi hj pc vs,_,vh',vt _ _ _ _ _ _ hi hj pc vh vy vh'⟩

variable {L U : M}

def ForCode (I : Machine E o) (P S p k φ F W L U : M) (c : Num E o) :=
  ∀ (n : Num E o) d w z l r t u v, setIncl E (width I c).val l →
    Aligned E o P S p k φ W d w z l n.val r t u v →
    PointTest E k F z (Eval E L r t c.val) (Holds E U c.val u v)

section Formulas
variable {α : Type}
private theorem fnForm (i j : α) : D E (fun s => graphOn E (s i) (s j)) :=
  ⟨Bool,inferInstance,Core.functionGraph true false,fun b => .inl (if b then i else j),
    fun _ => (graphFormulas E _ true false true).2.2.1⟩

private theorem intoForm (i j : α) : D E (fun s => Into E (s i) (s j) P) := by
  unfold Into
  repeat' first | apply fnForm | apply graphD | apply memC | apply D.and | apply D.imp | apply D.all

private theorem tableForm (r m : α) : D E (fun s => Table E P k (s m) (s r)) := by
  unfold Table
  repeat' first | apply fnD | apply graphD | apply intoForm | apply D.and | apply D.imp | apply D.all

private theorem followsForm (d w r m u : α) :
    D E (fun s => Follows E p k W (s d) (s w) (s r) (s m) (s u)) := by
  unfold Follows Slot Name
  repeat' first | apply tupleDef | apply graphD | apply graphC | apply pairD | apply D.mem | apply D.all | apply D.ex | apply D.and | apply D.imp

private theorem alignedForm (d w z l m r t u v : α) :
    D E (fun s => Aligned E o P S p k φ W (s d) (s w) (s z) (s l) (s m) (s r) (s t) (s u) (s v)) := by
  have tb {β : Type} (i : β) : D E (fun s => Table E P k o (s i)) :=
    (tableForm (E := E) (P := P) (k := k) true false).sub (fun b => if b then .inl i else .inr o)
  have fr {β : Type} (i : β) : D E (fun s => Into E (s i) o S) :=
    (intoForm (E := E) (P := S) true false).sub (fun b => if b then .inl i else .inr o)
  unfold Aligned
  repeat' first | apply tb | apply fr | apply tupleDef | apply intoForm | apply tableForm | apply followsForm | apply memC | apply D.and

private theorem pointForm (z r t c u v : α) :
    D E (fun s => PointTest E k F (s z) (Eval E L (s r) (s t) (s c)) (Holds E U (s c) (s u) (s v))) := by
  unfold PointTest Eval AtRow Holds Key
  repeat' first | apply graphC | apply graphD | apply pairD | apply memC | apply D.mem | apply iffD | apply D.all | apply D.imp | apply D.and | apply D.ex

private def Raw (I : Machine E o) (pr : Programs) (P S p k φ F W L U c : M) :=
  ∀ m d w z l r t u v a, E m o →
    Core.satisfies E (pr (.test .width)) ![o,I.ops.zero.val,I.ops.zero.val,c,a] →
    setIncl E a l → Aligned E o P S p k φ W d w z l m r t u v →
    PointTest E k F z (Eval E L r t c) (Holds E U c u v)

private theorem rawForm (I : Machine E o) (pr : Programs) (P S p k φ F W L U : M) :
    D E (fun s : Unit → M => Raw I pr P S p k φ F W L U (s ())) := by
  have wd {β : Type} (i j : β) : D E (fun s => Core.satisfies E (pr (.test .width))
      ![o,I.ops.zero.val,I.ops.zero.val,s i,s j]) := by
    refine ⟨Fin 5,inferInstance,pr (.test .width),
      ![.inr o,.inr I.ops.zero.val,.inr I.ops.zero.val,.inl i,.inl j],?_⟩
    intro s
    apply iff_of_eq
    congr 1
    funext j
    fin_cases j <;> rfl
  unfold Raw setIncl
  repeat' first | apply alignedForm | apply pointForm | apply wd | apply memC | apply D.mem | apply D.all | apply D.imp

private theorem rawIff (ctx : Context I pr) (c : Num E o) :
    Raw I pr P S p k φ F W L U c.val ↔ ForCode I P S p k φ F W L U c := by
  have rule := ctx.R (.test .width) I.ops.zero I.ops.zero c
  constructor
  · intro h n d w z l r t u v
    exact h n.val d w z l r t u v _ n.property ((rule _).mpr rfl)
  · intro h m d w z l r t u v a hm ha
    rw [(rule a).mp ha]
    exact h ⟨m,hm⟩ d w z l r t u v
end Formulas

omit [Nonempty M] in
theorem seedMem (al : Aligned E o P S p k φ W d w z l m r t u v) : E z φ := by
  obtain ⟨_,⟨_,_,_,_,fc,h⟩,_⟩ := al
  exact fc.1.2 _ _ h

variable {c e n : Num E o}
local notation "node" t:max x:max y:max => I.ops.mkNode (I.ops.num t) x y

omit [Nonempty M] in
theorem falseTest (D : TestSystem E N o p k φ F)
    (al : Aligned E o P S p k φ W d w z l m r t u v)
    {c : M} (src : ∀ s h, Into E s o P → Into E h m P → ¬ Holds E L c s h)
    (dst : ¬ Holds E U c u v) :
    PointTest E k F z (Eval E L r t c) (Holds E U c u v) := by
  have hz := seedMem al
  refine ((PointTest.top D hz).neg D hz).congr ?_ (iff_of_false (fun h => h trivial) dst)
  rintro i _
  refine iff_of_false (fun h => h trivial) ?_
  rintro ⟨s,h,vs,vh,yes⟩
  exact src _ _ (al.2.2.1.2 _ _ vs) (al.2.2.2.1.2 _ _ vh) yes

theorem invalid (ctx : Context I pr) (D : TestSystem E N o p k φ F)
    (hl : Graph I false P a P L) (hu : Graph I false S b S U)
    (al : Aligned E o P S p k φ W d w z l n.val r t u v)
    (no : ¬ I.accepts false n c) :
    PointTest E k F z (Eval E L r t c.val) (Holds E U c.val u v) :=
  falseTest D al (fun _ _ _ h q => no (Hull.validOf ctx hl h q))
    (fun q => no (Hull.validOf ctx hu al.2.2.2.2.2.1 q))

theorem implication (ctx : Context I pr) (D : TestSystem E N o p k φ F)
    (hl : Graph I false P a P L) (hu : Graph I false S b S U)
    (ic : ForCode I P S p k φ F W L U c) (ie : ForCode I P S p k φ F W L U e) :
    ForCode I P S p k φ F W L U (node 3 c e) := by
  intro n d w z l r t u v sub al
  by_cases hc : I.accepts false n (node 3 c e)
  · rw [(node3 ctx c e).2.1] at sub
    have tr := (omegaOrder E ctx.H o ctx.ho).1
    have x := ic n d w z l r t u v (fun i hi => sub i
      ((maxMono ctx _ (width I e)).1 ⟨i,tr _ (width I c).property _ hi⟩ hi)) al
    have y := ie n d w z l r t u v (fun i hi => sub i
      ((maxMono ctx (width I c) _).2 ⟨i,tr _ (width I e).property _ hi⟩ hi)) al
    have hz := seedMem al
    obtain ⟨_,_,gr,gt,gu,gv,_⟩ := al
    refine (x.imp D hz y).congr ?_ ?_
    · intro i hi
      obtain ⟨s,vs,gs⟩ := gr.get hi
      obtain ⟨h,vh,gh⟩ := gt.get hi
      unfold Eval
      rw [atRowIff gr.1 gt.1 vs vh,atRowIff gr.1 gt.1 vs vh,atRowIff gr.1 gt.1 vs vh,
        holdsStep ctx hl hc gs gh,nodeBranch ctx]
      simp [Branch,ctx.Lw.inject.eq_iff]
    · rw [holdsStep ctx hu hc gu gv,nodeBranch ctx]
      simp [Branch,ctx.Lw.inject.eq_iff]
  exact invalid ctx D hl hu al hc

theorem counterIff (Z : modelsZF E) (ap : appended E h m y v) :
    Counter E L x m s h y ↔ ¬ Holds E L x s v := by
  constructor
  · rintro ⟨w,q,bad⟩
    have eq : v = w := (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl))) v w
      (fun i => (ap i).trans (q i).symm)
    rwa [eq]
  exact fun no => ⟨_,ap,no⟩

theorem allIff (ctx : Context I pr) (hl : Graph I false P a P L)
    (hc : I.accepts false n (node 4 c e)) (gs : Into E u o P) (gh : Into E h n.val P) :
    (¬ ∃ y, E y P ∧ Counter E L c.val n.val u h y) ↔ Holds E L (node 4 c e).val u h := by
  rw [Hull.nodeAll ctx hl hc gs gh]
  constructor
  · intro no y hy
    obtain ⟨h',⟨ap,_⟩,_⟩ := (((finiteSequences E ctx.H o ctx.ho P).2 _ n.property).2 h gh).2.2
      y hy _ (ctx.Lw.next n)
    exact ⟨_,ap,Classical.byContradiction fun bad => no ⟨_,hy,_,ap,bad⟩⟩
  · rintro yes ⟨y,hy,bad⟩
    obtain ⟨h',ap,ok⟩ := yes y hy
    exact (counterIff ctx.H ap).mp bad ok

theorem universal (Z : SetTheory.models E Core.ZFC) (ctx : Context I pr)
    (D : TestSystem E N o p k φ F) (T : Tests E N P o p k φ F W)
    (cover : ∀ x, E x S ↔ ∃ f b, Name E W f b x)
    (hl : Graph I false P a P L) (hu : Graph I false S b S U)
    (choice : CounterChoice I P S p k φ W L)
    (ic : ForCode I P S p k φ F W L U c) (e : Num E o) :
    ForCode I P S p k φ F W L U (node 4 c e) := by
  intro n d w z l r t u v sub al
  by_cases hc : I.accepts false n (node 4 c e)
  · rw [(node4 ctx c e).2.1] at sub
    have hz := seedMem al
    obtain ⟨⟨X,xp,eq⟩,choose⟩ := choice c n d w z l r t u v sub al
    have xn := (T.shared X (fun i hi => ((eq i).mp hi).1)).mpr xp
    have gr := al.2.2.1
    have gt := al.2.2.2.1
    have test : PointTest E k F z (fun i => ∃ y, E y P ∧ BadRow E L c.val n.val r t i y)
        (∃ x, E x S ∧ Counter E U c.val n.val u v x) := by
      apply PointTest.existential Z D T.frag.1 T.quotient cover hz _ _ ⟨X,xn,eq⟩ choose
      intro g b x a nx pair
      have xs := (cover x).mpr ⟨_,_,nx⟩
      obtain ⟨v',⟨ap,_⟩,_⟩ := (((finiteSequences E ctx.H o ctx.ho S).2 _ n.property).2 v
        al.2.2.2.2.2.1).2.2 x xs _ (ctx.Lw.next n)
      obtain ⟨d',w',r',t',al',law⟩ := extendAligned Z ctx D T al nx xs pair ap
      have ih := ic (I.ops.succ n) d' w' a l r' t' u v' sub al'
      refine ⟨fun i => ¬ Eval E L r' t' c.val i,
        (ih.neg D (seedMem al')).congr (fun _ _ => Iff.rfl) (counterIff ctx.H ap).symm,?_⟩
      intro i j q hi hj pq
      obtain ⟨s,vs,_⟩ := gr.get hi
      obtain ⟨h,vh,_⟩ := gt.get hi
      have gg := ((nameFacts ctx.H T.quotient).2 _ _ _ nx).2.1
      obtain ⟨y,vy⟩ := (gg.1.1 _).mp hj
      obtain ⟨vs',h',vh',aph⟩ := law _ _ _ _ _ _ hi hj pq vs vh vy
      unfold Eval
      dsimp only
      rw [atRowIff al'.2.2.1.1 al'.2.2.2.1.1 vs' vh',← counterIff ctx.H aph]
      constructor
      · exact fun bad => ⟨y,vy,(atRowIff gr.1 gt.1 vs vh).mpr bad⟩
      · rintro ⟨y',vy',bad⟩
        rw [unique gg vy vy']
        exact (atRowIff gr.1 gt.1 vs vh).mp bad
    refine (test.neg D hz).congr ?_ (allIff ctx hu hc al.2.2.2.2.1 al.2.2.2.2.2.1)
    intro i hi
    obtain ⟨s,vs,gs⟩ := gr.get hi
    obtain ⟨h,vh,gh⟩ := gt.get hi
    unfold BadRow Eval
    simp only [atRowIff gr.1 gt.1 vs vh]
    exact allIff ctx hl hc gs gh
  exact invalid ctx D hl hu al hc

section Atomic
variable {α β tag : Num E o} {s : M}

/-- A read of a variable in a pair of assignments is unique. The two
kinds of variables have disjoint tags even in a nonstandard model. -/
private theorem readUnique (ctx : Context I pr) (gs : graphOn E s o) (gh : graphOn E h m)
    (rx : readVar I s h α x) (ry : readVar I s h α y) : x = y := by
  obtain ⟨i,⟨rfl,vx⟩|⟨rfl,vx⟩⟩ := rx
  · obtain ⟨j,⟨q,vy⟩|⟨q,_⟩⟩ := ry
    · have eq := congrArg I.ops.right q
      rw [ctx.Lw.snd,ctx.Lw.snd] at eq
      subst j
      exact unique gs vx vy
    have bad := congrArg I.ops.left q
    rw [ctx.Lw.fst,ctx.Lw.fst] at bad
    exact ((base ctx).nz _ bad).elim
  obtain ⟨j,⟨q,_⟩|⟨q,vy⟩⟩ := ry
  · have bad := congrArg I.ops.left q
    rw [ctx.Lw.fst,ctx.Lw.fst] at bad
    exact ((base ctx).nz _ bad.symm).elim
  have hh := congrArg I.ops.left q
  rw [ctx.Lw.fst,ctx.Lw.fst] at hh
  obtain rfl := (base ctx).inj hh
  exact unique gh vx vy

local notation "vw" α:max => I.ops.variableStep Test.width I.ops.zero I.ops.zero α

/-- Use a read in any stack of the given height to locate a variable.
Its free index is bounded by its width, or its bound index is in the stack. -/
private theorem readSlot (ctx : Context I pr)
    (al : Aligned E o P S p k φ W d w z l n.val r t u v)
    (sub : ∀ i : Num E o, E i.val (vw α).val → E i.val l)
    (gh : graphOn E h n.val) (read : readVar I s h α x) :
    ∃ i f a y, E i d ∧ graphValue E w i a ∧ Name E W f a y ∧ readVar I u v α y ∧
      ∀ q j s' h' b, Tuple E p k d q j → graphValue E r j s' → graphValue E t j h' →
        graphValue E q i b → ∃ y', graphValue E f b y' ∧ readVar I s' h' α y' := by
  obtain ⟨_,_,_,_,gu,gv,fr,ft⟩ := al
  obtain ⟨i,⟨rfl,_⟩|⟨rfl,vi⟩⟩ := read
  · have eq : vw (I.ops.pair I.ops.zero i) = I.ops.succ i := by
      simp only [Ops.variableStep,ctx.Lw.fst,ctx.Lw.snd,(ctx.Lw.select _ _ _ _).1 rfl]
    rw [eq] at sub
    obtain ⟨y,vy⟩ := (gu.1.1.1 _).mp i.property
    obtain ⟨j,f,a,hj,va,ny,law⟩ := fr _ (sub i ((base ctx).self i)) _ vy
    refine ⟨j,f,a,y,hj,va,ny,⟨i,.inl ⟨rfl,vy⟩⟩,?_⟩
    intro q l s' h' b tq vs _ vb
    obtain ⟨y',vf,ry⟩ := law _ _ _ _ tq vs vb
    exact ⟨y',vf,⟨i,.inl ⟨rfl,ry⟩⟩⟩
  have hi := (gh.1.1 _).mpr ⟨_,vi⟩
  obtain ⟨y,vy⟩ := (gv.1.1.1 _).mp hi
  obtain ⟨j,f,a,hj,va,ny,law⟩ := ft _ hi _ vy
  refine ⟨j,f,a,y,hj,va,ny,⟨i,.inr ⟨rfl,vy⟩⟩,?_⟩
  intro q l s' h' b tq _ vh vb
  obtain ⟨y',vf,ry⟩ := law _ _ _ _ tq vh vb
  exact ⟨y',vf,⟨i,.inr ⟨rfl,ry⟩⟩⟩

private theorem holdsAtom (ctx : Context I pr) (ma : Membership E P a)
    (hl : Graph I false P a P L) (hc : I.accepts false n (I.ops.mkNode tag α β))
    (gs : Into E s o P) (gh : Into E h n.val P)
    (rx : readVar I s h α x) (ry : readVar I s h β y)
    (R : M → M → Prop)
    (kind : tag = I.ops.num 0 ∧ R = Eq ∨ tag = I.ops.num 1 ∧ R = E) :
    Holds E L (I.ops.mkNode tag α β).val s h ↔ R x y := by
  have ra (v) : readVar I s h α v ↔ v = x :=
    ⟨fun q => readUnique ctx gs.1 gh.1 q rx,fun eq => eq.symm ▸ rx⟩
  have rb (v) : readVar I s h β v ↔ v = y :=
    ⟨fun q => readUnique ctx gs.1 gh.1 q ry,fun eq => eq.symm ▸ ry⟩
  rw [holdsStep ctx hl hc gs gh,nodeBranch ctx]
  rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [Branch,ctx.Lw.inject.eq_iff,ra,rb]
  have hx := Hull.readIn (n := n) gs gh rx
  have hy := Hull.readIn (n := n) gs gh ry
  simp [Branch,ctx.Lw.inject.eq_iff,ra,rb,ma.2,hx,hy]

private theorem atomicNode (ctx : Context I pr)
    (D : TestSystem E N o p k φ F) (T : Tests E N P o p k φ F W)
    (ma : Membership E P a) (mb : Membership E S b)
    (hl : Graph I false P a P L) (hu : Graph I false S b S U)
    (hc : I.accepts false n (I.ops.mkNode tag α β))
    (sub : setIncl E (width I (I.ops.mkNode tag α β)).val l)
    (al : Aligned E o P S p k φ W d w z l n.val r t u v)
    (gh : graphOn E h n.val) (rx : readVar I s h α x) (ry : readVar I s h β y)
    (R : M → M → Prop) (kind : tag = I.ops.num 0 ∧ R = Eq ∨ tag = I.ops.num 1 ∧ R = E) :
    PointTest E k F z (Eval E L r t (I.ops.mkNode tag α β).val)
      (Holds E U (I.ops.mkNode tag α β).val u v) := by
  have wd : width I (I.ops.mkNode tag α β) = I.ops.max (vw α) (vw β) := by
    rcases kind with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (node0 ctx α β).2.1
    exact (node1 ctx α β).2.1
  rw [wd] at sub
  have mx := maxMono ctx (vw α) (vw β)
  obtain ⟨i,f,a₀,x₀,hi,va,nx,r₀,law₀⟩ :=
    readSlot ctx al (fun j hj => sub _ (mx.1 j hj)) gh rx
  obtain ⟨j,g,b₀,y₀,hj,vb,ny,r₁,law₁⟩ :=
    readSlot ctx al (fun i hi => sub _ (mx.2 i hi)) gh ry
  obtain ⟨hd,tw,gr,gt,gu,gv,_⟩ := al
  rw [holdsAtom ctx mb hu hc gu gv r₀ r₁ R kind]
  refine PointTest.atomic ctx.H D T hd hi hj tw va vb nx ny R
    (kind.imp And.right And.right) _ ?_
  intro q c l₀ l₁ tq v₀ v₁
  have ck : E c k := by
    obtain ⟨_,_,_,_,fold,vc⟩ := tq
    exact fold.1.2 _ _ vc
  obtain ⟨s',vs,gs'⟩ := gr.get ck
  obtain ⟨h',vh,gh'⟩ := gt.get ck
  obtain ⟨x',vx,rx'⟩ := law₀ _ _ _ _ _ tq vs vh v₀
  obtain ⟨y',vy,ry'⟩ := law₁ _ _ _ _ _ tq vs vh v₁
  unfold Eval
  rw [atRowIff gr.1 gt.1 vs vh,holdsAtom ctx ma hl hc gs' gh' rx' ry' R kind]
  have facts := (nameFacts ctx.H T.quotient).2
  refine ⟨fun h => ⟨_,_,vx,vy,h⟩,?_⟩
  rintro ⟨x'',y'',vx',vy',rel⟩
  rwa [unique (facts _ _ _ nx).2.1 vx vx',unique (facts _ _ _ ny).2.1 vy vy']

/-- In the pure membership language a unary node is rejected. -/
private theorem noUnary (ctx : Context I pr) (hc : I.accepts false n (node 2 α β)) : False := by
  have bad := hc.2.2.resolve_left (by decide)
  change I.compute .usesUnary I.ops.zero I.ops.zero (node 2 α β) = I.ops.zero at bad
  rw [computeNode ctx] at bad
  simp only [Ops.branch,Machine.Laws.zero_num I.ops,
    Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag ctx] at bad
  simp [ctx.Lw.inject.eq_iff] at bad

/-- A possible evaluation step gives the tag and the two variable
positions in the atomic case. If there is no such step the two graphs
both reject the input, which also handles the code for falsity. -/
theorem baseCase (ctx : Context I pr)
    (D : TestSystem E N o p k φ F) (T : Tests E N P o p k φ F W)
    (ma : Membership E P a) (mb : Membership E S b)
    (hl : Graph I false P a P L) (hu : Graph I false S b S U)
    (c : Num E o) (ni : ∀ x y, node 3 x y ≠ c) (na : ∀ x y, node 4 x y ≠ c) :
    ForCode I P S p k φ F W L U c := by
  intro n d w z l r t u v sub al
  by_cases hc : I.accepts false n c
  · by_cases can : ∃ M' a' L' s h, graphOn E h n.val ∧ Core.Truth.Step I M' a' M' L' n c s h
    · obtain ⟨M',a',L',s,h,gh,tag,α,β,rfl,br⟩ := can
      rcases br with ⟨x,y,rx,ry,⟨rfl,_⟩|⟨rfl,_⟩⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
      · exact atomicNode ctx D T ma mb hl hu hc sub al gh rx ry Eq (.inl ⟨rfl,rfl⟩)
      · exact atomicNode ctx D T ma mb hl hu hc sub al gh rx ry E (.inr ⟨rfl,rfl⟩)
      · exact (noUnary ctx hc).elim
      · exact (ni _ _ rfl).elim
      · exact (na _ _ rfl).elim
    refine falseTest D al ?_ ?_
    · intro s h gs gh yes
      exact can ⟨_,_,_,_,_,gh.1,(holdsStep ctx hl hc gs gh).mp yes⟩
    · intro yes
      exact can ⟨_,_,_,_,_,al.2.2.2.2.2.1.1,
        (holdsStep ctx hu hc al.2.2.2.2.1 al.2.2.2.2.2.1).mp yes⟩
  exact invalid ctx D hl hu al hc
end Atomic

/-- Internal induction, simultaneously for all free assignments, stack
heights, and alignments with representatives at the seed tuple. -/
theorem forAllCodes (Z : SetTheory.models E Core.ZFC) (ctx : Context I pr)
    (D : TestSystem E N o p k φ F) (T : Tests E N P o p k φ F W)
    (cover : ∀ x, E x S ↔ ∃ f b, Name E W f b x)
    (ma : Membership E P a) (mb : Membership E S b)
    (hl : Graph I false P a P L) (hu : Graph I false S b S U)
    (choice : CounterChoice I P S p k φ W L) (c : Num E o) :
    ForCode I P S p k φ F W L U c := by
  apply (rawIff ctx c).mp
  refine codeInduction ctx _ (rawForm I pr P S p k φ F W L U) ?_ ?_ ?_ c
  · intro x ni na
    exact (rawIff ctx x).mpr (baseCase ctx D T ma mb hl hu x ni na)
  · intro x y ix iy
    exact (rawIff ctx (node 3 x y)).mpr
      (implication ctx D hl hu ((rawIff ctx x).mp ix) ((rawIff ctx y).mp iy))
  · intro x y ix
    exact (rawIff ctx (node 4 x y)).mpr
      (universal Z ctx D T cover hl hu choice ((rawIff ctx x).mp ix) y)

open private Core.Truth.emptySeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02

/-- Select an assignment in V for every decoded input. Uniqueness of
decoding makes all selected rows read the specified representatives. -/
private theorem initialTable (Z : SetTheory.models E Core.ZFC) (ctx : Context I pr)
    (tr : Core.transSet E P) (ma : Membership E P a)
    (pk : Coding E p k) (hd : E d o) (pos : ¬ Zero E d)
    {fs : M} (gf : Into E fs d P) (func : ∀ i f, graphValue E fs i f → graphOn E f k) :
    ∃ r, Table E P k o r ∧ ∀ i s, graphValue E r i s →
      ∃ q, Tuple E p k d q i ∧ Reads E d fs q s := by
  let R := fun i s => Into E s o P ∧ ∃ q, Tuple E p k d q i ∧ Reads E d fs q s
  have dr : Def₂ E R := by
    intro α i s
    have tuple {β : Type} (x y : β) : D E (fun v => Tuple E p k d (v x) (v y)) :=
      (tupleDef (E := E) (p := p) (a := k) (0 : Fin 3) 1 2).sub ![.inr d,.inl x,.inl y]
    unfold R Into Reads
    repeat' first | apply tuple | apply fnD | apply graphC | apply graphD | apply memC |
      apply D.and | apply D.imp | apply D.ex | apply D.all
  have total (i) (hi : E i k) : ∃ s, R i s := by
    obtain ⟨q,tq⟩ := tupleSurjective ctx.H ctx.ho pk hd pos hi
    obtain ⟨s,gs,rs⟩ := readsExist Z ctx tr ma hd gf func tq.1
    exact ⟨s,gs,q,tq,rs⟩
  obtain ⟨r,gr,val⟩ := select Z R dr total (fun _ _ _ h => h.1)
  exact ⟨r,gr,fun i s v => (val i s v).2⟩

private theorem emptyTable (Z : SetTheory.models E Core.ZFC) (ctx : Context I pr) (P k : M) :
    ∃ t, Table E P k I.ops.zero.val t ∧ ∀ i, E i k → graphValue E t i I.ops.zero.val := by
  let R := fun (_ h : M) => h = I.ops.zero.val
  have dr : Def₂ E R := by
    intro α _ h
    exact (ExtenderTruth.Ambient.eqD E true false).sub
      (fun b => if b then .inl h else .inr I.ops.zero.val)
  obtain ⟨t,gt,val⟩ := select Z R dr (P := P) (k := k) (m := I.ops.zero.val)
    (fun _ _ => ⟨_,rfl⟩) (by
      rintro _ _ _ rfl
      exact Core.Truth.emptySeq ctx P)
  refine ⟨t,gt,?_⟩
  intro i hi
  obtain ⟨h,vh,_⟩ := gt.get hi
  exact (val i h vh : h = I.ops.zero.val) ▸ vh

private theorem initialFollows (ctx : Context I pr) (pk : Coding E p k)
    {fs : M} (hd : E d o) (gf : Into E fs d P)
    (gu : Into E u o S) (names : TupleNames E W d fs w u)
    (rows : ∀ i s, graphValue E r i s → ∃ q, Tuple E p k d q i ∧ Reads E d fs q s) :
    Follows E p k W d w r d u := by
  intro i hi x vx
  obtain ⟨f,a,y,vf,va,vy,ny⟩ := names i hi
  rw [unique gu.1 vx vy]
  refine ⟨i,f,a,hi,va,ny,?_⟩
  intro q j s l tq vs vl
  obtain ⟨q',tq',read⟩ := rows _ _ vs
  rw [tupleInjective ctx.H ctx.ho pk hd tq' tq] at read
  obtain ⟨f',l',y',vf',vl',val,vy'⟩ := read i hi
  rw [unique gf.1 vf' vf,unique tq.1.1 vl' vl] at val
  exact ⟨y',val,vy'⟩

/-- Łoś's truth test for every accepted internal code. Arity is the
successor of the width so the seed tuple also exists for sentences. -/
theorem codedLos (Z : SetTheory.models E Core.ZFC) (ctx : Context I pr)
    (D : TestSystem E N o p k φ F) (T : Tests E N P o p k φ F W)
    (cover : ∀ x, E x S ↔ ∃ f b, Name E W f b x)
    (choice : ∀ a L, Membership E P a → Graph I false P a P L → CounterChoice I P S p k φ W L) :
    CodedLos I pr P k φ F W S p := by
  intro a b ma mb c _ d fs w u z X Y gf tw gu names test vy
  obtain ⟨L,hl⟩ := (graphExists ctx false P a P).exists
  obtain ⟨U,hu⟩ := (graphExists ctx false S b S).exists
  have hd := (arity I c).property
  have func := names.functions ctx.H T.quotient gf
  obtain ⟨r,gr,rows⟩ := initialTable Z ctx T.frag.1 ma D.small hd (arityPositive ctx c) gf func
  obtain ⟨t,gt,emp⟩ := emptyTable Z ctx P k
  have al : Aligned E o P S p k φ W (arity I c).val w z (arity I c).val I.ops.zero.val
      r t u I.ops.zero.val :=
    ⟨hd,tw,gr,gt,gu,Core.Truth.emptySeq ctx S,initialFollows ctx D.small hd gf gu names rows,
      fun i hi => (ctx.Lw.empty i hi).elim⟩
  have sub : setIncl E (width I c).val (arity I c).val :=
    fun i hi => (ctx.Lw.next _ _).mpr (.inl hi)
  have point := forAllCodes Z ctx D T cover ma mb hl hu (choice _ _ ma hl) c
    I.ops.zero _ _ _ _ _ _ _ _ sub al
  rw [trueSpec ctx mb.1 hu]
  refine point.read Z D (seedMem al) vy ?_
  intro i hi
  obtain ⟨s,vs,gs⟩ := gr.get hi
  obtain ⟨q,tq,read⟩ := rows i s vs
  unfold Eval
  rw [atRowIff gr.1 gt.1 vs (emp i hi),test.2 q i s tq gs read,trueSpec ctx ma.1 hl]
end Stack

/-- The coded matrix choices supply the quantified step of Łoś's theorem
in each ultrapower. The transfer premise identifies the two truth sets
before applying the extenders. -/
theorem truth_conditional
    (matrix : InternalMatrixChoice.Expected.choice.{u})
    (transfer : Expected.transfer.{u}) : Expected.truth.{u} := by
  intro V _ e Z o ho tree rows treeOK diagram I pr laws rep inst
    v H T q₀ t D reduction i j P σ hi next history
    b k r g β A C U J γ B Y Z' O d Q G X M N P' s π
    act ra rb rq hn hp hs hπ l φ F images step sup par frag parent legal op
    agree share complete W S L K col ran constants lower copy names atom
  have ctx : Context I pr := ⟨fun q h => Z q (.inr h),ho,laws,rep⟩
  obtain ⟨q,_,qk,_⟩ := step.legal.2.2.2.2.2.2.2
  obtain ⟨p₀,h₀,c₀⟩ := parentCoding ctx.H ho reduction.diagram hi act rb qk step.legal.2.2.2.2.1
  have ep := par.2.2.1
  obtain ⟨p₁,vp⟩ := (ep.1.1.1.1 p₀).mp h₀
  have h₁ := ep.1.2 _ _ vp
  have c₁ := moveCoding ctx.H step.parent.1 par.1 ep (inst _ _ _ ep) vp images.2.1 c₀
  obtain ⟨srcChoice,dstChoice⟩ := matrix e Z o ho tree rows treeOK diagram I pr laws rep inst
    v H T q₀ t D reduction i j P σ hi next history
    b k r g β A C U J γ B Y Z' O d Q G X M N P' s π
    act ra rb rq hn hp hs hπ l φ F images step sup par frag parent legal op
    agree share complete W S L K col ran constants lower copy names atom p₀ p₁ h₀ h₁ vp c₀ c₁
  have sets := transfer e Z o ho tree rows treeOK diagram I pr laws rep inst
    v H T q₀ t D reduction i j P σ hi next history
    b k r g β A C U J γ B Y Z' O d Q G X M N P' s π
    act ra rb rq hn hp hs hπ l φ F images step sup par frag parent legal op
    agree share complete W S L K col ran constants lower copy names atom p₀ p₁ h₀ h₁ vp c₀ c₁
  refine assembleCoded Z ctx inst ⟨p₁,h₁,c₁⟩ images step sup par frag parent
    legal agree share col ran.1 constants lower copy names ?_ ?_ sets
  · intro a ha ak ar law
    have system := sourceSystem Z ho sup (inst _ _ _ sup.2.2.1) step.supplier.1 frag
      step.legal ak ar law
    exact Stack.codedLos Z ctx system
      ⟨step.parent,step.legal.2.2.2.2.2.1,⟨p₀,h₀,c₀⟩,ak,ar,law,step.quotient⟩
      step.range.2 (srcChoice a ha ak ar law)
  · intro a ha al ap law
    have system := targetSystem Z ho frag sup.2.1 legal al ap law
    exact Stack.codedLos Z ctx system
      ⟨parent,legal.2.2.2.2.2.1,⟨p₁,h₁,c₁⟩,al,ap,law,col⟩ ran.2 (dstChoice a ha al ap law)
end PC2D1.FND06.InternalCopyTruth

universe v8_closure_0470f5e712949d94_u0
theorem _root_.«PC2D1».«FND06».«InternalCopyTruth».«truth» : _root_.«PC2D1».«FND06».«InternalCopyTruth».«Expected».«truth».{v8_closure_0470f5e712949d94_u0} :=
  @_root_.«PC2D1».«FND06».«InternalCopyTruth».«truth_conditional».{v8_closure_0470f5e712949d94_u0} (@_root_.«PC2D1».«FND06».«InternalMatrixChoice».«choice».{v8_closure_0470f5e712949d94_u0}) (@_root_.«PC2D1».«FND06».«InternalTruthTransfer».«transfer».{v8_closure_0470f5e712949d94_u0})
