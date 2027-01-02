import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalMatrixChoice
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCriticalSchemes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalCriticalSchemes
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Codes
universe u
namespace PC2D1.FND06.InternalMatrixChoice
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

variable {z u d t a p x y : M}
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

private theorem extend [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    {h n m v : M} (hn : E n o) (step : Next E n m) (seq : Into E h n a) (hv : E v a) :
    ∃ g, Into E g m a ∧ graphValue E g n v ∧
      ∀ i x, graphValue E h i x → graphValue E g i x := by
  obtain ⟨g,⟨app,tab⟩,_⟩ := ((finiteSequences E Z o ho a).2 n hn).2 h seq |>.2.2 v hv m step
  obtain ⟨w,hw⟩ := (pairExists E Z n v).exists
  refine ⟨g,tab,⟨w,(app w).mpr (.inr hw),hw⟩,?_⟩
  rintro i x ⟨r,hr,pair⟩
  exact ⟨r,(app r).mpr (.inl hr),pair⟩


variable [Nonempty M]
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

omit [Nonempty M] in
private theorem chooseAt [Nonempty {x // E x P}] (frag : Fragment E (fun x => E x P) P k)
    (R : {x // E x P} → {x // E x P} → Prop) (dr : Def₂ (RelN E P) R)
    (total : ∀ i : {x // E x P}, E i.val k → ∃ y, R i y) :
    ∃ g, E g P ∧ graphOn E g k ∧ ∀ i : {x // E x P}, E i.val k → ∃ y : {x // E x P}, graphValue E g i.val y.val ∧ R i y := by
  obtain ⟨tr,_,_,hk,ins,_⟩ := frag
  let a : {x // E x P} := ⟨k,hk⟩
  let _ : Nonempty {x // E x P} := ⟨a⟩
  obtain ⟨n,q,v,eq⟩ := Reflection.D.binary (R := R) (dr true false)
  obtain ⟨g,gg,val⟩ := (ins n q v).2 (by
    intro i hi
    obtain ⟨y,hy⟩ := total i hi
    exact ⟨y,(eq _ _).mpr hy⟩)
  refine ⟨g.val,g.property,(Absolute.graphIff (down tr) g a).mp gg,fun i hi => ?_⟩
  obtain ⟨y,vy,hy⟩ := val i hi
  exact ⟨y,(valueAbs tr g i y).mp vy,(eq _ _).mp hy⟩

private theorem pull (frag : Fragment E (fun x => E x P) P k)
    (hp : E p P) (pk : Coding E p k) (hf : E f P) (gf : graphOn E f k) (left : Bool) :
    ∃ g, E g P ∧ graphOn E g k ∧ ∀ z, E z k →
      ∃ x y v, E x k ∧ E y k ∧ Pair E p x y z ∧
        graphValue E f (if left then x else y) v ∧ graphValue E g z v := by
  let T := {x // E x P}
  let r := RelN E P
  have tr := frag.1
  obtain ⟨hk,_⟩ := frag.2.2.2
  let a : T := ⟨k,hk⟩
  let : Nonempty T := ⟨a⟩
  let b : T := ⟨p,hp⟩
  let c : T := ⟨f,hf⟩
  let R := fun z v => ∃ x y, r x a ∧ r y a ∧ Pair r b x y z ∧
    graphValue r c (if left then x else y) v
  have dr : Def₂ r R := by
    intro α i j
    have pair {β : Type} (x y z : β) : D r (fun s => Pair r b (s x) (s y) (s z)) :=
      joinD r b x y z
    cases left <;> simp only [R,Bool.false_eq_true,ite_false,ite_true]
    all_goals repeat' first | apply pair | apply graphC | apply memC | apply D.and | apply D.ex
  obtain ⟨g,hg,gg,val⟩ := chooseAt frag R dr (by
    intro z hz
    obtain ⟨x,y,hx,hy,q⟩ := pk.2.2.1 _ hz
    let i : T := ⟨x,tr _ hk _ hx⟩
    let j : T := ⟨y,tr _ hk _ hy⟩
    have small : E (if left then i else j).val k := by split <;> assumption
    obtain ⟨v,hv⟩ := (gf.1.1 _).mp small
    exact ⟨⟨v,(inside tr hf hv).2⟩,i,j,hx,hy,(codeAbs tr b i j z).mpr q,
      (valueAbs tr c _ _).mpr hv⟩)
  refine ⟨g,hg,gg,fun z hz => ?_⟩
  let l : T := ⟨z,tr _ hk _ hz⟩
  obtain ⟨v,hv,x,y,hx,hy,q,w⟩ := val l hz
  refine ⟨x.val,y.val,v.val,hx,hy,(codeAbs tr b x y l).mp q,?_,hv⟩
  simpa only [apply_ite Subtype.val] using (valueAbs tr c _ _).mp w

/-- Pull a representative back along coordinate j of a tuple code. The induction
uses internal minimality. For each code it suffices to produce one decoding,
since Slot works for every decoding. -/
private theorem column (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (frag : Fragment E (fun x => E x P) P k) {q j : M}
    (hp : E p P) (pk : Coding E p k) (qk : Coding E q k)
    (hf : E f P) (gf : graphOn E f k) (hd : E d o) (hj : E j d) :
    ∃ g, E g P ∧ graphOn E g k ∧ ∀ z, E z k →
      ∃ t x v, Tuple E q k d t z ∧ graphValue E t j x ∧
        graphValue E f x v ∧ graphValue E g z v := by
  let Good := fun n => ∃ g, E g P ∧ graphOn E g k ∧ ∀ z, E z k →
    ∃ t x v, Tuple E q k n t z ∧ graphValue E t j x ∧ graphValue E f x v ∧ graphValue E g z v
  let Bad := fun n => E j n ∧ ¬ Good n
  have db : D E (fun s : Unit → M => Bad (s ())) := by
    have jm {α : Type} (i : α) : D E (fun s => E j (s i)) :=
      (D.mem E true false).sub (fun b => if b then .inr j else .inl i)
    have read {α : Type} (i l : α) : D E (fun s => graphValue E (s i) j (s l)) :=
      (graphD E (0 : Fin 3) 1 2).sub ![.inl i,.inr j,.inl l]
    unfold Bad Good
    repeat' first | apply jm | apply read | apply tupleDef | apply fnD | apply graphD |
      apply graphC | apply memC | apply D.and | apply D.ex | apply D.all | apply D.neg | apply D.imp
  by_contra no
  obtain ⟨m,hm,⟨jm,fail⟩,least⟩ := minimal Z o Bad db ⟨d,hd,hj,no⟩
  have ord := omegaOrder E Z o ho
  obtain ⟨i,hi,step⟩ := (ord.2 _ hm).2.2.1.resolve_left (fun emp => emp _ jm)
  apply fail
  by_cases emp : Zero E i
  · obtain rfl := ((step j).mp jm).resolve_left (emp j)
    refine ⟨f,hf,gf,fun z hz => ?_⟩
    obtain ⟨t,gt,c,l,nl,fc,vz⟩ := tupleSurjective Z ho qk hm (fun h => h _ jm) hz
    obtain ⟨_,_,_,_,ax⟩ := axes Z ho
    obtain rfl := ax.pred j l m hm step nl
    obtain ⟨x,y,vx,vy,h,_⟩ := fc.2 _ jm
    have eq := (h emp).symm.trans (unique fc.1.1 vy vz)
    subst x
    obtain ⟨v,vv⟩ := (gf.1.1 _).mp hz
    exact ⟨t,z,v,⟨gt,c,j,step,fc,vz⟩,vx,vv,vv⟩
  rcases (step j).mp jm with ji|rfl
  · have prev : Good i := Classical.byContradiction fun h =>
      least i ((step i).mpr (.inr rfl)) hi ⟨ji,h⟩
    obtain ⟨h,hh,gh,rule⟩ := prev
    obtain ⟨g,hg,gg,val⟩ := pull frag hp pk hh gh true
    refine ⟨g,hg,gg,fun z hz => ?_⟩
    obtain ⟨x,y,v,hx,hy,qxy,vh,vg⟩ := val z hz
    obtain ⟨t,w,u,tu,vw,vu,hu⟩ := rule x hx
    obtain ⟨b,tb,_,keep⟩ := tupleAppend Z ho qk hi tu hy
      (codingAgreement Z pk qk _ _ _ hx hy qxy) step
    exact ⟨b,w,u,tb,keep _ _ vw,vu,unique gh vh hu ▸ vg⟩
  · obtain ⟨g,hg,gg,val⟩ := pull frag hp pk hf gf false
    refine ⟨g,hg,gg,fun z hz => ?_⟩
    obtain ⟨x,y,v,hx,hy,qxy,vf,vg⟩ := val z hz
    obtain ⟨t,tu⟩ := tupleSurjective Z ho qk hi emp hx
    obtain ⟨b,tb,vy,_⟩ := tupleAppend Z ho qk hi tu hy
      (codingAgreement Z pk qk _ _ _ hx hy qxy) step
    exact ⟨b,y,v,tb,vy,vf,vg⟩

open Core.Omega InternalCopyTruth.Stack InternalCriticalSchemes
open InternalCriticalSchemes.Joint
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

private def RowAt (E : M → M → Prop) (s ξ r : M) :=
  ∀ i f, graphValue E s i f → ∀ y, graphValue E r i y → graphValue E f ξ y

private def Family (E : M → M → Prop) (k B i s : M) (r : Part E k → M) :=
  ∀ x, finiteSeq E B i (r x) ∧ RowAt E s x.val (r x)

variable {q w r l m S s h b : M} {I : Machine E o} {pr : Programs}

private theorem pick (Z : SetTheory.models E Core.ZFC) (m : M) (R : M → M → Prop)
    (dr : Def₂ E R) (total : ∀ i, E i m → ∃ y, R i y) :
    ∃ g, graphOn E g m ∧ ∀ i y, graphValue E g i y → R i y := by
  obtain ⟨g,gg,w⟩ := D01_09b1.Internal.selectGraph Z m R dr total
  refine ⟨g,gg,fun i y v => ?_⟩
  obtain ⟨x,vx,hx⟩ := w i ((gg.1.1 _).mpr ⟨_,v⟩)
  rwa [unique gg v vx]

private theorem columns (Z : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    (frag : Fragment E (fun x => E x P) P k) (hp : E p P)
    (pk : Coding E p k) (qk : Coding E q k) {G : M}
    (col : InternalIteration.Collapse E P k φ G W)
    (rep : ∀ f, E f F ↔ E f P ∧ graphOn E f k)
    (hd : E d o) (gt : InternalCopyTruth.Stack.Table E P k m r)
    (gu : Into E u m S) (follow : Follows E q k W d w r l u) :
    ∃ s, finiteSeq E F m s ∧ ∀ i f, graphValue E s i f → E i l →
      ∀ z a y, E z k → graphValue E r z a → graphValue E a i y → graphValue E f z y := by
  have H : modelsZF E := fun _ h => Z _ (.inr h)
  let R := fun i f => E f F ∧ (E i l → ∀ z a y, E z k → graphValue E r z a →
    graphValue E a i y → graphValue E f z y)
  have dr : Def₂ E R := by
    intro α i j
    unfold R
    repeat' first | apply memC | apply graphC | apply graphD | apply D.and | apply D.imp | apply D.all
  obtain ⟨s,gs,rule⟩ := pick Z m R dr (by
    intro i hi
    by_cases il : E i l
    · obtain ⟨x,vx⟩ := (gu.1.1.1 _).mp hi
      obtain ⟨j,f,a,hj,_,na,read⟩ := follow i il x vx
      obtain ⟨hf,gf,_⟩ := (nameFacts H col).2 _ _ _ na
      obtain ⟨g,hg,gg,law⟩ := column H ho frag hp pk qk hf gf hd hj
      refine ⟨g,(rep _).mpr ⟨hg,gg⟩,fun _ z a y hz va vy => ?_⟩
      obtain ⟨t,b,v,tu,vb,vf,vg⟩ := law z hz
      obtain ⟨c,vc,ac⟩ := read _ _ _ _ tu va vb
      rwa [unique (gt.2 _ _ va).1 vy ac,unique gf vc vf]
    obtain ⟨g,hg,gg,_⟩ := identityGraph frag
    exact ⟨g,(rep _).mpr ⟨hg,gg⟩,fun h => (il h).elim⟩)
  exact ⟨s,⟨gs,fun i f v => (rule i f v).1⟩,fun i f v => (rule i f v).2⟩

private theorem rows (Z : SetTheory.models E Core.ZFC) (tr : Core.transSet E P)
    (rep : ∀ f, E f F ↔ E f P ∧ graphOn E f k) (hs : finiteSeq E F m s) :
    ∃ r, Family E k P m s r := by
  suffices ∀ z : Part E k, ∃ a, finiteSeq E P m a ∧ RowAt E s z.val a by
    choose r hr using this
    exact ⟨r,hr⟩
  intro z
  let R := fun i y => ∃ f, graphValue E s i f ∧ graphValue E f z.val y
  have dr : Def₂ E R := by
    intro α i y
    have read {β : Type} (f v : β) : D E (fun a => graphValue E (a f) z.val (a v)) :=
      (graphD E (0 : Fin 3) 1 2).sub ![.inl f,.inr z.val,.inl v]
    unfold R
    repeat' first | apply graphC | apply read | apply D.ex | apply D.and
  obtain ⟨a,ga,law⟩ := pick Z m R dr (by
    intro i hi
    obtain ⟨f,vf⟩ := (hs.1.1.1 _).mp hi
    obtain ⟨y,vy⟩ := (((rep f).mp (hs.2 _ _ vf)).2.1.1 _).mp z.property
    exact ⟨y,f,vf,vy⟩)
  refine ⟨a,⟨ga,?_⟩,?_⟩
  · intro i y vy
    obtain ⟨f,vf,w⟩ := law i y vy
    exact (inside tr ((rep f).mp (hs.2 _ _ vf)).1 w).2
  intro i f vf y vy
  obtain ⟨g,vg,w⟩ := law i y vy
  rwa [unique hs.1 vf vg]

namespace Pack
open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open Core.ClassRec Codes.Grid Core.Hull FirstOrder.Language
variable {D : Machine E o} {Pgm : Programs} (T : Context D Pgm) {n : Codes.Num E o}
local notation "nm" a:max => D.ops.num a
local notation "idx" a:max i:max => D.ops.pair (nm a) i
local notation "N" => Codes.Num E o
local notation "u2" x:max => some (some (x))
local notation "v1" => some none
local notation "v0" => none
variable {α : Type}
-- Local packing and row formulas adapted from FND02 LocalEmbedding.
/- Use tags 0 and 1 for free and bound representatives. The two spare slots with tags 2 and 3 carry the scheme arguments. -/
def Packed (D : Machine E o) (s h v : M) :=
  (∀ i : Num E o, ∀ f, graphValue E s i.val f →
    graphValue E v (D.ops.pair (D.ops.num 0) i).val f) ∧
  ∀ i : Num E o, ∀ f, graphValue E h i.val f →
    graphValue E v (D.ops.pair (D.ops.num 1) i).val f

def columnF (P : Programs) (o a s i y : α) :=
  Core.ball o ((paired P (some o) (some a) v0 (some i)).imp
    (Core.univ ((Core.eval (u2 s) v1 v0).imp (Core.eq v0 (u2 y)))))

include T
lemma columnLaw (p : α → M) (w a s i y : α) (j : N) (hw : p w = o) (ha : p a = j.val) :
    Core.satisfies E (columnF Pgm w a s i y) p ↔
    ∀ u : N, p i = (D.ops.pair j u).val → ∀ f, graphValue E (p s) u.val f → f = p y := by
  have R := T.R
  unfold Machine.represents at R
  simp only [columnF,Core.ball,sat_all,sat_imp,memClause,paired,show @operation = @call from rfl,
    call_clause,sat_eval,sat_eq,Option.elim,hw,ha,subAll (E := E) (o := o),R,Machine.exec]

/-- Adapted from MathGenome LocalEmbedding, PowerProof.Translate.pack.
Only membership of k is needed to fill the unused positions. -/
private lemma pack (ac : Core.satisfies E Core.choiceAx default) (kb : E k B)
    (reps : ∀ f, E f F ↔ E f B ∧ graphOn E f k)
    (hs : finiteSeq E F o s) (hh : finiteSeq E F n.val h) :
    ∃ v, finiteSeq E B o v ∧ Packed D s h v := by
  let p : Rel 5 := columnF Pgm (u2 0) (u2 1) (u2 2) v1 v0 ⊓ columnF Pgm (u2 0) (u2 3) (u2 4) v1 v0
  let b := ![o,(nm 0).val,s,(nm 1).val,h]
  let R := fun i y => (∀ u : N, i = (idx 0 u).val → ∀ f, graphValue E s u.val f → f = y) ∧
    ∀ u : N, i = (idx 1 u).val → ∀ f, graphValue E h u.val f → f = y
  have law (i y) : instanceRel E p b i y ↔ R i y := by
    unfold instanceRel p
    rw [sat_inf]
    exact and_congr (columnLaw T _ _ _ _ _ _ (nm 0) rfl rfl)
      (columnLaw T _ _ _ _ _ _ (nm 1) rfl rfl)
  have tot (i) (_ : E i o) : ∃ y, E y B ∧ R i y := by
    by_cases q : ∃ u : N, i = (idx 0 u).val
    · obtain ⟨u,rfl⟩ := q
      obtain ⟨y,hy,uy⟩ := hs.1.1.2 _ u.property
      refine ⟨y,((reps y).mp (hs.2 _ _ hy)).1,?_,fun v e => (by decide : 0 ≠ 1) (tags T e).1 |>.elim⟩
      intro v e f hf
      rw [← (tags T e).2] at hf
      exact uy f hf
    have no (y) (u : N) (e : i = (idx 0 u).val) : ∀ f, graphValue E s u.val f → f = y :=
      (q ⟨_,e⟩).elim
    by_cases r : ∃ u : N, i = (idx 1 u).val ∧ ∃ y, graphValue E h u.val y
    · obtain ⟨u,rfl,y,hy⟩ := r
      refine ⟨y,((reps y).mp (hh.2 _ _ hy)).1,no y,?_⟩
      intro v e f hf
      rw [← (tags T e).2] at hf
      exact (hh.1.1.2 _ ((hh.1.1.1 _).mpr ⟨_,hy⟩)).unique hf hy
    exact ⟨k,kb,no k,fun u e f hf => (r ⟨u,e,f,hf⟩).elim⟩
  obtain ⟨v,gv,rule⟩ := Arithmetic.uniform T.H ac o B R p b law tot
  have hv : finiteSeq E B o v := ⟨gv,fun _ _ h => (rule _ _ h).1⟩
  have col (i y) (h : graphValue E v i y) := (rule _ _ h).2
  refine ⟨v,hv,?_,?_⟩
  · intro i f hf
    obtain ⟨y,hy⟩ := (hv.1.1.1 _).mp (idx 0 i).property
    rwa [(col _ _ hy).1 i rfl f hf]
  · intro i f hf
    obtain ⟨y,hy⟩ := (hv.1.1.1 _).mp (idx 1 i).property
    rwa [(col _ _ hy).2 i rfl f hf]

end Pack

namespace Row
open Pack Codes.Grid Core.Hull FirstOrder.Language
variable {α : Type} {D : Machine E o} {P : Programs} {e g v : M}
variable (T : Core.Truth.Context D P) {n x : Codes.Num E o}
local notation "N" => Codes.Num E o
local notation "Z" => D.ops.zero
local notation "S" => D.ops.succ
local notation "nd" a:max x:max y:max => D.ops.mkNode (D.ops.num a) x y
local notation "nm" a:max => D.ops.num a
local notation "idx" a:max i:max => D.ops.pair (nm a) i
local notation "I" => idx 2 Z
local notation "J" => idx 3 Z
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))
local notation "u5" x:max => some (u4 x)
local notation "u6" x:max => some (u5 x)
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

def rowAtForm (s ξ r : α) :=
  Core.univ (Core.univ ((Core.eval (u2 s) v1 v0).imp (Core.univ
    ((Core.eval (u3 r) v2 v0).imp (Core.eval v1 (u3 ξ) v0)))))

lemma rowAtLaw (w : α → M) (s ξ r : α) :
    Core.satisfies E (rowAtForm s ξ r) w ↔ RowAt E (w s) (w ξ) (w r) := by
  simp only [rowAtForm,sat_all,sat_imp,sat_eval,Option.elim,RowAt]
def Body (E : M → M → Prop) (l p s h n y : M) :=
  ∃ a, appended E h n y a ∧ Holds E l p s a

lemma bodyIff (H : modelsZF E) {a n y p : M} (pa : appended E h n y a) :
    Body E l p s h n y ↔ Holds E l p s a := by
  refine ⟨?_,fun t => ⟨_,pa,t⟩⟩
  rintro ⟨b,pb,w⟩
  rwa [show a = b from extSet H fun z => (pa z).trans (pb z).symm]

include T
def Keeps (E : M → M → Prop) (b i j v : M) :=
  ∀ d, d ≠ i → d ≠ j → ∀ f, graphValue E b d f → graphValue E v d f

lemma keepPack (pb : Packed D s h b) (kp : Keeps E b (I).val (J).val v) :
    Packed D s h v := by
  have lift {a : ℕ} (ha : a ≠ 2) (hb : a ≠ 3) (u : N) :=
    kp (idx a u).val (fun q => ha (tags T q).1) (fun q => hb (tags T q).1)
  exact ⟨fun i f hf => lift (by decide) (by decide) i f (pb.1 i f hf),
    fun i f hf => lift (by decide) (by decide) i f (pb.2 i f hf)⟩


omit T
/- The target stack starts with the coordinate and a proposed witness. The source uses the corresponding rows with the witness appended. -/
def Start (E : M → M → Prop) (B k o n m z u d b i j s h r t v g : M) :=
  finiteSeq E B o r ∧ finiteSeq E B m t ∧ finiteSeq E B o v ∧ finiteSeq E B d g ∧
  Keeps E b i j v ∧ ∃ ξ y a, E ξ k ∧ graphValue E g z ξ ∧ graphValue E g u y ∧
    RowAt E s ξ r ∧ finiteSeq E B n a ∧ RowAt E h ξ a ∧ appended E a n y t

def keepF (b i j v : α) :=
  Core.univ ((Core.eq v0 (some i)).not.imp ((Core.eq v0 (some j)).not.imp
    (Core.univ ((Core.eval (u2 b) v1 v0).imp (Core.eval (u2 v) v1 v0)))))

def startF (B k o n m z u d b i j s h r t v g : α) :=
  seqF B o r ⊓ (seqF B m t ⊓ (seqF B o v ⊓
    (seqF B d g ⊓ (keepF b i j v ⊓ Core.exist (Core.exist (Core.exist
      (Core.mem v2 (u3 k) ⊓ (Core.eval (u3 g) (u3 z) v2 ⊓ (Core.eval (u3 g) (u3 u) v1 ⊓
      (rowAtForm (u3 s) v2 (u3 r) ⊓ (seqF (u3 B) (u3 n) v0 ⊓
      (rowAtForm (u3 h) v2 v0 ⊓ appendForm v0 (u3 n) v1 (u3 t)))))))))))))

lemma startLaw (p : α → M) (B k o n m z u d b i j s h r t v g : α) :
    Core.satisfies E (startF B k o n m z u d b i j s h r t v g) p ↔
    Start E (p B) (p k) (p o) (p n) (p m) (p z) (p u) (p d) (p b) (p i) (p j)
      (p s) (p h) (p r) (p t) (p v) (p g) := by
  simp only [startF,keepF,sat_inf,seqLaw,sat_all,sat_imp,sat_not,sat_eq,
    sat_eval,sat_ex,memClause,rowAtLaw,appendForm,Core.Truth.sat_iff,sat_or,sat_pair,
    Option.elim,Start,Keeps,appended,ne_eq]


include T
lemma accessStart (hs : finiteSeq E F o s) (hh : finiteSeq E F n.val h)
    (pb : Packed D s h b)
    (rep : ∀ f, E f F ↔ E f B ∧ graphOn E f k)
    (law : ∀ r t v g, Track E W r t v g ↔ Start E B k o n.val (S n).val D.ops.zero.val (nm 1).val (nm 2).val b (I).val (J).val s h r t v g) : Access D W := by
  intro x
  let free := D.ops.pair Z
  let bound := fun i => D.ops.pair (S i) Z
  have ev (i : N) (f : M) (hf : E f F)
      (pr : ∀ r t v g, Track E W r t v g → graphValue E v i.val f ∧
        ∃ y ξ, graphValue E g D.ops.zero.val ξ ∧ E ξ k ∧ graphValue E f ξ y ∧ readVar D r t x y) :
      Recipe D W x (free i) (bound Z) true := by
    intro r t v g w
    obtain ⟨a,c,_⟩ := (law _ _ _ _).mp w
    obtain ⟨q,y,ξ,p,u,z,rx⟩ := pr r t v g w
    refine ⟨f,ξ,⟨i,.inl ⟨rfl,q⟩⟩,⟨Z,.inr ⟨rfl,p⟩⟩,fun d => ?_⟩
    rw [checkRead T a c rx]
    exact ⟨by rintro rfl; exact z,fun hh => (((rep f).mp hf).2.1.2 _ u).unique hh z⟩
  by_cases q : ∃ i, free i = x
  · obtain ⟨i,rfl⟩ := q
    obtain ⟨f,hf⟩ := (hs.1.1.1 _).mp i.property
    refine .inr ⟨free (idx 0 i),bound Z,.inr (ev (idx 0 i) f (hs.2 _ _ hf) ?_)⟩
    intro r t v g w
    obtain ⟨hr,_,_,_,kp,ξ,y,a,hξ,p,_,rr,_⟩ := (law _ _ _ _).mp w
    obtain ⟨z,hz⟩ := (hr.1.1.1 _).mp i.property
    exact ⟨(keepPack T pb kp).1 i _ hf,z,ξ,p,hξ,rr i.val f hf _ hz,i,.inl ⟨rfl,hz⟩⟩
  by_cases l : ∃ i : N, E i.val (S n).val ∧ bound i = x
  · obtain ⟨i,hi,rfl⟩ := l
    rcases ((base T).ltS i n).mp hi with h'|rfl
    · obtain ⟨f,hf⟩ := (hh.1.1.1 _).mp h'
      refine .inr ⟨free (idx 1 i),bound Z,.inr (ev (idx 1 i) f (hh.2 _ _ hf) ?_)⟩
      intro r t v g w
      obtain ⟨_,_,_,_,kp,ξ,y,a,hξ,p,_,_,ha,ra,ap⟩ := (law _ _ _ _).mp w
      obtain ⟨z,hz⟩ := (ha.1.1.1 _).mp h'
      exact ⟨(keepPack T pb kp).2 i _ hf,z,ξ,p,hξ,ra i.val f hf _ hz,i,
        .inr ⟨rfl,(appVal T.H ap _ _).mpr (.inl hz)⟩⟩
    refine .inr ⟨bound (nm 1),bound (nm 1),.inl ?_⟩
    intro r t v g w
    obtain ⟨hr,ht,_,_,_,ξ,y,a,_,_,p,_,_,_,ap⟩ := (law _ _ _ _).mp w
    have rd : readVar D v g (bound (nm 1)) y := ⟨_,.inr ⟨rfl,p⟩⟩
    exact ⟨y,y,rd,rd,fun _ => checkRead T hr ht ⟨_,.inr ⟨rfl,lastRead T ap⟩⟩⟩
  refine .inl fun r t v g w y rd => ?_
  exact (slotOf ((law _ _ _ _).mp w).2.1.1 rd).elim q l



variable {r t : Part E k → M} (hl : Graph D false B e B l) (eb : MembershipStructure E B e)
include hl eb
lemma translateBody (tr : Core.transSet E B) (hs : finiteSeq E F o s) (hh : finiteSeq E F n.val h)
    (pb : Packed D s h b) (rep : ∀ f, E f F ↔ E f B ∧ graphOn E f k)
    (fr : Family E k B o s r) (ft : Family E k B n.val h t) (x : N) :
    ∃ q : N, D.accepts false (nm 2) q ∧
      ∀ v g, finiteSeq E B o v → Keeps E b (I).val (J).val v → finiteSeq E B (nm 2).val g →
      ∀ ξ : Part E k, ∀ y, graphValue E g D.ops.zero.val ξ.val → graphValue E g (nm 1).val y →
        (Holds E l q.val v g ↔ Body E l x.val (r ξ) (t ξ) n.val y) := by
  let R := Start E B k o n.val (S n).val D.ops.zero.val (nm 1).val (nm 2).val b (I).val (J).val s h
  let p : Form (Option (Option (Option (Option (Fin 13))))) :=
    startF (u4 0) (u4 1) (u4 2) (u4 3) (u4 4) (u4 5) (u4 6) (u4 7) (u4 8)
      (u4 9) (u4 10) (u4 11) (u4 12) v3 v2 v1 v0
  obtain ⟨W,seq,law⟩ := buildTrack T (S n) (nm 2) B R p
    ![B,k,o,n.val,(S n).val,D.ops.zero.val,(nm 1).val,(nm 2).val,b,(I).val,(J).val,s,h]
    (by intro r t v g; unfold p; rw [startLaw]; rfl)
    (fun _ _ _ _ u => ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1⟩)
  have mdl : PairModels D B B l B l := by
    constructor
    rintro X L (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact ⟨fun _ h => h,tr,_,hl,eb⟩
  obtain ⟨q,hq,w⟩ := commonSimulation T mdl x seq (accessStart T hs hh pb rep law)
  refine ⟨q,hq,fun v g hv keep hg ξ y hξ hy => ?_⟩
  obtain ⟨a,⟨ap,ha⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ n.property).2
    _ (ft ξ).1).2.2 y (hg.2 _ _ hy) _ (T.Lw.next n)
  exact (w B l (.inl ⟨rfl,rfl⟩) (r ξ) a v g ((law ..).mpr ⟨(fr ξ).1,ha,hv,hg,keep,ξ.val,y,t ξ,ξ.property,
    hξ,hy,(fr ξ).2,(ft ξ).1,(ft ξ).2,ap⟩) ⟨(fr ξ).1,ha,hv,hg⟩).symm.trans (bodyIff T.H ap).symm

lemma guardCode :
    ∃ q : N, D.accepts false (nm 2) q ∧
      ∀ v g, finiteSeq E B o v → finiteSeq E B (nm 2).val g →
      ∀ x y a b, graphValue E g D.ops.zero.val x → graphValue E g (nm 1).val y →
        graphValue E v (I).val a → graphValue E v (J).val b →
        (Holds E l q.val v g ↔ x = a ∧ y = b) := by
  let f := ![D.ops.pair (S Z) Z,D.ops.pair (S (nm 1)) Z,D.ops.pair Z (I),D.ops.pair Z (J)]
  have ok : ∀ i, Joint.Slot D (nm 2) (f i) := by
    intro i
    fin_cases i
    · exact .inr ⟨nm 0,(T.Lw.lt_num 0 2).mpr (by decide),rfl⟩
    · exact .inr ⟨nm 1,(T.Lw.lt_num 1 2).mpr (by decide),rfl⟩
    · exact .inl ⟨I,rfl⟩
    · exact .inl ⟨J,rfl⟩
  obtain ⟨q,hq,w⟩ := sharedTemplate T (Core.eq 0 2 ⊓ Core.eq 1 3) f ok
  refine ⟨q,hq,fun v g hv hg x y a b hx hy ha hb => ?_⟩
  let args : Fin 4 → Part E B := ![⟨x,hg.2 _ _ hx⟩,⟨y,hg.2 _ _ hy⟩,⟨a,hv.2 _ _ ha⟩,⟨b,hv.2 _ _ hb⟩]
  rw [w B e l hl eb v g hv hg args (by
    intro i
    fin_cases i
    · exact ⟨Z,.inr ⟨rfl,hx⟩⟩
    · exact ⟨nm 1,.inr ⟨rfl,hy⟩⟩
    · exact ⟨I,.inl ⟨rfl,ha⟩⟩
    · exact ⟨J,.inl ⟨rfl,hb⟩⟩)]
  let _ : Nonempty (Part E B) := ⟨args 0⟩

  change Core.satisfies (edge E B) _ _ ↔ _
  simp only [sat_inf,sat_eq,Subtype.ext_iff]
  rfl

omit eb in
lemma forallLaw (hx : D.accepts false (S n) x) (hv : finiteSeq E B o v)
    (hg : finiteSeq E B n.val g) :
    Holds E l (nd 4 x Z).val v g ↔ ∀ y, E y B → ∀ a, appended E g n.val y a →
      Holds E l x.val v a := by
  rw [nodeAll T hl (allOK T hx) hv hg]
  constructor
  · intro f y hy a pa
    obtain ⟨b,pb,hb⟩ := f y hy
    rwa [show a = b from extSet T.H fun z => (pa z).trans (pb z).symm]
  intro f y hy
  obtain ⟨b,⟨pb,_⟩,_⟩ :=
    (((finiteSequences E T.H o T.ho B).2 _ n.property).2 g hg).2.2 y hy _ (T.Lw.next n)
  exact ⟨b,pb,f y hy b pb⟩

end Row
open Row

open private Core.Truth.emptySeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
open Core.Hull
section Translation
variable (T : Core.Truth.Context I pr) {L : M} {c n : Codes.Num E o}
    (hl : Graph I false B a B L) (eb : MembershipStructure E B a)
local notation "Z₀" => I.ops.zero
local notation "oneN" => I.ops.num 1
local notation "twoN" => I.ops.num 2
local notation "ix" => I.ops.pair twoN Z₀
local notation "iy" => I.ops.pair (I.ops.num 3) Z₀
include T hl eb

private theorem firstGuard :
    ∃ q, I.accepts false oneN q ∧ ∀ v g, finiteSeq E B o v → finiteSeq E B (oneN).val g →
      ∀ x y, graphValue E g (Z₀).val x → graphValue E v (ix).val y →
        (Holds E L q.val v g ↔ x = y) := by
  let f := ![I.ops.pair (I.ops.succ Z₀) Z₀,I.ops.pair Z₀ ix]
  have ok : ∀ i, Joint.Slot I oneN (f i) := by
    intro i
    fin_cases i
    · exact .inr ⟨I.ops.num 0,(T.Lw.lt_num 0 1).mpr (by decide),rfl⟩
    · exact .inl ⟨ix,rfl⟩
  obtain ⟨q,hq,law⟩ := sharedTemplate T (Core.eq 0 1) f ok
  refine ⟨q,hq,fun v g hv hg x y vx vy => ?_⟩
  let args : Fin 2 → Part E B := ![⟨x,hg.2 _ _ vx⟩,⟨y,hv.2 _ _ vy⟩]
  rw [law B a L hl eb v g hv hg args (by
    intro i
    fin_cases i
    · exact ⟨Z₀,.inr ⟨rfl,vx⟩⟩
    · exact ⟨ix,.inl ⟨rfl,vy⟩⟩)]
  let _ : Nonempty (Part E B) := ⟨args 0⟩
  change Core.satisfies (edge E B) _ _ ↔ _
  rw [sat_eq,Subtype.ext_iff]
  rfl

/-- Test the existence of a failing extension at the index in the first spare slot. -/
private theorem separateCode {q : Codes.Num E o} (hq : I.accepts false twoN q)
    (R : M → M → Prop)
    (law : ∀ v g, finiteSeq E B o v → Keeps E b (ix).val (iy).val v → finiteSeq E B (twoN).val g →
      ∀ x y, E x k → graphValue E g (Z₀).val x → graphValue E g (oneN).val y →
        (¬ Holds E L q.val v g ↔ R x y)) :
    ∃ p, I.accepts false Z₀ p ∧ ∀ v, finiteSeq E B o v → Keeps E b (ix).val (iy).val v →
      ∀ x, E x k → graphValue E v (ix).val x →
        (TrueAt E pr false B a B p.val v ↔ ∃ y, E y B ∧ R x y) := by
  obtain ⟨z,hz,guard⟩ := firstGuard T hl eb
  have aq := allOK T (n := oneN) hq
  have bot := botOK T oneN
  have neg := impOK T aq bot
  have step := impOK T hz neg
  refine ⟨_,allOK T (n := Z₀) step,fun v hv keep x hx vx => ?_⟩
  have empty := Core.Truth.emptySeq T B
  erw [trueSpec T eb.1 hl,forallLaw T hl (n := Z₀) step hv empty]
  have atX (g) (pg : appended E (Z₀).val (Z₀).val x g) :
      Holds E L (I.ops.mkNode (I.ops.num 3) z
        (I.ops.mkNode (I.ops.num 3) (I.ops.mkNode (I.ops.num 4) q Z₀) Z₀)).val v g ↔
        ∃ y, E y B ∧ R x y := by
    have hg := appendSeq T (n := Z₀) empty (hv.2 _ _ vx) pg
    erw [impLaw T hl hv hg hz neg,guard v g hv hg x x (lastRead T (n := Z₀) pg) vx,
      impLaw T hl hv hg aq bot,forallLaw T hl (n := oneN) hq hv hg]
    simp only [botFalse T hl,imp_false, true_implies]
    constructor
    · intro no
      by_contra miss
      apply no
      intro y hy t pt
      by_contra bad
      exact miss ⟨y,hy,(law v t hv keep (appendSeq T (n := oneN) hg hy pt) x y hx
        ((Joint.appVal T.H pt _ _).mpr (.inl (lastRead T (n := Z₀) pg)))
        (lastRead T (n := oneN) pt)).mp bad⟩
    rintro ⟨y,hy,ry⟩ all
    obtain ⟨t,⟨pt,ht⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ (oneN).property).2
      g hg).2.2 y hy _ (T.Lw.next oneN)
    exact (law v t hv keep ht x y hx
      ((Joint.appVal T.H pt _ _).mpr (.inl (lastRead T (n := Z₀) pg)))
      (lastRead T (n := oneN) pt)).mpr ry (all y hy t pt)
  constructor
  · intro all
    obtain ⟨g,⟨pg,_⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ (Z₀).property).2
      _ empty).2.2 x (hv.2 _ _ vx) _ (T.Lw.next Z₀)
    exact (atX g pg).mp (all x (hv.2 _ _ vx) g pg)
  intro h i hi g pg
  by_cases eq : i = x
  · subst i
    exact (atX g pg).mpr h
  have hg := appendSeq T (n := Z₀) empty hi pg
  erw [impLaw T hl hv hg hz neg]
  exact fun test => (eq ((guard v g hv hg i x (lastRead T (n := Z₀) pg) vx).mp test)).elim

/-- Guard both bound variables by the two spare slots and negate the body. -/
private theorem choiceCode {q : Codes.Num E o} (hq : I.accepts false twoN q)
    (R : M → M → Prop)
    (law : ∀ v g, finiteSeq E B o v → Keeps E b (ix).val (iy).val v → finiteSeq E B (twoN).val g →
      ∀ x y, E x k → graphValue E g (Z₀).val x → graphValue E g (oneN).val y →
        (¬ Holds E L q.val v g ↔ R x y)) :
    ∃ p, I.accepts false Z₀ p ∧ ∀ v, finiteSeq E B o v → Keeps E b (ix).val (iy).val v →
      ∀ x y, E x k → graphValue E v (ix).val x → graphValue E v (iy).val y →
        (TrueAt E pr false B a B p.val v ↔ R x y) := by
  obtain ⟨z,hz,guard⟩ := guardCode T hl eb
  have neg := impOK T hq (botOK T twoN)
  have step := impOK T hz neg
  have aq := allOK T (n := oneN) step
  refine ⟨_,allOK T (n := Z₀) aq,fun v hv keep x y hx vx vy => ?_⟩
  have empty := Core.Truth.emptySeq T B
  erw [trueSpec T eb.1 hl,forallLaw T hl (n := Z₀) aq hv empty]
  have aux (i) (hi : E i B) (g) (pg : appended E (Z₀).val (Z₀).val i g)
      (j) (hj : E j B) (t) (pt : appended E g (oneN).val j t) :
      Holds E L (I.ops.mkNode (I.ops.num 3) z (I.ops.mkNode (I.ops.num 3) q Z₀)).val v t ↔
        (i = x ∧ j = y → R x y) := by
    have hg := appendSeq T (n := Z₀) empty hi pg
    have ht := appendSeq T (n := oneN) hg hj pt
    have vi := (Joint.appVal T.H pt _ _).mpr (.inl (lastRead T (n := Z₀) pg))
    have vj := lastRead T (n := oneN) pt
    erw [impLaw T hl hv ht hz neg,guard v t hv ht i j x y vi vj vx vy,
      impLaw T hl hv ht hq (botOK T twoN)]
    simp only [botFalse T hl,imp_false]
    apply imp_congr_right
    rintro ⟨rfl,rfl⟩
    exact law v t hv keep ht _ _ hx vi vj
  constructor
  · intro all
    have xb := hv.2 _ _ vx
    have yb := hv.2 _ _ vy
    obtain ⟨g,⟨pg,hg⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ (Z₀).property).2
      _ empty).2.2 x xb _ (T.Lw.next Z₀)
    obtain ⟨t,⟨pt,_⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ (oneN).property).2
      _ hg).2.2 y yb _ (T.Lw.next oneN)
    exact (aux x xb g pg y yb t pt).mp
      ((forallLaw T hl (n := oneN) step hv hg).mp (all x xb g pg) y yb t pt) ⟨rfl,rfl⟩
  intro h i hi g pg
  apply (forallLaw T hl (n := oneN) step hv (appendSeq T (n := Z₀) empty hi pg)).mpr
  exact fun j hj t pt => (aux i hi g pg j hj t pt).mpr (fun _ => h)

omit T hl eb in
private theorem update (Z : SetTheory.models E Core.ZFC) (hb : finiteSeq E B o b)
    (i j : Codes.Num E o) (hx : E x B) (hy : E y B) (eq : i = j → x = y) :
    ∃ v, finiteSeq E B o v ∧ graphValue E v i.val x ∧ graphValue E v j.val y ∧
      (∀ n, E n o → n ≠ i.val → n ≠ j.val → ∀ z, graphValue E v n z ↔ graphValue E b n z) := by
  obtain ⟨v,⟨gv,val⟩,hv⟩ := Joint.update (fun _ h => Z _ (.inr h)) hb i.val j.val hx hy
  refine ⟨v,hv,(val _ _).mpr ⟨i.property,.inl ⟨rfl,rfl⟩⟩,?_,?_⟩
  · by_cases ji : j.val = i.val
    · exact (val _ _).mpr ⟨j.property,.inl ⟨ji,(eq (Subtype.ext ji.symm)).symm⟩⟩
    exact (val _ _).mpr ⟨j.property,.inr ⟨ji,.inl ⟨rfl,rfl⟩⟩⟩
  intro n hn ni nj z
  simp [val,InternalCriticalSchemes.change,hn,ni,nj]

private theorem applySchemes (Z : SetTheory.models E Core.ZFC)
    (tr : Core.transSet E B) (kb : E k B) (ma : Membership E B a)
    (sch : SchemesAt E I pr B k) (hb : finiteSeq E B o b)
    {q : Codes.Num E o} (hq : I.accepts false twoN q)
    (R : M → M → Prop)
    (law : ∀ v g, finiteSeq E B o v → Keeps E b (ix).val (iy).val v → finiteSeq E B (twoN).val g →
      ∀ x y, E x k → graphValue E g (Z₀).val x → graphValue E g (oneN).val y →
        (¬ Holds E L q.val v g ↔ R x y)) :
    (∃ X, E X B ∧ ∀ i, E i X ↔ E i k ∧ ∃ y, E y B ∧ R i y) ∧
    ∃ g, E g B ∧ graphOn E g k ∧ ∀ i, E i k →
      (∃ y, E y B ∧ R i y) → ∀ y, graphValue E g i y → R i y := by
  have ne : ix ≠ iy := fun h => (by decide : 2 ≠ 3)
    (tags T (i := Z₀) (j := Z₀) (congrArg Subtype.val h)).1
  have keep (v) (j : Codes.Num E o) (hj : j = ix ∨ j = iy)
      (same : ∀ n, E n o → n ≠ (ix).val → n ≠ j.val →
        ∀ z, graphValue E v n z ↔ graphValue E b n z) :
      Keeps E b (ix).val (iy).val v := by
    intro n ni nj f vf
    exact (same n ((hb.1.1.1 _).mpr ⟨_,vf⟩) ni (hj.elim (fun h => h.symm ▸ ni)
      (fun h => h.symm ▸ nj)) f).mpr vf
  constructor
  · obtain ⟨p,hp,spec⟩ := separateCode T hl eb hq R law
    obtain ⟨X,hX,test⟩ := (sch a ma p hp b hb ix ix).1 rfl
    refine ⟨X,hX,fun i => (test i).trans (and_congr_right fun hi => ?_)⟩
    constructor
    · rintro ⟨v,hv,vi,_,same,ok⟩
      exact (spec v hv (keep v ix (.inl rfl) same) i hi vi).mp ok
    intro bad
    have ib := tr _ kb _ hi
    obtain ⟨v,hv,vi,wi,same⟩ := update Z hb ix ix ib ib (fun _ => rfl)
    exact ⟨v,hv,vi,wi,same,(spec v hv (keep v ix (.inl rfl) same) i hi vi).mpr bad⟩
  obtain ⟨p,hp,spec⟩ := choiceCode T hl eb hq R law
  obtain ⟨g,hg,gg,test⟩ := (sch a ma p hp b hb ix iy).2 ne
  refine ⟨g,hg,gg,?_⟩
  rintro i hi ⟨x,hx,bad⟩ y vy
  obtain ⟨v,hv,vi,vx,same⟩ := update Z hb ix iy (tr _ kb _ hi) hx (fun h => (ne h).elim)
  have ok := (spec v hv (keep v iy (.inr rfl) same) i x hi vi vx).mpr bad
  obtain ⟨u,hu,ui,uy,rest,w⟩ := test i hi ⟨x,hx,v,hv,vi,vx,same,ok⟩ y vy
  exact (spec u hu (keep u iy (.inr rfl) rest) i y hi ui uy).mp w
end Translation

/-- The translated body uses a normalized free assignment. Agreement up to
width suffices by compareAt, including when the original code is rejected. -/
private theorem matrix (Z : SetTheory.models E Core.ZFC) (T : Core.Truth.Context I pr)
    (frag : Fragment E (fun x => E x B) B k)
    (sch : SchemesAt E I pr B k) (hp : E p B)
    (pk : Coding E p k) (qk : Coding E q k) {G L : M}
    (col : InternalIteration.Collapse E B k φ G W)
    (ma : Membership E B a) (hl : Graph I false B a B L) :
    CounterChoice I B S q k φ W L := by
  intro c n d w z l r t u v sub aligned
  obtain ⟨hd,_,gr,gt,gu,gv,fu,fv⟩ := aligned
  obtain ⟨kb,_⟩ := frag.2.2.2
  have tr := frag.1
  have eb : MembershipStructure E B a :=
    ⟨ma.1,fun x y hx hy => (ma.2 x y).trans (by simp [hx,hy])⟩
  obtain ⟨_,form,env,eq⟩ := Reflection.one (P := fun f => graphOn E f k) (fnD E () k)
  obtain ⟨F,hF⟩ := (exactSubset E T.H form env B).exists
  have rep (f) : E f F ↔ E f B ∧ graphOn E f k :=
    (hF f).trans (and_congr_right fun _ => eq f)
  obtain ⟨s,hs,free⟩ := columns Z T.ho frag hp pk qk col rep hd gr gu fu
  obtain ⟨h,hh,bound⟩ := columns Z T.ho frag hp pk qk col rep hd gt gv fv
  obtain ⟨r',fr⟩ := rows Z tr rep hs
  have entry (i : Part E k) : ∃ b, graphValue E t i.val b := (gt.1.1.1 _).mp i.property
  choose t' vt using entry
  have ft : Family E k B n.val h t' := by
    intro i
    exact ⟨gt.2 _ _ (vt i),fun j f vf y vy =>
      bound j f vf ((hh.1.1.1 _).mpr ⟨_,vf⟩) _ _ y i.property (vt i) vy⟩
  obtain ⟨b,hb,pb⟩ := Pack.pack T (n := n) (Z _ (.inl rfl)) kb rep hs hh
  obtain ⟨q',hq,body⟩ := translateBody T (n := n) hl eb tr hs hh pb rep fr ft c
  apply applySchemes T hl eb Z tr kb ma sch hb hq (BadRow E L c.val n.val r t)
  intro v g hv keep hg x y hx vx vy
  let i : Part E k := ⟨x,hx⟩
  obtain ⟨s₀,vs⟩ := (gr.1.1.1 x).mp hx
  have hs₀ := gr.2 _ _ vs
  have ag : Agree I c (r' i) s₀ := by
    intro j hj _ a
    obtain ⟨f,vf⟩ := (hs.1.1.1 _).mp j.property
    have gf := ((rep f).mp (hs.2 _ _ vf)).2
    have val := free _ _ vf (sub _ hj) x s₀
    constructor
    · intro va
      obtain ⟨z,vz⟩ := (hs₀.1.1.1 _).mp j.property
      rwa [unique gf ((fr i).2 _ _ vf _ va) (val z hx vs vz)]
    intro va
    obtain ⟨z,vz⟩ := ((fr i).1.1.1.1 _).mp j.property
    rwa [unique gf (val a hx vs va) ((fr i).2 _ _ vf _ vz)]
  obtain ⟨u',⟨app,_⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ n.property).2
    _ (ft i).1).2.2 y (hg.2 _ _ vy) _ (T.Lw.next n)
  have comp := compareAt T (F := fun _ => True) (G := fun _ => True) hl hl
    (fr i).1 hs₀ ag (fun _ _ => ⟨trivial,trivial⟩)
  rw [body v g hv keep hg i y vx vy,bodyIff T.H app,comp u']
  constructor
  · intro bad
    exact ⟨s₀,t' i,vs,vt i,u',app,bad⟩
  rintro ⟨s₁,t₁,v₁,w₁,u₁,app₁,bad⟩
  have es : s₁ = s₀ := unique gr.1 v₁ vs
  have et : t₁ = t' i := unique gt.1 w₁ (vt i)
  subst s₁ t₁
  exact fun ok => bad ((bodyIff T.H app₁).mp ((bodyIff T.H app).mpr ok))

theorem choice_conditional : InternalCriticalSchemes.Expected.schemes.{u} → Expected.choice.{u} := by
  intro schemes V ne e Z o ho tree rows treeOk diag I pr laws repr inst
    v H T q₀ t D red i j P σ hi next hist b k r g β A C U J γ B Y Z' O d Q G X M N P' s π
    act ri rb rj ni nb si sb l φ F images step sup par frag parent legal op agree share existsP
    W S L K col ran constants lower copy names atom p₀ p₁ h₀ h₁ _ pk pl
  obtain ⟨left,right⟩ := schemes e Z o ho tree rows treeOk diag I pr laws repr inst
    v H T q₀ t D red i j P σ hi next hist b k r g β A C U J γ B Y Z' O d Q G X M N P' s π
    act ri rb rj ni nb si sb l φ F images step sup par frag parent legal op agree share existsP
    W S L K col ran constants lower copy names atom
  have ctx : Core.Truth.Context I pr := ⟨fun p h => Z p (.inr h),ho,laws,repr⟩
  exact ⟨fun q _ qk _ _ _ _ ma hl => matrix Z ctx step.parent left h₀ pk qk step.quotient ma hl,
    fun h _ hl _ _ _ _ ma hr => matrix Z ctx parent right h₁ pl hl col ma hr⟩

theorem choice : Expected.choice.{u} :=
  choice_conditional.{u} InternalCriticalSchemes.schemes.{u}

end PC2D1.FND06.InternalMatrixChoice
