import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCopyInaccessible
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Codes
universe u
namespace PC2D1.FND06.InternalCopyInaccessible
open InternalDescentCopy InternalIteration InternalCuts InternalDescentDiagram Reflection ExtenderTruth.Codes
open private minimal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
variable {M : Type u} {E : M → M → Prop}

private theorem unique {f d a x y : M} (h : graphOn E f d)
    (p : graphValue E f a x) (q : graphValue E f a y) : x = y :=
  (h.1.2 a ((h.1.1 a).mpr ⟨x,p⟩)).unique p q

variable {N S o r p k X : M}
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

private theorem maxAbs (x y z : {t // E t N}) :
    PreExtender.Maximum (RelN E N) x y z ↔ PreExtender.Maximum E x.val y.val z.val := by
  simp only [PreExtender.Maximum,Subtype.ext_iff,RelN]

private theorem maxInside (x y : {t // E t N}) (z : M)
    (h : PreExtender.Maximum E x.val y.val z) : E z N := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact x.property
  · exact y.property

private theorem beforeAbs (x y b c : {t // E t N}) :
    PreExtender.PairBefore (RelN E N) x y b c ↔
      PreExtender.PairBefore E x.val y.val b.val c.val := by
  unfold PreExtender.PairBefore
  simp only [maxAbs,Subtype.ext_iff,RelN]
  constructor
  · rintro ⟨s,t,h⟩
    exact ⟨s.val,t.val,h⟩
  · rintro ⟨s,t,hs,ht,h⟩
    exact ⟨⟨s,maxInside x y _ hs⟩,⟨t,maxInside b c _ ht⟩,hs,ht,h⟩

theorem inaccessibleLimit [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) {A r : M} (tr : Core.transSet E A) (cl : Closed E o A)
    (hr : E r A) (inac : Inaccessible E (fun x => E x A) o r) :
    ∀ i, E i r → ∃ j, E j r ∧ E i j := by
  intro i hi
  have defn : Def₂ E (fun _ y => y = i) := by
    intro α _ y
    exact (ExtenderTruth.Ambient.eqD E true false).sub (fun b => if b then .inl y else .inr i)
  obtain ⟨g,tab,vals⟩ := D01_09b1.Internal.selectGraph Z o (fun _ y => y = i) defn (fun _ _ => ⟨i,rfl⟩)
  have c (x y) (v : graphValue E g x y) : y = i := by
    obtain ⟨z,w,e⟩ := vals x ((tab.1.1 x).mpr ⟨_,v⟩)
    exact (unique tab v w).trans e
  have seq : Into E g o r := ⟨tab,fun x y v => (c x y v).symm ▸ hi⟩
  have ga := cl g ⟨tab,fun x y v => tr _ hr _ (seq.2 x y v)⟩
  obtain ⟨j,hj,u⟩ := inac.2.2.1 _ _ inac.2.1 ga seq
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨y,v,rfl⟩ := vals z hz
  exact ⟨j,hj,u.2 z y v⟩

private def Sep (E : M → M → Prop) (N : M) [Nonempty {x // E x N}] :=
  ∀ n (p : Form (Option (Fin n))), Core.satisfies (RelN E N) (Core.separation p) default

private theorem separate [Nonempty {x // E x N}] (_tr : Core.transSet E N) (sep : Sep E N)
    {a : M} (ha : E a N) (P : {x // E x N} → Prop)
    (df : D (RelN E N) (fun s : Unit → {x // E x N} => P (s ()))) :
    ∃ d : {x // E x N}, ∀ x : {x // E x N}, E x.val d.val ↔ E x.val a ∧ P x := by
  let _ : Nonempty {x // E x N} := ⟨⟨a,ha⟩⟩
  obtain ⟨n,q,v,hq⟩ := one (P := P) df
  obtain ⟨d,hd⟩ := (separationSemantics (RelN E N) q).mp (sep n q) ⟨a,ha⟩ v
  exact ⟨d,fun x => (hd x).trans (and_congr_right fun _ => hq x)⟩

private theorem pushSep [Nonempty {x // E x S}] {P L : M} (emb : Into E L P S)
    (inst : Instances E P S L) (src : Fragment E (fun x => E x P) P k) :
    Sep E S := by
  obtain ⟨_,_,_,ka,_,sep⟩ := src
  let A := {x // E x P}
  let B := {x // E x S}
  have total (x : A) : ∃ y : B, graphValue E L x.val y.val := by
    obtain ⟨y,hy⟩ := (emb.1.1.1 _).mp x.property
    exact ⟨⟨y,emb.2 _ _ hy⟩,hy⟩
  choose j hj using total
  let _ : Nonempty A := ⟨⟨k,ka⟩⟩
  let _ : Nonempty B := ⟨j ⟨k,ka⟩⟩
  have el : SetTheory.elementary (RelN E P) (RelN E S) j :=
    fun {n} p s => inst n p s (j ∘ s) (fun i => hj _)
  intro n p
  have e := (ChangeBase.elementaryFinite el (Core.separation p) default).mp (sep n p)
  rwa [Subsingleton.elim (j ∘ (default : Empty → A)) default] at e

private def Bounds (E : M → M → Prop) (N r X : M) :=
  ∃ B : M → Prop,
    (∀ i, E i r → ∃ W, B W ∧ setIncl E i W) ∧
    (∀ W, B W → setIncl E W X) ∧
    (∀ W, B W → ∀ a, E a N → setIncl E a W → E a X) ∧
    (∀ W, B W → ∃ V, B V ∧ setIncl E W V ∧ ∀ a, E a N → setIncl E a W → E a V) ∧
    (∀ W, B W → ∃ V, B V ∧ setIncl E W V ∧
      ∀ a b z, E z N → E a W → E b W → kuratowski E a b z → E z V)

private theorem levels [Nonempty M] (Z : modelsZF E)
    (tr : Core.transSet E N) (lev : Level E (fun x => E x N) r X)
    (lim : ∀ i, E i r → ∃ j, E j r ∧ E i j) : Bounds E N r X := by
  obtain ⟨hr,_,ord,d,H,_,_,next,tab,top,eq⟩ := lev
  let bad := fun i => ∃ W, graphValue E H i W ∧ ∃ z, E z i ∧ ¬ E z W
  have db : D E (fun s : Unit → M => bad (s ())) := by
    unfold bad
    repeat' first | apply graphC | apply D.mem | apply D.ex | apply D.and | apply D.neg
  have hit (j) (hj : E j r) := (tab.1.1 j).mp ((next j).mpr (.inl hj))
  let B := fun W => ∃ i, E i r ∧ graphValue E H i W
  have up (W) (hw : B W) : ∃ V, B V ∧ setIncl E W V ∧
      ∀ a, E a N → setIncl E a W → E a V := by
    obtain ⟨i,hi,v⟩ := hw
    obtain ⟨j,hj,ij⟩ := lim i hi
    obtain ⟨V,w⟩ := hit j hj
    refine ⟨V,⟨j,hj,w⟩,?_,fun a ha sub => (eq _ _ w a).mpr ⟨ha,i,W,ij,v,sub⟩⟩
    intro x hx
    obtain ⟨hx,k,U,ki,t,s⟩ := (eq _ _ v x).mp hx
    exact (eq _ _ w x).mpr ⟨hx,k,U,(ordMember ord hj).1 _ ij _ ki,t,s⟩
  refine ⟨B,?_,?_,?_,up,?_⟩
  · intro i hi
    obtain ⟨W,hw⟩ := hit i hi
    refine ⟨W,⟨i,hi,hw⟩,?_⟩
    intro x hx
    by_contra fail
    obtain ⟨j,hj,⟨U,hu,z,hz,no⟩,least⟩ := minimal Z r bad db ⟨i,hi,W,hw,x,hx,fail⟩
    have zr := ord.1 _ hj _ hz
    obtain ⟨V,hv⟩ := hit z zr
    exact no ((eq _ _ hu z).mpr ⟨tr _ hr _ zr,z,V,hz,hv,fun a ha =>
      Classical.byContradiction fun miss => least z hz zr ⟨V,hv,a,ha,miss⟩⟩)
  · rintro W ⟨i,hi,h⟩ a ha
    obtain ⟨an,j,V,ji,t,s⟩ := (eq _ _ h a).mp ha
    exact (eq _ _ top a).mpr ⟨an,j,V,ord.1 _ hi _ ji,t,s⟩
  · rintro W ⟨i,hi,h⟩ a ha sub
    exact (eq _ _ top a).mpr ⟨ha,i,W,hi,h,sub⟩
  · intro W hw
    obtain ⟨V,hv,wv,u⟩ := up W hw
    obtain ⟨T,ht,vt,v⟩ := up V hv
    refine ⟨T,ht,fun a h => vt _ (wv _ h),?_⟩
    rintro a b z hz ha hb ⟨s,hs,t,ht',h⟩
    have h1 := u s (tr _ hz _ ((h s).mpr (.inl rfl))) (fun x hx =>
      ((hs x).mp hx).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ ha))
    have h2 := u t (tr _ hz _ ((h t).mpr (.inr rfl))) (fun x hx =>
      ((ht' x).mp hx).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb))
    exact v z hz fun x hx => ((h x).mp hx).elim (fun e => e.symm ▸ h1) (fun e => e.symm ▸ h2)

private theorem larger (ord : isOrdSet E r)
    (lim : ∀ i, E i r → ∃ j, E j r ∧ E i j) {a b : M} (ha : E a r) (hb : E b r) :
    ∃ i, E i r ∧ E a i ∧ E b i := by
  obtain ⟨i,hi,ai⟩ := lim a ha
  obtain ⟨j,hj,bj⟩ := lim b hb
  rcases ord.2.2.2.1 a ha b hb with h|h|h
  · exact ⟨j,hj,h.symm ▸ bj,bj⟩
  · exact ⟨j,hj,(ordMember ord hj).1 _ bj _ h,bj⟩
  · exact ⟨i,hi,ai,(ordMember ord hi).1 _ ai _ h⟩

private def Entry (E : M → M → Prop) (a w : M) :=
  ∃ x y z t, E x a ∧ E y a ∧ E z a ∧ kuratowski E x y t ∧ kuratowski E t z w

private theorem trim [Nonempty {x // E x N}] (tr : Core.transSet E N) (sep : Sep E N)
    (hp : E p N) (bd : Bounds E N r X) {a : M} (ha : E a r) (hr : E r N) :
    ∃ q, E q X ∧ ∀ x y z, Pair E q x y z ↔
      E x a ∧ E y a ∧ E z a ∧ Pair E p x y z := by
  let R := RelN E N
  let b : {x // E x N} := ⟨a,tr _ hr _ ha⟩
  have df : D R (fun s : Unit → {x // E x N} => Entry R b (s ())) := by
    unfold Entry
    repeat' first | apply pairD | apply memC | apply D.and | apply D.ex
  obtain ⟨q,hq⟩ := separate tr sep hp (Entry R b) df
  have sound (w) (hw : E w q.val) : E w p ∧ Entry E a w := by
    obtain ⟨u,x,y,z,t,hx,hy,hz,h,g⟩ := (hq ⟨w,tr _ q.property _ hw⟩).mp hw
    exact ⟨u,_,_,_,_,hx,hy,hz,(pairAbs tr _ _ _).mp h,(pairAbs tr _ _ _).mp g⟩
  refine ⟨q.val,?_,?_⟩
  · obtain ⟨B,base,_,finish,_,step⟩ := bd
    obtain ⟨W,w,inc⟩ := base a ha
    obtain ⟨V,v,wv,p1⟩ := step W w
    obtain ⟨T,t,_,p2⟩ := step V v
    apply finish T t _ q.property
    intro u hu
    obtain ⟨_,x,y,z,c,hx,hy,hz,h,g⟩ := sound u hu
    have un := tr _ q.property _ hu
    exact p2 _ _ _ un (p1 _ _ _ (coords tr un g).1 (inc _ hx) (inc _ hy) h)
      (wv _ (inc _ hz)) g
  · intro x y z
    constructor
    · rintro ⟨t,h,w,hw,g⟩
      obtain ⟨u,i,j,k,c,hi,hj,hk,h',g'⟩ := sound w hw
      obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique g g'
      obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique h h'
      exact ⟨hi,hj,hk,t,h,w,u,g⟩
    · rintro ⟨hx,hy,hz,t,h,w,hw,g⟩
      have wn := tr _ hp _ hw
      have ⟨tn,zn⟩ := coords tr wn g
      have ⟨xn,yn⟩ := coords tr tn h
      refine ⟨t,h,w,(hq ⟨w,wn⟩).mpr ⟨hw,⟨x,xn⟩,⟨y,yn⟩,⟨z,zn⟩,⟨t,tn⟩,hx,hy,hz,?_,?_⟩,g⟩
      · exact (pairAbs tr _ _ _).mpr h
      · exact (pairAbs tr _ _ _).mpr g

open PreExtender (PairBefore)
private def Initial (E : M → M → Prop) (r q : M) :=
  ∀ x y z, E x r → E y r → E z r → Pair E q x y z →
    (∀ b c, E b r → E c r → PairBefore E b c x y → ∃ d, E d z ∧ Pair E q b c d) ∧
    ∀ d, E d z → ∃ b c, E b r ∧ E c r ∧ PairBefore E b c x y ∧ Pair E q b c d

private theorem initialD [Nonempty M] (E : M → M → Prop) {α : Type} (r : M) (q : α) :
    D E (fun s => Initial E r (s q)) := by
  have bef {β : Type} (b c x y : β) :
      D E (fun s => PairBefore E (s b) (s c) (s x) (s y)) := by
    unfold PairBefore PreExtender.Maximum
    repeat' first | apply ExtenderTruth.Ambient.eqD | apply D.mem | apply D.ex
                  | apply D.and | apply ExtenderTruth.Ambient.orD
  have code {β : Type} (p x y z : β) :
      D E (fun s => Pair E (s p) (s x) (s y) (s z)) := by
    unfold Pair
    repeat' first | apply pairD | apply graphD | apply D.ex | apply D.and
  unfold Initial
  repeat' first | apply bef | apply code | apply memC | apply D.mem | apply D.and
                | apply D.ex | apply D.all | apply D.imp

private theorem initialAbs (tr : Core.transSet E S) (a q : {x // E x S})
    (ord : isOrdSet E a.val) :
    Initial (RelN E S) a q ↔ Initial E a.val q.val := by
  let lift := fun x (h : E x a.val) => (⟨x,tr _ a.property _ h⟩ : {x // E x S})
  constructor
  · intro h x y z hx hy hz v
    obtain ⟨l,u⟩ := h (lift _ hx) (lift _ hy) (lift _ hz) hx hy hz ((codeAbs tr _ _ _ _).mpr v)
    constructor
    · intro b c hb hc bef
      obtain ⟨d,hd,w⟩ := l (lift _ hb) (lift _ hc) hb hc ((beforeAbs _ _ _ _).mpr bef)
      exact ⟨_,hd,(codeAbs tr _ _ _ _).mp w⟩
    · intro d hd
      obtain ⟨b,c,hb,hc,bef,w⟩ := u (lift _ (ord.1 _ hz _ hd)) hd
      exact ⟨_,_,hb,hc,(beforeAbs _ _ _ _).mp bef,(codeAbs tr _ _ _ _).mp w⟩
  · intro h x y z hx hy hz v
    obtain ⟨l,u⟩ := h _ _ _ hx hy hz ((codeAbs tr _ _ _ _).mp v)
    constructor
    · intro b c hb hc bef
      obtain ⟨d,hd,w⟩ := l _ _ hb hc ((beforeAbs _ _ _ _).mp bef)
      exact ⟨lift _ (ord.1 _ hz _ hd),hd,(codeAbs tr _ _ _ _).mpr w⟩
    · intro d hd
      obtain ⟨b,c,hb,hc,bef,w⟩ := u d.val hd
      exact ⟨lift _ hb,lift _ hc,hb,hc,(beforeAbs _ _ _ _).mpr bef,(codeAbs tr _ _ _ _).mpr w⟩

/-- Foundation is applied in the interpreting universe to the set of wrong outputs. -/
private theorem initialSound [Nonempty M] (Z : modelsZF E)
    {q : M} (cp : Coding E p r) (ini : Initial E r q) :
    ∀ i j m, E i r → E j r → E m r → Pair E q i j m → Pair E p i j m := by
  let bad := fun z => ∃ x y, E x r ∧ E y r ∧ Pair E q x y z ∧ ¬ Pair E p x y z
  have df : D E (fun s : Unit → M => bad (s ())) := by
    unfold bad
    have pair {α : Type} (b : M) (x y z : α) :
        D E (fun s => Pair E b (s x) (s y) (s z)) := joinD E b x y z
    repeat' first | apply pair | apply memC | apply D.ex | apply D.and | apply D.neg
  intro i j m hi hj hm h
  by_contra fail
  obtain ⟨z,hz,⟨x,y,hx,hy,v,no⟩,least⟩ := minimal Z r bad df ⟨m,hm,i,j,hi,hj,h,fail⟩
  obtain ⟨w,u⟩ := (cp.2.1 x y hx hy).exists
  have hw := cp.2.2.2.1 x y w hx hy u
  have prev (b c d) (hb : E b r) (hc : E c r) (hd : E d z) (g : Pair E q b c d) :
      Pair E p b c d := Classical.byContradiction fun e =>
    least d hd (cp.1.1 _ hz _ hd) ⟨b,c,hb,hc,g,e⟩
  obtain ⟨l,t⟩ := ini _ _ _ hx hy hz v
  have same : z = w := by
    apply (extensionalitySemantics E).mp (Z _ (.inl (.inl (by simp))))
    intro d
    constructor
    · intro hd
      obtain ⟨b,c,hb,hc,bef,g⟩ := t d hd
      exact (cp.2.2.2.2 _ _ _ _ _ _ hb hc hx hy (prev _ _ _ hb hc hd g) u).2.mpr bef
    · intro hd
      obtain ⟨b,c,hb,hc,g⟩ := cp.2.2.1 d (cp.1.1 _ hw _ hd)
      obtain ⟨e,he,ge⟩ := l _ _ hb hc ((cp.2.2.2.2 _ _ _ _ _ _ hb hc hx hy g u).2.mp hd)
      exact (cp.2.1 _ _ hb hc).unique (prev _ _ _ hb hc he ge) g ▸ he
  exact no (same.symm ▸ u)

private theorem earlier {a x y b c : M} (tr : Core.transSet E a)
    (hx : E x a) (hy : E y a) (before : PairBefore E b c x y) :
    E b a ∧ E c a := by
  obtain ⟨s,t,hs,ht,h⟩ := before
  have ta : E t a := ht.elim (fun e => e.1.symm ▸ hx) (fun e => e.1.symm ▸ hy)
  have sa : E s a := h.elim (tr _ ta _) (fun e => e.1.symm ▸ ta)
  rcases hs with ⟨rfl,rfl|lt⟩|⟨rfl,lt⟩
  · exact ⟨sa,sa⟩
  · exact ⟨sa,tr _ sa _ lt⟩
  · exact ⟨tr _ sa _ lt,sa⟩

private theorem initialExists [Nonempty {x // E x N}] (tr : Core.transSet E N)
    (sep : Sep E N) (hp : E p N) (bd : Bounds E N r X) (hr : E r N)
    (cp : Coding E p r) (lim : ∀ i, E i r → ∃ j, E j r ∧ E i j)
    {i j m : M} (hi : E i r) (hj : E j r) (v : Pair E p i j m) :
    ∃ q, E q X ∧ Initial E r q ∧ Pair E q i j m := by
  obtain ⟨u,hu,iu,ju⟩ := larger cp.1 lim hi hj
  obtain ⟨a,ha,ua,ma⟩ := larger cp.1 lim hu (cp.2.2.2.1 _ _ _ hi hj v)
  obtain ⟨q,hq,eq⟩ := trim tr sep hp bd ha hr
  have ta := (ordMember cp.1 ha).1
  refine ⟨q,hq,?_,(eq _ _ _).mpr ⟨ta _ ua _ iu,ta _ ua _ ju,ma,v⟩⟩
  intro x y z hx hy hz g
  obtain ⟨xa,ya,za,h⟩ := (eq _ _ _).mp g
  constructor
  · intro b c hb hc bef
    obtain ⟨d,w⟩ := (cp.2.1 b c hb hc).exists
    have dz := (cp.2.2.2.2 _ _ _ _ _ _ hb hc hx hy w h).2.mpr bef
    have ⟨ba,ca⟩ := earlier ta xa ya bef
    exact ⟨d,dz,(eq _ _ _).mpr ⟨ba,ca,ta _ za _ dz,w⟩⟩
  · intro d dz
    obtain ⟨b,c,hb,hc,w⟩ := cp.2.2.1 d (cp.1.1 _ hz _ dz)
    have bef := (cp.2.2.2.2 _ _ _ _ _ _ hb hc hx hy w h).2.mp dz
    have ⟨ba,ca⟩ := earlier ta xa ya bef
    exact ⟨b,c,hb,hc,bef,(eq _ _ _).mpr ⟨ba,ca,ta _ za _ dz,w⟩⟩

private def Mark (E : M → M → Prop) (r X f z : M) :=
  ∃ i j y q, E i r ∧ E j r ∧ graphValue E f i y ∧ E j y ∧ E q X ∧
    Initial E r q ∧ Pair E q i j z

private theorem markD [Nonempty M] (E : M → M → Prop) (r X f : M) :
    D E (fun s : Unit → M => Mark E r X f (s ())) := by
  unfold Mark Pair
  repeat' first | apply initialD | apply pairD | apply graphD | apply graphC | apply memC
                | apply D.mem | apply D.ex | apply D.and

/-- The graph is recorded by the relation j ∈ f(i). Only its code is
transferred from S to N. -/
private theorem encode [Nonempty M] [Nonempty {x // E x N}] [Nonempty {x // E x S}]
    (Z : modelsZF E) (tn : Core.transSet E N) (ts : Core.transSet E S)
    (sn : Sep E N) (ss : Sep E S) (hp : E p N) (cp : Coding E p r)
    (lev : Common E N S r X) (lim : ∀ i, E i r → ∃ j, E j r ∧ E i j)
    (sub : ∀ x, E x S → setIncl E x r → E x N)
    {f d : M} (hf : E f S) (tab : graphOn E f d) :
    ∃ C, E C N ∧ ∀ i j y z, E i r → E j r → graphValue E f i y →
      Pair E p i j z → (E z C ↔ E j y) := by
  let T := {x // E x S}
  let R := RelN E S
  let a : T := ⟨r,lev.2.1⟩
  let b : T := ⟨X,lev.2.2.1⟩
  let g : T := ⟨f,hf⟩
  obtain ⟨C,hC⟩ := separate ts ss a.property (Mark R a b g) (markD R a b g)
  refine ⟨C.val,sub _ C.property (fun z hz => ((hC ⟨z,ts _ C.property _ hz⟩).mp hz).1),?_⟩
  intro i j y z hi hj v w
  have hz := cp.2.2.2.1 _ _ _ hi hj w
  let m : T := ⟨z,ts _ a.property _ hz⟩
  constructor
  · intro h
    obtain ⟨_,x,t,u,q,hx,ht,val,hj',_,ini,pair⟩ := (hC m).mp h
    have code := initialSound Z cp ((initialAbs ts a q cp.1).mp ini)
      x.val t.val z hx ht hz ((codeAbs ts _ _ _ _).mp pair)
    obtain ⟨ex,et⟩ := (cp.2.2.2.2 _ _ _ _ _ _ hx ht hi hj code w).1.mp rfl
    have eu := unique tab ((valueAbs ts _ _ _).mp val) (ex.symm ▸ v : graphValue E f x.val y)
    exact (show E t.val u.val from hj') |> fun h => et ▸ eu ▸ h
  · intro jy
    obtain ⟨q,hq,ini,pair⟩ := initialExists tn sn hp (levels Z tn lev.1 lim) lev.1.1 cp lim hi hj w
    let q' : T := ⟨q,ts _ b.property _ hq⟩
    refine (hC m).mpr ⟨hz,⟨i,ts _ a.property _ hi⟩,⟨j,ts _ a.property _ hj⟩,
      ⟨y,(inside ts hf v).2⟩,q',hi,hj,?_,jy,hq,(initialAbs ts a q' cp.1).mpr ini,?_⟩
    · exact (valueAbs ts _ _ _).mpr v
    · exact (codeAbs ts _ _ _ _).mpr pair

private theorem graphBound (ts : Core.transSet E S) (ord : isOrdSet E r)
    (bd : Bounds E S r X) (lim : ∀ i, E i r → ∃ j, E j r ∧ E i j)
    {f d : M} (hf : E f S) (tab : graphOn E f d) (dom : setIncl E d r)
    (small : ∀ i y, graphValue E f i y → ∃ a, E a r ∧ setIncl E y a) :
    setIncl E f X := by
  intro z hz
  obtain ⟨i,hi,y,h⟩ := tab.2 z hz
  obtain ⟨a,ha,s⟩ := small i y ⟨z,hz,h⟩
  obtain ⟨j,hj,ij,aj⟩ := larger ord lim (dom _ hi) ha
  obtain ⟨B,base,finish,_,up,pair⟩ := bd
  obtain ⟨W,w,inc⟩ := base _ hj
  obtain ⟨V,v,wv,u⟩ := up W w
  obtain ⟨T,t,_,p1⟩ := pair V v
  have zs := ts _ hf _ hz
  exact finish _ t _ (p1 _ _ _ zs (wv _ (inc _ ij))
    (u y (coords ts zs h).2 fun x hx => inc _ ((ordMember ord hj).1 _ aj _ (s _ hx))) h)

private def ReadValue (E : M → M → Prop) (r p C i y : M) :=
  ∀ j, E j y ↔ E j r ∧ ∃ z, E z C ∧ Pair E p i j z

private def Decode (E : M → M → Prop) (r p C d w : M) :=
  ∃ i y, E i d ∧ kuratowski E i y w ∧ ReadValue E r p C i y

private theorem decodeD [Nonempty M] (E : M → M → Prop) (r p C d : M) :
    D E (fun s : Unit → M => Decode E r p C d (s ())) := by
  have code {α : Type} (i j z : α) :
      D E (fun s => Pair E p (s i) (s j) (s z)) := joinD E p i j z
  unfold Decode ReadValue
  repeat' first | apply code | apply pairD | apply memC | apply D.mem | apply D.and
                | apply D.ex | apply D.all | apply iffD

private theorem recover [Nonempty M] [Nonempty {x // E x N}]
    (Z : modelsZF E) (tn : Core.transSet E N) (sn : Sep E N) (hp : E p N)
    (cp : Coding E p r) (hr : E r N) (hX : E X N)
    {f d C : M} (hd : E d N) (dom : setIncl E d r) (tab : graphOn E f d)
    (bound : setIncl E f X) (ran : ∀ i y, graphValue E f i y → setIncl E y r)
    (hc : E C N) (spec : ∀ i j y z, E i r → E j r → graphValue E f i y →
      Pair E p i j z → (E z C ↔ E j y)) : E f N := by
  let T := {x // E x N}
  let R := RelN E N
  let a : T := ⟨r,hr⟩
  let b : T := ⟨p,hp⟩
  let c : T := ⟨C,hc⟩
  let u : T := ⟨d,hd⟩
  have read (i y : T) (hi : E i.val d) (v : M) (hv : graphValue E f i.val v) :
      ReadValue R a b c i y ↔ y.val = v := by
    have ir := dom _ hi
    have vr := ran _ _ hv
    have rhs (j : T) :
        (R j a ∧ ∃ z, R z c ∧ Pair R b i j z) ↔ E j.val v := by
      constructor
      · rintro ⟨hj,z,hz,h⟩
        exact (spec _ _ _ _ ir hj hv ((codeAbs tn _ _ _ _).mp h)).mp hz
      · intro h
        have hj := vr _ h
        obtain ⟨z,w⟩ := (cp.2.1 _ _ ir hj).exists
        have hz := (spec _ _ _ _ ir hj hv w).mpr h
        exact ⟨hj,⟨z,tn _ hc _ hz⟩,hz,(codeAbs tn _ _ _ _).mpr w⟩
    constructor
    · intro h
      apply (extensionalitySemantics E).mp (Z _ (.inl (.inl (by simp))))
      intro j
      have eq (t : T) := (h t).trans (rhs t)
      exact ⟨fun hj => (eq ⟨j,tn _ y.property _ hj⟩).mp hj,
        fun hj => (eq ⟨j,tn _ hr _ (vr _ hj)⟩).mpr hj⟩
    · intro h j
      exact (show E j.val y.val ↔ E j.val v by rw [h]).trans (rhs j).symm
  obtain ⟨g,hg⟩ := separate tn sn hX (Decode R a b c u) (decodeD R a b c u)
  have same : f = g.val := by
    apply (extensionalitySemantics E).mp (Z _ (.inl (.inl (by simp))))
    intro w
    constructor
    · intro hw
      have wx := bound _ hw
      have wn := tn _ hX _ wx
      obtain ⟨i,hi,y,h⟩ := tab.2 _ hw
      have ⟨inN,yn⟩ := coords tn wn h
      refine (hg ⟨w,wn⟩).mpr ⟨wx,⟨i,inN⟩,⟨y,yn⟩,hi,(pairAbs tn _ _ _).mpr h,?_⟩
      exact (read _ _ hi y ⟨w,hw,h⟩).mpr rfl
    · intro hw
      obtain ⟨_,i,y,hi,h,v⟩ := (hg ⟨w,tn _ g.property _ hw⟩).mp hw
      obtain ⟨x,hx⟩ := (tab.1.1 i.val).mp hi
      obtain rfl := (read i y hi x hx).mp v
      obtain ⟨z,hz,q⟩ := hx
      have zw : z = w := (pairExists E Z _ _).unique q ((pairAbs tn _ _ _).mp h)
      exact zw ▸ hz
  exact same.symm ▸ g.property

private theorem transfer [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) (tn : Core.transSet E N) (cl : Closed E o N)
    (ts : Core.transSet E S) (lev : Common E N S r X)
    (fn : Fragment E (fun x => E x N) N k)
    (ss : ∀ [Nonempty {x // E x S}], Sep E S)
    (hp : E p N) (cp : Coding E p r) (inac : Inaccessible E (fun x => E x N) o r)
    (sub : ∀ x, E x S → setIncl E x r → E x N) :
    Inaccessible E (fun x => E x S) o r := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  let _ : Nonempty {x // E x N} := ⟨⟨r,lev.1.1⟩⟩
  let _ : Nonempty {x // E x S} := ⟨⟨r,lev.2.1⟩⟩
  obtain ⟨_,_,_,_,_,sn⟩ := fn
  have lim := inaccessibleLimit Z ho tn cl lev.1.1 inac
  have move (d f : M) (hd : E d N) (dom : setIncl E d r) (hf : E f S) (tab : graphOn E f d)
      (small : ∀ i y, graphValue E f i y → ∃ a, E a r ∧ setIncl E y a) : E f N := by
    obtain ⟨C,hC,spec⟩ := encode zf tn ts sn ss hp cp lev lim sub hf tab
    apply recover zf tn sn hp cp lev.1.1 lev.1.2.1 hd dom tab
      (graphBound ts cp.1 (levels zf ts lev.2 lim) lim hf tab dom small) _ hC spec
    intro i y v
    obtain ⟨a,ha,h⟩ := small _ _ v
    exact fun j hj => cp.1.1 _ ha _ (h _ hj)
  refine ⟨inac.1,inac.2.1,?_,?_⟩
  · intro d f hd hf h
    exact inac.2.2.1 d f hd (move d f (tn _ lev.1.1 _ hd) (cp.1.1 _ hd) hf h.1
      (fun i y v => ⟨y,h.2 i y v,fun _ => id⟩)) h
  · rintro d hd ⟨f,hf,h,ran,inj⟩
    exact inac.2.2.2 d hd ⟨f,move r f lev.1.1 (fun _ => id) hf h
      (fun i y v => ⟨d,hd,ran i y v⟩),h,ran,inj⟩

theorem inaccessible : Expected.inaccessible.{u} := by
  intro V _ e Z o ho tree rows _ _ I prog _ _ inst v H T q t D _
    i j P σ _ _ _ b k r g β A C U J γ B Y Z' O d Q G X M N P' s π
    _ _ _ _ _ _ _ _ l φ F _ _ target _ fn fp legal _ _ _ coding
    W S L K _ cover _ into _ _ _ lower _ _ _ common _ sub
  obtain ⟨p,hp,_,cp,_⟩ := coding
  obtain ⟨X',lev⟩ := common
  exact transfer Z ho target.1 target.2.1 cover.1 lev fn
    (fun [_] => pushSep into (inst _ _ _ lower) fp) hp cp legal.2.2.2.2.2.2.1 sub

end PC2D1.FND06.InternalCopyInaccessible
