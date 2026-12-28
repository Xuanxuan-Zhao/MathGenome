import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CompactFromTree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallPrefixes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalEmbedding
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core Core.ClassRec Core.Hereditary Core.Inf PowerProof PrefixProof Truth
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
namespace CompactProof
variable {M : Type w} {E : M → M → Prop} {N k o a : M}
local notation "S" => Part E N
local notation "R" => PowerProof.rel E N

structure World (E : M → M → Prop) (k N : M) : Prop where
  tr : transSet E N
  incl : setIncl E k N
  closed : Core.Closed.ClosedUnder E k N
  minus : ∀ hn : Nonempty (Part E N), @modelsMinus (Part E N) (PowerProof.rel E N) hn

variable (W : World E k N)
include W

/-- Enumerate the small subset by an ordinal below k. Sequence closure puts the
enumeration in N, and Replacement there recovers its range. -/
lemma smallSubset [Nonempty M] (H : modelsZF E) (sm : small E k a) (sub : setIncl E a N) :
    E a N := by
  obtain ⟨l,cl,lk⟩ := sm
  obtain ⟨g,hg,rg,_⟩ := enumerate H cl.2.1
  have gn := W.closed g ⟨l,lk,hg,fun i y h => sub y ((rg y).mpr ⟨i,h⟩)⟩
  let G : S := ⟨g,gn⟩
  let L : S := ⟨l,W.incl l lk⟩
  let _ : Nonempty S := ⟨G⟩
  let p : Rel 1 := Core.eval (some (some 0)) (some none) none
  have law (x y : S) : instanceRel R p (fun _ => G) x y ↔ graphValue E g x.val y.val := by
    unfold instanceRel p
    rw [Codes.Grid.sat_eval]
    exact evalAbsolute W.tr G x y
  have total (x : S) (hx : R x L) : ∃! y, instanceRel R p (fun _ => G) x y := by
    obtain ⟨y,hy,uy⟩ := hg.1.2 x.val hx
    exact ⟨⟨y,(coords W.tr gn hy).2⟩,(law _ _).mpr hy,fun t ht =>
      Subtype.ext (uy _ ((law _ _).mp ht))⟩
  obtain ⟨b,hb⟩ := (replacementSemantics R p).mp
    ((W.minus inferInstance).2.2.2.2.2.2.2.2.1 _) L (fun _ => G) total
  have eq : a = b.val := by
    apply extSet H
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := (rg y).mp hy
      exact (hb ⟨y,sub _ hy⟩).mpr ⟨⟨x,(coords W.tr gn hx).1⟩,(show E x l from dom hg hx),(law _ _).mpr hx⟩
    · intro hy
      obtain ⟨x,_,hx⟩ := (hb ⟨y,W.tr _ b.property _ hy⟩).mp hy
      exact (rg y).mpr ⟨_,(law _ _).mp hx⟩
  exact eq.symm ▸ b.property

lemma pairClosed [Nonempty M] (H : modelsZF E) {x y z : M}
    (hx : E x N) (hy : E y N) (p : kuratowski E x y z) : E z N := by
  let X : S := ⟨x,hx⟩
  let Y : S := ⟨y,hy⟩
  let _ : Nonempty S := ⟨X⟩
  have pair := (pairingSemantics R).mp (W.minus inferInstance).2.2.1
  obtain ⟨s,hs⟩ := pair X X
  obtain ⟨t,ht⟩ := pair X Y
  obtain ⟨u,hu⟩ := pair s t
  have q := (pairAbsolute W.tr X Y u).mp ⟨s,hs,t,ht,hu⟩
  have e : z = u.val := (pairEquality E H _ _ _ _ _ _ p q).mpr ⟨rfl,rfl⟩
  exact e.symm ▸ u.property

lemma tupleClosed [Nonempty M] (D : HProof.Data E k o) (v d : S)
    (sm : small E k v.val) {f} (h : Stuple E v.val d.val f) : E f N := by
  apply smallSubset W D.z (HProof.graphSmall D h.1 sm)
  intro z hz
  obtain ⟨x,hx,y,p⟩ := h.1.2 z hz
  exact pairClosed W D.z (W.tr _ v.property _ hx)
    (W.tr _ d.property _ (h.2 _ _ ⟨z,hz,p⟩)) p

lemma tupleAbs (v d f : S) : Stuple R v d f ↔ Stuple E v.val d.val f.val := by
  refine and_congr (graphAbsolute W.tr f v) ⟨?_,?_⟩
  · intro h x y p
    obtain ⟨hx,hy⟩ := coords W.tr f.property p
    exact h ⟨x,hx⟩ ⟨y,hy⟩ ((evalAbsolute W.tr _ _ _).mpr p)
  · exact fun h x y p => h _ _ ((evalAbsolute W.tr _ _ _).mp p)

lemma assignmentsAbs [Nonempty M] (D : HProof.Data E k o) (v d b : S)
    (sm : small E k v.val) : Sassignments R v d b ↔ Sassignments E v.val d.val b.val := by
  constructor
  · intro h f
    constructor
    · intro hf
      let F : S := ⟨f,W.tr _ b.property _ hf⟩
      exact (tupleAbs W v d F).mp ((h F).mp hf)
    · intro hf
      let F : S := ⟨f,tupleClosed W D v d sm hf⟩
      exact (h F).mpr ((tupleAbs W v d F).mpr hf)
  · exact fun h f => (h f.val).trans (tupleAbs W v d f).symm

lemma numAbs (m : ℕ) (z : S) : Truth.Num R m z ↔ Truth.Num E m z.val := by
  induction m generalizing z with
  | zero =>
    exact ⟨fun h x hx => h ⟨x,W.tr _ z.property _ hx⟩ hx,fun h x => h x.val⟩
  | succ m ih =>
    constructor
    · rintro ⟨x,hx,h⟩
      refine ⟨x.val,(ih x).mp hx,fun y => ⟨fun hy => ?_,?_⟩⟩
      · exact ((h ⟨y,W.tr _ z.property _ hy⟩).mp hy).imp_right (congrArg Subtype.val)
      · rintro (hy|rfl)
        · exact (h ⟨y,W.tr _ x.property _ hy⟩).mpr (.inl hy)
        · exact (h x).mpr (.inr rfl)
    · rintro ⟨x,hx,h⟩
      let X : S := ⟨x,W.tr _ z.property _ ((h x).mpr (.inr rfl))⟩
      exact ⟨X,(ih X).mpr hx,fun y => (h y.val).trans (or_congr Iff.rfl (show y.val = X.val ↔ y = X from Subtype.ext_iff.symm))⟩

lemma tagAbs (m : ℕ) (t x : S) :
    (∃ z, Truth.Num R m z ∧ Stag R t x z) ↔
    ∃ z, Truth.Num E m z ∧ Stag E t.val x.val z := by
  simp only [Stag,numAbs W,evalAbsolute W.tr]
  exact ⟨fun ⟨z,h⟩ => ⟨z.val,h⟩,fun ⟨z,h,p⟩ =>
    ⟨⟨z,(coords W.tr t.property p).2⟩,h,p⟩⟩

lemma readAbs (g x u y : S) :
    SreadAt R g x u y ↔ SreadAt E g.val x.val u.val y.val := by
  simp only [SreadAt,evalAbsolute W.tr]
  exact ⟨fun ⟨z,h⟩ => ⟨z.val,h⟩,fun ⟨z,h,p⟩ =>
    ⟨⟨z,(coords W.tr g.property h).2⟩,h,p⟩⟩

lemma holdsAbs (g x u : S) :
    SholdsAt R g x u ↔ SholdsAt E g.val x.val u.val := by
  simp only [SholdsAt,readAbs W]
  constructor
  · exact fun ⟨y,h⟩ => ⟨y.val,h⟩
  · rintro ⟨y,z,h,p⟩
    exact ⟨⟨y,(coords W.tr (coords W.tr g.property h).2 p).2⟩,z,h,p⟩

lemma anyAbs (g u : S) :
    (∃ x, SholdsAt R g x u) ↔ ∃ x, SholdsAt E g.val x u.val := by
  simp only [holdsAbs W]
  exact ⟨fun ⟨x,h⟩ => ⟨x.val,h⟩,fun ⟨x,y,z,h,p⟩ =>
    ⟨⟨x,(coords W.tr g.property h).1⟩,y,z,h,p⟩⟩

lemma domAbs (g x : S) :
    (∃ y, graphValue R g x y) ↔ ∃ y, graphValue E g.val x.val y := by
  simp only [evalAbsolute W.tr]
  exact ⟨fun ⟨y,h⟩ => ⟨y.val,h⟩,fun ⟨y,h⟩ =>
    ⟨⟨y,(coords W.tr g.property h).2⟩,h⟩⟩

lemma variantAbs (n x u v : S) :
    Svariant R n x u v ↔ Svariant E n.val x.val u.val v.val := by
  simp only [Svariant,SagreeOff,evalAbsolute W.tr,PowerProof.rel]
  constructor
  · rintro ⟨z,h,p⟩
    refine ⟨z.val,h,fun i y q => ?_⟩
    obtain ⟨hi,hy⟩ := coords W.tr u.property q.2
    exact p ⟨i,hi⟩ ⟨y,hy⟩ q
  · rintro ⟨z,h,p⟩
    exact ⟨⟨z,(coords W.tr n.property h).2⟩,h,fun i y => p i.val y.val⟩

lemma argsAbs (l x h q : S) :
    Sargs R l x h q ↔ Sargs E l.val x.val h.val q.val := by
  simp only [Sargs,evalAbsolute W.tr,pairAbsolute W.tr]
  exact ⟨fun ⟨z,p⟩ => ⟨z.val,p⟩,fun ⟨z,p,r⟩ =>
    ⟨⟨z,(coords W.tr l.property p).2⟩,p,r⟩⟩

lemma argsIn (l x : S) {h q} (p : Sargs E l.val x.val h q) : E h N ∧ E q N := by
  obtain ⟨z,hz,r⟩ := p
  exact coordsIn W.tr (coords W.tr l.property hz).2 r

lemma inputsAbs (g u h q d t : S) :
    Sinputs R g u h q d t ↔ Sinputs E g.val u.val h.val q.val d.val t.val := by
  simp only [Sinputs,tupleAbs W,evalAbsolute W.tr,readAbs W]
  refine and_congr_right' ⟨?_,fun p z x y => p z.val x.val y.val⟩
  intro p z x y b
  obtain ⟨hz,hx⟩ := coords W.tr q.property b.1
  exact p ⟨z,hz⟩ ⟨x,hx⟩ ⟨y,(coords W.tr t.property b.2).2⟩ b
open private byInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes

lemma operationAbs (i c s u y : S) :
    Soperation R i c s u y ↔ Soperation E i.val c.val s.val u.val y.val := by
  unfold Soperation
  refine or_congr ?_ (and_congr (not_congr (domAbs W i s)) Subtype.ext_iff)
  simp only [evalAbsolute W.tr]
  exact ⟨fun ⟨z,p⟩ => ⟨z.val,p⟩,fun ⟨z,p,r⟩ =>
    ⟨⟨z,(coords W.tr i.property p).2⟩,p,r⟩⟩

lemma predicateAbs (j s u : S) :
    Spredicate R j s u ↔ Spredicate E j.val s.val u.val := by
  simp only [Spredicate,evalAbsolute W.tr,PowerProof.rel]
  exact ⟨fun ⟨z,p⟩ => ⟨z.val,p⟩,fun ⟨z,p,r⟩ =>
    ⟨⟨z,(coords W.tr j.property p).2⟩,p,r⟩⟩

lemma atomicAbs [Nonempty M] (D : HProof.Data E k o) (l n d g x u : S)
    (P : S → S → Prop) (Q : M → M → Prop) (pq : ∀ s t, P s t ↔ Q s.val t.val)
    (short : ∀ h q s, Sargs E l.val x.val h q → graphValue E n.val x.val s → E h k) :
    (∃ h q t s, Sargs R l x h q ∧ Sinputs R g u h q d t ∧ graphValue R n x s ∧ P s t) ↔
    ∃ h q t s, Sargs E l.val x.val h q ∧ Sinputs E g.val u.val h q d.val t ∧
      graphValue E n.val x.val s ∧ Q s t := by
  simp only [argsAbs W,inputsAbs W,evalAbsolute W.tr,pq]
  constructor
  · exact fun ⟨h,q,t,s,p⟩ => ⟨h.val,q.val,t.val,s.val,p⟩
  · rintro ⟨h,q,t,s,ar,inp,ev,p⟩
    obtain ⟨hh,hq⟩ := argsIn W l x ar
    have hk := short _ _ _ ar ev
    have smallh := byInj D.z D.ac D.hk.1 hk (a := h) (inclusionInjection D.z fun _ => id)
    exact ⟨⟨h,hh⟩,⟨q,hq⟩,⟨t,tupleClosed W D ⟨h,hh⟩ d smallh inp.1⟩,
      ⟨s,(coords W.tr n.property ev).2⟩,ar,inp,ev,p⟩

open PrefixProof.Hull
variable {f p : M}
lemma clauseAbs [Nonempty M] (D : HProof.Data E k o) (sig : Ssignature E k f p)
    (A r v O l n b d c i j B x g u y : S)
    (ty : Typed E f p A.val r.val v.val O.val l.val n.val b.val) (hx : E x.val A.val) :
    Sclause R O l n d c i j B x g u y ↔
    Sclause E O.val l.val n.val d.val c.val i.val j.val B.val x.val g.val u.val y.val := by
  obtain ⟨⟨_,_,af⟩,⟨_,_,ap⟩⟩ := sig
  unfold Sclause Sop0 Sop1 Sop2 Sop3 Sop4 Sop5 Sop6 Sop7 Sop8
  simp only [tagAbs W]
  refine or_congr (and_congr_right' ?_) (or_congr (and_congr_right ?_)
    (or_congr (and_congr_right ?_) (or_congr (and_congr_right' ?_)
    (or_congr (and_congr_right' (not_congr (anyAbs W g u)))
    (or_congr (and_congr_right' ?_) (or_congr (and_congr_right' (anyAbs W g u))
    (or_congr (and_congr_right' ?_) (and_congr_right' ?_))))))))
  · simp only [evalAbsolute W.tr]
    exact ⟨fun ⟨z,p⟩ => ⟨z.val,p⟩,fun ⟨z,h,q⟩ =>
      ⟨⟨z,(coords W.tr n.property h).2⟩,h,q⟩⟩
  · intro tag
    exact atomicAbs W D l n d g x u (fun s t => Soperation R i c s t y)
      (fun s t => Soperation E i.val c.val s t y.val) (fun s t => operationAbs W i c s t y)
      (fun h q s ar ev => af _ _ (ty.shape.app _ _ _ _ hx tag ar ev))
  · intro tag
    exact atomicAbs W D l n d g x u (Spredicate R j) (Spredicate E j.val)
      (predicateAbs W j) (fun h q s ar ev => ap _ _ (ty.predName _ _ _ _ hx tag ar ev))
  · simp only [argsAbs W,readAbs W]
    constructor
    · exact fun ⟨a,b,z,h⟩ => ⟨a.val,b.val,z.val,h⟩
    · rintro ⟨a,b,z,ar,⟨t,ht,hz⟩,q⟩
      obtain ⟨ha,hb⟩ := argsIn W l x ar
      exact ⟨⟨a,ha⟩,⟨b,hb⟩,⟨z,(coords W.tr (coords W.tr g.property ht).2 hz).2⟩,
        ar,⟨t,ht,hz⟩,q⟩
  · simp only [domAbs W,holdsAbs W]
    exact ⟨fun h a ⟨z,hz⟩ => h ⟨a,(coords W.tr g.property hz).1⟩ ⟨z,hz⟩,
      fun h a => h a.val⟩
  · simp only [variantAbs W,anyAbs W,PowerProof.rel]
    exact ⟨fun ⟨w,h⟩ => ⟨w.val,h⟩,fun ⟨w,h,t⟩ => ⟨⟨w,W.tr _ B.property _ h⟩,h,t⟩⟩
  · simp only [variantAbs W,anyAbs W,PowerProof.rel]
    exact ⟨fun h w hw => h ⟨w,W.tr _ B.property _ hw.1⟩ hw,fun h w => h w.val⟩

lemma setAbs (s : S) (P : S → Prop) (Q : M → Prop)
    (h : ∀ z, P z ↔ Q z.val) (sub : ∀ z, Q z → E z N) :
    (∀ z, R z s ↔ P z) ↔ ∀ z, E z s.val ↔ Q z := by
  constructor
  · intro t z
    exact ⟨fun hz => let Z : S := ⟨z,W.tr _ s.property _ hz⟩
                     (h Z).mp ((t Z).mp hz),
      fun hz => let Z : S := ⟨z,sub z hz⟩
                (t Z).mpr ((h Z).mpr hz)⟩
  · exact fun t z => (t z.val).trans (h z).symm

lemma rectAbs [Nonempty M] (H : modelsZF E) (b d w : S) :
    Srectangle R b d w ↔ Srectangle E b.val d.val w.val := by
  unfold Srectangle
  apply setAbs W
  · intro z
    simp only [pairAbsolute W.tr,PowerProof.rel]
    exact ⟨fun ⟨x,h,y,t,p⟩ => ⟨x.val,h,y.val,t,p⟩,fun ⟨x,h,y,t,p⟩ =>
      ⟨⟨x,W.tr _ b.property _ h⟩,h,⟨y,W.tr _ d.property _ t⟩,t,p⟩⟩
  · rintro z ⟨x,h,y,t,p⟩
    exact pairClosed W H (W.tr _ b.property _ h) (W.tr _ d.property _ t) p

lemma restrAbs (F s g : S) :
    isRestriction R F s g ↔ isRestriction E F.val s.val g.val := by
  unfold isRestriction
  apply setAbs W _ _ _ _ (fun z h => W.tr _ F.property z h.1)
  intro z
  simp only [pairAbsolute W.tr,PowerProof.rel]
  refine and_congr_right' ⟨fun ⟨x,h,y,p⟩ => ⟨x.val,h,y.val,p⟩,?_⟩
  rintro ⟨x,h,y,p⟩
  exact ⟨⟨x,W.tr _ s.property _ h⟩,h,⟨y,(coordsIn W.tr z.property p).2⟩,p⟩

/-- Compare the recursion equations at every node. The table records all stages of
the recursion, so this check also works for trees well founded only internally. -/
lemma tableAbs [Nonempty M] (D : HProof.Data E k o) (sig : Ssignature E k f p)
    (A r v O l n b d c i j B w F : S)
    (ty : Typed E f p A.val r.val v.val O.val l.val n.val b.val)
    (sm : small E k A.val) :
    Stable R A r O l n d c i j B w F ↔
    Stable E A.val r.val O.val l.val n.val d.val c.val i.val j.val B.val w.val F.val := by
  unfold Stable
  rw [graphAbsolute W.tr F A]
  apply and_congr_right
  intro fn
  have kids (x s : S) : Skids R A r x s ↔ Skids E A.val r.val x.val s.val := by
    unfold Skids
    exact setAbs W _ _ _ (fun z => and_congr_right' (evalAbsolute W.tr r z x))
      (fun z h => W.tr _ A.property z h.1)
  have step (x g t : S) (hx : E x.val A.val) :
      Sstep R O l n d c i j B w x g t ↔
      Sstep E O.val l.val n.val d.val c.val i.val j.val B.val w.val x.val g.val t.val := by
    unfold Sstep
    apply setAbs W _ _ _ _ (fun z h => W.tr _ w.property z h.1)
    intro z
    apply and_congr_right'
    simp only [Sentry,pairAbsolute W.tr,clauseAbs W D sig A r v O l n b d c i j B x g _ _ ty hx]
    exact ⟨fun ⟨u,y,h⟩ => ⟨u.val,y.val,h⟩,fun ⟨u,y,q,h⟩ =>
      ⟨⟨u,(coordsIn W.tr z.property q).1⟩,⟨y,(coordsIn W.tr z.property q).2⟩,q,h⟩⟩
  constructor
  · intro h x hx
    let X : S := ⟨x,W.tr _ A.property _ hx⟩
    obtain ⟨s,g,t,a,b,e,u⟩ := h X hx
    exact ⟨s.val,g.val,t.val,(kids X s).mp a,(restrAbs W F s g).mp b,
      (evalAbsolute W.tr F X t).mp e,(step X g t hx).mp u⟩
  · intro h x hx
    obtain ⟨s,g,t,a,b,e,u⟩ := h x.val hx
    have sub : setIncl E s A.val := fun y hy => ((a y).mp hy).1
    have ss := HProof.sub D sub sm
    let s' : S := ⟨s,smallSubset W D.z ss (fun y hy => W.tr _ A.property _ (sub y hy))⟩
    have sg := HProof.sub D (a := g) (b := F.val) (fun z hz => ((b z).mp hz).1)
      (HProof.graphSmall D fn sm)
    let G : S := ⟨g,smallSubset W D.z sg (fun z hz => W.tr _ F.property _ ((b z).mp hz).1)⟩
    let T : S := ⟨t,(coords W.tr F.property e).2⟩
    exact ⟨s',G,T,(kids x s').mpr a,(restrAbs W F s' G).mpr b,
      (evalAbsolute W.tr F x T).mpr e,(step x G T hx).mpr u⟩

lemma treeUp (z a r t v O l n b e : S) (h : TreeCode R z a r t v O l n b e) :
    TreeCode E z.val a.val r.val t.val v.val O.val l.val n.val b.val e.val := by
  simp only [TreeCode,pairAbsolute W.tr] at h
  obtain ⟨z₁,p₁,z₂,p₂,z₃,p₃,z₄,p₄,z₅,p₅,z₆,p₆,z₇,p₇,p₈⟩ := h
  exact ⟨_,p₁,_,p₂,_,p₃,_,p₄,_,p₅,_,p₆,_,p₇,p₈⟩

lemma treeDown (z a r t v O l n b e : S)
    (h : TreeCode E z.val a.val r.val t.val v.val O.val l.val n.val b.val e.val) :
    TreeCode R z a r t v O l n b e := by
  obtain ⟨z₁,p₁,z₂,p₂,z₃,p₃,z₄,p₄,z₅,p₅,z₆,p₆,z₇,p₇,p₈⟩ := h
  simp only [TreeCode,pairAbsolute W.tr]
  have h1 := (coordsIn W.tr z.property p₁).2
  have h2 := (coordsIn W.tr h1 p₂).2
  have h3 := (coordsIn W.tr h2 p₃).2
  have h4 := (coordsIn W.tr h3 p₄).2
  have h5 := (coordsIn W.tr h4 p₅).2
  have h6 := (coordsIn W.tr h5 p₆).2
  have h7 := (coordsIn W.tr h6 p₇).2
  exact ⟨⟨_,h1⟩,p₁,⟨_,h2⟩,p₂,⟨_,h3⟩,p₃,⟨_,h4⟩,p₄,⟨_,h5⟩,p₅,
    ⟨_,h6⟩,p₆,⟨_,h7⟩,p₇,p₈⟩

omit W in
def Valid (E : M → M → Prop) (f p z : M) :=
  ∃ a r t v O l n b e, TreeCode E z a r t v O l n b e ∧
    E t a ∧ Typed E f p a r v O l n b

omit W in
lemma Valid.ofTree [Nonempty M] (H : modelsZF E) {z a r t v O l n b e : M}
    (h : Valid E f p z) (tree : TreeCode E z a r t v O l n b e) :
    Typed E f p a r v O l n b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q,_,ty⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := treeUnique H tree q
  exact ty

structure Level (E : M → M → Prop) (k K : M) : Prop where
  cl : PrefixProof.Closed E K
  incl : setIncl E k K
  sm : ∀ x, E x K → small E k x

variable {K : M}
lemma trueUp [Nonempty M] (D : HProof.Data E k o) (L : Level E k K)
    (sig : Ssignature E k f p) (z d c i j : S) (hz : E z.val K)
    (valid : Valid E f p z.val) (h : TrueCode R z d c i j) :
    TrueCode E z.val d.val c.val i.val j.val := by
  obtain ⟨a,r,t,v,O,l,n,b,e,G,tree,⟨B,w,hB,hw,hG⟩,u,hu⟩ := h
  have q := treeUp W _ _ _ _ _ _ _ _ _ _ tree
  have ty := valid.ofTree D.z q
  obtain ⟨ak,vk⟩ := treeSets L.cl.trans hz q
  exact ⟨_,_,_,_,_,_,_,_,_,G.val,q,⟨B.val,w.val,
    (assignmentsAbs W D v d B (L.sm _ vk)).mp hB,(rectAbs W D.z B d w).mp hw,
    (tableAbs W D sig a r v O l n b d c i j B w G ty (L.sm _ ak)).mp hG⟩,
    u.val,(holdsAbs W G t u).mp hu⟩

lemma trueDown [Nonempty M] (D : HProof.Data E k o) (L : Level E k K)
    (sub : setIncl E K N) (sig : Ssignature E k f p) (z d c i j : S) (hz : E z.val K)
    (hd : E d.val K) (valid : Valid E f p z.val)
    (h : TrueCode E z.val d.val c.val i.val j.val) : TrueCode R z d c i j := by
  obtain ⟨a,r,t,v,O,l,n,b,e,G,tree,⟨B,w,hB,hw,hG⟩,u,hu⟩ := h
  have ty := valid.ofTree D.z tree
  obtain ⟨ak,vk⟩ := treeSets L.cl.trans hz tree
  have Bk := L.cl.assignmentsMem vk hd hB
  have wk := L.cl.rectangleMem Bk hd hw
  let B' : S := ⟨B,sub _ Bk⟩
  let w' : S := ⟨w,sub _ wk⟩
  let G' : S := ⟨G,sub _ (L.cl.tableMem ak wk hG)⟩
  let u' : S := ⟨u,W.tr _ B'.property _ (validInput D.z hw hG hu)⟩
  obtain ⟨_,p₁,_,p₂,_,p₃,_,p₄,_,p₅,_,p₆,_,p₇,p₈⟩ := tree
  obtain ⟨ha,h1⟩ := coordsIn W.tr z.property p₁
  obtain ⟨hr,h2⟩ := coordsIn W.tr h1 p₂
  obtain ⟨ht,h3⟩ := coordsIn W.tr h2 p₃
  obtain ⟨hv,h4⟩ := coordsIn W.tr h3 p₄
  obtain ⟨hO,h5⟩ := coordsIn W.tr h4 p₅
  obtain ⟨hl,h6⟩ := coordsIn W.tr h5 p₆
  obtain ⟨hn,h7⟩ := coordsIn W.tr h6 p₇
  obtain ⟨hb,he⟩ := coordsIn W.tr h7 p₈
  refine ⟨⟨a,ha⟩,⟨r,hr⟩,⟨t,ht⟩,⟨v,hv⟩,⟨O,hO⟩,⟨l,hl⟩,⟨n,hn⟩,⟨b,hb⟩,⟨e,he⟩,G',
    treeDown W _ _ _ _ _ _ _ _ _ _ ⟨_,p₁,_,p₂,_,p₃,_,p₄,_,p₅,_,p₆,_,p₇,p₈⟩,
    ⟨B',w',(assignmentsAbs W D ⟨v,hv⟩ d B' (L.sm _ vk)).mpr hB,
      (rectAbs W D.z B' d w').mpr hw,?_⟩,u',(holdsAbs W G' ⟨t,ht⟩ u').mpr hu⟩
  exact (tableAbs W D sig ⟨a,ha⟩ ⟨r,hr⟩ ⟨v,hv⟩ ⟨O,hO⟩ ⟨l,hl⟩ ⟨n,hn⟩ ⟨b,hb⟩
    d c i j B' w' G' ty (L.sm _ ak)).mpr hG

omit W
open FirstOrder FirstOrder.Language
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {α : Type}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "U2" x:max => some (some x)
local notation "U3" x:max => some (some (some x))
local notation "U4" x:max => some (some (some (some x)))

def output (d c i s t y : α) : Form α := mem y d ⊓ operation i c s t y

def functional (d c i s t : α) : Form α :=
  exist (output (some d) (some c) (some i) (some s) (some t) v0 ⊓
    univ ((output (U2 d) (U2 c) (U2 i) (U2 s) (U2 t) v0).imp (Core.eq v0 v1)))

def total (f d c i : α) : Form α :=
  univ (univ ((Core.eval (U2 f) v1 v0).imp (univ ((Core.Inf.tuple v1 (U3 d) v0).imp
    (functional (U3 d) (U3 c) (U3 i) v2 v0)))))

def segment (T a d c i j : α) : Form α :=
  univ ((mem v0 (some a)).imp (exist (Core.eval (U2 T) v1 v0 ⊓
    trueIn v0 (U2 d) (U2 c) (U2 i) (U2 j))))

/-- Transfer truth together with totality on the declared function arities. This
allows extra symbols in the image language. Predicate tables need only be read
on the relevant tuples, and copyStructure constructs the external reduct. -/
def allSegments (k f T : α) : Form α :=
  univ ((mem v0 (some k)).imp (exist (exist (exist (exist
    (mem v2 v3 ⊓ total (U4 (some f)) v3 v2 v1 ⊓
      segment (U4 (some T)) (U4 (none : Option α)) v3 v2 v1 v0))))))

def Witness (E : M → M → Prop) (f T a : M) :=
  ∃ d c i j, E c d ∧ TotalOn E f d c i ∧
    ∀ x, E x a → ∃ z, graphValue E T x z ∧ TrueCode E z d c i j

lemma totalLaw [Nonempty M] (f d c i : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (total f d c i) s ↔ TotalOn E (s f) (s d) (s c) (s i) := by
  let _ := interpret E
  simp only [total,functional,output,TotalOn,univClause,Formula.realize_imp,realEval,
    rtuple,existClause,Formula.realize_inf,memReal,roperation,eqReal,Option.elim,ExistsUnique]

lemma segmentLaw [Nonempty M] (T a d c i j : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (segment T a d c i j) s ↔
    ∀ x, E x (s a) → ∃ z, graphValue E (s T) x z ∧ TrueCode E z (s d) (s c) (s i) (s j) := by
  let _ := interpret E
  simp only [segment,univClause,Formula.realize_imp,realEval,existClause,Formula.realize_inf,
    memReal,rTrue,Option.elim]

lemma allLaw [Nonempty M] (k f T : α) (s : α → M) :
    satisfies E (allSegments k f T) s ↔ ∀ a, E a (s k) → Witness E (s f) (s T) a := by
  let _ := interpret E
  simp only [Core.satisfies,allSegments,univClause,Formula.realize_imp,existClause,
    Formula.realize_inf,memReal,totalLaw,segmentLaw,Option.elim,Witness,and_assoc]

variable {T h : M}
structure ListData [Nonempty M] (E : M → M → Prop) (k K f p T h : M) : Prop where
  sig : Ssignature E k f p
  fn : graphOn E T k
  ran : isRange E T h
  sub : setIncl E h K
  sym : ∀ x m, graphValue E f x m → E x k
  valid : ∀ z, E z h → Valid E f p z
  pref : ∀ a, E a k → Prefix.smallModel E k K f p T a

lemma expandTotal [Nonempty M] (H : modelsZF E) {g q d c i j : M}
    (sig : Ssignature E k f p) (sf : setIncl E g f) (sp : setIncl E q p)
    (m : Prefix.model E g q d c i j) : TotalOn E f d c i := by
  have law := infinitaryExpansion E H ![k,g,q,f,p,d,c,i,j] 0 1 2 3 4 5 6 7 8
  simp only [Core.satisfies,rsignature,rextendsMap,rstructureOn] at law
  have full : SstructureOn E f p d c i j :=
    (law sig (fun _ _ e => Reduct.extend sf e) (fun _ _ e => Reduct.extend sp e)
      (modelIff.mp m)).1
  exact fun _ _ ev _ ht => operationTotal full ev ht

include W
lemma prefixDown [Nonempty M] (D : HProof.Data E k o) (L : Level E k K)
    (sub : setIncl E K N) (data : ListData E k K f p T h)
    (fn : E f N) (tn : E T N) (a : S) (ha : E a.val k) :
    Witness R ⟨f,fn⟩ ⟨T,tn⟩ a := by
  obtain ⟨A,g,q,d,c,i,j,μ,θ,im,_,_,_,sf,sp,_,_,_,_,_,_,_,_,hd,hc,hi,hj,m,all⟩ :=
    data.pref a.val ha
  let d' : S := ⟨d,sub _ hd⟩
  let c' : S := ⟨c,sub _ hc⟩
  let i' : S := ⟨i,sub _ hi⟩
  let j' : S := ⟨j,sub _ hj⟩
  refine ⟨d',c',i',j',(modelIff.mp m).1,?_,?_⟩
  · intro s l ev u tu
    have raw := (evalAbsolute W.tr ⟨f,fn⟩ s l).mp ev
    obtain ⟨y,⟨hy,op⟩,uy⟩ := expandTotal D.z data.sig sf sp m _ _ raw _
      ((tupleAbs W l d' u).mp tu)
    let Y : S := ⟨y,W.tr _ d'.property _ hy⟩
    refine ⟨Y,⟨hy,(operationAbs W i' c' s u Y).mpr op⟩,?_⟩
    exact fun t ht => Subtype.ext (uy _ ⟨ht.1,(operationAbs W i' c' s u t).mp ht.2⟩)
  · intro x hx
    obtain ⟨z,hz,_⟩ := data.fn.1.2 x.val (D.hk.1.1 _ ha _ hx)
    have zh := (data.ran z).mpr ⟨_,hz⟩
    have zk := data.sub z zh
    let Z : S := ⟨z,sub _ zk⟩
    exact ⟨Z,(evalAbsolute W.tr ⟨T,tn⟩ x Z).mpr hz,
      trueDown W D L sub data.sig Z d' c' i' j' zk hd (data.valid _ zh)
        (holdsIff.mp (all z ((im z).mpr ⟨x.val,hx,hz⟩)).1)⟩

lemma prefixUp [Nonempty M] (D : HProof.Data E k o) (L : Level E k K)
    (data : ListData E k K f p T h) (F U : S) (kn : E k N)
    (ef : SextendsMap E f F.val) (et : SextendsMap E T U.val)
    (fu : ∀ x y z, graphValue E U.val x y → graphValue E U.val x z → y = z)
    (wit : Witness R F U ⟨k,kn⟩) : Sat E f p h := by
  obtain ⟨d,c,i,j,hc,tot,all⟩ := wit
  have raw : TotalOn E f d.val c.val i.val := by
    intro s l ev u tu
    have e := ef _ _ ev
    obtain ⟨sn,ln⟩ := coords W.tr F.property e
    let s' : S := ⟨s,sn⟩
    let l' : S := ⟨l,ln⟩
    obtain ⟨_,_,ar⟩ := data.sig.1
    have sm := byInj D.z D.ac D.hk.1 (ar _ _ ev) (a := l) (inclusionInjection D.z fun _ => id)
    let u' : S := ⟨u,tupleClosed W D l' d sm tu⟩
    obtain ⟨y,⟨hy,op⟩,uy⟩ := tot s' l' ((evalAbsolute W.tr F s' l').mpr e) u'
      ((tupleAbs W l' d u').mpr tu)
    refine ⟨y.val,⟨hy,(operationAbs W i c s' u' y).mp op⟩,?_⟩
    rintro t ⟨ht,top⟩
    let t' : S := ⟨t,W.tr _ d.property _ ht⟩
    exact congrArg Subtype.val (uy t' ⟨ht,(operationAbs W i c s' u' t').mpr top⟩)
  obtain ⟨m,iso,_⟩ := identityIso D.z d.val
  obtain ⟨C,I,J,model,matchData⟩ := copyStructure D.z iso data.sig raw hc j.val
  refine ⟨_,_,_,_,modelIff.mpr model,?_⟩
  intro z hz
  obtain ⟨x,ev⟩ := (data.ran z).mp hz
  let X : S := ⟨x,W.incl _ (dom data.fn ev)⟩
  obtain ⟨Z,e,t⟩ := all X (show E x k from dom data.fn ev)
  have eq := fu _ _ _ (et _ _ ev) ((evalAbsolute W.tr U X Z).mp e)
  subst z
  have v := data.valid _ hz
  have truth := trueUp W D L data.sig Z d c i j (data.sub _ hz) v t
  obtain ⟨_,_,_,_,_,_,_,_,_,tree,ht,ty⟩ := v
  exact holdsIff.mpr (trueCopy D.z matchData tree ht ty truth)
omit W

open Core.LocalPower
variable {B j : M}

/-- Use k itself as the prefix length in the target. Every original list entry
and every original function arity is fixed, even when the lists grow. -/
lemma viaEmbedding [Nonempty M] (D : HProof.Data E k o) (L : Level E k K)
    (data : ListData E k K f p T h) (db : Domain E k K B)
    (fb : E f B) (tb : E T B) (tr : transSet E N)
    (emb : Embedding E k K B N j) : Sat E f p h := by
  obtain ⟨bt,_,kb,bk,bK,bc,bm⟩ := db
  have WB : World E k B := ⟨bt,bk,bc,bm⟩
  obtain ⟨gj,into,el,fixK,fixk,⟨l,kl,_,hk⟩,cn⟩ := emb
  have ln := into _ _ kl
  have kn := tr _ ln _ hk
  let _ : Nonempty (Part E B) := ⟨⟨k,kb⟩⟩
  let _ : Nonempty (Part E N) := ⟨⟨k,kn⟩⟩
  have WN : World E k N := by
    refine ⟨tr,tr k kn,cn,fun hn => ?_⟩
    apply ClosedProof.transfer _ (bm inferInstance)
    intro q hq
    exact (el q default default (fun e => nomatch e)).mp hq
  obtain ⟨F,hF⟩ := (gj.1.1 f).mp fb
  obtain ⟨U,hU⟩ := (gj.1.1 T).mp tb
  let b : Fin 3 → Part E B := ![⟨k,kb⟩,⟨f,fb⟩,⟨T,tb⟩]
  let n : Fin 3 → S := ![⟨l,ln⟩,⟨F,into _ _ hF⟩,⟨U,into _ _ hU⟩]
  have map (i : Fin 3) : graphValue E j (b i).val (n i).val := by
    fin_cases i
    · exact kl
    · exact hF
    · exact hU
  have all : satisfies (PowerProof.rel E B) (allSegments 0 1 2) b :=
    (allLaw _ _ _ _).mpr (fun a ha => prefixDown WB D L bK data fb tb a ha)
  have moved : satisfies R (allSegments 0 1 2) n := (el _ b n map).mp all
  have wit := (allLaw _ _ _ _).mp moved ⟨k,kn⟩ hk
  have ext (i : Fin 3) (a : ∀ x y, graphValue E (b i).val x y → E x k)
      (z : ∀ x y, graphValue E (b i).val x y → E y K) :
      SextendsMap E (b i).val (n i).val := by
    intro x y ev
    have xk := a _ _ ev
    have yK := z _ _ ev
    let v : Fin 3 → Part E B := ![b i,⟨x,bk x xk⟩,⟨y,bK y yK⟩]
    let u : Fin 3 → S := ![n i,⟨x,into _ _ (fixk x xk)⟩,⟨y,into _ _ (fixK y yK)⟩]
    have m (r : Fin 3) : graphValue E j (v r).val (u r).val := by
      fin_cases r
      · exact map i
      · exact fixk _ xk
      · exact fixK _ yK
    have old : satisfies (PowerProof.rel E B) (Core.eval 0 1 2) v :=
      (Codes.Grid.sat_eval ..).mpr ((evalAbsolute bt (v 0) (v 1) (v 2)).mpr ev)
    have new : satisfies R (Core.eval 0 1 2) u := (el _ v u m).mp old
    exact (evalAbsolute tr (u 0) (u 1) (u 2)).mp ((Codes.Grid.sat_eval ..).mp new)
  have old : satisfies (PowerProof.rel E B) (functionGraph 2 0) b :=
    (Core.Hull.graphLaw ..).mpr ((graphAbsolute bt (b 2) (b 0)).mpr data.fn)
  have new : satisfies R (functionGraph 2 0) n := (el _ b n map).mp old
  have fn := (graphAbsolute tr (n 2) (n 0)).mp ((Core.Hull.graphLaw ..).mp new)
  obtain ⟨_,_,ar⟩ := data.sig.1
  exact prefixUp WN D L data (n 1) (n 2) kn
    (ext 1 data.sym (fun x y e => L.incl _ (ar x y e)))
    (ext 2 (fun _ _ e => dom data.fn e) (fun x y e => data.sub _ ((data.ran y).mpr ⟨x,e⟩)))
    (fun _ _ _ => uniq fn) wit

open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

lemma collapsedParam [Nonempty M] (H : modelsZF E) {X r c u : M}
    (edge : ∀ x y, graphValue E r x y ↔ E x X ∧ E y X ∧ E x y)
    (iso : Collapse.setIso E X r B c) (inc : setIncl E K X)
    (fix : ∀ x, E x K → graphValue E c x x) (ux : E u X) (sub : setIncl E u K) :
    E u B := by
  obtain ⟨_,tr,_,tot,ran,_,eqn⟩ := iso
  obtain ⟨z,hz,_⟩ := tot u ux
  have e : z = u := by
    apply extSet H
    intro y
    constructor
    · intro hy
      have yb := tr z ((ran z).mpr ⟨u,hz⟩) y hy
      obtain ⟨t,ht⟩ := (ran y).mp yb
      have tu := ((edge _ _).mp ((eqn _ _ _ _ ht hz).mpr hy)).2.2
      have ty := (tot t (inc _ (sub t tu))).unique (fix _ (sub _ tu)) ht
      exact ty ▸ tu
    · intro hy
      exact (eqn _ _ _ _ (fix _ (sub _ hy)) hz).mp
        ((edge _ _).mpr ⟨inc _ (sub _ hy),ux,hy⟩)
  exact (ran u).mpr ⟨_,e ▸ hz⟩

/-- Put the enumeration and the function arity graph into the hull together.
Their members lie in the fixed level, so collapse preserves both parameters. -/
lemma getDomain [Nonempty M] (D : HProof.Data E k o)
    (hi : satisfies E (stronglyInaccessible ()) (fun _ => k))
    {n} (q : Rel n) (u : Fin n → M) (r : M → M → Prop)
    (hh : hierarchy E r (instanceRel E q u)) (hk : instanceRel E q u k K)
    (L : Level E k K) (data : ListData E k K f p T h) :
    ∃ B, Domain E k K B ∧ E f B ∧ E T B := by
  obtain ⟨P,prog⟩ := internalCodes.{w}
  obtain ⟨mach,laws,rep,_⟩ := prog E D.z o D.ho
  obtain ⟨a,ha⟩ := two D.z f T
  have inj := ClosedProof.smallInj D.z D.hk.1 (HProof.pairSmall D ha)
  obtain ⟨b,ob,_,above,go⟩ := closedHull E D.z D.ac _ _ hi o D.ho mach P laws rep
    q u r hh K hk a inj
  obtain ⟨t,_,bt,it,rt⟩ := above b ob
  obtain ⟨_,_,_,X,s,B,c,_,_,_,_,inc,incK,_,_,_,edge,iso,cb,_,_,fix,cl,kb,kB,KB,bm⟩ :=
    go t bt it rt
  refine ⟨B,⟨iso.2.1,cb,kb,kB,KB,cl,bm⟩,?_,?_⟩
  · apply collapsedParam D.z edge iso incK fix (inc _ ((ha f).mpr (.inl rfl)))
    intro z hz
    obtain ⟨a,fn,ar⟩ := data.sig.1
    obtain ⟨x,_,y,pr⟩ := fn.2 z hz
    have ev : graphValue E f x y := ⟨z,hz,pr⟩
    exact Recode.pairMem L.cl (L.incl _ (data.sym _ _ ev)) (L.incl _ (ar _ _ ev)) pr
  · apply collapsedParam D.z edge iso incK fix (inc _ ((ha T).mpr (.inr rfl)))
    intro z hz
    obtain ⟨x,hx,y,pr⟩ := data.fn.2 z hz
    have yh := (data.ran y).mpr ⟨x,z,hz,pr⟩
    exact Recode.pairMem L.cl (L.incl _ hx) (data.sub y yh) pr

open private Patterns.regReal Patterns.initReal Patterns.treeReal Patterns.heightReal
  Patterns.levelReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalFilter
open private Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

lemma inaccessibleAt [Nonempty M] (s : α → M) (x : α) :
    satisfies E (stronglyInaccessible x) s ↔
    satisfies E (stronglyInaccessible ()) (fun _ => s x) := by
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,Core.strongLimit,
    Patterns.regReal,Patterns.initReal,Core.ball,Core.bex,univClause,existClause,
    Formula.realize_inf,Formula.realize_imp,memReal,Option.elim,Core.twoPower,
    Core.cardinalPow,Core.functionSet,realCard,realGraph,realEval,rNum,rOmega,
    Formula.realize_iff]

lemma treeAt [Nonempty M] (s : α → M) (x : α) (ht : satisfies E (treeProperty x) s) :
    satisfies E (treeProperty ()) (fun _ => s x) := by
  let _ := interpret E
  simpa only [Core.satisfies,Core.treeProperty,Core.kappaTree,Core.treeLevel,
    Core.cofinalBranch,Core.treeChain,Core.subset,Core.empty,Core.ball,Core.bex,
    univClause,existClause,Formula.realize_inf,Formula.realize_sup,Formula.realize_imp,
    Formula.realize_iff,Formula.realize_not,Patterns.initReal,Patterns.treeReal,
    Patterns.heightReal,Patterns.levelReal,Hartogs.ro,memReal,eqReal,realEval,realCard,
    Option.elim] using ht

lemma compactTheory [Nonempty M] (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (x g q a : α)
    (hi : satisfies E (stronglyInaccessible ()) (fun _ => s x))
    (tp : satisfies E (treeProperty ()) (fun _ => s x))
    (th : satisfies E (theory x g q a) s)
    (size : satisfies E (short x a) s ∨ satisfies E (equipotent a x) s)
    (loc : satisfies E (localModels x g q a) s) : satisfies E (satisfiable g q a) s := by
  rcases size with sm|eq
  · let _ := interpret E
    simp only [Core.satisfies,localModels,univClause,Formula.realize_imp,Formula.realize_inf,
      Core.subset,Core.ball,memReal,rshort,rSat,Option.elim] at sm loc ⊢
    exact loc (s a) ⟨fun _ h => h,sm⟩
  have reg := Patterns.regularData H ac hi
  obtain ⟨o,ok,ho⟩ := PowerProof.uncountable hi
  have D : HProof.Data E (s x) o := ⟨H,ac,reg.hk,ho,ok,reg.cf⟩
  obtain ⟨r,V,hier⟩ := cumulativeHierarchy.{w}
  have hh := hier E H Fin.elim0
  obtain ⟨K,hk,_⟩ := hh.2.2.1 (s x) reg.hk.1
  have hi' := (inaccessibleAt (E := E) s x).mpr hi
  have world := Recode.worldOf H ac s x hi' hh hk
  have lev : Level E (s x) K := ⟨world.closed,world.ords,
    ((rankSizes E H ac s x hi' V Fin.elim0 (instanceRel E r Fin.elim0) hh).2 K hk).1⟩
  obtain ⟨_,F,P,U,A,_,_,_,fn,ran,sub,sym,th',_,_,iffSat,pref⟩ :=
    smallPrefixes E H ac s x g q a hi' th eq loc V Fin.elim0 (instanceRel E r Fin.elim0) hh K hk
  obtain ⟨sig,valid⟩ := typedTheory H ![s x,F,P,A] 0 1 2 3 th'
  have data : ListData E (s x) K F P U A :=
    ⟨sig,fn,ran,sub,fun i m h => sym i m (.inl h),valid,pref⟩
  obtain ⟨B,db,fb,tb⟩ := getDomain D hi V Fin.elim0 _ hh hk lev data
  obtain ⟨_,_,_,N,_,j,_,_,_,tr,_,_,_,_,emb⟩ :=
    localEmbedding E H ac (s x) hi tp V Fin.elim0 _ hh K hk B db
  apply iffSat.mpr
  exact (rSat (E := E) (0 : Fin 3) 1 2 ![F,P,A]).mpr (viaEmbedding D lev data db fb tb tr emb)

end CompactProof

open FirstOrder FirstOrder.Language
theorem compactFromTree : Specs.JointFoundations.FND02.compactFromTree_type.{w} := by
  intro M _ E H ac α s k hi tp
  have hi' := (CompactProof.inaccessibleAt (E := E) s k).mp hi
  have tp' := CompactProof.treeAt s k tp
  let _ := interpret E
  simp only [Core.satisfies,weaklyCompact,Formula.realize_inf,univClause,
    Formula.realize_imp,Formula.realize_sup]
  refine ⟨hi,?_⟩
  rintro f p h ⟨⟨th,size⟩,loc⟩
  let v : Option (Option (Option α)) → M :=
    fun i => i.elim h (fun j => j.elim p (fun l => l.elim f s))
  exact CompactProof.compactTheory H ac v (some (some (some k))) (some (some none))
    (some none) none hi' tp' th size loc

end JointFoundations.FND02
