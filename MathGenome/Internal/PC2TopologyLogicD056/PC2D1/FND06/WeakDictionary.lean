import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakDictionary
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakDictionary
open JointFoundations.FND02 FirstOrder.Language WeakRanks WeakCodes
open JointFoundations.FND02.Core (graphOn graphValue isOrdSet setIncl)
open private satAnd satAll satEx satBall satBex satImp satOr satNeg satEq satIff satEval
  satGraph satOrdinal satMem satExact satK from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
variable {α : Type} {M : Type} [Nonempty M] {E : M → M → Prop}
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base
local notation "G" => Core.graphValue
local notation "Inc" => Core.setIncl
local notation "Sat" => Core.satisfies

def Earlier (E : M → M → Prop) (w x y : M) :=
  (Inc E y x ∧ ¬ y = x) ∨
  ∃ i, E i w ∧ ∃ a, E a w ∧ ∃ b, E b w ∧ G E x i a ∧ G E y i b ∧ E a b ∧
    ∀ j, E j i → ∀ c, E c w → G E x j c → G E y j c

theorem satEarlier (w x y : α) (s : α → M) :
    Sat E (before w x y) s ↔ Earlier E (s w) (s x) (s y) := by
  simp only [before,Core.subset,satAnd,satOr,satBex,satBall,satImp,satNeg,satEq,
    satMem,satEval,Option.elim,Earlier,Core.setIncl,and_assoc]

def Lex (E : M → M → Prop) (w x y : M) :=
  ∃ i, E i w ∧ (∀ j, E j i → ∀ c, G E x j c ↔ G E y j c) ∧
    ∃ a, G E x i a ∧ ∀ b, G E y i b → E a b

variable {w t n m x y z i a b : M}
theorem liftVal (h : Inc E x y) (g : G E x i a) : G E y i a := by
  obtain ⟨p,hp,k⟩ := g
  exact ⟨p,h p hp,k⟩

theorem uniqueVal (s : Seq E w n x) (g : G E x i a) (k : G E x i b) : a = b :=
  (s.2 i (entryBound s.1 g).1).unique ⟨(entryBound s.1 g).2,g⟩ ⟨(entryBound s.1 k).2,k⟩

theorem incl (H : Weak E) (s : Seq E w n x)
    (h : ∀ j, E j n → ∀ c, G E x j c → G E y j c) : Inc E x y := by
  intro p hp
  obtain ⟨j,hj,c,_,k⟩ := s.1 p hp
  obtain ⟨q,hq,l⟩ := h j hj c ⟨p,hp,k⟩
  exact (pairWeak H j c).unique l k ▸ hq

theorem agrees (s : Seq E w n x) (r : Seq E w m y) (hi : E i n)
    (h : ∀ c, G E x i c → G E y i c) : ∀ c, G E x i c ↔ G E y i c := by
  obtain ⟨a,_,ga⟩ := (s.2 i hi).exists
  exact fun c => ⟨h c,fun gc => uniqueVal r (h a ga) gc ▸ ga⟩

theorem lexIff (H : Weak E) (hw : Omega E w) (hn : E n w) (hm : E m w)
    (s : Seq E w n x) (r : Seq E w m y) :
    Earlier E w x y ↔ Lex E w x y := by
  have nf := natFacts H hw
  constructor
  · rintro (⟨sub,ne⟩|⟨i,hi,a,_,b,_,ga,gb,lt,h⟩)
    · have mn : E m n := by
        by_contra no
        apply ne
        apply extWeak H
        have rev : Inc E x y := by
          apply incl H s
          intro j hj c gc
          have jm : E j m := by
            rcases ordCompare H (nf n hn).1 (nf m hm).1 with e|e|e
            · exact e ▸ hj
            · exact (nf m hm).1.1 n e j hj
            · exact (no e).elim
          exact (agrees r s jm (fun _ => liftVal sub) c).mpr gc
        exact fun p => ⟨sub p,rev p⟩
      obtain ⟨a,_,ga⟩ := (s.2 m mn).exists
      exact ⟨m,hm,fun j hj c => (agrees r s hj (fun _ => liftVal sub) c).symm,
        a,ga,fun _ gb => (noCycle H m m (entryBound r.1 gb).1 (entryBound r.1 gb).1).elim⟩
    · exact ⟨i,hi,fun j hj => agrees s r ((nf n hn).1.1 i (entryBound s.1 ga).1 j hj)
        (fun c gc => h j hj c (entryBound s.1 gc).2 gc),
        a,ga,fun _ g => uniqueVal r gb g ▸ lt⟩
  · rintro ⟨i,hi,eq,a,ga,lt⟩
    by_cases e : E i m
    · obtain ⟨b,hb,gb⟩ := (r.2 i e).exists
      exact .inr ⟨i,hi,a,(entryBound s.1 ga).2,b,hb,ga,gb,lt b gb,
        fun j hj c _ => (eq j hj c).mp⟩
    · left
      constructor
      · apply incl H r
        intro j hj c gc
        have ji : E j i := by
          rcases ordCompare H (nf m hm).1 (nf i hi).1 with p|p|p
          · exact p ▸ hj
          · exact (nf i hi).1.1 m p j hj
          · exact (e p).elim
        exact (eq j ji c).mpr gc
      · rintro rfl
        exact e (entryBound r.1 ga).1

theorem lexTotal (H : Weak E) (hw : Omega E w) (hn : E n w) (hm : E m w)
    (s : Seq E w n x) (r : Seq E w m y) :
    x = y ∨ Lex E w x y ∨ Lex E w y x := by
  have nf := natFacts H hw
  obtain ⟨d,hd⟩ := subsetWeak H (Core.univ
    ((Core.eval (u2 (0 : Fin 2)) v1 v0).iff (Core.eval (u2 1) v1 v0))).not ![x,y] w
    (fun i => ¬ ∀ c, G E x i c ↔ G E y i c)
    (by intro i; simp only [satNeg,satAll,satIff,satEval,Option.elim]; rfl)
  by_cases ne : ∃ i, E i d
  · obtain ⟨i,hi,minI⟩ := minimalWeak H d ne
    obtain ⟨iw,diff⟩ := (hd i).mp hi
    have eq (j) (hj : E j i) : ∀ c, G E x j c ↔ G E y j c := by
      by_contra h
      exact minI j ((hd j).mpr ⟨(nf i iw).2 j hj,h⟩) hj
    have rev := fun j hj c => (eq j hj c).symm
    right
    by_cases ix : E i n
    · obtain ⟨a,ha,ga⟩ := (s.2 i ix).exists
      by_cases iy : E i m
      · obtain ⟨b,hb,gb⟩ := (r.2 i iy).exists
        rcases ordCompare H (nf a ha).1 (nf b hb).1 with e|e|e
        · subst b
          exact (diff (agrees s r ix (fun _ k => uniqueVal s ga k ▸ gb))).elim
        · exact .inl ⟨i,iw,eq,a,ga,fun _ k => uniqueVal r gb k ▸ e⟩
        · exact .inr ⟨i,iw,rev,b,gb,fun _ k => uniqueVal s ga k ▸ e⟩
      · exact .inl ⟨i,iw,eq,a,ga,fun _ k => (iy (entryBound r.1 k).1).elim⟩
    · by_cases iy : E i m
      · obtain ⟨b,_,gb⟩ := (r.2 i iy).exists
        exact .inr ⟨i,iw,rev,b,gb,fun _ k => (ix (entryBound s.1 k).1).elim⟩
      · exact (diff fun _ => ⟨fun k => (ix (entryBound s.1 k).1).elim,
          fun k => (iy (entryBound r.1 k).1).elim⟩).elim
  · have eq (i) (hi : E i w) : ∀ c, G E x i c ↔ G E y i c := by
      by_contra h
      exact ne ⟨i,(hd i).mpr ⟨hi,h⟩⟩
    exact .inl (extWeak H fun p =>
      ⟨incl H s (fun j hj c => (eq j ((nf n hn).2 j hj) c).mp) p,
       incl H r (fun j hj c => (eq j ((nf m hm).2 j hj) c).mpr) p⟩)

theorem lexTrans (H : Weak E) (hw : Omega E w) (s : Seq E w n z)
    (h : Lex E w x y) (k : Lex E w y z) : Lex E w x z := by
  obtain ⟨i,hi,eq,a,ga,lt⟩ := h
  obtain ⟨j,hj,eq',b,gb,lt'⟩ := k
  have nf := natFacts H hw
  rcases ordCompare H (nf i hi).1 (nf j hj).1 with e|e|e
  · subst j
    exact ⟨i,hi,fun u hu c => (eq u hu c).trans (eq' u hu c),a,ga,
      fun c gc => (nf c (entryBound s.1 gc).2).1.1 b (lt' c gc) a (lt b gb)⟩
  · exact ⟨i,hi,fun u hu c =>
      (eq u hu c).trans (eq' u ((nf j hj).1.1 i e u hu) c),a,ga,
      fun c gc => lt c ((eq' i e c).mpr gc)⟩
  · exact ⟨j,hj,fun u hu c =>
      (eq u ((nf i hi).1.1 j e u hu) c).trans (eq' u hu c),b,(eq j e b).mpr gb,lt'⟩

theorem child (H : Weak E) (hw : Omega E w) (ht : Tree E w w t)
    (hn : E n w) (s : Seq E w n z) (hx : E x t) (sub : Inc E z x) (ga : G E x n a) :
    ∃ u, E u t ∧ Step E z u ∧ Inc E u x ∧ G E u n a ∧
      ∀ y, Inc E z y → G E y n a → Inc E u y := by
  obtain ⟨m,hm,f,restr⟩ := ht x hx
  have nm := (entryBound f.1 ga).1
  obtain ⟨k,hk,sk⟩ := hw.1.2 n hn
  have nf := natFacts H hw
  have km : Inc E k m := fun i hi =>
    ((sk i).mp hi).elim (fun e => (nf m hm).1.1 n nm i e) (fun e => e.symm ▸ nm)
  obtain ⟨u,hu,ru⟩ : ∃ u, E u t ∧ Restr E x k u := by
    rcases ordCompare H (nf k hk).1 (nf m hm).1 with e|e|e
    · subst k
      refine ⟨x,hx,fun p => ⟨fun hp => ?_,fun h => h.1⟩⟩
      obtain ⟨j,hj,c,_,l⟩ := f.1 p hp
      exact ⟨hp,j,hj,c,l⟩
    · exact restr k e
    · exact (noCycle H m m (km m e) (km m e)).elim
  have gu (i c) : G E u i c ↔ E i k ∧ G E x i c := by
    constructor
    · rintro ⟨p,hp,l⟩
      obtain ⟨h,j,hj,b,r⟩ := (ru p).mp hp
      obtain ⟨rfl,rfl⟩ := pairCoords l r
      exact ⟨hj,p,h,l⟩
    · rintro ⟨hi,p,hp,l⟩
      exact ⟨p,(ru p).mpr ⟨hp,i,hi,c,l⟩,l⟩
  have du : Dom E u k := by
    intro i
    constructor
    · intro hi
      obtain ⟨c,g⟩ := (seqDom f i).mp (km i hi)
      exact ⟨c,(gu i c).mpr ⟨hi,g⟩⟩
    · rintro ⟨c,g⟩
      exact ((gu i c).mp g).1
  have zu : Inc E z u := incl H s fun i hi c g =>
    (gu i c).mpr ⟨(sk i).mpr (.inl hi),liftVal sub g⟩
  refine ⟨u,hu,⟨zu,n,seqDom s,k,du,sk⟩,fun p hp => ((ru p).mp hp).1,
    (gu n a).mpr ⟨(sk n).mpr (.inr rfl),ga⟩,?_⟩
  intro y zy gy
  obtain ⟨l,_,fu,_⟩ := ht u hu
  apply incl H fu
  intro i _ c gc
  obtain ⟨hi,g⟩ := (gu i c).mp gc
  rcases (sk i).mp hi with e|rfl
  · exact liftVal zy ((agrees s f e (fun _ => liftVal sub) c).mpr g)
  · exact uniqueVal f ga g ▸ gy

theorem coneDigit (H : Weak E) (hw : Omega E w) (hn : E n w) (hm : E m w)
    (s : Seq E w n z) (f : Seq E w m x) {l : M} (g : Seq E w l y)
    (zx : Inc E z x) (zy : Inc E z y) (lt : Lex E w x y) :
    ∃ a, G E x n a ∧ ∀ b, G E y n b → a = b ∨ E a b := by
  obtain ⟨i,hi,eq,c,gc,k⟩ := lt
  have nf := natFacts H hw
  rcases ordCompare H (nf i hi).1 (nf n hn).1 with e|e|e
  · subst i
    exact ⟨c,gc,fun b gb => .inr (k b gb)⟩
  · have h := liftVal zy ((agrees s f e (fun _ => liftVal zx) c).mpr gc)
    exact (noCycle H c c (k c h) (k c h)).elim
  · obtain ⟨a,_,ga⟩ := (f.2 n ((nf m hm).1.1 i (entryBound f.1 gc).1 n e)).exists
    exact ⟨a,ga,fun b gb => .inl (uniqueVal g ((eq n e a).mp ga) gb)⟩

def Bad (E : M → M → Prop) (d r z : M) :=
  (∃ x, E x d ∧ Inc E z x) ∧
  ∀ x, E x d → Inc E z x → ∃ y, E y d ∧ Inc E z y ∧ G E r x y

def badForm (d r z : α) : Form α :=
  Core.bex d (Core.subset (u1 z) v0) ⊓
    Core.ball d ((Core.subset (u1 z) v0).imp
      (Core.bex (u1 d) (Core.subset (u2 z) v0 ⊓ Core.eval (u2 r) v1 v0)))

theorem satBad (d r z : α) (s : α → M) :
    Sat E (badForm d r z) s ↔ Bad E (s d) (s r) (s z) := by
  simp only [badForm,Core.subset,satBex,satAnd,satBall,satMem,satImp,satEval,
    Option.elim,Bad,Core.setIncl]

variable {d r : M}
theorem descend (H : Weak E) (hw : Omega E w) (ht : Tree E w w t)
    (sub : Inc E d t) (hr : ∀ x, E x t → ∀ y, E y t → (G E r x y ↔ Lex E w y x))
    (hz : E z t) (bad : Bad E d r z) : ∃ u, E u t ∧ Bad E d r u ∧ Step E z u := by
  obtain ⟨n,hn,s,_⟩ := ht z hz
  obtain ⟨digits,spec⟩ := subsetWeak H (Core.bex (u1 (0 : Fin 3))
    (Core.subset (u2 1) v0 ⊓ Core.eval v0 (u2 2) v1)) ![d,z,n] w
    (fun a => ∃ x, E x d ∧ Inc E z x ∧ G E x n a)
    (by intro a; simp only [satBex,satAnd,Core.subset,satBall,satMem,satEval,Option.elim]; rfl)
  have ne : ∃ a, E a digits := by
    obtain ⟨x,hx,zx⟩ := bad.1
    obtain ⟨y,hy,zy,lt⟩ := bad.2 x hx zx
    obtain ⟨m,hm,f,_⟩ := ht y (sub y hy)
    obtain ⟨l,_,g,_⟩ := ht x (sub x hx)
    obtain ⟨a,ga,_⟩ := coneDigit H hw hn hm s f g zy zx
      ((hr x (sub x hx) y (sub y hy)).mp lt)
    exact ⟨a,(spec a).mpr ⟨(entryBound f.1 ga).2,y,hy,zy,ga⟩⟩
  obtain ⟨a,ha,minA⟩ := minimalWeak H digits ne
  obtain ⟨_,x,hx,zx,ga⟩ := (spec a).mp ha
  obtain ⟨u,hu,step,ux,gu,cone⟩ := child H hw ht hn s (sub x hx) zx ga
  refine ⟨u,hu,⟨⟨x,hx,ux⟩,?_⟩,step⟩
  intro v hv uv
  have zv : Inc E z v := fun p hp => uv p (step.1 p hp)
  obtain ⟨y,hy,zy,lt⟩ := bad.2 v hv zv
  obtain ⟨m,hm,f,_⟩ := ht y (sub y hy)
  obtain ⟨l,_,g,_⟩ := ht v (sub v hv)
  obtain ⟨b,gb,cmp⟩ := coneDigit H hw hn hm s f g zy zv
    ((hr v (sub v hv) y (sub y hy)).mp lt)
  refine ⟨y,hy,cone y zy ?_,lt⟩
  rcases cmp a (liftVal uv gu) with e|e
  · exact e ▸ gb
  · exact (minA b ((spec b).mpr ⟨(entryBound f.1 gb).2,y,hy,zy,gb⟩) e).elim

theorem lexMinimal (H : Weak E) (hw : Omega E w) (ht : Tree E w w t)
    (root : ∃ z, E z t ∧ WeakRanks.Empty E z) (np : ¬ ∃ x, Play E w w t x)
    (hr : ∀ x, E x t → ∀ y, E y t → (G E r x y ↔ Lex E w y x)) :
    MinimalOn E t r := by
  intro d sub ne
  by_contra no
  obtain ⟨b,hb⟩ := subsetWeak H (badForm (u1 (0 : Fin 2)) (u1 1) v0) ![d,r] t
    (Bad E d r) (by intro z; exact satBad ..)
  obtain ⟨z,hz,empty⟩ := root
  have base (x) : Inc E z x := fun p hp => (empty p hp).elim
  obtain ⟨x,hx⟩ := ne
  have bz : E z b := by
    refine (hb z).mpr ⟨hz,⟨x,hx,base x⟩,?_⟩
    intro v hv _
    by_contra stop
    exact no ⟨v,hv,fun y hy e => stop ⟨y,hy,base y,e⟩⟩
  obtain ⟨edgesR,hed⟩ := edges H t
  obtain ⟨v,hv,terminal⟩ := treeMinimal H hw ht np hed b
    (fun i hi => ((hb i).mp hi).1) ⟨z,bz⟩
  obtain ⟨vt,bad⟩ := (hb v).mp hv
  obtain ⟨u,hu,bu,step⟩ := descend H hw ht sub hr vt bad
  exact terminal u ((hb u).mpr ⟨hu,bu⟩) ((hed v vt u hu).mpr step)

theorem dictionaryGraph (H : Weak E) (w t : M) :
    ∃ r, ∀ x, E x t → ∀ y, E y t → (G E r x y ↔ Earlier E w y x) := by
  let p : BinaryForm (Fin 1) := before (u2 0) v0 v1
  have h := (SetProof.consequence.{0} _ _).mp (relations p) M E H
  have k := (closeInputSemantics E _).mp h t (fun _ => w)
  simp only [satAll,satEx,satExact,satBex,satAnd,satK,satApply,p,satEarlier,
    Option.elim,Function.comp_def] at k
  obtain ⟨r,spec⟩ := k t
  refine ⟨r,fun x hx y hy => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,kp⟩
    obtain ⟨i,_,j,_,lp,e⟩ := (spec z).mp hz
    obtain ⟨rfl,rfl⟩ := pairCoords kp lp
    exact e
  · intro e
    obtain ⟨z,kp,_⟩ := pairWeak H x y
    exact ⟨z,(spec z).mpr ⟨x,hx,y,hy,kp,e⟩,kp⟩

theorem result : WeakTheory.provable orderSentence := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [orderSentence,syntaxTree,dictionary,wellOrder,Core.subset,Core.empty,
    satAll,satImp,satAnd,satOmega,satTree,satBex,satEx,satNeg,satPlay,satBall,
    satIff,satEval,satEarlier,satOr,satEq,satMem,Option.elim]
  rintro w t ⟨hw,⟨ht,root⟩,np⟩
  obtain ⟨r,hr⟩ := dictionaryGraph H w t
  have lex (x) (hx : E x t) (y) (hy : E y t) : G E r x y ↔ Lex E w y x := by
    obtain ⟨n,hn,s,_⟩ := ht y hy
    obtain ⟨m,hm,f,_⟩ := ht x hx
    exact (hr x hx y hy).trans (lexIff H hw hn hm s f)
  refine ⟨r,hr,?_,?_⟩
  · intro x hx y hy
    obtain ⟨n,hn,s,_⟩ := ht x hx
    obtain ⟨m,hm,f,_⟩ := ht y hy
    constructor
    · rcases lexTotal H hw hn hm s f with e|e|e
      · exact .inl (.inl e)
      · exact .inr ((lex y hy x hx).mpr e)
      · exact .inl (.inr ((lex x hx y hy).mpr e))
    · rintro z hz ⟨xy,yz⟩
      exact (lex x hx z hz).mpr (lexTrans H hw s ((lex y hy z hz).mp yz)
        ((lex x hx y hy).mp xy))
  · rintro d ⟨sub,nonempty⟩
    apply lexMinimal H hw ht root np lex d sub
    by_contra no
    exact nonempty (fun x hx => no ⟨x,hx⟩)

end PC2D1.FND06.WeakDictionary
