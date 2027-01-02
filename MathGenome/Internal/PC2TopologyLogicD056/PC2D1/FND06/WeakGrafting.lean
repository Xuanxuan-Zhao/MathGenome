import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakGrafting
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakGrafting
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

def Inj (E : M → M → Prop) (d w f : M) :=
  Seq E w d f ∧ ∀ x, E x d → ∀ y, E y d → ∀ i, E i w →
    graphValue E f x i ∧ graphValue E f y i → x = y

theorem satInj (d w f : α) (s : α → M) :
    Core.satisfies E (injects d w f) s ↔ Inj E (s d) (s w) (s f) := by
  simp only [injects,satAnd,satSequence,satBall,satImp,satEval,satEq,Option.elim,Inj]

omit [Nonempty M] in
theorem seqGraph {d w f : M} (g : graphOn E f d)
    (h : ∀ x, E x d → ∃ i, E i w ∧ graphValue E f x i) : Seq E w d f := by
  constructor
  · intro z hz
    obtain ⟨x,hx,i,hp⟩ := g.2 z hz
    obtain ⟨j,hj,hg⟩ := h x hx
    have eq := (g.1.2 x hx).unique hg ⟨z,hz,hp⟩
    exact ⟨x,hx,i,eq ▸ hj,hp⟩
  · intro x hx
    obtain ⟨i,hi,hg⟩ := h x hx
    exact ⟨i,⟨hi,hg⟩,fun _ k => (g.1.2 x hx).unique k.2 hg⟩

def Supply (E : M → M → Prop) (w t : M) :=
  ∀ i, isOrdSet E i ∧ (∃ j, Inj E i w j) → ∃ d, Succ E i d ∧ ∃ f, graphOn E f d ∧
    ∀ k, E k d → ∃ b, graphValue E f k b ∧
      ∀ z, E z b ↔ E z t ∨ ∃ n, E n k ∧ ∃ u, graphValue E f n u ∧ setIncl E z u

theorem satSupply (w t : α) (s : α → M) :
    Core.satisfies E (supply w t) s ↔ Supply E (s w) (s t) := by
  simp only [supply,countable,iteration,Core.successor,Core.subset,satAll,satEx,satBall,
    satBex,satExact,satGraph,satAnd,satImp,satInj,satOrdinal,satEval,satIff,satOr,
    satMem,satEq,Option.elim,Supply,Succ,setIncl]

theorem omegaOrd (H : Weak E) {w : M} (hw : Omega E w) : isOrdSet E w :=
  ordWeak H (fun n hn => (natFacts H hw n hn).2) (fun n hn => (natFacts H hw n hn).1.1)
    (fun n hn k hk => ordCompare H (natFacts H hw n hn).1 (natFacts H hw k hk).1)

theorem idInj (H : Weak E) (w : M) : ∃ j, Inj E w w j := by
  obtain ⟨j,hj,h⟩ := graphWeak H (n := 0) (Core.eq v1 v0) Fin.elim0 w w
    (fun x y => x = y) (fun _ _ => satEq ..)
    (fun x hx => ⟨x,⟨hx,rfl⟩,fun _ hh => hh.2.symm⟩)
  have val (x : M) (hx : E x w) : graphValue E j x x := by
    obtain ⟨_,_,g,rfl⟩ := h x hx
    exact g
  refine ⟨j,seqGraph hj (fun x hx => ⟨x,hx,val x hx⟩),?_⟩
  rintro x hx y hy i _ ⟨gx,gy⟩
  exact ((hj.1.2 x hx).unique (val x hx) gx).trans ((hj.1.2 y hy).unique gy (val y hy))

def Test (E : M → M → Prop) (d c l p h x : M) :=
  (E x c ∧ ∃ y, E y d ∧ Step E x y ∧ ¬ E y h) ∨
  (¬ E x c ∧ ((∃ y, E y d ∧ Step E x y ∧ E y h) ∨
    (¬ (∃ y, E y d ∧ Step E x y)) ∧ ∃ i, E i p ∧ graphValue E l x i))

theorem satTest (d c l p h x : α) (s : α → M) :
    Core.satisfies E (test d c l p h x) s ↔ Test E (s d) (s c) (s l) (s p) (s h) (s x) := by
  simp only [test,satAnd,satOr,satBex,satMem,satNeg,satStep,satEval,Option.elim,Test]

def Code (E : M → M → Prop) (w t d c l : M) :=
  ((((Tree E w w d ∧ ∃ x, E x d ∧ Empty E x) ∧ ¬ ∃ x, Play E w w d x) ∧ setIncl E c d) ∧
    ∀ x, E x c → ∃ y, E y d ∧ Step E x y ∧ ∀ z, E z d → Step E x z → z = y) ∧
  ∀ z, E z l → ∃ x, E x d ∧ ∃ i, E i t ∧ Core.kuratowski E x i z

def Accept (E : M → M → Prop) (d c l p : M) :=
  ∃ h, (setIncl E h d ∧ ∀ x, E x d → (E x h ↔ Test E d c l p h x)) ∧
    ∃ x, E x h ∧ Empty E x

def Coded (E : M → M → Prop) (w t B A : M) :=
  ∃ d c l, Code E w t d c l ∧ ∀ p, E p A ↔ E p B ∧ Accept E d c l p

theorem satCoded (w t B A : α) (s : α → M) :
    Core.satisfies E (coded w t B A) s ↔ Coded E (s w) (s t) (s B) (s A) := by
  simp only [coded,code,syntaxTree,represents,truth,Core.subset,Core.empty,satEx,satAll,
    satAnd,satBall,satBex,satImp,satMem,satEq,satIff,satNeg,satExact,satTree,satPlay,
    satStep,satK,satTest,Option.elim,Coded,Code,Accept,WeakRanks.Empty,setIncl]


open JointFoundations.FND02.Core (kuratowski)
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))
local notation "u6" x:max => some (some (some (some (some (some x)))))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
variable {w t z i j k n m a b d c l f g x y : M}

theorem emptyEq (H : Weak E) (h : Empty E x) (e : Empty E y) : x = y :=
  extWeak H fun i => iff_of_false (h i) (e i)

theorem succEq (H : Weak E) (h : Succ E n x) (e : Succ E n y) : x = y :=
  extWeak H fun i => (h i).trans (e i).symm

theorem predEq (H : Weak E) (h : Succ E x n) (e : Succ E y n) : x = y := by
  rcases (e x).mp ((h x).mpr (.inr rfl)) with xy|eq
  · rcases (h y).mp ((e y).mpr (.inr rfl)) with yx|eq
    · exact (noCycle H x y xy yx).elim
    exact eq.symm
  exact eq

omit [Nonempty M] in
theorem nonzero (s : Succ E i j) (e : Empty E j) : False :=
  e i ((s i).mpr (.inr rfl))

omit [Nonempty M] in
theorem uniqueVal (h : Seq E a n f) (p : graphValue E f i x)
    (q : graphValue E f i y) : x = y :=
  (h.2 i (entryBound h.1 p).1).unique ⟨(entryBound h.1 p).2,p⟩ ⟨(entryBound h.1 q).2,q⟩

def Small (E : M → M → Prop) (w a : M) := isOrdSet E a ∧ ∃ f, Inj E a w f

theorem larger (H : Weak E) (hw : Omega E w) (ha : Small E w a) :
    ∃ b, Small E w b ∧ Succ E a b := by
  obtain ⟨o,f,hf⟩ := ha
  obtain ⟨u,hu⟩ := (pairingSemantics E).mp
    (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) a a
  obtain ⟨b,hb⟩ := unionWeak H a u
  have sb : Succ E a b := by intro x; simp only [hb,hu,or_self]
  have ord (x : M) (hx : E x b) : isOrdSet E x :=
    ((sb x).mp hx).elim (ordMember o) (fun e => e.symm ▸ o)
  refine ⟨b,⟨ordWeak H ?_ (fun x hx => (ord x hx).1)
      (fun x hx y hy => ordCompare H (ord x hx) (ord y hy)),?_⟩,sb⟩
  · intro x hx y hy
    exact (sb y).mpr (.inl (((sb x).mp hx).elim (fun h => o.1 x h y hy) (fun e => e ▸ hy)))
  let R := fun x y => (x = a ∧ Empty E y) ∨ ∃ i, graphValue E f x i ∧ Succ E i y
  have inj {x y i : M} (hx : R x i) (hy : R y i) : x = y := by
    rcases hx with ⟨rfl,e⟩|⟨j,hj,sj⟩ <;> rcases hy with ⟨eq,e'⟩|⟨k,hk,sk⟩
    · exact eq.symm
    · exact (nonzero sk e).elim
    · exact (nonzero sj e').elim
    obtain rfl := predEq H sj sk
    exact hf.2 x (entryBound hf.1.1 hj).1 y (entryBound hf.1.1 hk).1 j
      (entryBound hf.1.1 hj).2 ⟨hj,hk⟩
  have hu' (x : M) (hx : E x b) : ∃! y, E y w ∧ R x y := by
    rcases (sb x).mp hx with h|rfl
    · obtain ⟨i,hi,gi⟩ := (hf.1.2 x h).exists
      obtain ⟨j,hj,sj⟩ := hw.1.2 i hi
      refine ⟨j,⟨hj,.inr ⟨i,gi,sj⟩⟩,?_⟩
      rintro y ⟨_,⟨rfl,_⟩|⟨k,gk,sk⟩⟩
      · exact (noCycle H _ _ h h).elim
      obtain rfl := uniqueVal hf.1 gi gk
      exact succEq H sk sj
    · obtain ⟨z,hz,ez⟩ := hw.1.1
      refine ⟨z,⟨hz,.inl ⟨rfl,ez⟩⟩,?_⟩
      rintro y ⟨_,⟨_,e⟩|⟨k,gk,_⟩⟩
      · exact emptyEq H e ez
      have h := (entryBound hf.1.1 gk).1
      exact (noCycle H _ _ h h).elim
  obtain ⟨g,hg,r⟩ := graphWeak H
    ((Core.eq v1 (u2 (0 : Fin 2)) ⊓ Core.empty v0) ⊔
      Core.exist (Core.eval (u3 1) v2 v0 ⊓ Core.successor v0 v1)) ![a,f] b w R
    (by intro x y; simp only [satOr,satAnd,satEq,Core.empty,satAll,satNeg,satMem,
      satEx,satEval,Core.successor,satIff,Option.elim]; rfl) hu'
  refine ⟨g,seqGraph hg (fun x hx => ?_),?_⟩
  · obtain ⟨i,hi,gi,_⟩ := r x hx
    exact ⟨i,hi,gi⟩
  rintro x hx y hy i _ ⟨gx,gy⟩
  obtain ⟨j,_,gj,rj⟩ := r x hx
  obtain ⟨k,_,gk,rk⟩ := r y hy
  obtain rfl := (hg.1.2 x hx).unique gx gj
  obtain rfl := (hg.1.2 y hy).unique gy gk
  exact inj rj rk


def Above (E : M → M → Prop) (a b : M) :=
  setIncl E a b ∧ ∀ x, setIncl E x a → E x b

omit [Nonempty M] in
theorem pairBound (h : Above E a b) (k : Above E b c) (hx : E x a) (hy : E y a)
    (p : kuratowski E x y z) : E z c := by
  obtain ⟨s,hs,u,hu,hz⟩ := p
  apply k.2
  intro v hv
  rcases (hz v).mp hv with rfl|rfl
  · exact h.2 _ fun i hi => ((hs i).mp hi).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hx)
  exact h.2 _ fun i hi => ((hu i).mp hi).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

/- At level ω all finite ordinals and tokens are available. Two more levels
form ordered pairs and a third contains strings. Two further levels form
string-token pairs, and one final level contains all three code fields. -/
theorem bounds (H : Weak E) (hw : Omega E w) (hs : Supply E w t) :
    ∃ b, ∀ d c l, Code E w t d c l → E d b ∧ E c b ∧ E l b := by
  have ho0 : Small E w w := ⟨omegaOrd H hw,idInj H w⟩
  obtain ⟨o1,ho1,s1⟩ := larger H hw ho0
  obtain ⟨o2,ho2,s2⟩ := larger H hw ho1
  obtain ⟨o3,ho3,s3⟩ := larger H hw ho2
  obtain ⟨o4,ho4,s4⟩ := larger H hw ho3
  obtain ⟨o5,ho5,s5⟩ := larger H hw ho4
  obtain ⟨o6,ho6,s6⟩ := larger H hw ho5
  obtain ⟨D,sD,f,hf,lv⟩ := hs o6 ho6
  have h6 := (sD o6).mpr (.inr rfl)
  have tr : Core.transSet E D := by
    intro x hx y hy
    exact (sD y).mpr (.inl (((sD x).mp hx).elim (fun h => ho6.1.1 x h y hy) (fun e => e ▸ hy)))
  have h5 := tr o6 h6 o5 ((s6 _).mpr (.inr rfl))
  have h4 := tr o5 h5 o4 ((s5 _).mpr (.inr rfl))
  have h3 := tr o4 h4 o3 ((s4 _).mpr (.inr rfl))
  have h2 := tr o3 h3 o2 ((s3 _).mpr (.inr rfl))
  have h1 := tr o2 h2 o1 ((s2 _).mpr (.inr rfl))
  have h0 := tr o1 h1 w ((s1 _).mpr (.inr rfl))
  have inc {i j u v : M} (hi : E i D) (hj : E j D) (ij : E i j)
      (gu : graphValue E f i u) (gv : graphValue E f j v) : Above E u v := by
    obtain ⟨r,gr,hr⟩ := lv i hi
    obtain ⟨s,gs,ht⟩ := lv j hj
    obtain rfl := (hf.1.2 i hi).unique gu gr
    obtain rfl := (hf.1.2 j hj).unique gv gs
    have oj : isOrdSet E j := ((sD j).mp hj).elim (ordMember ho6.1) (fun e => e.symm ▸ ho6.1)
    refine ⟨?_,fun x hx => (ht x).mpr (.inr ⟨i,ij,u,gu,hx⟩)⟩
    intro x hx
    apply (ht x).mpr
    rcases (hr x).mp hx with h|⟨k,hk,p⟩
    · exact .inl h
    exact .inr ⟨k,oj.1 i ij k hk,p⟩
  have first : ∀ n, E n w → ∀ u, graphValue E f n u → setIncl E n u := by
    apply inductionWeak H hw (Core.univ ((Core.eval (u2 (0 : Fin 1)) v1 v0).imp
      (Core.subset v1 v0))) ![f] (fun n => ∀ u, graphValue E f n u → setIncl E n u)
      (by intro n; simp only [satAll,satImp,satEval,Core.subset,satBall,satMem,Option.elim]; rfl)
    · exact fun z ez _ _ i hi => (ez i hi).elim
    intro n k hn sk ih v gv
    obtain ⟨j,hj,sj⟩ := hw.1.2 n hn
    obtain rfl := succEq H sk sj
    obtain ⟨u,gu,_⟩ := lv n (tr w h0 n hn)
    have ab := inc (tr w h0 n hn) (tr w h0 k hj) ((sk n).mpr (.inr rfl)) gu gv
    intro x hx
    rcases (sk x).mp hx with h|rfl
    · exact ab.1 x (ih u gu x h)
    exact ab.2 _ (ih u gu)
  obtain ⟨b0,g0,hb⟩ := lv w h0
  have sub : setIncl E w b0 := by
    intro n hn
    obtain ⟨u,gu,_⟩ := lv n (tr w h0 n hn)
    exact (hb n).mpr (.inr ⟨n,hn,u,gu,first n hn u gu⟩)
  obtain ⟨b1,g1,hb1⟩ := lv o1 h1
  have a1 := inc h0 h1 ((s1 _).mpr (.inr rfl)) g0 g1
  obtain ⟨b2,g2,hb2⟩ := lv o2 h2
  have a2 := inc h1 h2 ((s2 _).mpr (.inr rfl)) g1 g2
  obtain ⟨b3,g3,hb3⟩ := lv o3 h3
  have a3 := inc h2 h3 ((s3 _).mpr (.inr rfl)) g2 g3
  obtain ⟨b4,g4,hb4⟩ := lv o4 h4
  have a4 := inc h3 h4 ((s4 _).mpr (.inr rfl)) g3 g4
  obtain ⟨b5,g5,hb5⟩ := lv o5 h5
  have a5 := inc h4 h5 ((s5 _).mpr (.inr rfl)) g4 g5
  obtain ⟨b6,g6,hb6⟩ := lv o6 h6
  have a6 := inc h5 h6 ((s6 _).mpr (.inr rfl)) g5 g6
  refine ⟨b6,?_⟩
  intro d c l hc
  have sd : setIncl E d b3 := by
    intro s hs'
    obtain ⟨n,hn,sq,_⟩ := hc.1.1.1.1.1 s hs'
    apply a3.2
    intro p hp
    obtain ⟨i,hi,y,hy,kp⟩ := sq.1 p hp
    exact pairBound a1 a2 (sub i ((natFacts H hw n hn).2 i hi)) (sub y hy) kp
  refine ⟨a6.1 _ (a5.1 _ (a4.2 _ sd)),a6.1 _ (a5.1 _ (a4.2 _
    (fun x hx => sd x (hc.1.1.2 x hx)))),a6.2 _ ?_⟩
  intro p hp
  obtain ⟨s,hs',y,hy,kp⟩ := hc.2 p hp
  exact pairBound a4 a5 (sd s hs') ((hb3 y).mpr (.inl hy)) kp


theorem selectWeak (H : Weak E) {N : ℕ} (p : BinaryForm (Fin N)) (v : Fin N → M)
    (a b : M) (R : M → M → Prop)
    (hr : ∀ x y, Core.satisfies E p (fun i => i.elim y (fun j => j.elim x v)) ↔ R x y)
    (hu : ∀ x, E x a → ∃ y, E y b ∧ R x y) :
    ∃ f, graphOn E f a ∧ ∀ x, E x a → ∃ y, graphValue E f x y ∧ R x y := by
  have k := (closeInputSemantics E _).mp
    ((SetProof.consequence.{0} _ _).mp (relations p) M E H) a v
  simp only [satAll,satEx,satExact,satBex,satAnd,satK,satApply,Function.comp_def,Option.elim] at k
  obtain ⟨r,h⟩ := k b
  have spec (z : M) : E z r ↔ ∃ x, E x a ∧ ∃ y, E y b ∧ kuratowski E x y z ∧ R x y := by
    simp only [← hr]
    exact h z
  have ch := (SetProof.consequence.{0} _ _).mp WeakRanks.choice M E H
  simp only [choiceSentence,satAll,satEx,satAnd,satExact,satMem,satBex,satEval,
    satGraph,satBall,Option.elim] at ch
  obtain ⟨d,hd,f,hf,pick⟩ := ch a b r
  have eq : d = a := by
    apply extWeak H
    intro x
    refine (hd x).trans ⟨And.left,fun hx => ⟨hx,?_⟩⟩
    obtain ⟨y,hy,q⟩ := hu x hx
    obtain ⟨z,hz,_⟩ := pairWeak H x y
    exact ⟨y,hy,z,(spec z).mpr ⟨x,hx,y,hy,hz,q⟩,hz⟩
  subst d
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨y,_,fy,z,hz,hp⟩ := pick x hx
  obtain ⟨i,_,j,_,hq,rr⟩ := (spec z).mp hz
  obtain ⟨rfl,rfl⟩ := pairCoords hp hq
  exact ⟨y,fy,rr⟩

def Pack (E : M → M → Prop) (d c l y : M) :=
  ∃ q, kuratowski E c l q ∧ kuratowski E d q y

def packForm (d c l y : α) : Form α :=
  Core.exist (Core.pair (u1 c) (u1 l) v0 ⊓ Core.pair (u1 d) v0 (u1 y))

def AtCode (E : M → M → Prop) (g i d c l : M) :=
  ∃ y, graphValue E g i y ∧ Pack E d c l y

def atForm (g i d c l : α) : Form α :=
  Core.exist (Core.eval (u1 g) (u1 i) v0 ⊓ packForm (u1 d) (u1 c) (u1 l) v0)

theorem satAt (g i d c l : α) (s : α → M) :
    Core.satisfies E (atForm g i d c l) s ↔ AtCode E (s g) (s i) (s d) (s c) (s l) := by
  simp only [atForm,packForm,satEx,satAnd,satEval,satK,Option.elim,AtCode,Pack]

omit [Nonempty M] in
theorem unpack {D C L : M} (hg : graphOn E g a) (hi : E i a)
    (p : AtCode E g i d c l) (q : AtCode E g i D C L) : d = D ∧ c = C ∧ l = L := by
  obtain ⟨y,gy,u,hu,pu⟩ := p
  obtain ⟨x,gx,v,hv,pv⟩ := q
  obtain rfl := (hg.1.2 i hi).unique gy gx
  obtain ⟨rfl,rfl⟩ := pairCoords pu pv
  exact ⟨rfl,pairCoords hu hv⟩

variable {F B A : M}
def Repr (E : M → M → Prop) (B A d c l : M) :=
  ∀ p, E p A ↔ E p B ∧ Accept E d c l p

theorem satCode (w t d c l : α) (s : α → M) :
    Core.satisfies E (code w t d c l) s ↔ Code E (s w) (s t) (s d) (s c) (s l) := by
  simp only [code,syntaxTree,Core.subset,Core.empty,satEx,satAll,satAnd,satBall,satBex,
    satImp,satMem,satEq,satNeg,satTree,satPlay,satStep,satK,Option.elim,Code,WeakRanks.Empty,setIncl]

theorem satRepr (B A d c l : α) (s : α → M) :
    Core.satisfies E (represents B A d c l) s ↔ Repr E (s B) (s A) (s d) (s c) (s l) := by
  simp only [represents,truth,Core.subset,Core.empty,satEx,satAll,satAnd,satBall,satBex,
    satMem,satIff,satNeg,satExact,satTest,Option.elim,Repr,Accept,WeakRanks.Empty,setIncl]

/- Apply internal row choice to pairs of an index and a packed triple. -/
theorem chooseCodes (H : Weak E) (hw : Omega E w) (hs : Supply E w t)
    (hf : Seq E F a f) (hF : ∀ A, E A F ↔ Coded E w t B A) :
    ∃ g, graphOn E g a ∧ ∀ i, E i a → ∃ d c l, AtCode E g i d c l ∧ Code E w t d c l ∧
      ∃ A, graphValue E f i A ∧ Repr E B A d c l := by
  obtain ⟨b,hb⟩ := bounds H hw hs
  obtain ⟨u,hu⟩ := productWeak H b b
  obtain ⟨v,hv⟩ := productWeak H b u
  let R := fun i y => ∃ d c l, Pack E d c l y ∧ Code E w t d c l ∧
      ∃ A, graphValue E f i A ∧ Repr E B A d c l
  have total (i : M) (hi : E i a) : ∃ y, E y v ∧ R i y := by
    obtain ⟨A,hA,ga⟩ := (hf.2 i hi).exists
    obtain ⟨d,c,l,hc,r⟩ := (hF A).mp hA
    obtain ⟨hd,hc',hl⟩ := hb d c l hc
    obtain ⟨q,hq,_⟩ := pairWeak H c l
    obtain ⟨y,hy,_⟩ := pairWeak H d q
    exact ⟨y,(hv y).mpr ⟨d,hd,q,(hu q).mpr ⟨c,hc',l,hl,hq⟩,hy⟩,
      d,c,l,⟨q,hq,hy⟩,hc,A,ga,r⟩
  obtain ⟨g,hg,h⟩ := selectWeak H (Core.exist (Core.exist (Core.exist
    (packForm v2 v1 v0 v3 ⊓ (code (u5 (0 : Fin 4)) (u5 1) v2 v1 v0 ⊓
      Core.exist (Core.eval (u6 2) v5 v0 ⊓ represents (u6 3) v0 v3 v2 v1))))))
    ![w,t,f,B] a v R (by intro i y; simp only [satEx,satAnd,packForm,satK,satCode,
      satEval,satRepr,Option.elim]; rfl) total
  refine ⟨g,hg,?_⟩
  intro i hi
  obtain ⟨y,gy,d,c,l,p,r⟩ := h i hi
  exact ⟨d,c,l,⟨y,gy,p⟩,r⟩


variable {s u v r p q : M}

theorem natCases (H : Weak E) (hw : Omega E w) (hi : E i w) :
    Empty E i ∨ ∃ j, E j w ∧ Succ E j i := by
  revert i
  apply inductionWeak H hw (Core.empty v0 ⊔ Core.bex (u1 (0 : Fin 1))
    (Core.successor v0 v1)) ![w] (fun i => Empty E i ∨ ∃ j, E j w ∧ Succ E j i)
    (by intro i; simp only [Core.empty,Core.successor,satOr,satBex,satAll,satIff,
      satEq,satNeg,satMem,Option.elim]; rfl)
  · exact fun _ e => .inl e
  exact fun j _ hj sj _ => .inr ⟨j,hj,sj⟩

theorem shiftLt (H : Weak E) (hw : Omega E w) (hi : E i w) (hn : E n w)
    (sj : Succ E i j) (sm : Succ E n m) : E j m ↔ E i n := by
  constructor
  · intro h
    rcases (sm j).mp h with h|rfl
    · exact (natFacts H hw n hn).1.1 j h i ((sj i).mpr (.inr rfl))
    exact (sj i).mpr (.inr rfl)
  intro h
  obtain ⟨k,hk,sk⟩ := hw.1.2 i hi
  obtain rfl := succEq H sj sk
  apply (sm j).mpr
  rcases ordCompare H (natFacts H hw j hk).1 (natFacts H hw n hn).1 with e|lt|gt
  · exact .inr e
  · exact .inl lt
  rcases (sj n).mp gt with gt|rfl
  · exact (noCycle H _ _ gt h).elim
  exact (noCycle H _ _ h h).elim

theorem zeroLe (H : Weak E) (hw : Omega E w) (hz : E z w) (ez : Empty E z)
    (hn : E n w) (sm : Succ E n m) : E z m := by
  apply (sm z).mpr
  rcases ordCompare H (natFacts H hw z hz).1 (natFacts H hw n hn).1 with e|lt|gt
  · exact .inr e
  · exact .inl lt
  exact (ez n gt).elim

def Shift (E : M → M → Prop) (z i s j y : M) :=
  (j = z ∧ y = i) ∨ ∃ k, Succ E k j ∧ graphValue E s k y

/- Prepend digit i at zero z and shift the coordinates of s by one. -/
def Push (E : M → M → Prop) (z i s u : M) :=
  ∀ p, E p u ↔ ∃ j y, kuratowski E j y p ∧ Shift E z i s j y

def shiftForm (z i s j y : α) : Form α :=
  (Core.eq j z ⊓ Core.eq y i) ⊔ Core.exist
    (Core.successor v0 (u1 j) ⊓ Core.eval (u1 s) v0 (u1 y))

def pushForm (z i s u : α) : Form α :=
  Core.exactSet (Core.exist (Core.exist (Core.pair v1 v0 v2 ⊓
    shiftForm (u3 z) (u3 i) (u3 s) v1 v0))) u

theorem satShift (z i s j y : α) (e : α → M) :
    Core.satisfies E (shiftForm z i s j y) e ↔ Shift E (e z) (e i) (e s) (e j) (e y) := by
  simp only [shiftForm,Core.successor,satAll,satIff,satOr,satAnd,satEq,satEx,satEval,
    satMem,Option.elim,Shift,Succ]

theorem satPush (z i s u : α) (e : α → M) :
    Core.satisfies E (pushForm z i s u) e ↔ Push E (e z) (e i) (e s) (e u) := by
  simp only [pushForm,satExact,satEx,satAnd,satK,satShift,Option.elim,Push]

theorem pushVal (H : Weak E) (pu : Push E z i s u) :
    graphValue E u j y ↔ Shift E z i s j y := by
  constructor
  · rintro ⟨p,hp,kp⟩
    obtain ⟨a,b,kq,h⟩ := (pu p).mp hp
    obtain ⟨rfl,rfl⟩ := pairCoords kp kq
    exact h
  intro h
  obtain ⟨p,hp,_⟩ := pairWeak H j y
  exact ⟨p,(pu p).mpr ⟨j,y,hp,h⟩,hp⟩

theorem pushUnique (H : Weak E) (pu : Push E z i s u) (pv : Push E z i s v) : u = v :=
  extWeak H fun p => (pu p).trans (pv p).symm

theorem pushExists (H : Weak E) (hw : Omega E w) (hz : E z w) (ez : Empty E z)
    (hi : E i w) (hn : E n w) (sq : Seq E w n s) (hm : E m w) (sm : Succ E n m) :
    ∃ u, Push E z i s u ∧ Seq E w m u := by
  have total (j : M) (hj : E j m) : ∃! y, E y w ∧ Shift E z i s j y := by
    rcases natCases H hw ((natFacts H hw m hm).2 j hj) with e|⟨k,hk,sk⟩
    · obtain rfl := emptyEq H e ez
      refine ⟨i,⟨hi,.inl ⟨rfl,rfl⟩⟩,?_⟩
      rintro y ⟨_,⟨_,eq⟩|⟨k,sk,_⟩⟩
      · exact eq
      exact (nonzero sk e).elim
    obtain ⟨y,hy,gy⟩ := (sq.2 k ((shiftLt H hw hk hn sk sm).mp hj)).exists
    refine ⟨y,⟨hy,.inr ⟨k,sk,gy⟩⟩,?_⟩
    rintro x ⟨_,⟨rfl,_⟩|⟨l,sl,gl⟩⟩
    · exact (nonzero sk ez).elim
    obtain rfl := predEq H sk sl
    exact uniqueVal sq gl gy
  obtain ⟨u,gu,vals⟩ := graphWeak H (shiftForm (u2 (0 : Fin 3)) (u2 1) (u2 2) v1 v0)
    ![z,i,s] m w (Shift E z i s) (fun _ _ => satShift ..) total
  refine ⟨u,?_,seqGraph gu (fun j hj => ?_)⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨j,hj,y,kp⟩ := gu.2 p hp
      obtain ⟨x,_,gx,hx⟩ := vals j hj
      obtain rfl := (gu.1.2 j hj).unique gx ⟨p,hp,kp⟩
      exact ⟨j,x,kp,hx⟩
    rintro ⟨j,y,kp,r⟩
    have h : E j m ∧ E y w := by
      rcases r with ⟨rfl,rfl⟩|⟨k,sk,gk⟩
      · exact ⟨zeroLe H hw hz ez hn sm,hi⟩
      obtain ⟨hk,hy⟩ := entryBound sq.1 gk
      exact ⟨(shiftLt H hw ((natFacts H hw n hn).2 k hk) hn sk sm).mpr hk,hy⟩
    obtain ⟨x,hx,gx,rx⟩ := vals j h.1
    obtain rfl := (total j h.1).unique ⟨hx,rx⟩ ⟨h.2,r⟩
    obtain ⟨q,hq,kq⟩ := gx
    obtain rfl := (pairWeak H _ _).unique kp kq
    exact hq
  obtain ⟨y,hy,gy,_⟩ := vals j hj
  exact ⟨y,hy,gy⟩


def Node (E : M → M → Prop) (w s : M) := ∃ n, E n w ∧ Seq E w n s

structure Base (E : M → M → Prop) (w z : M) : Prop where
  H : Weak E
  hw : Omega E w
  hz : E z w
  ez : Empty E z

variable (bse : Base E w z)
include bse

theorem pushNode (hi : E i w) (ns : Node E w s) : ∃ u, Push E z i s u ∧ Node E w u := by
  obtain ⟨n,hn,sq⟩ := ns
  obtain ⟨m,hm,sm⟩ := bse.hw.1.2 n hn
  obtain ⟨u,pu,su⟩ := pushExists bse.H bse.hw bse.hz bse.ez hi hn sq hm sm
  exact ⟨u,pu,m,hm,su⟩

theorem pushSeq (hi : E i w) (hn : E n w) (sq : Seq E w n s) (pu : Push E z i s u)
    (hm : E m w) (sm : Succ E n m) : Seq E w m u := by
  obtain ⟨v,pv,sv⟩ := pushExists bse.H bse.hw bse.hz bse.ez hi hn sq hm sm
  obtain rfl := pushUnique bse.H pu pv
  exact sv

theorem pushNonempty (pu : Push E z i s u) (e : Empty E u) : False := by
  obtain ⟨p,hp,_⟩ := (pushVal bse.H pu (j := z) (y := i)).mpr (.inl ⟨rfl,rfl⟩)
  exact e p hp

theorem pushIncl (ns : Node E w s) (pu : Push E z i s u) (pv : Push E z j r v) :
    setIncl E u v ↔ i = j ∧ setIncl E s r := by
  constructor
  · intro h
    have tr {k y : M} (q : Shift E z i s k y) : Shift E z j r k y := by
      obtain ⟨p,hp,kp⟩ := (pushVal bse.H pu).mpr q
      exact (pushVal bse.H pv).mp ⟨p,h p hp,kp⟩
    constructor
    · rcases tr (k := z) (y := i) (.inl ⟨rfl,rfl⟩) with h|⟨k,sk,_⟩
      · exact h.2
      exact (nonzero sk bse.ez).elim
    intro p hp
    obtain ⟨n,hn,sq⟩ := ns
    obtain ⟨k,hk,y,_,kp⟩ := sq.1 p hp
    obtain ⟨m,_,sm⟩ := bse.hw.1.2 k ((natFacts bse.H bse.hw n hn).2 k hk)
    rcases tr (k := m) (y := y) (.inr ⟨k,sm,p,hp,kp⟩) with ⟨rfl,_⟩|⟨l,sl,q,hq,kq⟩
    · exact (nonzero sm bse.ez).elim
    obtain rfl := predEq bse.H sm sl
    obtain rfl := (pairWeak bse.H _ _).unique kp kq
    exact hq
  rintro ⟨rfl,h⟩ p hp
  obtain ⟨k,y,kp,q⟩ := (pu p).mp hp
  refine (pv p).mpr ⟨k,y,kp,?_⟩
  rcases q with q|⟨l,sl,r,hr,kr⟩
  · exact .inl q
  exact .inr ⟨l,sl,r,h r hr,kr⟩

theorem pushInj (ns : Node E w s) (nr : Node E w r) (pu : Push E z i s u)
    (pv : Push E z j r u) : i = j ∧ s = r := by
  obtain ⟨e,h⟩ := (pushIncl bse ns pu pv).mp (fun _ h => h)
  have k := ((pushIncl bse nr pv pu).mp (fun _ h => h)).2
  exact ⟨e,extWeak bse.H fun x => ⟨h x,k x⟩⟩

omit bse in
theorem stepIff (H : Weak E) (dn : Dom E s n) (dm : Dom E r m) :
    Step E s r ↔ setIncl E s r ∧ Succ E n m := by
  refine ⟨?_,fun h => ⟨h.1,n,dn,m,dm,h.2⟩⟩
  rintro ⟨sub,k,dk,j,dj,h⟩
  obtain rfl := extWeak H fun i => (dn i).trans (dk i).symm
  obtain rfl := extWeak H fun i => (dm i).trans (dj i).symm
  exact ⟨sub,h⟩

theorem pushStep (hi : E i w) (hj : E j w) (ns : Node E w s) (nr : Node E w r)
    (pu : Push E z i s u) (pv : Push E z j r v) :
    Step E u v ↔ i = j ∧ Step E s r := by
  have incl := pushIncl bse ns pu pv
  obtain ⟨n,hn,sq⟩ := ns
  obtain ⟨m,hm,rq⟩ := nr
  obtain ⟨k,hk,sk⟩ := bse.hw.1.2 n hn
  obtain ⟨l,hl,sl⟩ := bse.hw.1.2 m hm
  rw [stepIff bse.H (seqDom (pushSeq bse hi hn sq pu hk sk))
    (seqDom (pushSeq bse hj hm rq pv hl sl)),incl,stepIff bse.H (seqDom sq) (seqDom rq),
    and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => (predEq bse.H h sl) ▸ sk,fun h => (succEq bse.H h sk) ▸ sl⟩

theorem zeroSeq : Seq E w z z :=
  ⟨fun x h => (bse.ez x h).elim,fun x h => (bse.ez x h).elim⟩

theorem rootStep (hi : E i w) (ns : Node E w s) (pu : Push E z i s u) :
    Step E z u ↔ s = z := by
  obtain ⟨n,hn,sq⟩ := ns
  obtain ⟨k,hk,sk⟩ := bse.hw.1.2 n hn
  rw [stepIff bse.H (seqDom (zeroSeq bse)) (seqDom (pushSeq bse hi hn sq pu hk sk))]
  constructor
  · intro h
    obtain rfl := predEq bse.H sk h.2
    apply emptyEq bse.H _ bse.ez
    intro p hp
    obtain ⟨i,hi,_⟩ := sq.1 p hp
    exact bse.ez i hi
  rintro rfl
  have eq : n = s := emptyEq bse.H (fun i h => by
    obtain ⟨y,_,p,hp,_⟩ := (sq.2 i h).exists
    exact bse.ez p hp) bse.ez
  subst n
  exact ⟨fun x h => (bse.ez x h).elim,sk⟩

omit bse in
theorem restrictOf (H : Weak E) (ss : Seq E w n s) (sr : Seq E w m r)
    (sub : setIncl E s r) : Restr E r n s := by
  intro p
  constructor
  · intro hp
    obtain ⟨i,hi,y,_,kp⟩ := ss.1 p hp
    exact ⟨sub p hp,i,hi,y,kp⟩
  rintro ⟨hp,i,hi,y,kp⟩
  obtain ⟨x,_,q,hq,kq⟩ := (ss.2 i hi).exists
  obtain rfl := uniqueVal sr (i := i) (x := x) (y := y) ⟨q,sub q hq,kq⟩ ⟨p,hp,kp⟩
  obtain rfl := (pairWeak H _ _).unique kp kq
  exact hq

omit bse in
theorem restrSeq (H : Weak E) (ss : Seq E w n s) (sr : Seq E w m r)
    (sub : setIncl E k m) (res : Restr E r k s) : Seq E w k s := by
  have eq : n = k := by
    apply extWeak H
    intro i
    rw [seqDom ss i]
    constructor
    · rintro ⟨y,p,hp,kp⟩
      obtain ⟨_,j,hj,x,kq⟩ := (res p).mp hp
      exact (pairCoords kp kq).1.symm ▸ hj
    intro hi
    obtain ⟨y,_,p,hp,kp⟩ := (sr.2 i (sub _ hi)).exists
    exact ⟨y,p,(res p).mpr ⟨hp,i,hi,y,kp⟩,kp⟩
  exact eq ▸ ss


theorem tailSeq (sx : Seq E w w x) :
    ∃ y, Seq E w w y ∧ ∀ k, E k w → ∀ j, Succ E k j → ∀ v,
      graphValue E x j v → graphValue E y k v := by
  let R := fun k v => ∃ j, Succ E k j ∧ graphValue E x j v
  have total (k : M) (hk : E k w) : ∃! v, E v w ∧ R k v := by
    obtain ⟨j,hj,sj⟩ := bse.hw.1.2 k hk
    obtain ⟨v,hv,gv⟩ := (sx.2 j hj).exists
    refine ⟨v,⟨hv,j,sj,gv⟩,?_⟩
    rintro u ⟨_,m,sm,gu⟩
    obtain rfl := succEq bse.H sj sm
    exact uniqueVal sx gu gv
  obtain ⟨y,gy,hy⟩ := graphWeak bse.H
    (Core.exist (Core.successor v2 v0 ⊓ Core.eval (u3 (0 : Fin 1)) v0 v1)) ![x] w w R
    (by intro k v; simp only [satEx,Core.successor,satAll,satIff,satMem,satEq,satOr,
      satAnd,satEval,Option.elim]; rfl) total
  refine ⟨y,seqGraph gy (fun k hk => ?_),?_⟩
  · obtain ⟨v,hv,gv,_⟩ := hy k hk
    exact ⟨v,hv,gv⟩
  intro k hk j sj v gv
  obtain ⟨u,_,gu,m,sm,gm⟩ := hy k hk
  obtain rfl := succEq bse.H sj sm
  obtain rfl := uniqueVal sx gv gm
  exact gu

omit bse
variable {D C L' : M}
structure Forest (E : M → M → Prop) (w t a g : M) : Prop where
  sub : setIncl E a w
  ne : ∃ i, E i a
  graph : graphOn E g a
  total : ∀ i, E i a → ∃ d c l, AtCode E g i d c l ∧ Code E w t d c l

def Layer (E : M → M → Prop) (z a g D : M) :=
  ∀ u, E u D ↔ u = z ∨ ∃ i, E i a ∧ ∃ d c l, AtCode E g i d c l ∧
    ∃ s, E s d ∧ Push E z i s u

variable (fr : Forest E w t a g) (lay : Layer E z a g D)
include fr
theorem component (hi : E i a) (atc : AtCode E g i d c l) : Code E w t d c l := by
  obtain ⟨r,p,q,h,hc⟩ := fr.total i hi
  obtain ⟨rfl,rfl,rfl⟩ := unpack fr.graph hi atc h
  exact hc

theorem inNode (hi : E i a) (atc : AtCode E g i d c l) (hs : E s d) : Node E w s := by
  obtain ⟨n,hn,sq,_⟩ := (component fr hi atc).1.1.1.1.1 s hs
  exact ⟨n,hn,sq⟩

include bse
theorem inRoot (hi : E i a) (atc : AtCode E g i d c l) : E z d := by
  obtain ⟨x,hx,ex⟩ := (component fr hi atc).1.1.1.1.2
  exact emptyEq bse.H ex bse.ez ▸ hx

include lay
theorem graftTree : Tree E w w D := by
  intro u hu
  rcases (lay u).mp hu with rfl|⟨i,hi,d,c,l,atc,s,hs,pu⟩
  · exact ⟨u,bse.hz,zeroSeq bse,fun i hi => (bse.ez i hi).elim⟩
  obtain ⟨n,hn,sq,cl⟩ := (component fr hi atc).1.1.1.1.1 s hs
  obtain ⟨m,hm,sm⟩ := bse.hw.1.2 n hn
  have su := pushSeq bse (fr.sub i hi) hn sq pu hm sm
  refine ⟨m,hm,su,?_⟩
  intro j hj
  have jw := (natFacts bse.H bse.hw m hm).2 j hj
  rcases natCases bse.H bse.hw jw with e|⟨k,hk,sk⟩
  · obtain rfl := emptyEq bse.H e bse.ez
    exact ⟨j,(lay j).mpr (.inl rfl),restrictOf bse.H (zeroSeq bse) su
      (fun p hp => (e p hp).elim)⟩
  have kn := (shiftLt bse.H bse.hw hk hn sk sm).mp hj
  obtain ⟨r,hr,res⟩ := cl k kn
  obtain ⟨p,_,sr,_⟩ := (component fr hi atc).1.1.1.1.1 r hr
  have sr' := restrSeq bse.H sr sq ((natFacts bse.H bse.hw n hn).1.1 k kn) res
  obtain ⟨v,pv,sv⟩ := pushExists bse.H bse.hw bse.hz bse.ez (fr.sub i hi) hk sr' jw sk
  exact ⟨v,(lay v).mpr (.inr ⟨i,hi,d,c,l,atc,r,hr,pv⟩),restrictOf bse.H sv su
    ((pushIncl bse ⟨k,hk,sr'⟩ pv pu).mpr ⟨rfl,fun p hp => ((res p).mp hp).1⟩)⟩

/- The first digit selects a component. Deleting it from the branch and
each nonempty prefix gives a play through that component. -/
theorem graftNoPlay : ¬ ∃ x, Play E w w D x := by
  rintro ⟨x,sx,px⟩
  obtain ⟨i,_,gi⟩ := (sx.2 z bse.hz).exists
  obtain ⟨y,sy,tail⟩ := tailSeq bse sx
  have cut (n : M) (hn : E n w) : E i a ∧ ∃ d c l, AtCode E g i d c l ∧
      ∃ s, E s d ∧ Restr E y n s := by
    obtain ⟨m,hm,sm⟩ := bse.hw.1.2 n hn
    obtain ⟨u,hu,res⟩ := px m hm
    obtain ⟨r,_,su,_⟩ := graftTree bse fr lay u hu
    have su' := restrSeq bse.H su sx (natFacts bse.H bse.hw m hm).2 res
    have inc : setIncl E u x := fun p hp => ((res p).mp hp).1
    rcases (lay u).mp hu with eq|⟨j,hj,d,c,l,atc,s,hs,pu⟩
    · subst u
      obtain ⟨v,_,p,hp,_⟩ := (su'.2 n ((sm n).mpr (.inr rfl))).exists
      exact (bse.ez p hp).elim
    obtain ⟨p,hp,kp⟩ := (pushVal bse.H pu (j := z) (y := j)).mpr (.inl ⟨rfl,rfl⟩)
    obtain rfl := uniqueVal sx gi ⟨p,inc p hp,kp⟩
    obtain ⟨k,hk,ss⟩ := inNode fr hj atc hs
    obtain ⟨v,hv,sv⟩ := bse.hw.1.2 k hk
    have suv := pushSeq bse (fr.sub i hj) hk ss pu hv sv
    obtain rfl := extWeak bse.H fun j => (seqDom su' j).trans (seqDom suv j).symm
    obtain rfl := predEq bse.H sm sv
    refine ⟨hj,d,c,l,atc,s,hs,restrictOf bse.H ss sy ?_⟩
    intro q hq
    obtain ⟨j,hj',b,_,kq⟩ := ss.1 q hq
    have jw := (natFacts bse.H bse.hw n hn).2 j hj'
    obtain ⟨l',_,sl⟩ := bse.hw.1.2 j jw
    obtain ⟨o,ho,ko⟩ := (pushVal bse.H pu (j := l') (y := b)).mpr (.inr ⟨j,sl,q,hq,kq⟩)
    obtain ⟨p',hp',kp'⟩ := tail j jw l' sl b ⟨o,inc o ho,ko⟩
    obtain rfl := (pairWeak bse.H _ _).unique kq kp'
    exact hp'
  obtain ⟨hi,d,c,l,atc,_⟩ := cut z bse.hz
  apply (component fr hi atc).1.1.1.2
  refine ⟨y,sy,?_⟩
  intro n hn
  obtain ⟨_,r,p,q,h,res⟩ := cut n hn
  obtain ⟨rfl,rfl,rfl⟩ := unpack fr.graph hi atc h
  exact res


omit lay
def Copies (E : M → M → Prop) (z a g u : M) (P : M → M → M → M → Prop) :=
  ∃ i, E i a ∧ ∃ d c l, AtCode E g i d c l ∧ ∃ s, E s d ∧ Push E z i s u ∧ P d c l s

def copyForm (z a g u : α)
    (P : Form (Option (Option (Option (Option (Option α)))))) : Form α :=
  Core.bex a (Core.exist (Core.exist (Core.exist (atForm (u4 g) v3 v2 v1 v0 ⊓
    Core.bex v2 (pushForm (u5 z) v4 v0 (u5 u) ⊓ P)))))

/- Copy the complement flags and mark the new root exactly when z belongs to b. -/
def Marks (E : M → M → Prop) (z a g b C : M) :=
  ∀ u, E u C ↔ (u = z ∧ E z b) ∨ Copies E z a g u (fun _ c _ s => E s c)

def Labels (E : M → M → Prop) (z a g L' : M) :=
  ∀ u y, graphValue E L' u y ↔ Copies E z a g u (fun _ _ l s => graphValue E l s y)

theorem copiesIff (hi : E i a) (atc : AtCode E g i d c l) (hs : E s d)
    (pu : Push E z i s u) (P : M → M → M → M → Prop) :
    Copies E z a g u P ↔ P d c l s := by
  refine ⟨?_,fun h => ⟨i,hi,d,c,l,atc,s,hs,pu,h⟩⟩
  rintro ⟨j,hj,r,p,q,h,v,hv,pv,hp⟩
  obtain ⟨rfl,rfl⟩ := pushInj bse (inNode fr hi atc hs) (inNode fr hj h hv) pu pv
  obtain ⟨rfl,rfl,rfl⟩ := unpack fr.graph hi atc h
  exact hp

theorem layerExists : ∃ D, Layer E z a g D := by
  obtain ⟨S,hS⟩ := stringsWeak bse.H bse.hw w
  let R := fun u => u = z ∨ ∃ i, E i a ∧ ∃ d c l, AtCode E g i d c l ∧
    ∃ s, E s d ∧ Push E z i s u
  obtain ⟨D,hD⟩ := subsetWeak bse.H
    (Core.eq v0 (u1 (0 : Fin 3)) ⊔ Core.bex (u1 1) (Core.exist (Core.exist (Core.exist
      (atForm (u5 2) v3 v2 v1 v0 ⊓ Core.bex v2 (pushForm (u6 0) v4 v0 v5))))))
    ![z,a,g] S R (by intro x; simp only [satOr,satEq,satBex,satEx,satAnd,satAt,satPush,Option.elim]; rfl)
  refine ⟨D,fun u => (hD u).trans ⟨And.right,fun h => ⟨(hS u).mpr ?_,h⟩⟩⟩
  rcases h with rfl|⟨i,hi,d,c,l,h,s,hs,pu⟩
  · exact ⟨u,bse.hz,zeroSeq bse⟩
  obtain ⟨v,pv,nv⟩ := pushNode bse (fr.sub i hi) (inNode fr hi h hs)
  obtain rfl := pushUnique bse.H pu pv
  exact nv

include lay
omit fr in
theorem marksExist (b : M) : ∃ C, Marks E z a g b C ∧ setIncl E C D := by
  let R := fun u => (u = z ∧ E z b) ∨ Copies E z a g u (fun _ c _ s => E s c)
  obtain ⟨C,hC⟩ := subsetWeak bse.H
    ((Core.eq v0 (u1 (0 : Fin 4)) ⊓ Core.mem (u1 0) (u1 3)) ⊔
      copyForm (u1 0) (u1 1) (u1 2) v0 (Core.mem v0 v2)) ![z,a,g,b] D R
    (by intro u; simp only [copyForm,satOr,satAnd,satEq,satMem,satBex,satEx,satAt,
      satPush,Option.elim]; rfl)
  refine ⟨C,fun u => (hC u).trans ⟨And.right,fun h => ⟨(lay u).mpr ?_,h⟩⟩,
    fun u hu => ((hC u).mp hu).1⟩
  rcases h with h|⟨i,hi,d,c,l,atc,s,hs,pu,_⟩
  · exact .inl h.1
  exact .inr ⟨i,hi,d,c,l,atc,s,hs,pu⟩

theorem labelsExist : ∃ L', Labels E z a g L' ∧
    ∀ p, E p L' → ∃ u, E u D ∧ ∃ y, E y t ∧ kuratowski E u y p := by
  obtain ⟨S,hS⟩ := productWeak bse.H D t
  let R := fun p => ∃ u y, kuratowski E u y p ∧
    Copies E z a g u (fun _ _ l s => graphValue E l s y)
  obtain ⟨L',hL⟩ := subsetWeak bse.H (Core.exist (Core.exist (Core.pair v1 v0 v2 ⊓
    copyForm (u3 (0 : Fin 3)) (u3 1) (u3 2) v1 (Core.eval v1 v0 v5)))) ![z,a,g] S R
    (by intro p; simp only [copyForm,satAnd,satEx,satBex,satK,satAt,satPush,satEval,
      Option.elim]; rfl)
  refine ⟨L',?_,fun p hp => (hS p).mp ((hL p).mp hp).1⟩
  intro u y
  constructor
  · rintro ⟨p,hp,kp⟩
    obtain ⟨v,x,kq,r⟩ := ((hL p).mp hp).2
    obtain ⟨rfl,rfl⟩ := pairCoords kp kq
    exact r
  intro h
  obtain ⟨p,kp,_⟩ := pairWeak bse.H u y
  refine ⟨p,(hL p).mpr ⟨(hS p).mpr ?_,u,y,kp,h⟩,kp⟩
  obtain ⟨i,hi,d,c,l,atc,s,hs,pu,q,hq,kq⟩ := h
  obtain ⟨r,_,x,hx,kr⟩ := (component fr hi atc).2 q hq
  obtain ⟨rfl,rfl⟩ := pairCoords kq kr
  exact ⟨u,(lay u).mpr (.inr ⟨i,hi,d,c,l,atc,s,hs,pu⟩),y,hx,kp⟩


theorem children (hi : E i a) (atc : AtCode E g i d c l) (hs : E s d)
    (pu : Push E z i s u) :
    E v D ∧ Step E u v ↔ ∃ r, E r d ∧ Step E s r ∧ Push E z i r v := by
  constructor
  · rintro ⟨hv,st⟩
    rcases (lay v).mp hv with eq|⟨j,hj,d',c',l',h,r,hr,pv⟩
    · subst v
      exact (pushNonempty bse pu (fun p hp => bse.ez p (st.1 p hp))).elim
    obtain ⟨rfl,k⟩ := (pushStep bse (fr.sub i hi) (fr.sub j hj) (inNode fr hi atc hs)
      (inNode fr hj h hr) pu pv).mp st
    obtain ⟨rfl,rfl,rfl⟩ := unpack fr.graph hi atc h
    exact ⟨r,hr,k,pv⟩
  rintro ⟨r,hr,k,pv⟩
  exact ⟨(lay v).mpr (.inr ⟨i,hi,d,c,l,atc,r,hr,pv⟩),
    (pushStep bse (fr.sub i hi) (fr.sub i hi) (inNode fr hi atc hs)
      (inNode fr hi atc hr) pu pv).mpr ⟨rfl,k⟩⟩

theorem roots : E v D ∧ Step E z v ↔ ∃ i, E i a ∧ Push E z i z v := by
  constructor
  · rintro ⟨hv,st⟩
    rcases (lay v).mp hv with eq|⟨i,hi,d,c,l,h,s,hs,pv⟩
    · subst v
      have k := ((stepIff bse.H (seqDom (zeroSeq bse)) (seqDom (zeroSeq bse))).mp st).2
      exact (nonzero k bse.ez).elim
    obtain rfl := (rootStep bse (fr.sub i hi) (inNode fr hi h hs) pv).mp st
    exact ⟨i,hi,pv⟩
  rintro ⟨i,hi,pv⟩
  obtain ⟨d,c,l,h,_⟩ := fr.total i hi
  exact ⟨(lay v).mpr (.inr ⟨i,hi,d,c,l,h,z,inRoot bse fr hi h,pv⟩),
    (rootStep bse (fr.sub i hi) ⟨z,bse.hz,zeroSeq bse⟩ pv).mpr rfl⟩

theorem rootChild (hi : E i a) : ∃ v, E v D ∧ Step E z v ∧ Push E z i z v := by
  obtain ⟨v,pv,_⟩ := pushNode bse (fr.sub i hi) ⟨z,bse.hz,zeroSeq bse⟩
  obtain ⟨hv,st⟩ := (roots bse fr lay).mpr ⟨i,hi,pv⟩
  exact ⟨v,hv,st,pv⟩

omit lay fr in
theorem markRoot (mc : Marks E z a g b C) : E z C ↔ E z b := by
  refine ⟨fun h => ?_,fun h => (mc z).mpr (.inl ⟨rfl,h⟩)⟩
  rcases (mc z).mp h with h|⟨_,_,_,_,_,_,_,_,pu,_⟩
  · exact h.2
  exact (pushNonempty bse pu bse.ez).elim

omit lay in
theorem markInner (mc : Marks E z a g b C) (hi : E i a) (atc : AtCode E g i d c l)
    (hs : E s d) (pu : Push E z i s u) : E u C ↔ E s c := by
  rw [mc, copiesIff bse fr hi atc hs pu]
  refine ⟨?_,Or.inr⟩
  rintro (⟨eq,_⟩|h)
  · subst u
    exact (pushNonempty bse pu bse.ez).elim
  exact h

omit lay in
theorem build (b : M) (unary : E z b → ∀ i, E i a → ∀ j, E j a → i = j) :
    ∃ D C L', Layer E z a g D ∧ Marks E z a g b C ∧ Labels E z a g L' ∧ Code E w t D C L' := by
  obtain ⟨D,hD⟩ := layerExists bse fr
  obtain ⟨C,hC,sub⟩ := marksExist bse hD b
  obtain ⟨L',hL,bnd⟩ := labelsExist bse fr hD
  refine ⟨D,C,L',hD,hC,hL,⟨⟨⟨⟨⟨graftTree bse fr hD,z,(hD z).mpr (.inl rfl),bse.ez⟩,
    graftNoPlay bse fr hD⟩,sub⟩,?_⟩,bnd⟩⟩
  intro u hu
  rcases (hC u).mp hu with ⟨eq,hb⟩|⟨i,hi,d,c,l,atc,s,hs,pu,sc⟩
  · subst u
    obtain ⟨i,hi⟩ := fr.ne
    obtain ⟨v,hv,st,pv⟩ := rootChild bse fr hD hi
    refine ⟨v,hv,st,?_⟩
    intro x hx sx
    obtain ⟨j,hj,px⟩ := (roots bse fr hD).mp ⟨hx,sx⟩
    obtain rfl := unary hb i hi j hj
    exact pushUnique bse.H px pv
  obtain ⟨r,hr,st,only⟩ := (component fr hi atc).1.2 s sc
  obtain ⟨v,pv,_⟩ := pushNode bse (fr.sub i hi) (inNode fr hi atc hr)
  obtain ⟨hv,sv⟩ := (children bse fr hD hi atc hs pu).mpr ⟨r,hr,st,pv⟩
  refine ⟨v,hv,sv,?_⟩
  intro x hx sx
  obtain ⟨y,hy,sy,px⟩ := (children bse fr hD hi atc hs pu).mp ⟨hx,sx⟩
  obtain rfl := only y hy sy
  exact pushUnique bse.H px pv


omit lay fr bse
def Eval (E : M → M → Prop) (d c l p h : M) :=
  setIncl E h d ∧ ∀ x, E x d → (E x h ↔ Test E d c l p h x)

def Law (E : M → M → Prop) :=
  ∀ w t d c l p, Omega E w ∧ Code E w t d c l →
    ∃ h, Eval E d c l p h ∧ ∀ g, Eval E d c l p g → g = h

theorem satLaw (e : _root_.Empty → M) :
    Core.satisfies E truthSentence e ↔ Law E := by
  simp only [truthSentence,truth,Core.subset,satAll,satEx,satAnd,satImp,satOmega,
    satCode,satBall,satMem,satIff,satTest,satEq,Option.elim,Law,Eval,setIncl]

variable (law : Law E) {h H' : M}
include bse law
theorem acceptIff (hc : Code E w t d c l) (ev : Eval E d c l p h) :
    Accept E d c l p ↔ E z h := by
  refine ⟨?_,fun hz => ⟨h,ev,z,hz,bse.ez⟩⟩
  rintro ⟨g,eg,x,hx,ex⟩
  obtain ⟨u,_,uniq⟩ := law w t d c l p ⟨bse.hw,hc⟩
  have eq := (uniq g eg).trans (uniq h ev).symm
  subst g
  exact emptyEq bse.H ex bse.ez ▸ hx

include fr lay
variable (mc : Marks E z a g b C) (lb : Labels E z a g L')
include mc lb

/- Separate the inverse image of the true nodes in one component. The child
and label correspondences transport the local test, including at leaves. -/
omit law in
theorem pullEval (hi : E i a) (atc : AtCode E g i d c l) (ev : Eval E D C L' p H') :
    ∃ h, Eval E d c l p h ∧ ∀ s, E s d → ∀ u, Push E z i s u → (E s h ↔ E u H') := by
  obtain ⟨h,hh⟩ := subsetWeak bse.H
    (Core.bex (u1 (0 : Fin 3)) (pushForm (u2 1) (u2 2) v1 v0)) ![H',z,i] d
    (fun s => ∃ u, E u H' ∧ Push E z i s u)
    (by intro s; simp only [satBex,satPush,Option.elim]; rfl)
  have equiv (s : M) (hs : E s d) (u : M) (pu : Push E z i s u) : E s h ↔ E u H' := by
    refine ⟨fun e => ?_,fun e => (hh s).mpr ⟨hs,u,e,pu⟩⟩
    obtain ⟨_,v,hv,pv⟩ := (hh s).mp e
    obtain rfl := pushUnique bse.H pu pv
    exact hv
  refine ⟨h,⟨fun s hs => ((hh s).mp hs).1,?_⟩,equiv⟩
  intro s hs
  obtain ⟨u,pu,_⟩ := pushNode bse (fr.sub i hi) (inNode fr hi atc hs)
  have hu := (lay u).mpr (.inr ⟨i,hi,d,c,l,atc,s,hs,pu⟩)
  have near (P : Prop → Prop) :
      (∃ v, E v D ∧ Step E u v ∧ P (E v H')) ↔ ∃ r, E r d ∧ Step E s r ∧ P (E r h) := by
    constructor
    · rintro ⟨v,hv,st,k⟩
      obtain ⟨r,hr,sr,pv⟩ := (children bse fr lay hi atc hs pu).mp ⟨hv,st⟩
      exact ⟨r,hr,sr,(propext (equiv r hr v pv)).symm ▸ k⟩
    rintro ⟨r,hr,sr,k⟩
    obtain ⟨v,pv,_⟩ := pushNode bse (fr.sub i hi) (inNode fr hi atc hr)
    obtain ⟨hv,st⟩ := (children bse fr lay hi atc hs pu).mpr ⟨r,hr,sr,pv⟩
    exact ⟨v,hv,st,(propext (equiv r hr v pv)) ▸ k⟩
  have has : (∃ v, E v D ∧ Step E u v) ↔ ∃ r, E r d ∧ Step E s r := by
    simpa only [and_true] using near (fun _ => True)
  have leaf (y : M) : graphValue E L' u y ↔ graphValue E l s y :=
    (lb u y).trans (copiesIff bse fr hi atc hs pu _)
  rw [equiv s hs u pu,ev.2 u hu]
  simp only [Test,markInner bse fr mc hi atc hs pu,near Not,near (fun x => x),has,leaf]

theorem readChild (hi : E i a) (atc : AtCode E g i d c l) (ev : Eval E D C L' p H')
    (pu : Push E z i z u) : E u H' ↔ Accept E d c l p := by
  obtain ⟨h,eh,eq⟩ := pullEval bse fr lay mc lb hi atc ev
  exact (eq z (inRoot bse fr hi atc) u pu).symm.trans
    (acceptIff bse law (component fr hi atc) eh).symm


def Signed (e P : Prop) := (e ∧ ¬ P) ∨ (¬ e ∧ P)

theorem readRoot (hc : Code E w t D C L') (hf : Seq E F a f)
    (chosen : ∀ i, E i a → ∃ d c l, AtCode E g i d c l ∧ Code E w t d c l ∧
      ∃ A, graphValue E f i A ∧ Repr E B A d c l) (hp : E p B) :
    Accept E D C L' p ↔ ∃ i, E i a ∧ ∃ A, graphValue E f i A ∧ Signed (E z b) (E p A) := by
  obtain ⟨h,ev,_⟩ := law w t D C L' p ⟨bse.hw,hc⟩
  have eq {i v A : M} (hi : E i a) (pv : Push E z i z v) (ga : graphValue E f i A) :
      E v h ↔ E p A := by
    obtain ⟨d,c,l,atc,_,X,gx,r⟩ := chosen i hi
    obtain rfl := uniqueVal hf ga gx
    exact (readChild bse fr lay law mc lb hi atc ev pv).trans
      (show Accept E d c l p ↔ E p A by rw [r p, and_iff_right hp])
  have ne : ∃ v, E v D ∧ Step E z v := by
    obtain ⟨i,hi⟩ := fr.ne
    obtain ⟨v,hv,st,_⟩ := rootChild bse fr lay hi
    exact ⟨v,hv,st⟩
  rw [acceptIff bse law hc ev,ev.2 z ((lay z).mpr (.inl rfl)),Test,markRoot bse mc]
  constructor
  · intro htest
    have aux : ∃ v, E v D ∧ Step E z v ∧ Signed (E z b) (E v h) := by
      rcases htest with ⟨e,v,hv,st,q⟩|⟨e,⟨v,hv,st,q⟩|⟨no,_⟩⟩
      · exact ⟨v,hv,st,.inl ⟨e,q⟩⟩
      · exact ⟨v,hv,st,.inr ⟨e,q⟩⟩
      exact (no ne).elim
    obtain ⟨v,hv,st,q⟩ := aux
    obtain ⟨i,hi,pv⟩ := (roots bse fr lay).mp ⟨hv,st⟩
    obtain ⟨A,_,ga⟩ := (hf.2 i hi).exists
    exact ⟨i,hi,A,ga,(propext (eq hi pv ga)) ▸ q⟩
  rintro ⟨i,hi,A,ga,q⟩
  obtain ⟨v,hv,st,pv⟩ := rootChild bse fr lay hi
  rw [← eq hi pv ga] at q
  rcases q with ⟨e,q⟩|⟨e,q⟩
  · exact .inl ⟨e,v,hv,st,q⟩
  exact .inr ⟨e,.inl ⟨v,hv,st,q⟩⟩

omit fr lay mc lb
/- The same construction handles a marked unary root and an unmarked union root. -/
theorem combine (hs : Supply E w t) (hF : ∀ A, E A F ↔ Coded E w t B A)
    (sub : setIncl E a w) (ne : ∃ i, E i a) (hf : Seq E F a f)
    (b : M) (unary : E z b → ∀ i, E i a → ∀ j, E j a → i = j) :
    ∃ X, E X F ∧ ∀ p, E p X ↔ E p B ∧
      ∃ i, E i a ∧ ∃ A, graphValue E f i A ∧ Signed (E z b) (E p A) := by
  obtain ⟨g,hg,ch⟩ := chooseCodes bse.H bse.hw hs hf hF
  have forest : Forest E w t a g := by
    refine ⟨sub,ne,hg,?_⟩
    intro i hi
    obtain ⟨d,c,l,atc,hc,_⟩ := ch i hi
    exact ⟨d,c,l,atc,hc⟩
  obtain ⟨D,C,L',hd,hc,hl,code'⟩ := build bse forest b unary
  obtain ⟨X,hX⟩ := subsetWeak bse.H
    (Core.exist (truth (u2 (0 : Fin 3)) (u2 1) (u2 2) v1 v0 ⊓ Core.bex v0 (Core.empty v0)))
    ![D,C,L'] B (Accept E D C L') (by
      intro p
      simp only [truth,Core.subset,Core.empty,satEx,satAnd,satBall,satMem,satIff,
        satTest,satBex,satAll,satNeg,Option.elim]
      rfl)
  exact ⟨X,(hF X).mpr ⟨D,C,L',code',hX⟩,fun p => (hX p).trans
    (and_congr_right fun hp => readRoot bse forest hd law hc hl code' hf ch hp)⟩


theorem complementClosed (hs : Supply E w t) (hF : ∀ A, E A F ↔ Coded E w t B A)
    (hA : E A F) : ∃ X, E X F ∧ ∀ p, E p X ↔ E p B ∧ ¬ E p A := by
  obtain ⟨a,_,sa⟩ := bse.hw.1.2 z bse.hz
  have single (i : M) (hi : E i a) : i = z :=
    ((sa i).mp hi).resolve_left (bse.ez i)
  have sub : setIncl E a w := fun i hi => (single i hi).symm ▸ bse.hz
  have za := (sa z).mpr (.inr rfl)
  obtain ⟨f,hf,vals⟩ := graphWeak bse.H (Core.eq v0 (u2 (0 : Fin 1))) ![A] a F
    (fun _ y => y = A) (fun _ _ => satEq ..)
    (fun _ _ => ⟨A,⟨hA,rfl⟩,fun _ h => h.2⟩)
  have ga (i : M) (hi : E i a) : graphValue E f i A := by
    obtain ⟨y,_,gy,eq⟩ := vals i hi
    exact eq ▸ gy
  have sq := seqGraph hf (fun i hi => ⟨A,hA,ga i hi⟩)
  obtain ⟨X,hX,eq⟩ := combine bse law hs hF sub ⟨z,za⟩ sq a
    (fun _ i hi j hj => (single i hi).trans (single j hj).symm)
  refine ⟨X,hX,fun p => (eq p).trans (and_congr_right fun _ => ⟨?_,?_⟩)⟩
  · rintro ⟨i,hi,Y,gy,sy⟩
    obtain rfl := uniqueVal sq (ga i hi) gy
    exact sy.elim And.right (fun h => (h.1 za).elim)
  exact fun h => ⟨z,za,A,ga z za,.inl ⟨za,h⟩⟩

theorem unionClosed (hs : Supply E w t) (hF : ∀ A, E A F ↔ Coded E w t B A)
    (hf : Seq E F w f) : ∃ X, E X F ∧ ∀ p, E p X ↔
      ∃ i, E i w ∧ ∃ A, graphValue E f i A ∧ E p A := by
  obtain ⟨X,hX,eq⟩ := combine bse law hs hF (fun i (hi : E i w) => hi)
    ⟨z,bse.hz⟩ hf z (fun h => (bse.ez z h).elim)
  refine ⟨X,hX,fun p => (eq p).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,i,hi,A,ga,sa⟩
    exact ⟨i,hi,A,ga,sa.elim (fun h => (bse.ez z h.1).elim) And.right⟩
  rintro ⟨i,hi,A,ga,hp⟩
  obtain ⟨d,c,l,_,r⟩ := (hF A).mp (entryBound hf.1 ga).2
  exact ⟨((r p).mp hp).1,i,hi,A,ga,.inr ⟨bse.ez z,hp⟩⟩

omit bse law
theorem result : WeakTheory.provable (truthSentence.imp graftSentence) := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  apply (satImp _ _ _).mpr
  intro he
  have ev := (satLaw _).mp he
  simp only [graftSentence,complement,joined,satAll,satEx,satAnd,satBall,satBex,satImp,
    satMem,satNeg,satExact,satOmega,satSupply,satCoded,satSequence,satEval,Option.elim]
  rintro w t B F ⟨⟨hw,hs⟩,hF⟩
  obtain ⟨z,hz,ez⟩ := hw.1.1
  have bs : Base E w z := ⟨H,hw,hz,ez⟩
  exact ⟨fun _ h => complementClosed bs ev hs hF h,fun _ hf => unionClosed bs ev hs hF hf⟩

end PC2D1.FND06.WeakGrafting

