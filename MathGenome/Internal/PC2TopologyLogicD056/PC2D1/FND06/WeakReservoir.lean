import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakLimits
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakReservoir
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakReservoir
open JointFoundations.FND02 FirstOrder.Language WeakRanks WeakOpen WeakBounds
open JointFoundations.FND02.Core (graphOn graphValue setIncl kuratowski isOrdSet)
open WeakGrafting (Small Above seqGraph uniqueVal selectWeak omegaOrd)
open WeakStringSize (T tri satT)
open private satAnd satAll satEx satBall satBex satExact satK satMem satEval satGraph
  satImp satNeg satOr satIff satEq satOrdinal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
set_option linter.unusedSectionVars false
variable {α M : Type} [Nonempty M] {E : M → M → Prop}
local notation "Sat" => Core.satisfies
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base
local notation "G" => graphValue
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))
variable {w a b d l f p i j k n m x y z t : M}

open WeakCodes in
theorem reduceOrder (H : Weak E) (o : WO E d l) (inj : ∃ g, WeakGrafting.Inj E d w g) :
    ∃ a f, Small E w a ∧ Seq E a d f ∧
      ∀ x y i j, G E f x i → G E f y j → G E l x y → E j i := by
  have h := (SetProof.consequence.{0} _ _).mp ordinalCollapse M E H
  simp only [collapseSentence,WeakCodes.collapse,countable,WeakCodes.wellOrder,Core.subset,Core.empty,satAll,
    satAnd,satEx,satBall,satBex,satImp,satNeg,satOr,satIff,satMem,satEq,satOrdinal,
    WeakGrafting.satInj,satEval,Option.elim] at h
  obtain ⟨a,ha,f,⟨⟨oa,hf⟩,_⟩,corr⟩ := h w d l ⟨inj,by
    intro x hx y hy
    refine ⟨?_,fun z _ e => o.2.2.2.1 x y z e.1 e.2⟩
    exact or_assoc.mpr (o.2.2.1 x hx y hy),by
    rintro s ⟨sub,ne⟩
    exact o.2.2.2.2 s sub (Classical.byContradiction fun h => ne (fun x hx => h ⟨x,hx⟩))⟩
  refine ⟨a,f,⟨oa,ha⟩,hf.1,?_⟩
  intro x y i j xi yj
  obtain ⟨hx,hi⟩ := entryBound hf.1.1 xi
  obtain ⟨hy,hj⟩ := entryBound hf.1.1 yj
  exact (corr x hx y hy i hi j hj ⟨xi,yj⟩).mp

theorem countProduct (H : Weak E) (hw : Omega E w) (ha : Small E w a)
    (hp : Core.isProduct E a w p) : ∃ g, WeakGrafting.Inj E p w g := by
  obtain ⟨_,f,hf⟩ := ha
  obtain ⟨r,hr,low⟩ := WeakStringSize.diagonal H w
  let R := fun x i => ∃ j n k, kuratowski E j n x ∧ G E f j k ∧ T E r k n i
  obtain ⟨g,hg,pick⟩ := selectWeak H (Core.exist (Core.exist (Core.exist
    (Core.pair v2 v1 v4 ⊓ (Core.eval (u5 (0 : Fin 2)) v2 v0 ⊓ tri (u5 1) v0 v1 v3)))))
    ![f,r] p w R (by intro x i; simp only [satEx,satAnd,satK,satEval,satT,Option.elim]; rfl)
    (by
      intro x hx
      obtain ⟨j,hj,n,hn,q⟩ := (hp x).mp hx
      obtain ⟨k,hk,gk⟩ := (hf.1.2 j hj).exists
      obtain ⟨i,hi⟩ := WeakStringSize.pairTotal H hw hr low n hn k hk
      exact ⟨i,(hr _ _ _).mp hi |>.2.2.1,j,n,k,q,gk,hi⟩)
  have val (x) (hx : E x p) (i) (gi : G E g x i) : R x i := by
    obtain ⟨j,gj,hj⟩ := pick x hx
    exact (hg.1.2 x hx).unique gj gi ▸ hj
  refine ⟨g,seqGraph hg ?_,?_⟩
  · intro x hx
    obtain ⟨i,gi,_,_,_,_,_,h⟩ := pick x hx
    exact ⟨i,((hr _ _ _).mp h).2.2.1,gi⟩
  rintro x hx y hy i hi ⟨gx,gy⟩
  obtain ⟨j,n,k,q,u,s⟩ := val x hx i gx
  obtain ⟨j',n',k',q',u',s'⟩ := val y hy i gy
  obtain ⟨rfl,rfl⟩ := WeakStringSize.pairDecode H hw hr i hi _ _ _ _ s s'
  obtain rfl := hf.2 j (entryBound hf.1.1 u).1 j' (entryBound hf.1.1 u').1 k
    (entryBound hf.1.1 u).2 ⟨u,u'⟩
  exact (pairWeak H j n).unique q q'

def Lex (E : M → M → Prop) (x y : M) :=
  ∃ i n j m, kuratowski E i n x ∧ kuratowski E j m y ∧ (E j i ∨ i = j ∧ E m n)

theorem lexOrder (H : Weak E) (hw : Omega E w) (ha : isOrdSet E a)
    (hp : Core.isProduct E a w p) :
    ∃ l, WO E p l ∧ ∀ x, E x p → ∀ y, E y p → (G E l x y ↔ Lex E x y) := by
  obtain ⟨l,rel,h⟩ := Simulation.table H (n := 0)
    (Core.exist (Core.exist (Core.exist (Core.exist
      (Core.pair v3 v2 v5 ⊓ (Core.pair v1 v0 v4 ⊓
        (Core.mem v1 v3 ⊔ (Core.eq v3 v1 ⊓ Core.mem v0 v2))))))))
    Fin.elim0 p p (Lex E) (by intro x y; simp only [satEx,satAnd,satK,satOr,satEq,satMem,Option.elim]; rfl)
  have ends {x y} (g : G E l x y) : E x p ∧ E y p := by
    obtain ⟨z,hz,q⟩ := g
    obtain ⟨_,hu,_,hv,q'⟩ := rel z hz
    obtain ⟨rfl,rfl⟩ := pairCoords q q'
    exact ⟨hu,hv⟩
  have test {x y i n j m} (hx : E x p) (hy : E y p)
      (u : kuratowski E i n x) (v : kuratowski E j m y) :
      G E l x y ↔ E j i ∨ i = j ∧ E m n := by
    rw [h x hx y hy]
    refine ⟨?_,fun e => ⟨i,n,j,m,u,v,e⟩⟩
    rintro ⟨_,_,_,_,q,q',e⟩
    obtain ⟨rfl,rfl⟩ := pairCoords u q
    obtain ⟨rfl,rfl⟩ := pairCoords v q'
    exact e
  refine ⟨l,⟨rel,?_,?_,?_,?_⟩,h⟩
  · intro x hx g
    obtain ⟨i,_,n,_,u⟩ := (hp x).mp hx
    rcases (test hx hx u u).mp g with e|⟨_,e⟩ <;> exact noCycle H _ _ e e
  · intro x hx y hy
    obtain ⟨i,hi,n,hn,u⟩ := (hp x).mp hx
    obtain ⟨j,hj,m,hm,v⟩ := (hp y).mp hy
    rw [test hx hy u v,test hy hx v u]
    rcases ordCompare H (ordMember ha hi) (ordMember ha hj) with rfl|ij|ji
    · rcases ordCompare H (natFacts H hw n hn).1 (natFacts H hw m hm).1 with rfl|nm|mn
      · exact .inl ((pairWeak H i n).unique u v)
      · exact .inr (.inr (.inr ⟨rfl,nm⟩))
      · exact .inr (.inl (.inr ⟨rfl,mn⟩))
    · exact .inr (.inr (.inl ij))
    · exact .inr (.inl (.inl ji))
  · intro x y z xy yz
    obtain ⟨hx,hy⟩ := ends xy
    have hz := (ends yz).2
    obtain ⟨i,hi,n,hn,u⟩ := (hp x).mp hx
    obtain ⟨j,_,m,_,v⟩ := (hp y).mp hy
    obtain ⟨k,_,b,_,q⟩ := (hp z).mp hz
    apply (test hx hz u q).mpr
    rcases (test hx hy u v).mp xy with ji|⟨rfl,mn⟩ <;>
      rcases (test hy hz v q).mp yz with kj|⟨rfl,bm⟩
    · exact .inl ((ordMember ha hi).1 _ ji _ kj)
    · exact .inl ji
    · exact .inl kj
    · exact .inr ⟨rfl,(natFacts H hw n hn).1.1 _ mn _ bm⟩
  · rintro s sub ⟨x,hx⟩
    obtain ⟨i,hi,n,hn,u⟩ := (hp x).mp (sub x hx)
    obtain ⟨c,hc⟩ := subsetWeak H (Core.exist (Core.bex (u2 (0 : Fin 1)) (Core.pair v2 v1 v0)))
      ![s] a (fun j => ∃ m y, E y s ∧ kuratowski E j m y)
      (by intro j; simp only [satEx,satBex,satK,Option.elim]; rfl)
    obtain ⟨j,hj,mj⟩ := minimalWeak H c ⟨i,(hc i).mpr ⟨hi,n,x,hx,u⟩⟩
    obtain ⟨_,m,y,hy,v⟩ := (hc j).mp hj
    obtain ⟨_,_,_,hm,v'⟩ := (hp y).mp (sub y hy)
    obtain ⟨rfl,rfl⟩ := pairCoords v v'
    obtain ⟨b,hb⟩ := subsetWeak H (Core.bex (u1 (0 : Fin 2)) (Core.pair (u2 1) v1 v0))
      ![s,j] w (fun k => ∃ z, E z s ∧ kuratowski E j k z)
      (by intro k; simp only [satBex,satK,Option.elim]; rfl)
    obtain ⟨k,hk,mk⟩ := minimalWeak H b ⟨m,(hb m).mpr ⟨hm,y,hy,v⟩⟩
    obtain ⟨_,z,hz,q⟩ := (hb k).mp hk
    refine ⟨z,hz,?_⟩
    intro r hr zr
    obtain ⟨e,he,f,hf,g⟩ := (hp r).mp (sub r hr)
    rcases (test (sub z hz) (sub r hr) q g).mp zr with lt|⟨rfl,lt⟩
    · exact mj e ((hc e).mpr ⟨he,f,r,hr,g⟩) lt
    exact mk f ((hb f).mpr ⟨hf,r,hr,g⟩) lt

structure Stretch (E : M → M → Prop) (w a b f : M) : Prop where
  total : ∀ i, E i a → ∀ n, E n w → ∃ x, T E f i n x
  bound : ∀ i n x, T E f i n x → E x b
  lt : ∀ i n j m x y, T E f i n x → T E f j m y → (E i j ∨ i = j ∧ E n m) → E x y

theorem stretch (H : Weak E) (hw : Omega E w) (ha : Small E w a) :
    ∃ b f, Small E w b ∧ Stretch E w a b f := by
  obtain ⟨p,hp⟩ := productWeak H a w
  obtain ⟨l,o,h⟩ := lexOrder H hw ha.1 hp
  obtain ⟨b,f,hb,hf,lt⟩ := reduceOrder H o (countProduct H hw ha hp)
  refine ⟨b,f,hb,?_,?_,?_⟩
  · intro i hi n hn
    obtain ⟨x,q,_⟩ := pairWeak H i n
    obtain ⟨y,_,g⟩ := (hf.2 x ((hp x).mpr ⟨i,hi,n,hn,q⟩)).exists
    exact ⟨y,x,q,g⟩
  · rintro i n x ⟨_,_,g⟩
    exact (entryBound hf.1 g).2
  · rintro i n j m x y ⟨u,q,g⟩ ⟨v,r,k⟩ e
    apply lt v u y x k g
    apply (h v (entryBound hf.1 k).1 u (entryBound hf.1 g).1).mpr
    exact ⟨j,m,i,n,r,q,e.imp_right (fun s => ⟨s.1.symm,s.2⟩)⟩

def Cell (E : M → M → Prop) (f g i n x : M) := ∃ k, T E f i n k ∧ G E g k x

def cellForm (f g i n x : α) : Form α :=
  Core.exist (tri (u1 f) (u1 i) (u1 n) v0 ⊓ Core.eval (u1 g) v0 (u1 x))

theorem satCell (f g i n x : α) (s : α → M) :
    Sat E (cellForm f g i n x) s ↔ Cell E (s f) (s g) (s i) (s n) (s x) := by
  simp only [cellForm,satEx,satAnd,satT,satEval,Option.elim,Cell]

structure Grid (E : M → M → Prop) (w t a f g top : M) : Prop where
  total : ∀ i, E i a → ∀ n, E n w → ∃ x, Cell E f g i n x
  bound : ∀ i n x, Cell E f g i n x → E x top ∧ setIncl E t x
  inc : ∀ {i n j m x y}, Cell E f g i n x → Cell E f g j m y →
    (E i j ∨ i = j ∧ E n m) → Above E x y

theorem grid (H : Weak E) (hw : Omega E w) (ha : Small E w a)
    (hs : WeakGrafting.Supply E w t) : ∃ f g top, Grid E w t a f g top := by
  obtain ⟨b,f,hb,F⟩ := stretch H hw ha
  obtain ⟨d,sd,g,hg,level⟩ := hs b hb
  have bd := (sd b).mpr (.inr rfl)
  have sub : setIncl E b d := fun i hi => (sd i).mpr (.inl hi)
  obtain ⟨top,gt,ht⟩ := level b bd
  refine ⟨f,g,top,?_,?_,?_⟩
  · intro i hi n hn
    obtain ⟨k,hk⟩ := F.total i hi n hn
    obtain ⟨x,gx,_⟩ := level k (sub k (F.bound _ _ _ hk))
    exact ⟨x,k,hk,gx⟩
  · rintro i n x ⟨k,hk,gx⟩
    have kb := F.bound _ _ _ hk
    obtain ⟨u,gu,hu⟩ := level k (sub k kb)
    obtain rfl := (hg.1.2 k (sub k kb)).unique gx gu
    exact ⟨(ht x).mpr (.inr ⟨k,kb,x,gx,fun _ e => e⟩),fun z hz => (hu z).mpr (.inl hz)⟩
  · rintro i n j m x y ⟨k,hk,gx⟩ ⟨l,hl,gy⟩ e
    have kl := F.lt _ _ _ _ _ _ hk hl e
    have kd := sub k (F.bound _ _ _ hk)
    have lb := F.bound _ _ _ hl
    obtain ⟨u,gu,hu⟩ := level k kd
    obtain ⟨v,gv,hv⟩ := level l (sub l lb)
    obtain rfl := (hg.1.2 k kd).unique gx gu
    obtain rfl := (hg.1.2 l (sub l lb)).unique gy gv
    refine ⟨?_,fun z hz => (hv z).mpr (.inr ⟨k,kl,x,gx,hz⟩)⟩
    intro z hz
    apply (hv z).mpr
    rcases (hu z).mp hz with h|⟨r,rk,q⟩
    · exact .inl h
    exact .inr ⟨r,(ordMember hb.1 lb).1 k kl r rk,q⟩

variable {g top r : M}

theorem Grid.block (C : Grid E w t a f g top) (H : Weak E) (hw : Omega E w)
    (hi : E i a) (hn : E n w) (cx : Cell E f g i n x)
    (cy : Cell E f g j m y) (ij : E i j) : Block E x y := by
  intro N
  suffices ∀ n, E n w → ∀ u, Cell E f g i n u → ∀ d, setIncl E d u →
      ∃ p : ℕ → M, p 0 = d ∧ setIncl E (p N) y ∧ ∀ k < N, Level E (p k) (p (k+1)) from
    this n hn x cx x (subRefl x)
  induction N with
  | zero =>
    intro n _ u cu d du
    exact ⟨fun _ => d,rfl,subTrans du (C.inc cu cy (.inl ij)).1,fun _ h => by omega⟩
  | succ N ih =>
    intro n hn u cu d du
    obtain ⟨k,hk,sk⟩ := hw.1.2 n hn
    obtain ⟨v,cv⟩ := C.total i hi k hk
    have up := C.inc cu cv (.inr ⟨rfl,(sk n).mpr (.inr rfl)⟩)
    obtain ⟨b,hb⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 1)) ⊔ Core.subset v0 (u1 0))
      ![d] v (fun z => E z d ∨ setIncl E z d) (by intro z; rw [satOr,satMem,satSub]; rfl)
    have L : Level E d b := by
      intro z
      rw [hb]
      exact and_iff_right_of_imp (fun e => e.elim (fun h => up.1 z (du z h))
        (fun h => up.2 z (subTrans h du)))
    obtain ⟨p,hp,py,steps⟩ := ih k hk v cv b (fun z h => ((hb z).mp h).1)
    subst b
    refine ⟨fun j => Nat.casesOn j d p,rfl,py,?_⟩
    intro j hj
    cases j with
    | zero => exact L
    | succ j => exact steps j (by omega)

theorem Grid.naturals (C : Grid E w t a f g top) (H : Weak E) (hw : Omega E w)
    (hi : E i a) (cy : Cell E f g j m y) (ij : E i j) : setIncl E w y := by
  have first : ∀ n, E n w → ∀ u, Cell E f g i n u → setIncl E n u := by
    apply inductionWeak H hw (Core.univ ((cellForm (u2 (0 : Fin 3)) (u2 1) (u2 2) v1 v0).imp
      (Core.subset v1 v0))) ![f,g,i] (fun n => ∀ u, Cell E f g i n u → setIncl E n u)
      (by intro n; simp only [satAll,satImp,satCell,satSub,Option.elim]; rfl)
    · exact fun z ez _ _ s hs => (ez s hs).elim
    intro n k hn sk ih v cv
    obtain ⟨u,cu⟩ := C.total i hi n hn
    have up := C.inc cu cv (.inr ⟨rfl,(sk n).mpr (.inr rfl)⟩)
    intro z hz
    rcases (sk z).mp hz with h|rfl
    · exact up.1 _ (ih u cu _ h)
    exact up.2 _ (ih u cu)
  intro n hn
  obtain ⟨u,cu⟩ := C.total i hi n hn
  exact (C.inc cu cy (.inl ij)).2 n (first n hn u cu)

theorem indexed (H : Weak E) (C : Grid E w t a f g top)
    (F : Stretch E w b a p) (hf : Seq E r d l) (rb : setIncl E r b)
    (hn : E n w) (hz : E z w) :
    ∃ A, graphOn E A d ∧ ∀ i x, G E A i x →
      ∃ j k, G E l i j ∧ T E p j n k ∧ Cell E f g k z x := by
  let R := fun i x => ∃ j k, G E l i j ∧ T E p j n k ∧ Cell E f g k z x
  obtain ⟨A,hA,h⟩ := selectWeak H (Core.exist (Core.exist
    (Core.eval (u4 (0 : Fin 6)) v3 v1 ⊓ (tri (u4 1) v1 (u4 2) v0 ⊓
      cellForm (u4 3) (u4 4) v0 (u4 5) v2)))) ![l,p,n,f,g,z] d top R
    (by intro i x; simp only [satEx,satAnd,satEval,satT,satCell,Option.elim]; rfl)
    (by
      intro i hi
      obtain ⟨j,hj,gj⟩ := (hf.2 i hi).exists
      obtain ⟨k,tk⟩ := F.total j (rb j hj) n hn
      obtain ⟨x,cx⟩ := C.total k (F.bound _ _ _ tk) z hz
      exact ⟨x,(C.bound _ _ _ cx).1,j,k,gj,tk,cx⟩)
  refine ⟨A,hA,?_⟩
  intro i x gx
  have hi := (hA.1.1 i).mpr ⟨x,gx⟩
  obtain ⟨y,gy,hy⟩ := h i hi
  exact (hA.1.2 i hi).unique gy gx ▸ hy

/-- Use rows (i,2) and (i,3) for the two endpoints. Rows (i,0) and
(i,1) give a uniform capacity proof even at the first index. The
additional index at the end works also when the given order is empty. -/
theorem build : Expected.build := by
  intro M ne E H w t D l K om sup tree o inj
  have hw : Omega E w := (satOmega w id).mp om
  have hs : WeakGrafting.Supply E w t := (WeakGrafting.satSupply w t id).mp sup
  have ht : Tree E w w D := (satTree w w D id).mp tree
  obtain ⟨a,h,ha,hh,lt⟩ := reduceOrder (w := w) H o
    ⟨K,seqGraph inj.1 inj.2.1,fun x _ y _ k _ e => inj.2.2 x y k e.1 e.2⟩
  obtain ⟨b,hb,sb⟩ := WeakGrafting.larger H hw ha
  have ab : setIncl E a b := fun x hx => (sb x).mpr (.inl hx)
  have last := (sb a).mpr (.inr rfl)
  obtain ⟨c,p,hc,F⟩ := stretch H hw hb
  obtain ⟨f,g,top,C⟩ := grid H hw hc hs
  obtain ⟨z,hz,_⟩ := hw.1.1
  obtain ⟨u,hu,su⟩ := hw.1.2 z hz
  obtain ⟨v,hv,sv⟩ := hw.1.2 u hu
  obtain ⟨e,he,se⟩ := hw.1.2 v hv
  have zu := (su z).mpr (.inr rfl)
  have uv := (sv u).mpr (.inr rfl)
  have ve := (se v).mpr (.inr rfl)
  obtain ⟨A,hA,valA⟩ := indexed H C F hh ab hv hz
  obtain ⟨B,hB,valB⟩ := indexed H C F hh ab he hz
  obtain ⟨i0,t0⟩ := F.total a last z hz
  obtain ⟨i1,t1⟩ := F.total a last u hu
  obtain ⟨i2,t2⟩ := F.total a last v hv
  obtain ⟨i3,t3⟩ := F.total a last e he
  obtain ⟨q,cq⟩ := C.total i0 (F.bound _ _ _ t0) z hz
  obtain ⟨s,cs⟩ := C.total i1 (F.bound _ _ _ t1) z hz
  obtain ⟨R,cR⟩ := C.total i2 (F.bound _ _ _ t2) z hz
  obtain ⟨S,cS⟩ := C.total i3 (F.bound _ _ _ t3) z hz
  refine ⟨A,B,q,s,R,S,hA,hB,?_,
    C.block H hw (F.bound _ _ _ t0) hz cq cs (F.lt _ _ _ _ _ _ t0 t1 (.inr ⟨rfl,zu⟩)),
    C.block H hw (F.bound _ _ _ t1) hz cs cR (F.lt _ _ _ _ _ _ t1 t2 (.inr ⟨rfl,uv⟩)),
    C.block H hw (F.bound _ _ _ t2) hz cR cS (F.lt _ _ _ _ _ _ t2 t3 (.inr ⟨rfl,ve⟩))⟩
  intro i d r gi gr
  obtain ⟨j,k,gj,tk,cd⟩ := valA i d gi
  obtain ⟨j',m,gj',tm,cr⟩ := valB i r gr
  obtain rfl := uniqueVal hh gj gj'
  have ja := (entryBound hh.1 gj).2
  obtain ⟨x,tx⟩ := F.total j (ab j ja) z hz
  obtain ⟨y,ty⟩ := F.total j (ab j ja) u hu
  obtain ⟨b1,c1⟩ := C.total y (F.bound _ _ _ ty) z hz
  have wb := C.naturals H hw (F.bound _ _ _ tx) c1 (F.lt _ _ _ _ _ _ tx ty (.inr ⟨rfl,zu⟩))
  have yk := F.lt _ _ _ _ _ _ ty tk (.inr ⟨rfl,uv⟩)
  have bd := C.block H hw (F.bound _ _ _ ty) hz c1 cd yk
  refine ⟨(C.bound _ _ _ cd).2,subTrans wb (C.inc c1 cd (.inl yk)).1,?_,
    C.block H hw (F.bound _ _ _ tk) hz cd cr (F.lt _ _ _ _ _ _ tk tm (.inr ⟨rfl,ve⟩)),
    (C.inc cr cq (.inl (F.lt _ _ _ _ _ _ tm t0 (.inl ja)))).1,?_⟩
  · intro X hX
    obtain ⟨n,hn,seq,_⟩ := ht X hX
    exact smallRel bd (subTrans (natFacts H hw n hn).2 wb) wb seq.1
  · intro i' r' ii' gi'
    obtain ⟨j',m',gj',tm',cr'⟩ := valB i' r' gi'
    exact (C.inc cr' cd (.inl (F.lt _ _ _ _ _ _ tm' tk (.inl (lt i i' j j' gj gj' ii'))))).1

end PC2D1.FND06.WeakReservoir
