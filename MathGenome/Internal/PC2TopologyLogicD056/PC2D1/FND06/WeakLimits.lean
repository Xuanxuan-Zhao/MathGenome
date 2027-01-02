import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakLimits
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakBounds
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakCodes
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakLimits
open JointFoundations.FND02 FirstOrder.Language WeakRanks WeakOpen WeakBounds
open JointFoundations.FND02.Core (graphOn graphValue setIncl)
open private satAnd satAll satEx satBall satBex satExact satK satMem satEval satGraph
  satImp satNeg satOr satIff satEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
set_option linter.unusedSectionVars false
variable {α M : Type} [Nonempty M] {E : M → M → Prop}
local notation "Sat" => Core.satisfies
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base
local notation "G" => graphValue
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
variable {w h l i j k m n K D c g : M}

theorem assign : Expected.assign := by
  intro M ne E w h hc
  simp only [WeakCodes.countable,WeakCodes.injects,satEx,satAnd,satGraph,
    WeakTheory.sequence,satBall,satBex,satEval,satImp,satEq,Option.elim,id] at hc
  obtain ⟨K,⟨gr,ran⟩,inj⟩ := hc
  refine ⟨K,gr,ran,?_⟩
  intro x y z xz yz
  have hx := (gr.1.1 x).mpr ⟨z,xz⟩
  have hy := (gr.1.1 y).mpr ⟨z,yz⟩
  obtain ⟨t,tw,xt⟩ := ran x hx
  obtain rfl := (gr.1.2 x hx).unique xt xz
  exact inj x hx y hy t tw ⟨xz,yz⟩

def Above (E : M → M → Prop) (h l K g n i : M) :=
  ∀ a, E a n → ∀ j, E j h → (G E K j a ∨ G E g a j) → G E l i j

def aboveForm (h l K g n i : α) :=
  Core.ball n (Core.ball (u1 h)
    ((Core.eval (u2 K) v0 v1 ⊔ Core.eval (u2 g) v1 v0).imp (Core.eval (u2 l) (u2 i) v0)))

theorem satAbove (h l K g n i : α) (v : α → M) :
    Sat E (aboveForm h l K g n i) v ↔ Above E (v h) (v l) (v K) (v g) (v n) (v i) := by
  simp only [aboveForm,Above,satBall,satImp,satOr,satEval,Option.elim]

theorem higher (o : LimitOrder E h l) (hi : E i h) (hj : E j h) :
    ∃ k, E k h ∧ G E l k i ∧ G E l k j := by
  rcases o.1.2.2.1 i hi j hj with rfl|ij|ji
  · obtain ⟨k,ki⟩ := o.2.2 i hi
    exact ⟨k,(endpoints o.1 ki).1,ki,ki⟩
  · obtain ⟨k,ki⟩ := o.2.2 i hi
    exact ⟨k,(endpoints o.1 ki).1,ki,o.1.2.2.2.1 _ _ _ ki ij⟩
  · obtain ⟨k,kj⟩ := o.2.2 j hj
    exact ⟨k,(endpoints o.1 kj).1,o.1.2.2.2.1 _ _ _ kj ji,kj⟩

theorem bound (H : Weak E) (hw : Omega E w) (o : LimitOrder E h l)
    (inj : Inj E h w K) (gr : graphOn E g c) :
    ∀ n, E n w → ∃ i, E i h ∧ Above E h l K g n i := by
  apply inductionWeak H hw (Core.bex (u1 (0 : Fin 4))
    (aboveForm (u2 0) (u2 1) (u2 2) (u2 3) v1 v0)) ![h,l,K,g]
    (fun n => ∃ i, E i h ∧ Above E h l K g n i)
    (by intro x; simp only [satBex,satAbove,Option.elim]; rfl)
  · intro z hz
    obtain ⟨i,hi⟩ := o.2.1
    exact ⟨i,hi,fun a ha => (hz a ha).elim⟩
  rintro n m _ nm ⟨i,hi,bi⟩
  have aux (R : M → Prop) (uniq : ∀ x y, R x → R y → x = y) :
      ∃ j, E j h ∧ ∀ x, E x h → R x → G E l j x := by
    by_cases ex : ∃ x, E x h ∧ R x
    · obtain ⟨x,hx,rx⟩ := ex
      obtain ⟨j,jx⟩ := o.2.2 x hx
      exact ⟨j,(endpoints o.1 jx).1,fun y _ ry => uniq x y rx ry ▸ jx⟩
    exact ⟨i,hi,fun y hy ry => (ex ⟨y,hy,ry⟩).elim⟩
  obtain ⟨j,hj,bj⟩ := aux (fun x => G E K x n) (fun x y => inj.2.2 x y n)
  obtain ⟨k,hk,bk⟩ := aux (G E g n) (fun _ _ x y =>
    (gr.1.2 n ((gr.1.1 n).mpr ⟨_,x⟩)).unique x y)
  obtain ⟨u,hu,uj,uk⟩ := higher o hj hk
  obtain ⟨v,hv,vi,vu⟩ := higher o hi hu
  refine ⟨v,hv,?_⟩
  intro a ha x hx e
  rcases (nm a).mp ha with ha|rfl
  · exact o.1.2.2.2.1 _ _ _ vi (bi a ha x hx e)
  apply o.1.2.2.2.1 _ _ _ vu
  exact e.elim (fun p => o.1.2.2.2.1 _ _ _ uj (bj x hx p))
    (fun p => o.1.2.2.2.1 _ _ _ uk (bk x hx p))

theorem stabilization : Expected.stabilization := by
  intro M ne E H w h l K D hw o sch m mw
  have om : Omega E w := (satOmega w id).mp hw
  obtain ⟨i,hi,b⟩ := bound H om o sch.1 sch.2.1 m mw
  refine ⟨i,hi,?_⟩
  intro j d jd dm
  have hj := (sch.2.1.1.1 j).mpr ⟨d,jd⟩
  obtain ⟨k,kw,jk⟩ := sch.1.2.1 j hj
  apply b k _ j hj (.inl jk)
  have kd := (sch.2.2 j k d jk jd).2
  rcases ordCompare H (natFacts H om k kw).1 (natFacts H om m mw).1 with rfl|km|mk
  · exact (noCycle H d d (kd d dm) (kd d dm)).elim
  · exact km
  · exact (noCycle H d m dm (kd m mk)).elim

theorem naturalOrder (H : Weak E) (hw : Omega E w) :
    ∃ r, WO E w r ∧ ∀ n, E n w → ∀ m, G E r n m ↔ E m n := by
  obtain ⟨r,rel,spec⟩ := Simulation.table H (n := 0) (Core.mem v0 v1) Fin.elim0 w w
    (fun n m => E m n) (fun _ _ => Iff.rfl)
  have ends {n m} (e : G E r n m) : E n w ∧ E m w := by
    obtain ⟨z,hz,p⟩ := e
    obtain ⟨x,hx,y,hy,q⟩ := rel z hz
    obtain ⟨rfl,rfl⟩ := pairCoords p q
    exact ⟨hx,hy⟩
  have iff (n) (nw : E n w) (m) : G E r n m ↔ E m n :=
    ⟨fun e => (spec n nw m (ends e).2).mp e,
     fun e => (spec n nw m ((natFacts H hw n nw).2 m e)).mpr e⟩
  refine ⟨r,⟨rel,?_,?_,?_,?_⟩,iff⟩
  · intro x hx e
    have xx := (iff x hx x).mp e
    exact noCycle H x x xx xx
  · intro x hx y hy
    rw [iff x hx,iff y hy,(show E y x ∨ E x y ↔ E x y ∨ E y x from or_comm)]
    exact ordCompare H (natFacts H hw x hx).1 (natFacts H hw y hy).1
  · intro x y z xy yz
    have hx := (ends xy).1
    exact (iff x hx z).mpr ((natFacts H hw x hx).1.1 y ((iff x hx y).mp xy)
      z ((iff y (ends xy).2 z).mp yz))
  · intro a aw ne
    obtain ⟨x,hx,min⟩ := minimalWeak H a ne
    exact ⟨x,hx,fun y hy e => min y hy ((iff x (aw x hx) y).mp e)⟩

def Pick (E : M → M → Prop) (h l K i n g y : M) :=
  Above E h l K g n y ∧ (WeakRanks.Empty E n → y = i) ∧
  (¬ WeakRanks.Empty E n → ∀ z, E z h → Above E h l K g n z → ¬ G E l y z)

def pickForm (h l K i n g y : α) :=
  aboveForm h l K g n y ⊓ ((Core.empty n).imp (Core.eq y i)) ⊓
  ((Core.empty n).not.imp (Core.ball h
    ((aboveForm (u1 h) (u1 l) (u1 K) (u1 g) (u1 n) v0).imp
      (Core.eval (u1 l) (u1 y) v0).not)))

def rule := pickForm (u3 (0 : Fin 4)) (u3 1) (u3 2) (u3 3) v2 v1 v0

theorem pickRule (h l K i n g y : M) :
    Rule E rule ![h,l,K,i] n g y ↔ Pick E h l K i n g y := by
  simp only [Rule,rule,pickForm,satAnd,satAbove,satImp,satNeg,satEq,satBall,
    Core.empty,satAll,satMem,satEval,Option.elim,Pick,WeakRanks.Empty,and_assoc]
  rfl

theorem sequence : Expected.sequence := by
  intro M ne E H w h l K hw o inj i hi
  have om : Omega E w := (satOmega w id).mp hw
  obtain ⟨r,wo,rr⟩ := naturalOrder H om
  suffices ∃ g, Initial E w r h w g ∧ Valid E (Rule E rule ![h,l,K,i]) g by
    obtain ⟨g,A,V⟩ := this
    have pick {n y} (e : G E g n y) := (pickRule ..).mp (V n y e)
    refine ⟨g,A.1,fun _ _ e => ⟨rangeMem A e,(pick e).2.1⟩,
      fun n m j k nm nj mk => (pick mk).1 n nm j (rangeMem A nj) (.inr nj),?_⟩
    intro j hj
    obtain ⟨a,aw,ja⟩ := inj.2.1 j hj
    obtain ⟨b,bw,ab⟩ := om.1.2 a aw
    obtain ⟨k,bk⟩ := (A.1.1.1 b).mp bw
    exact ⟨b,k,bw,bk,(pick bk).1 a ((ab a).mpr (.inr rfl)) j hj (.inl ja)⟩
  apply recursion M E H w r h wo rule ![h,l,K,i]
  · intro n nw c g _ c' g' _ past y
    have eq : Above E h l K g n = Above E h l K g' n := by
      funext x
      unfold Above
      apply propext
      exact forall_congr' fun a => forall_congr' fun an => forall_congr' fun j =>
        forall_congr' fun _ => imp_congr (or_congr Iff.rfl
          (past a ((rr n nw a).mpr an) j)) Iff.rfl
    rw [pickRule,pickRule]
    unfold Pick
    rw [eq]
  · intro n nw c g A _ _
    simp only [pickRule]
    by_cases z : WeakRanks.Empty E n
    · exact ⟨i,⟨hi,(fun a ha => (z a ha).elim),fun _ => rfl,fun nz => (nz z).elim⟩,
        fun _ h => h.2.2.1 z⟩
    obtain ⟨b,hb⟩ := subsetWeak H (aboveForm (u1 (0 : Fin 5)) (u1 1) (u1 2)
      (u1 3) (u1 4) v0) ![h,l,K,g,n] h (Above E h l K g n)
      (by intro x; rw [satAbove]; rfl)
    obtain ⟨a,ha,ba⟩ := bound H om o inj A.1 n nw
    obtain ⟨x,xb,min⟩ := o.1.2.2.2.2 b (fun y hy => ((hb y).mp hy).1)
      ⟨a,(hb a).mpr ⟨ha,ba⟩⟩
    obtain ⟨xh,bx⟩ := (hb x).mp xb
    refine ⟨x,⟨xh,bx,fun e => (z e).elim,fun _ y yh by' =>
      min y ((hb y).mpr ⟨yh,by'⟩)⟩,?_⟩
    rintro y ⟨yh,by',_,my⟩
    rcases o.1.2.2.1 y yh x xh with e|yx|xy
    · exact e
    · exact (my z x xh bx yx).elim
    · exact (min y ((hb y).mpr ⟨yh,by'⟩) xy).elim

variable {d r A T P F U a b s t x y z p f u : M}
open Simulation (satDepth depthForm)
theorem quiet (o : LimitOrder E h l) (li : Late E h l D m i) (j : M) :
    Quiet E l D m i j := by
  rintro k n kn nm (rfl|ki) _
  · exact o.1.2.1 k li.1 (li.2 k n kn nm)
  · exact o.1.2.1 i li.1 (o.1.2.2.2.1 _ _ _ (li.2 k n kn nm) ki)

theorem later (o : LimitOrder E h l) (li : Late E h l D m i) (ji : G E l j i) :
    Late E h l D m j :=
  ⟨(endpoints o.1 ji).1,fun k n kn nm => o.1.2.2.2.1 _ _ _ ji (li.2 k n kn nm)⟩

def lateForm (h l D m i : α) :=
  Core.mem i h ⊓ Core.univ (Core.univ ((Core.eval (u2 D) v1 v0).imp
    ((Core.mem v0 (u2 m)).imp (Core.eval (u2 l) (u2 i) v1))))

theorem satLate (h l D m i : α) (v : α → M) :
    Sat E (lateForm h l D m i) v ↔ Late E (v h) (v l) (v D) (v m) (v i) := by
  simp only [lateForm,Late,satAnd,satAll,satImp,satMem,satEval,Option.elim]

theorem depth (dx : Dom E x n) : Depth E x n :=
  ⟨n,(satDom _ _ id).mpr dx,subRefl _⟩

theorem widen (ad : setIncl E a d) (fx : Seq E a n x) : Seq E d n x := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,y,hy,pair⟩ := fx.1 z hz
    exact ⟨i,hi,y,ad y hy,pair⟩
  · intro i hi
    obtain ⟨y,⟨hy,iy⟩,un⟩ := fx.2 i hi
    exact ⟨y,⟨ad y hy,iy⟩,fun z e => un z ⟨(entryBound fx.1 e.2).2,e.2⟩⟩

structure System (E : M → M → Prop) [Nonempty M] (w h l K D d A T P F U : M) : Prop
    extends Tower E w h l K D d A T P F U where
  model : Weak E
  nat : Omega E w

namespace System
variable (C : System E w h l K D d A T P F U)
include C

theorem stage (ih : E i h) :
    ∃ a t, G E A i a ∧ G E T i t ∧ setIncl E a d ∧ setIncl E t d ∧ Arena E w a t := by
  obtain ⟨a,ia⟩ := (C.alph.1.1 i).mp ih
  obtain ⟨t,it⟩ := (C.trees.1.1 i).mp ih
  obtain ⟨ad,td,pr⟩ := C.bounded i a t ia it
  obtain ⟨tr,rt,nx⟩ := (satPruned ..).mp pr
  exact ⟨a,t,ia,it,ad,td,C.model,C.nat,tr,rt,nx⟩

theorem late (mw : E m w) : ∃ i, Late E h l D m i :=
  stabilization M E C.model w h l K D ((satOmega w id).mpr C.nat)
    C.order C.schedule m mw

theorem sync (mw : E m w) (li : Late E h l D m i) (lj : Late E h l D m j)
    (it : G E T i t) (js : G E T j s) : Agree E m t s := by
  obtain ⟨k,_,ki,kj⟩ := higher C.order li.1 lj.1
  obtain ⟨b,z,kb,kz,_⟩ := C.stage (endpoints C.order.1 ki).1
  have aux {i t} (hi : Late E h l D m i) (ki : G E l k i) (it : G E T i t) :
      Agree E m z t := by
    obtain ⟨a,ia⟩ := (C.alph.1.1 i).mp hi.1
    obtain ⟨p,hp⟩ := (C.maps i k ki).exists
    obtain ⟨f,hf⟩ := (C.first i k ki).exists
    obtain ⟨u,hu⟩ := (C.second i k ki).exists
    exact ((C.covers i k a t b z p f u ki ia it kb kz hp hf hu).2 m mw
      (quiet C.order hi k)).1
  exact fun x dx => (aux li ki it x dx).symm.trans (aux lj kj js x dx)

def StableTree (E : M → M → Prop) (w h l D T d s : M) :=
  setIncl E s d ∧ Arena E w d s ∧
  ∀ m, E m w → ∀ i, Late E h l D m i → ∀ t, G E T i t → Agree E m s t

theorem tree : ∃ s, StableTree E w h l D T d s := by
  let R := fun x => ∃ n, E n w ∧ Dom E x n ∧
    ∃ i t, Late E h l D n i ∧ G E T i t ∧ E x t
  obtain ⟨s,hs⟩ := subsetWeak C.model (Core.bex (u1 (0 : Fin 5))
    (Core.domain v1 v0 ⊓ Core.exist (Core.exist
      (lateForm (some (u3 1)) (some (u3 2)) (some (u3 3)) v2 v1 ⊓
        Core.eval (some (u3 4)) v1 v0 ⊓ Core.mem v3 v0))))
    ![w,h,l,D,T] d R (by
      intro x
      simp only [satBex,satAnd,satEx,satDom,satLate,satEval,satMem,Option.elim,and_assoc]
      rfl)
  have agree (m) (mw : E m w) (i) (li : Late E h l D m i) (t) (it : G E T i t) :
      Agree E m s t := by
    rintro x ⟨n,dn,nm⟩
    have dx : Dom E x n := (satDom _ _ id).mp dn
    have ln : Late E h l D n i := ⟨li.1,fun j k jk kn => li.2 j k jk (nm k kn)⟩
    constructor
    · intro xs
      obtain ⟨_,k,kw,dk,j,u,lj,ju,xu⟩ := (hs x).mp xs
      obtain rfl := Token.domEq C.model dk dx
      exact (C.sync kw lj ln ju it x (depth dk)).mp xu
    · intro xt
      obtain ⟨a,ia⟩ := (C.alph.1.1 i).mp li.1
      obtain ⟨_,td,pr⟩ := C.bounded i a t ia it
      obtain ⟨k,kw,fx,_⟩ := ((satPruned ..).mp pr).1 x xt
      obtain rfl := Token.domEq C.model (seqDom fx) dx
      exact (hs x).mpr ⟨td x xt,k,kw,seqDom fx,i,t,ln,it,xt⟩
  refine ⟨s,fun x hx => ((hs x).mp hx).1,⟨C.model,C.nat,?_,?_,?_⟩,agree⟩
  · intro x xs
    obtain ⟨_,n,nw,dn,i,t,li,it,xt⟩ := (hs x).mp xs
    obtain ⟨a,ia⟩ := (C.alph.1.1 i).mp li.1
    obtain ⟨ad,_,pr⟩ := C.bounded i a t ia it
    obtain ⟨k,kw,fx,res⟩ := ((satPruned ..).mp pr).1 x xt
    obtain rfl := Token.domEq C.model dn (seqDom fx)
    refine ⟨n,nw,widen ad fx,?_⟩
    intro j jn
    obtain ⟨y,yt,ry⟩ := res j jn
    have sub := (natFacts C.model C.nat n nw).1.1 j jn
    exact ⟨y,(agree n nw i li t it y ⟨j,(satDom _ _ id).mpr
      (Token.domRestr C.model fx sub ry),sub⟩).mpr yt,ry⟩
  · obtain ⟨z,zw,ez⟩ := C.nat.1.1
    obtain ⟨i,li⟩ := C.late zw
    obtain ⟨a,t,_,it,_,_,ar⟩ := C.stage li.1
    obtain ⟨x,xt,ex⟩ := ar.root
    have dx : Dom E x z := by
      intro j
      exact ⟨fun e => (ez j e).elim,by rintro ⟨_,p,hp,_⟩; exact (ex p hp).elim⟩
    exact ⟨x,(agree z zw i li t it x (depth dx)).mpr xt,ex⟩
  · intro x xs
    obtain ⟨_,n,nw,dn,_⟩ := (hs x).mp xs
    obtain ⟨m,mw,nm⟩ := C.nat.1.2 n nw
    obtain ⟨i,li⟩ := C.late mw
    obtain ⟨a,t,_,it,_,_,ar⟩ := C.stage li.1
    have ag := agree m mw i li t it
    obtain ⟨y,yt,xy⟩ := ar.next x ((ag x ⟨n,(satDom _ _ id).mpr dn,
      fun j hj => (nm j).mpr (.inl hj)⟩).mp xs)
    exact ⟨y,(ag y (depth (Decorate.childDom C.model dn xy nm))).mpr yt,xy⟩

end System

local notation "u4" x:max => some (u3 x)
local notation "u5" x:max => some (u4 x)
local notation "u6" x:max => some (u5 x)
local notation "v4" => some v3
local notation "v5" => some v4

/-- Assemble a uniformly definable array of functions, with room in the same
block for the graph of the array itself. -/
theorem array (H : Weak E) (B : Block E d r) (hd : setIncl E h d) (cd : setIncl E c d)
    {N : ℕ} (q : Form (Option (Option (Option (Fin N))))) (v : Fin N → M)
    (R : M → M → M → Prop) (sat : ∀ i x y, Rule E q v i x y ↔ R i x y)
    (total : ∀ i, E i h → ∀ x, E x c → ∃! y, E y d ∧ R i x y) :
    ∃ f, Family E h r f ∧ ∀ i p, G E f i p → graphOn E p c ∧
      ∀ x y, G E p x y → R i x y := by
  obtain ⟨a,L,Ba⟩ := advance H B
  obtain ⟨b,J,Bb⟩ := advance H Ba
  obtain ⟨e,O,Be⟩ := advance H Bb
  let S := fun i p => ∀ z, E z p ↔ ∃ x, E x c ∧ ∃ y, E y d ∧ Core.kuratowski E x y z ∧ R i x y
  have make (i) (ih : E i h) : ∃! p, E p e ∧ S i p := by
    obtain ⟨p,gr,sel⟩ := graphWeak H (n := N+1)
      (ruleForm q (fun j => u2 j.succ) (u2 0) v1 v0) (Fin.cons i v) c d (R i)
      (by intro x y; simp only [satRule,Function.comp_def,Option.elim,Fin.cons_succ,
        Fin.cons_zero]; exact sat i x y) (total i ih)
    have sp : S i p := by
      intro z
      constructor
      · intro zp
        obtain ⟨x,xc,y,xy⟩ := gr.2 z zp
        obtain ⟨t,td,xt,rt⟩ := sel x xc
        obtain rfl := (gr.1.2 x xc).unique xt (show G E p x y from ⟨z,zp,xy⟩)
        exact ⟨x,xc,t,td,xy,rt⟩
      · rintro ⟨x,xc,y,yd,xy,ry⟩
        obtain ⟨t,td,⟨u,up,xu⟩,rt⟩ := sel x xc
        obtain rfl := (total i ih x xc).unique ⟨td,rt⟩ ⟨yd,ry⟩
        exact (pairWeak H x t).unique xu xy ▸ up
    exact ⟨p,⟨O.pow (relBound L J (fun z hz => by
      obtain ⟨x,xc,y,yd,xy,_⟩ := (sp z).mp hz
      exact ⟨x,xc,y,yd,xy⟩) cd (subRefl d)),sp⟩,
      fun _ h' => extWeak H fun z => (h'.2 z).trans (sp z).symm⟩
  obtain ⟨f,gr,sel⟩ := graphWeak H (n := N+2)
    (Core.exactSet (Core.bex (u3 0) (Core.bex (u4 1) (Core.pair v1 v0 v2 ⊓
      ruleForm q (fun j => u5 j.succ.succ) v4 v1 v0))) v0)
    (Fin.cons c (Fin.cons d v)) h e S (by
      intro i p
      simp only [satExact,satBex,satAnd,satK,satRule,Function.comp_def,Option.elim,
        Fin.cons_succ,Fin.cons_zero,sat,S]
      rfl) make
  have data {i p} (ip : G E f i p) : E p e ∧ S i p := by
    have ih := (gr.1.1 i).mpr ⟨p,ip⟩
    obtain ⟨u,ue,iu,su⟩ := sel i ih
    obtain rfl := (gr.1.2 i ih).unique iu ip
    exact ⟨ue,su⟩
  have small : E f r := by
    apply smallRel Be (subTrans hd (subTrans L.up (subTrans J.up O.up))) (subRefl e)
    intro z hz
    obtain ⟨i,ih,p,kp⟩ := gr.2 z hz
    exact ⟨i,ih,p,(data ⟨z,hz,kp⟩).1,kp⟩
  refine ⟨f,⟨gr,small,fun _ _ ip => baseIncl Be _ (data ip).1⟩,?_⟩
  intro i p ip
  have sp := (data ip).2
  have val (x y) : G E p x y ↔ E x c ∧ E y d ∧ R i x y := by
    constructor
    · rintro ⟨z,hz,kp⟩
      obtain ⟨u,uc,t,td,kt,rt⟩ := (sp z).mp hz
      obtain ⟨rfl,rfl⟩ := pairCoords kp kt
      exact ⟨uc,td,rt⟩
    · rintro ⟨xc,yd,ry⟩
      obtain ⟨z,kp,_⟩ := pairWeak H x y
      exact ⟨z,(sp z).mpr ⟨x,xc,y,yd,kp,ry⟩,kp⟩
  have ex (x) (xc : E x c) : ∃! y, G E p x y := by
    simp only [val,and_iff_right xc]
    exact total i ((gr.1.1 i).mpr ⟨p,ip⟩) x xc
  refine ⟨⟨⟨fun x => ⟨fun xc => (ex x xc).exists,?_⟩,ex⟩,?_⟩,
    fun x y xy => ((val x y).mp xy).2.2⟩
  · rintro ⟨y,xy⟩
    exact ((val x y).mp xy).1
  · intro z hz
    obtain ⟨x,xc,y,_,kp,_⟩ := (sp z).mp hz
    exact ⟨x,xc,y,kp⟩

def AtLevel (E : M → M → Prop) (h l D P i x y : M) :=
  ∃ n, Dom E x n ∧ ∃ j, Late E h l D n j ∧ G E l j i ∧
    ∃ p, Row E P j i p ∧ G E p x y

def rowForm (P j i p : α) :=
  Core.exist (Core.eval (u1 P) (u1 j) v0 ⊓ Core.eval v0 (u1 i) (u1 p))

theorem satRowForm (P j i p : α) (v : α → M) :
    Sat E (rowForm P j i p) v ↔ Row E (v P) (v j) (v i) (v p) := by
  simp only [rowForm,Row,satEx,satAnd,satEval,Option.elim]

def projectionRule : Form (Option (Option (Option (Fin 4)))) :=
  Core.exist (Core.domain v2 v0 ⊓ Core.exist
    (lateForm (u5 0) (u5 1) (u5 2) v1 v0 ⊓ Core.eval (u5 1) v0 v4 ⊓
      Core.exist (rowForm (u6 3) v1 v5 v0 ⊓ Core.eval v0 v4 v3)))

theorem projectionIff (h l D P i x y : M) :
    Rule E projectionRule ![h,l,D,P] i x y ↔ AtLevel E h l D P i x y := by
  simp only [Rule,projectionRule,satEx,satAnd,satDom,satLate,satEval,satRowForm,
    Option.elim,AtLevel,and_assoc]
  rfl

namespace System
variable (C : System E w h l K D d A T P F U)
include C

theorem beyond (mw : E m w) (ih : E i h) : ∃ j, Late E h l D m j ∧ G E l j i := by
  obtain ⟨k,lk⟩ := C.late mw
  obtain ⟨j,_,jk,ji⟩ := higher C.order lk.1 ih
  exact ⟨j,later C.order lk jk,ji⟩

theorem projectData (ji : G E l j i) (it : G E T i t) (js : G E T j s)
    (hp : Row E P j i p) :
    graphOn E p s ∧
    (∀ x y, G E p x y → E y t ∧ (∀ n, Dom E x n ↔ Dom E y n) ∧
      ∀ z v, G E p z v → setIncl E z x → setIncl E v y) ∧
    ∀ m, E m w → Late E h l D m i → ∀ x y, G E p x y → Depth E x m → x = y := by
  obtain ⟨jh,ih⟩ := endpoints C.order.1 ji
  obtain ⟨a,ia⟩ := (C.alph.1.1 i).mp ih
  obtain ⟨b,jb⟩ := (C.alph.1.1 j).mp jh
  obtain ⟨f,hf⟩ := (C.first i j ji).exists
  obtain ⟨u,hu⟩ := (C.second i j ji).exists
  obtain ⟨⟨z,_,_,_,gr,pr,_⟩,fix⟩ := C.covers i j a t b s p f u ji ia it jb js hp hf hu
  refine ⟨gr,?_,fun m mw li => (fix m mw (quiet C.order li j)).2.1⟩
  intro x y xy
  obtain ⟨yt,_,dm,pref⟩ := pr x y xy
  exact ⟨yt,fun n => by simpa only [satDom,id] using dm n,pref⟩

variable (S : StableTree E w h l D T d s)
include S

theorem evaluate (xs : E x s) (dx : Dom E x n) (lj : Late E h l D n j)
    (ji : G E l j i) (hp : Row E P j i p) :
    ∃ y, E y d ∧ G E p x y := by
  obtain ⟨_,t,_,it,_,td,_⟩ := C.stage (endpoints C.order.1 ji).2
  obtain ⟨_,u,_,ju,_⟩ := C.stage lj.1
  obtain ⟨gr,pr,_⟩ := C.projectData ji it ju hp
  obtain ⟨n',nw,fx,_⟩ := S.2.1.tree x xs
  obtain rfl := Token.domEq C.model (seqDom fx) dx
  obtain ⟨y,xy⟩ := (gr.1.1 x).mp ((S.2.2 n' nw j lj u ju x (depth dx)).mp xs)
  exact ⟨y,td y (pr x y xy).1,xy⟩

theorem consistent (xs : E x s) (dx : Dom E x n) (lj : Late E h l D n j)
    (ji : G E l j i) (hp : Row E P j i p) (xy : G E p x y)
    (kj : G E l k j) (hf : Row E P k i f) : G E f x y := by
  obtain ⟨q,hq⟩ := (C.maps j k kj).exists
  obtain ⟨_,t,_,jt,_⟩ := C.stage lj.1
  obtain ⟨_,u,_,ku,_⟩ := C.stage (endpoints C.order.1 kj).1
  obtain ⟨z,_,xz⟩ := C.evaluate S xs dx (later C.order lj kj) kj hq
  obtain ⟨m,mw,fx,_⟩ := S.2.1.tree x xs
  obtain rfl := Token.domEq C.model (seqDom fx) dx
  obtain rfl := (C.projectData kj jt ku hq).2.2 m mw lj x z xz (depth dx)
  exact C.compose P (.inl rfl) i j k q p f kj ji hq hp hf x x y xz xy

theorem unique (xs : E x s) (hy : AtLevel E h l D P i x y)
    (hz : AtLevel E h l D P i x z) : y = z := by
  obtain ⟨n,dn,j,lj,ji,p,hp,xy⟩ := hy
  obtain ⟨m,dm,k,lk,ki,q,hq,xz⟩ := hz
  obtain ⟨v,vh,vj,vk⟩ := higher C.order lj.1 lk.1
  have vi := C.order.1.2.2.2.1 _ _ _ vj ji
  obtain ⟨f,hf⟩ := (C.maps i v vi).exists
  obtain ⟨_,t,_,it,_⟩ := C.stage (endpoints C.order.1 vi).2
  obtain ⟨_,u,_,vu,_⟩ := C.stage vh
  have gr := (C.projectData vi it vu hf).1
  have a := C.consistent S xs dn lj ji hp xy vj hf
  have b := C.consistent S xs dm lk ki hq xz vk hf
  exact (gr.1.2 x ((gr.1.1 x).mpr ⟨y,a⟩)).unique a b

theorem projections (B : Block E d r) (hd : setIncl E h d) :
    ∃ f, Family E h r f ∧ ∀ i p, G E f i p → graphOn E p s ∧
      ∀ x y, G E p x y → AtLevel E h l D P i x y := by
  apply array C.model B hd S.1 projectionRule ![h,l,D,P]
    (AtLevel E h l D P) (projectionIff h l D P)
  intro i ih x xs
  obtain ⟨n,nw,fx,_⟩ := S.2.1.tree x xs
  obtain ⟨j,lj,ji⟩ := C.beyond nw ih
  obtain ⟨p,hp⟩ := (C.maps i j ji).exists
  obtain ⟨y,yd,xy⟩ := C.evaluate S xs (seqDom fx) lj ji hp
  have a : AtLevel E h l D P i x y := ⟨n,seqDom fx,j,lj,ji,p,hp,xy⟩
  exact ⟨y,⟨yd,a⟩,fun _ hz => C.unique S xs hz.2 a⟩

theorem atLate (xs : E x s) (dep : Depth E x m) (lj : Late E h l D m j)
    (ji : G E l j i) (hp : Row E P j i p) (xy : AtLevel E h l D P i x y) : G E p x y := by
  obtain ⟨n,dn,nm⟩ := dep
  have dx : Dom E x n := (satDom _ _ id).mp dn
  have ln : Late E h l D n j := ⟨lj.1,fun k a ka an => lj.2 k a ka (nm a an)⟩
  obtain ⟨z,_,xz⟩ := C.evaluate S xs dx ln ji hp
  exact C.unique S xs ⟨n,dx,j,ln,ji,p,hp,xz⟩ xy ▸ xz

def Projection (E : M → M → Prop) (h l D P s i p : M) :=
  graphOn E p s ∧ ∀ x y, G E p x y → AtLevel E h l D P i x y

theorem project (it : G E T i t) (hp : Projection E h l D P s i p)
    (xy : G E p x y) :
    E y t ∧ (∀ m, E m w → Late E h l D m i → Depth E x m → x = y) ∧
    (∀ n, Sat E (Core.domain x n) id ↔ Sat E (Core.domain y n) id) ∧
    ∀ z v, G E p z v → setIncl E z x → setIncl E v y := by
  have xs := (hp.1.1.1 x).mpr ⟨y,xy⟩
  obtain ⟨n,dn,j,lj,ji,q,hq,qxy⟩ := hp.2 x y xy
  obtain ⟨_,u,_,ju,_⟩ := C.stage lj.1
  obtain ⟨_,pr,_⟩ := C.projectData ji it ju hq
  obtain ⟨yt,dm,pref⟩ := pr x y qxy
  refine ⟨yt,?_,fun k => by simpa only [satDom,id] using dm k,?_⟩
  · intro m mw li dep
    obtain ⟨k,lk,ki⟩ := C.beyond mw li.1
    obtain ⟨f,hf⟩ := (C.maps i k ki).exists
    obtain ⟨_,v,_,kv,_⟩ := C.stage lk.1
    exact (C.projectData ki it kv hf).2.2 m mw li x y
      (C.atLate S xs dep lk ki hf (hp.2 x y xy)) dep
  · intro z v zv zx
    have zs := (hp.1.1.1 z).mpr ⟨v,zv⟩
    exact pref z v (C.atLate S zs (Simulation.depthSub S.2.1 zs zx (depth dn))
      lj ji hq (hp.2 z v zv)) zx

theorem commute (ji : G E l j i) (hp : Projection E h l D P s j p)
    (hf : Row E P j i f) (hu : Projection E h l D P s i u) : Commutes E p f u := by
  intro x y z xy yz
  have xs := (hp.1.1.1 x).mpr ⟨y,xy⟩
  obtain ⟨n,dn,k,lk,kj,q,hq,qxy⟩ := hp.2 x y xy
  have ki := C.order.1.2.2.2.1 _ _ _ kj ji
  obtain ⟨v,hv⟩ := (C.maps i k ki).exists
  obtain ⟨b,xb⟩ := (hu.1.1.1 x).mp xs
  have xz := C.compose P (.inl rfl) i j k q f v kj ji hq hf hv x y z qxy yz
  exact C.unique S xs (hu.2 x b xb) ⟨n,dn,k,lk,ki,v,hv,xz⟩ ▸ xb

end System

variable {X Y : M} {B : GameRules.Player}

theorem arenaOf (H : Weak E) (hw : Omega E w) (pr : Sat E (WeakTheory.pruned w a t) id) :
    Arena E w a t := by
  obtain ⟨tr,rt,nx⟩ := (satPruned ..).mp pr
  exact ⟨H,hw,tr,rt,nx⟩

theorem emptyDom (ex : WeakRanks.Empty E x) (ez : WeakRanks.Empty E z) : Dom E x z := by
  intro j
  exact ⟨fun e => (ez j e).elim,by rintro ⟨_,q,hq,_⟩; exact (ex q hq).elim⟩

theorem stratExtension (L : Arena E w a t) (R : Arena E w b s) (ag : Agree E m s t)
    (st : Strat E B w b s X) : ∃ Y, Strat E B w a t Y ∧ Agree E m X Y := by
  obtain ⟨pr,sub,opp,det⟩ := stratIff.mp st
  have W := arenaOf R.model R.nat pr
  obtain ⟨e,ex,ee⟩ := W.root
  obtain ⟨z,_,ez⟩ := L.nat.1.1
  have et := (ag e ⟨z,(satDom _ _ id).mpr (emptyDom ee ez),fun i hi =>
    (ez i hi).elim⟩).mp (sub e ex)
  let ok := fun x => ∀ y, E y t → setIncl E y x → Depth E y m → E y X
  obtain ⟨q,hq⟩ := subsetWeak L.model (Core.ball (u1 (0 : Fin 3))
    ((Core.subset v0 v1).imp ((depthForm v0 (u2 1)).imp (Core.mem v0 (u2 2)))))
    ![t,m,X] t ok (by intro x; simp only [satBall,satImp,satSub,satDepth,satMem,Option.elim]; rfl)
  have qt : setIncl E q t := fun x hx => ((hq x).mp hx).1
  have early {x} (xq : E x q) (dx : Depth E x m) :=
    ((hq x).mp xq).2 x (qt x xq) (subRefl _) dx
  have eq : E e q := (hq e).mpr ⟨et,fun y _ ye _ =>
    (subEq L.model ye (fun j hj => (ee j hj).elim)).symm ▸ ex⟩
  have add {x y} (xq : E x q) (yt : E y t) (xy : Child E x y)
      (good : Depth E y m → E y X) : E y q := by
    refine (hq y).mpr ⟨yt,?_⟩
    intro v vt vy dv
    rcases L.before (qt x xq) yt vt xy vy with vx|rfl
    · exact ((hq x).mp xq).2 v vt vx dv
    · exact good dv
  have prq := L.subArena qt eq (fun x xq y yt yx => (hq y).mpr
    ⟨yt,fun v vt vy => ((hq x).mp xq).2 v vt (subTrans vy yx)⟩) (by
      intro x xq
      by_cases hx : ∃ y, E y t ∧ Child E x y ∧ Depth E y m
      · obtain ⟨y,yt,xy,dy⟩ := hx
        have xx := early xq (Simulation.depthSub L (qt x xq) (edge xy).1 dy)
        obtain ⟨v,vx,xv⟩ := W.next x xx
        obtain ⟨_,i,di,j,dj,ij⟩ := edge xy
        have dv : Depth E v m := ⟨j,(satDom _ _ id).mpr (Decorate.childDom L.model di xv ij),
          Simulation.depthLe L yt dj dy⟩
        exact ⟨v,add xq ((ag v dv).mp (sub v vx)) xv (fun _ => vx),xv⟩
      obtain ⟨y,yt,xy⟩ := L.next x (qt x xq)
      exact ⟨y,add xq yt xy (fun dy => (hx ⟨y,yt,xy,dy⟩).elim),xy⟩)
  have Q := arenaOf L.model L.nat prq
  obtain ⟨f,hf,sel⟩ := WeakGrafting.selectWeak L.model
    (Core.mem v0 (u2 (0 : Fin 1)) ⊓ WeakTheory.step v1 v0) ![q] q q
    (fun x y => E y q ∧ Child E x y) (by intro x y; rw [satAnd,satMem,satChild]; rfl)
    (by intro x xq; obtain ⟨y,yq,xy⟩ := Q.next x xq; exact ⟨y,yq,yq,xy⟩)
  obtain ⟨Y,yq,sy,_⟩ := rootWin ee (thin Q eq B hf (by
    intro x xq
    obtain ⟨y,xy,yq,cxy⟩ := sel x xq
    exact ⟨y,yq,xy,cxy⟩) (fun _ => True) (by intros; trivial))
  obtain ⟨py,_,oy,dy⟩ := stratIff.mp sy
  have sy' : Strat E B w a t Y := by
    refine stratIff.mpr ⟨py,subTrans yq qt,?_,dy⟩
    intro x xY nt y yt xy
    exact oy x xY nt y (add (yq x xY) yt xy (fun dm => opp x
      (early (yq x xY) (Simulation.depthSub L (qt x (yq x xY)) (edge xy).1 dm))
      nt y ((ag y dm).mpr yt) xy)) xy
  have V := arenaOf L.model L.nat py
  refine ⟨Y,sy',?_⟩
  intro x dx
  refine ⟨?_,fun xY => early (yq x xY) dx⟩
  intro xx
  by_contra miss
  obtain ⟨bad,hb⟩ := subsetWeak L.model (Core.bex (u1 (0 : Fin 3))
    (Core.domain v0 v1 ⊓ depthForm v0 (u2 1) ⊓ (Core.mem v0 (u2 2)).not))
    ![X,m,Y] w (fun i => ∃ y, E y X ∧ Dom E y i ∧ Depth E y m ∧ ¬ E y Y)
    (by intro i; simp only [satBex,satAnd,satDom,satDepth,satNeg,satMem,Option.elim,and_assoc]; rfl)
  obtain ⟨n,nw,fx,_⟩ := W.tree x xx
  obtain ⟨j,jb,mn⟩ := minimalWeak L.model bad ⟨n,(hb n).mpr ⟨nw,x,xx,seqDom fx,dx,miss⟩⟩
  obtain ⟨jw,y,yx,dj,dep,ny⟩ := (hb j).mp jb
  apply ny
  rcases WeakGrafting.natCases L.model L.nat jw with ej|⟨i,iw,ij⟩
  · obtain ⟨v,vy,ev⟩ := V.root
    obtain ⟨k,_,fy,_⟩ := W.tree y yx
    obtain rfl := Token.domEq L.model (seqDom fy) dj
    have ey : WeakRanks.Empty E y := by
      intro p hp
      obtain ⟨u,hu,_⟩ := fy.1 p hp
      exact ej u hu
    exact WeakGrafting.emptyEq L.model ev ey ▸ vy
  obtain ⟨u,ux,du,uy⟩ := Simulation.predecessor W yx dj ij
  have ud := Simulation.depthSub W ux (edge uy).1 dep
  have uY : E u Y := by
    by_contra nu
    exact mn i ((hb i).mpr ⟨iw,u,ux,du,ud,nu⟩) ((ij i).mpr (.inr rfl))
  by_cases turn : Turn E B w u
  · obtain ⟨v,vY,uv⟩ := V.next u uY
    have vd : Depth E v m := ⟨j,(satDom _ _ id).mpr (Decorate.childDom L.model du uv ij),
      Simulation.depthLe W yx dj dep⟩
    exact det u ux turn v (early (yq v vY) vd) y yx ⟨uv,uy⟩ ▸ vY
  exact (stratIff.mp sy').2.2.1 u uY turn y ((ag y dep).mp (sub y yx)) uy

theorem agreeTrans (a : Agree E m x y) (b : Agree E m y z) : Agree E m x z :=
  fun u d => (a u d).trans (b u d)
theorem agreeSymm (a : Agree E m x y) : Agree E m y x :=
  fun u d => (a u d).symm
theorem agreeDown (a : Agree E m x y) (nm : setIncl E n m) : Agree E n x y :=
  fun u d => a u (Simulation.lower d nm)

def Side (B : GameRules.Player) (F U : M) := match B with
  | .I => F
  | .II => U

def Approx (E : M → M → Prop) (h l D V i X m Y : M) :=
  ∃ j, Late E h l D m j ∧ G E l j i ∧
    ∃ f Z, Row E V j i f ∧ Agree E m X Z ∧ G E f Z Y

def approxForm (h l D V i X m Y : α) :=
  Core.exist (lateForm (u1 h) (u1 l) (u1 D) (u1 m) v0 ⊓ Core.eval (u1 l) v0 (u1 i) ⊓
    Core.exist (Core.exist (rowForm (u3 V) v2 (u3 i) v1 ⊓
      Simulation.agreeForm (u3 m) (u3 X) v0 ⊓ Core.eval v1 v0 (u3 Y))))

theorem satApprox (h l D V i X m Y : α) (v : α → M) :
    Sat E (approxForm h l D V i X m Y) v ↔
      Approx E (v h) (v l) (v D) (v V) (v i) (v X) (v m) (v Y) := by
  simp only [approxForm,Approx,satEx,satAnd,satLate,satEval,satRowForm,
    Simulation.satAgree,Option.elim,and_assoc]

variable {V Z : M}
namespace System
variable (C : System E w h l K D d A T P F U)
include C

theorem sideMap (B : GameRules.Player) (ji : G E l j i) :
    ∃! f, Row E (Side B F U) j i f := by
  cases B
  · exact C.first i j ji
  · exact C.second i j ji

theorem transferData (ji : G E l j i) (ia : G E A i a) (it : G E T i t)
    (jb : G E A j b) (js : G E T j s) (hp : Row E P j i p)
    (hf : Row E (Side B F U) j i f) :
    (∃ z, Transfer E B w a t b s p z f) ∧
    ∀ m, E m w → Late E h l D m i → ∀ X Y, G E f X Y → Agree E m X Y := by
  cases B
  · obtain ⟨u,hu⟩ := (C.second i j ji).exists
    obtain ⟨⟨z,_,cv⟩,fix⟩ := C.covers i j a t b s p f u ji ia it jb js hp hf hu
    exact ⟨⟨z,cv.2.2.2.2.1⟩,fun m mw li => (fix m mw (quiet C.order li j)).2.2.1⟩
  · obtain ⟨u,hu⟩ := (C.first i j ji).exists
    obtain ⟨⟨z,_,cv⟩,fix⟩ := C.covers i j a t b s p u f ji ia it jb js hp hu hf
    exact ⟨⟨z,cv.2.2.2.2.2⟩,fun m mw li => (fix m mw (quiet C.order li j)).2.2.2⟩

theorem applyMap (ji : G E l j i) (jb : G E A j b) (js : G E T j s)
    (hf : Row E (Side B F U) j i f) (st : Strat E B w b s X) : ∃ Y, G E f X Y := by
  obtain ⟨a,t,ia,it,_⟩ := C.stage (endpoints C.order.1 ji).2
  obtain ⟨p,hp⟩ := (C.maps i j ji).exists
  obtain ⟨z,⟨c,gr,dom⟩,_⟩ := (C.transferData ji ia it jb js hp hf).1
  exact (gr.1.1 X).mp ((dom X).mpr st)

theorem localMap (ji : G E l j i) (hf : Row E (Side B F U) j i f)
    (mw : E m w) {X' Y'} (xy : G E f X Y) (xy' : G E f X' Y')
    (ag : Agree E m X X') : Agree E m Y Y' := by
  obtain ⟨jh,ih⟩ := endpoints C.order.1 ji
  obtain ⟨a,t,ia,it,_⟩ := C.stage ih
  obtain ⟨b,v,jb,jv,_⟩ := C.stage jh
  obtain ⟨p,hp⟩ := (C.maps i j ji).exists
  obtain ⟨_,tr⟩ := (C.transferData ji ia it jb jv hp hf).1
  exact tr.2.2 m mw X Y X' Y' xy xy' ag

theorem composeSide (kj : G E l k j) (ji : G E l j i)
    (hu : Row E (Side B F U) k j u) (hf : Row E (Side B F U) j i f)
    (hg : Row E (Side B F U) k i g) : Commutes E u f g :=
  C.compose (Side B F U) (by cases B <;> simp [Side]) i j k u f g kj ji hu hf hg

variable (S : StableTree E w h l D T d s)
include S

theorem extendAt (st : Strat E B w d s X) (mw : E m w) (lj : Late E h l D m j) :
    ∃ b t Z, G E A j b ∧ G E T j t ∧ Strat E B w b t Z ∧ Agree E m X Z := by
  obtain ⟨a,v,ja,jv,_,_,ar⟩ := C.stage lj.1
  obtain ⟨Z,z,ag⟩ := stratExtension ar S.2.1 (S.2.2 m mw j lj v jv) st
  exact ⟨a,v,Z,ja,jv,z,ag⟩

theorem approxExists (st : Strat E B w d s X) (ih : E i h) (mw : E m w) :
    ∃ Y, Approx E h l D (Side B F U) i X m Y := by
  obtain ⟨j,lj,ji⟩ := C.beyond mw ih
  obtain ⟨b,v,Z,jb,jv,sz,ag⟩ := C.extendAt S st mw lj
  obtain ⟨f,hf⟩ := (C.sideMap B ji).exists
  obtain ⟨Y,zy⟩ := C.applyMap ji jb jv hf sz
  exact ⟨Y,j,lj,ji,f,Z,hf,ag,zy⟩

omit S in
theorem approxStrat (ia : G E A i a) (it : G E T i t)
    (ap : Approx E h l D (Side B F U) i X m Y) : Strat E B w a t Y := by
  obtain ⟨j,lj,ji,f,Z,hf,_,zy⟩ := ap
  obtain ⟨b,v,jb,jv,_⟩ := C.stage lj.1
  obtain ⟨p,hp⟩ := (C.maps i j ji).exists
  obtain ⟨_,tr⟩ := (C.transferData ji ia it jb jv hp hf).1
  exact (tr.2.1 Z Y zy).1

omit S in
theorem compareAt (mw : E m w) (lj : Late E h l D m j) (ji : G E l j i)
    (hf : Row E (Side B F U) j i f) (ag : Agree E m X Z) (zy : G E f Z Y)
    (kj : G E l k j) (kb : G E A k b) (kt : G E T k t)
    (sz : Strat E B w b t x) (ax : Agree E m X x)
    (hg : Row E (Side B F U) k i g) (xy : G E g x y) : Agree E m Y y := by
  obtain ⟨a,v,ja,jv,_⟩ := C.stage lj.1
  obtain ⟨p,hp⟩ := (C.maps j k kj).exists
  obtain ⟨u,hu⟩ := (C.sideMap B kj).exists
  obtain ⟨z,xz⟩ := C.applyMap kj kb kt hu sz
  obtain ⟨⟨_,tr⟩,fix⟩ := C.transferData kj ja jv kb kt hp hu
  obtain ⟨y',zy'⟩ := C.applyMap ji ja jv hf (tr.2.1 x z xz).1
  have eq := C.composeSide kj ji hu hf hg x z y' xz zy'
  have ki := C.order.1.2.2.2.1 _ _ _ kj ji
  exact agreeTrans (C.localMap ji hf mw zy zy' (agreeTrans (agreeSymm ag)
    (agreeTrans ax (fix m mw lj x z xz)))) (C.localMap ki hg mw eq xy (fun _ _ => Iff.rfl))

theorem approxUnique (st : Strat E B w d s X) (mw : E m w)
    (ap : Approx E h l D (Side B F U) i X m Y)
    (aq : Approx E h l D (Side B F U) i X m Z) : Agree E m Y Z := by
  obtain ⟨j,lj,ji,f,x,hf,ax,xy⟩ := ap
  obtain ⟨k,lk,ki,g,y,hg,ay,yz⟩ := aq
  obtain ⟨u,_,uj,uk⟩ := higher C.order lj.1 lk.1
  obtain ⟨b,v,z,ub,uv,sz,az⟩ := C.extendAt S st mw (later C.order lj uj)
  have ui := C.order.1.2.2.2.1 _ _ _ uj ji
  obtain ⟨p,hp⟩ := (C.sideMap B ui).exists
  obtain ⟨q,zq⟩ := C.applyMap ui ub uv hp sz
  exact agreeTrans (C.compareAt mw lj ji hf ax xy uj ub uv sz az hp zq)
    (agreeSymm (C.compareAt mw lk ki hg ay yz uk ub uv sz az hp zq))
end System

theorem stratOfLevels (L : Arena E w a t) (yt : setIncl E Y t)
    (levels : ∀ m, E m w → ∃ Z, Strat E B w a t Z ∧ Agree E m Y Z) :
    Strat E B w a t Y := by
  have two (x) (xt : E x t) :
      ∃ Z, Strat E B w a t Z ∧ (E x Y ↔ E x Z) ∧
        ∀ y, Child E x y → (E y Y ↔ E y Z) := by
    obtain ⟨n,nw,fx,_⟩ := L.tree x xt
    obtain ⟨m,mw,nm⟩ := L.nat.1.2 n nw
    obtain ⟨Z,sz,ag⟩ := levels m mw
    exact ⟨Z,sz,ag x ⟨n,(satDom _ _ id).mpr (seqDom fx),fun i hi =>
      (nm i).mpr (.inl hi)⟩,fun y xy => ag y (depth (Decorate.childDom L.model (seqDom fx) xy nm))⟩
  refine stratIff.mpr ⟨?_,yt,?_,?_⟩
  · obtain ⟨z,zw,ez⟩ := L.nat.1.1
    obtain ⟨Z,sz,ag⟩ := levels z zw
    obtain ⟨e,eZ,ee⟩ := (arenaOf L.model L.nat (stratIff.mp sz).1).root
    apply L.subArena yt ((ag e (depth (emptyDom ee ez))).mpr eZ)
    · intro x xY y yt' yx
      obtain ⟨n,nw,fx,_⟩ := L.tree x (yt x xY)
      obtain ⟨V,sv,av⟩ := levels n nw
      have dx := depth (seqDom fx)
      exact (av y (Simulation.depthSub L yt' yx dx)).mpr
        (Token.closed L (arenaOf L.model L.nat (stratIff.mp sv).1).tree
          ((av x dx).mp xY) yt' yx)
    · intro x xY
      obtain ⟨V,sv,ax,ay⟩ := two x (yt x xY)
      obtain ⟨y,yv,xy⟩ := (arenaOf L.model L.nat (stratIff.mp sv).1).next x (ax.mp xY)
      exact ⟨y,(ay y xy).mpr yv,xy⟩
  · intro x xY nt y yt' xy
    obtain ⟨V,sv,ax,ay⟩ := two x (yt x xY)
    exact (ay y xy).mpr ((stratIff.mp sv).2.2.1 x (ax.mp xY) nt y yt' xy)
  · intro x xY tx y yY z zY h
    obtain ⟨V,sv,ax,ay⟩ := two x (yt x xY)
    exact (stratIff.mp sv).2.2.2 x (ax.mp xY) tx y ((ay y h.1).mp yY)
      z ((ay z h.2).mp zY) h

def Output (E : M → M → Prop) (h l D V i X Y : M) :=
  ∀ x, E x Y ↔ ∃ n, Dom E x n ∧ ∃ Z, Approx E h l D V i X n Z ∧ E x Z

def outputForm (h l D V i X Y : α) :=
  Core.exactSet (Core.exist (Core.domain v1 v0 ⊓ Core.exist
    (approxForm (u3 h) (u3 l) (u3 D) (u3 V) (u3 i) (u3 X) v1 v0 ⊓ Core.mem v2 v0))) Y

theorem satOutput (h l D V i X Y : α) (v : α → M) :
    Sat E (outputForm h l D V i X Y) v ↔
      Output E (v h) (v l) (v D) (v V) (v i) (v X) (v Y) := by
  simp only [outputForm,Output,satExact,satEx,satAnd,satDom,satApprox,satMem,Option.elim]

namespace System
variable (C : System E w h l K D d A T P F U)
variable (S : StableTree E w h l D T d s)
include C S

omit S in
theorem outputExists (ia : G E A i a) (it : G E T i t) (B : GameRules.Player) (X : M) :
    ∃ Y, setIncl E Y t ∧ Output E h l D (Side B F U) i X Y := by
  obtain ⟨Y,hy⟩ := subsetWeak C.model (Core.exist (Core.domain v1 v0 ⊓ Core.exist
    (approxForm (u3 (0 : Fin 6)) (u3 1) (u3 2) (u3 3) (u3 4) (u3 5) v1 v0 ⊓ Core.mem v2 v0)))
    ![h,l,D,Side B F U,i,X] t (fun x => ∃ n, Dom E x n ∧ ∃ Z,
      Approx E h l D (Side B F U) i X n Z ∧ E x Z)
    (by intro x; simp only [satEx,satAnd,satDom,satApprox,satMem,Option.elim]; rfl)
  refine ⟨Y,fun x hx => ((hy x).mp hx).1,fun x => (hy x).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,_,Z,ap,xZ⟩
  exact (stratIff.mp (C.approxStrat ia it ap)).2.1 x xZ

theorem outputApprox (st : Strat E B w d s X) (out : Output E h l D (Side B F U) i X Y)
    (_mw : E m w) (ap : Approx E h l D (Side B F U) i X m Z) : Agree E m Y Z := by
  rintro x ⟨n,dn,nm⟩
  have dx : Dom E x n := (satDom _ _ id).mp dn
  obtain ⟨j,lj,ji,f,u,hf,ag,uz⟩ := ap
  have an : Approx E h l D (Side B F U) i X n Z :=
    ⟨j,⟨lj.1,fun k a ka ak => lj.2 k a ka (nm a ak)⟩,ji,f,u,hf,agreeDown ag nm,uz⟩
  rw [out]
  refine ⟨?_,fun xz => ⟨n,dx,Z,an,xz⟩⟩
  rintro ⟨k,dk,v,av,xv⟩
  obtain rfl := Token.domEq C.model dk dx
  obtain ⟨a,t,ia,it,_⟩ := C.stage (endpoints C.order.1 ji).2
  obtain ⟨l',lw,fx,_⟩ := (arenaOf C.model C.nat (stratIff.mp (C.approxStrat ia it av)).1).tree x xv
  obtain rfl := Token.domEq C.model (seqDom fx) dk
  exact (C.approxUnique S st lw av an x (depth dk)).mp xv

theorem outputStrat (ia : G E A i a) (it : G E T i t) (st : Strat E B w d s X)
    (out : Output E h l D (Side B F U) i X Y) : Strat E B w a t Y := by
  have ar := arenaOf C.model C.nat (C.bounded i a t ia it).2.2
  apply stratOfLevels ar
  · intro x hx
    obtain ⟨_,_,Z,ap,xz⟩ := (out x).mp hx
    exact (stratIff.mp (C.approxStrat ia it ap)).2.1 x xz
  · intro m mw
    obtain ⟨Z,ap⟩ := C.approxExists S st ((C.alph.1.1 i).mpr ⟨a,ia⟩) mw
    exact ⟨Z,C.approxStrat ia it ap,C.outputApprox S st out mw ap⟩

theorem outputLocal (st : Strat E B w d s X) (out : Output E h l D (Side B F U) i X Y)
    (ih : E i h) (mw : E m w) {X' Y'} (st' : Strat E B w d s X')
    (out' : Output E h l D (Side B F U) i X' Y') (ag : Agree E m X X') : Agree E m Y Y' := by
  obtain ⟨Z,ap⟩ := C.approxExists S st ih mw
  refine agreeTrans (C.outputApprox S st out mw ap) (agreeSymm (C.outputApprox S st' out' mw ?_))
  obtain ⟨j,lj,ji,f,u,hf,ax,uz⟩ := ap
  exact ⟨j,lj,ji,f,u,hf,agreeTrans (agreeSymm ag) ax,uz⟩

theorem outputFixed (st : Strat E B w d s X) (out : Output E h l D (Side B F U) i X Y)
    (mw : E m w) (li : Late E h l D m i) : Agree E m X Y := by
  obtain ⟨Z,ap⟩ := C.approxExists S st li.1 mw
  refine agreeTrans ?_ (agreeSymm (C.outputApprox S st out mw ap))
  obtain ⟨j,lj,ji,f,u,hf,ax,uz⟩ := ap
  obtain ⟨a,t,ia,it,_⟩ := C.stage li.1
  obtain ⟨b,v,jb,jv,_⟩ := C.stage lj.1
  obtain ⟨p,hp⟩ := (C.maps i j ji).exists
  exact agreeTrans ax ((C.transferData ji ia it jb jv hp hf).2 m mw li u Z uz)

theorem outputCommute (st : Strat E B w d s X) (ji : G E l j i)
    (out : Output E h l D (Side B F U) i X Y)
    (out' : Output E h l D (Side B F U) j X Z)
    (hf : Row E (Side B F U) j i f) : G E f Z Y := by
  obtain ⟨jh,ih⟩ := endpoints C.order.1 ji
  obtain ⟨a,t,ia,it,_,_,ar⟩ := C.stage ih
  obtain ⟨b,v,jb,jv,_⟩ := C.stage jh
  obtain ⟨p,hp⟩ := (C.maps i j ji).exists
  obtain ⟨_,tr⟩ := (C.transferData ji ia it jb jv hp hf).1
  obtain ⟨y,zy⟩ := C.applyMap ji jb jv hf (C.outputStrat S jb jv st out')
  have all (m) (mw : E m w) : Agree E m y Y := by
    obtain ⟨k,lk,kj⟩ := C.beyond mw jh
    obtain ⟨c,u,z,kc,ku,sz,ag⟩ := C.extendAt S st mw lk
    obtain ⟨g,hg⟩ := (C.sideMap B kj).exists
    obtain ⟨x,zx⟩ := C.applyMap kj kc ku hg sz
    obtain ⟨q,hq⟩ := (C.maps j k kj).exists
    obtain ⟨_,tg⟩ := (C.transferData kj jb jv kc ku hq hg).1
    obtain ⟨y',xy⟩ := C.applyMap ji jb jv hf (tg.2.1 z x zx).1
    have ki := C.order.1.2.2.2.1 _ _ _ kj ji
    obtain ⟨u',hu⟩ := (C.sideMap B ki).exists
    exact agreeTrans (C.localMap ji hf mw zy xy
      (C.outputApprox S st out' mw ⟨k,lk,kj,g,z,hg,ag,zx⟩))
      (agreeSymm (C.outputApprox S st out mw ⟨k,lk,ki,u',z,hu,ag,
        C.composeSide kj ji hg hf hu z x y' zx xy⟩))
  have eq : y = Y := by
    apply extWeak C.model
    intro x
    by_cases xt : E x t
    · obtain ⟨n,nw,fx,_⟩ := ar.tree x xt
      exact all n nw x (depth (seqDom fx))
    exact iff_of_false (fun hx => xt ((stratIff.mp (tr.2.1 Z y zy).1).2.1 x hx))
      (fun hx => xt ((stratIff.mp (C.outputStrat S ia it st out)).2.1 x hx))
  exact eq ▸ zy
end System

def Translations (E : M → M → Prop) (B : GameRules.Player)
    (w h l D V d s r f : M) :=
  Family E h r f ∧ ∀ i u, G E f i u →
    (∃ c, graphOn E u c ∧ ∀ X, E X c ↔ Strat E B w d s X) ∧
    ∀ X Y, G E u X Y → Strat E B w d s X ∧ Output E h l D V i X Y

theorem Translations.get (tr : Translations E B w h l D V d s r f)
    (ih : E i h) (st : Strat E B w d s X) : ∃ u Y, G E f i u ∧ G E u X Y := by
  obtain ⟨u,iu⟩ := (tr.1.1.1.1 i).mp ih
  obtain ⟨c,gr,dom⟩ := (tr.2 i u iu).1
  obtain ⟨Y,xy⟩ := (gr.1.1 X).mp ((dom X).mpr st)
  exact ⟨u,Y,iu,xy⟩

theorem Translations.unique (tr : Translations E B w h l D V d s r f)
    (iu : G E f i u) (ig : G E f i g) (xy : G E u X Y) (xz : G E g X Z) : Y = Z := by
  obtain rfl := (tr.1.1.1.2 i ((tr.1.1.1.1 i).mpr ⟨u,iu⟩)).unique iu ig
  obtain ⟨_,gr,_⟩ := (tr.2 i u iu).1
  exact (gr.1.2 X ((gr.1.1 X).mpr ⟨Y,xy⟩)).unique xy xz

namespace System
variable (C : System E w h l K D d A T P F U)
variable (S : StableTree E w h l D T d s)
include C S

theorem translations (bl : Block E d r) (hd : setIncl E h d) (B : GameRules.Player) :
    ∃ f, Translations E B w h l D (Side B F U) d s r f := by
  obtain ⟨e,L,bl'⟩ := advance C.model bl
  obtain ⟨c,hc⟩ := subsetWeak C.model
    (WeakTheory.strategy B (u1 (0 : Fin 3)) (u1 1) (u1 2) v0)
    ![w,d,s] e (Strat E B w d s) (fun _ => satStrat ..)
  have dom (X) : E X c ↔ Strat E B w d s X := (hc X).trans
    (and_iff_right_of_imp fun st => L.pow (subTrans (stratIff.mp st).2.1 S.1))
  have total (i) (ih : E i h) (X) (_ : E X c) :
      ∃! Y, E Y e ∧ Output E h l D (Side B F U) i X Y := by
    obtain ⟨a,t,ia,it,_,td,_⟩ := C.stage ih
    obtain ⟨Y,yt,out⟩ := C.outputExists ia it B X
    exact ⟨Y,⟨L.pow (subTrans yt td),out⟩,fun Z hz =>
      extWeak C.model fun x => (hz.2 x).trans (out x).symm⟩
  obtain ⟨f,hf,data⟩ := array C.model bl' (subTrans hd L.up)
    (show setIncl E c e from fun x hx => ((hc x).mp hx).1)
    (outputForm (u3 (0 : Fin 4)) (u3 1) (u3 2) (u3 3) v2 v1 v0)
    ![h,l,D,Side B F U] (Output E h l D (Side B F U))
    (by intro i X Y; rw [Rule,satOutput]; rfl) total
  refine ⟨f,hf,?_⟩
  intro i u iu
  obtain ⟨gr,out⟩ := data i u iu
  exact ⟨⟨c,gr,dom⟩,fun X Y xy => ⟨(dom X).mp ((gr.1.1 X).mpr ⟨Y,xy⟩),out X Y xy⟩⟩

theorem commutes (tr : Translations E B w h l D (Side B F U) d s r f)
    (ji : G E l j i) (ju : G E f j u) (hv : Row E (Side B F U) j i V)
    (ig : G E f i g) : Commutes E u V g := by
  intro X Z Y xz zy
  obtain ⟨st,out⟩ := (tr.2 j u ju).2 X Z xz
  obtain ⟨q,gr,dom⟩ := (tr.2 i g ig).1
  obtain ⟨y,xy⟩ := (gr.1.1 X).mp ((dom X).mpr st)
  have zy' := C.outputCommute S st ji ((tr.2 i g ig).2 X y xy).2 out hv
  obtain ⟨jh,ih⟩ := endpoints C.order.1 ji
  obtain ⟨a,t,ia,it,_⟩ := C.stage ih
  obtain ⟨b,v,jb,jv,_⟩ := C.stage jh
  obtain ⟨p,hp⟩ := (C.maps i j ji).exists
  obtain ⟨_,⟨_,gv,_⟩,_⟩ := (C.transferData ji ia it jb jv hp hv).1
  exact (gv.1.2 Z ((gv.1.1 Z).mpr ⟨y,zy'⟩)).unique zy' zy ▸ xy
end System

/-- Plays at terms of a cofinal sequence, and projection between terms. -/
def State (E : M → M → Prop) (w A c f X n y : M) :=
  ∃ i a u Y, G E c n i ∧ G E A i a ∧ G E f i u ∧ G E u X Y ∧ Branch E w a Y y

def Link (E : M → M → Prop) (T P c m n x y : M) :=
  ∃ j i t p, G E c m j ∧ G E c n i ∧ G E T j t ∧ Row E P j i p ∧ Projects E t p x y

def stateForm (w A c f X n y : α) :=
  Core.exist (Core.exist (Core.exist (Core.exist
    (Core.eval (u4 c) (u4 n) v3 ⊓ Core.eval (u4 A) v3 v2 ⊓ Core.eval (u4 f) v3 v1 ⊓
     Core.eval v1 (u4 X) v0 ⊓ WeakTheory.play (u4 w) v2 v0 (u4 y)))))

def projectsForm (t p x y : α) :=
  Core.ball t ((Core.subset v0 (u1 x)).imp (Core.exist
    (Core.eval (u2 p) v1 v0 ⊓ Core.subset v0 (u2 y))))

def linkForm (T P c m n x y : α) :=
  Core.exist (Core.exist (Core.exist (Core.exist
    (Core.eval (u4 c) (u4 m) v3 ⊓ Core.eval (u4 c) (u4 n) v2 ⊓ Core.eval (u4 T) v3 v1 ⊓
      rowForm (u4 P) v3 v2 v0 ⊓ projectsForm v1 v0 (u4 x) (u4 y)))))

theorem satState (w A c f X n y : α) (v : α → M) :
    Sat E (stateForm w A c f X n y) v ↔
      State E (v w) (v A) (v c) (v f) (v X) (v n) (v y) := by
  simp only [stateForm,State,Branch,satEx,satAnd,satEval,satPlay,Option.elim,id,and_assoc]

theorem satLink (T P c m n x y : α) (v : α → M) :
    Sat E (linkForm T P c m n x y) v ↔
      Link E (v T) (v P) (v c) (v m) (v n) (v x) (v y) := by
  simp only [linkForm,Link,projectsForm,Projects,satEx,satAnd,satEval,satRowForm,
    satBall,satImp,satSub,Option.elim,and_assoc]

def Eligible (E : M → M → Prop) (w A T P c f X x m g y : M) :=
  State E w A c f X m y ∧ (WeakRanks.Empty E m → y = x) ∧
  ∀ n, E n m → ∀ z, G E g n z → Link E T P c m n y z

def eligibleForm (w A T P c f X x m g y : α) :=
  stateForm w A c f X m y ⊓ ((Core.empty m).imp (Core.eq y x)) ⊓
    Core.ball m (Core.univ ((Core.eval (u2 g) v1 v0).imp
      (linkForm (u2 T) (u2 P) (u2 c) (u2 m) v1 (u2 y) v0)))

theorem satEligible (w A T P c f X x m g y : α) (v : α → M) :
    Sat E (eligibleForm w A T P c f X x m g y) v ↔
      Eligible E (v w) (v A) (v T) (v P) (v c) (v f) (v X) (v x) (v m) (v g) (v y) := by
  simp only [eligibleForm,Eligible,satState,satAnd,satImp,Core.empty,satAll,satNeg,
    satMem,satEq,satBall,satEval,satLink,Option.elim,WeakRanks.Empty,and_assoc]

def liftRule : Form (Option (Option (Option (Fin 10)))) :=
  eligibleForm (u3 0) (u3 1) (u3 2) (u3 3) (u3 4) (u3 5) (u3 6) (u3 7) v2 v1 v0 ⊓
    Core.ball (u3 8) ((eligibleForm (u4 0) (u4 1) (u4 2) (u4 3) (u4 4) (u4 5)
      (u4 6) (u4 7) v3 v2 v0).imp (Core.eval (u4 9) v1 v0).not)

theorem liftIff (w A T P c f X x b l m g y : M) :
    Rule E liftRule ![w,A,T,P,c,f,X,x,b,l] m g y ↔ Eligible E w A T P c f X x m g y ∧
    ∀ z, E z b → Eligible E w A T P c f X x m g z → ¬ G E l y z := by
  simp only [Rule,liftRule,satAnd,satEligible,satBall,satImp,satNeg,satEval,Option.elim]
  rfl

theorem liftRecursion (H : Weak E) (hw : Omega E w) (o : WO E b l)
    (init : ∀ n, E n w → WeakRanks.Empty E n → State E w A c f X n x)
    (small : ∀ n y, State E w A c f X n y → E y b)
    (step : ∀ n m y, E n m → E m w → State E w A c f X n y →
      ∃ z, State E w A c f X m z ∧ Link E T P c m n z y)
    (comp : ∀ n m k x y z, E n m → E m k → Link E T P c k m x y → Link E T P c m n y z →
      Link E T P c k n x z) :
    ∃ g, graphOn E g w ∧ Valid E (Eligible E w A T P c f X x) g := by
  obtain ⟨r,wo,rr⟩ := naturalOrder H hw
  let v := ![w,A,T,P,c,f,X,x,b,l]
  suffices ∃ g, Initial E w r b w g ∧ Valid E (Rule E liftRule v) g by
    obtain ⟨g,gr,ok⟩ := this
    exact ⟨g,gr.1,fun n y ny => ((liftIff ..).mp (ok n y ny)).1⟩
  apply recursion M E H w r b wo liftRule v
  · intro n nw a g _ a' g' _ past y
    have eq : Eligible E w A T P c f X x n g = Eligible E w A T P c f X x n g' := by
      funext u
      apply propext
      unfold Eligible
      exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i =>
        forall_congr' fun hi => forall_congr' fun z =>
          imp_congr (past i ((rr n nw i).mpr hi) z) Iff.rfl))
    dsimp only [v]
    rw [liftIff,liftIff,eq]
  intro m mw a g gr ok dom
  have ex : ∃ y, Eligible E w A T P c f X x m g y := by
    rcases WeakGrafting.natCases H hw mw with em|⟨n,_,nm⟩
    · exact ⟨x,init m mw em,fun _ => rfl,fun i hi => (em i hi).elim⟩
    have lt := (nm n).mpr (.inr rfl)
    have na := (dom n).mpr ((rr m mw n).mpr lt)
    obtain ⟨y,ny⟩ := (gr.1.1.1 n).mp na
    have prev := ((liftIff ..).mp (ok n y ny)).1
    obtain ⟨z,sz,zy⟩ := step n m y lt mw prev.1
    refine ⟨z,sz,fun e => (e n lt).elim,?_⟩
    intro k km u ku
    rcases (nm k).mp km with kn|rfl
    · exact comp k n m z y u kn lt zy (prev.2.2 k kn u ku)
    exact (gr.1.1.2 k na).unique ny ku ▸ zy
  obtain ⟨q,hq⟩ := subsetWeak H (eligibleForm (u1 (0 : Fin 10)) (u1 1) (u1 2) (u1 3)
    (u1 4) (u1 5) (u1 6) (u1 7) (u1 8) (u1 9) v0)
    ![w,A,T,P,c,f,X,x,m,g] b (Eligible E w A T P c f X x m g)
    (by intro y; rw [satEligible]; rfl)
  obtain ⟨y,hy⟩ := ex
  obtain ⟨u,uq,least⟩ := o.2.2.2.2 q (fun z hz => ((hq z).mp hz).1)
    ⟨y,(hq y).mpr ⟨small m y hy.1,hy⟩⟩
  obtain ⟨ub,eu⟩ := (hq u).mp uq
  dsimp only [v]
  simp only [liftIff]
  refine ⟨u,⟨ub,eu,fun z zb ez => least z ((hq z).mpr ⟨zb,ez⟩)⟩,?_⟩
  rintro z ⟨zb,ez,minz⟩
  rcases o.2.2.1 z zb u ub with e|zu|uz
  · exact e
  · exact (minz u ub eu zu).elim
  · exact (least z ((hq z).mpr ⟨zb,ez⟩) uz).elim

theorem same (gr : graphOn E g h) {i x y} (ix : G E g i x) (iy : G E g i y) : x = y :=
  (gr.1.2 i ((gr.1.1 i).mpr ⟨x,ix⟩)).unique ix iy

namespace System
variable (C : System E w h l K D d A T P F U)
variable (S : StableTree E w h l D T d s)
variable (tr : Translations E B w h l D (Side B F U) d s r f)
variable (co : Cofinal E w h l i c)
include C co

theorem linkComp {n m k x y z} (nm : E n m) (mk : E m k)
    (xy : Link E T P c k m x y) (yz : Link E T P c m n y z) : Link E T P c k n x z := by
  obtain ⟨a,b,v,q,ka,mb,av,hq,pr⟩ := xy
  obtain ⟨b',e,t,p,mb',ne,bt,hp,ps⟩ := yz
  obtain rfl := same co.1 mb mb'
  have ab := co.2.2.1 m k b a mk mb ka
  have be := co.2.2.1 n m e b nm ne mb
  have ae := C.order.1.2.2.2.1 _ _ _ ab be
  obtain ⟨g,hg⟩ := (C.maps e a ae).exists
  refine ⟨a,e,v,g,ka,ne,av,hg,?_⟩
  intro u uv ux
  obtain ⟨u',qu,uy⟩ := pr u uv ux
  obtain ⟨u'',pu,uz⟩ := ps u' (((C.projectData ab bt av hq).2.1 u u' qu).1) uy
  exact ⟨u'',C.compose P (.inl rfl) e b a q p g ab be hq hp hg u u' u'' qu pu,uz⟩

include S tr

theorem liftStep (st : Strat E B w d s X) (nm : E n m) (mw : E m w)
    (sy : State E w A c f X n y) : ∃ z, State E w A c f X m z ∧ Link E T P c m n z y := by
  obtain ⟨e,a,u,Y,ne,ea,eu,xy,by'⟩ := sy
  obtain ⟨j,mj⟩ := (co.1.1.1 m).mp mw
  have je := co.2.2.1 n m e j nm ne mj
  obtain ⟨jh,eh⟩ := endpoints C.order.1 je
  obtain ⟨t,et⟩ := (C.trees.1.1 e).mp eh
  obtain ⟨b,v,jb,jv,_⟩ := C.stage jh
  obtain ⟨g,Z,jg,xz⟩ := tr.get jh st
  obtain ⟨p,hp⟩ := (C.maps e j je).exists
  obtain ⟨q,hq⟩ := (C.sideMap B je).exists
  obtain ⟨_,tq⟩ := (C.transferData je ea et jb jv hp hq).1
  have zy := C.outputCommute S st je ((tr.2 e u eu).2 X Y xy).2
    ((tr.2 j g jg).2 X Z xz).2 hq
  obtain ⟨z,bz,pr⟩ := (tq.2.1 Z Y zy).2.2 y by'
  exact ⟨z,⟨j,b,g,Z,mj,jb,jg,xz,bz⟩,j,e,v,p,mj,ne,jv,hp,pr⟩

theorem lifts (bl : Block E d r) (wd : setIncl E w d) (st : Strat E B w d s X)
    (ia : G E A i a) (iu : G E f i u) (xy : G E u X Y) (br : Branch E w a Y x) :
    ∃ g, graphOn E g w ∧ Valid E (Eligible E w A T P c f X x) g := by
  obtain ⟨d1,L,b1⟩ := advance C.model bl
  obtain ⟨d2,J,b2⟩ := advance C.model b1
  obtain ⟨d3,O,b3⟩ := advance C.model b2
  obtain ⟨_,_,o,_,wo,_⟩ := wellOrder M E C.model d3 r b3
  apply liftRecursion C.model C.nat wo _ _ (fun _ _ _ => C.liftStep S tr co st)
    (fun _ _ _ _ _ _ => C.linkComp co)
  · intro n nw en
    obtain ⟨j,nj⟩ := (co.1.1.1 n).mp nw
    obtain rfl := (co.2.1 n j nj).2 en
    exact ⟨j,a,u,Y,nj,ia,iu,xy,br⟩
  · rintro n y ⟨j,b,_,_,nj,jb,_,_,by'⟩
    obtain ⟨t,jt⟩ := (C.trees.1.1 j).mp (co.2.1 n j nj).1
    exact O.pow (relBound L J ((satPlay ..).mp by').1.1 wd (C.bounded j b t jb jt).1)
end System

def Persistent (E : M → M → Prop) (h l c g q : M) :=
  ∃ i, E i h ∧ ∀ n j y, G E c n j → G E l j i → G E g n y → E q y

def persistentForm (h l c g q : α) :=
  Core.bex h (Core.univ (Core.univ (Core.univ ((Core.eval (u4 c) v2 v1).imp
    ((Core.eval (u4 l) v1 v3).imp ((Core.eval (u4 g) v2 v0).imp (Core.mem (u4 q) v0)))))))

theorem satPersistent (h l c g q : α) (v : α → M) :
    Sat E (persistentForm h l c g q) v ↔ Persistent E (v h) (v l) (v c) (v g) (v q) := by
  simp only [persistentForm,Persistent,satBex,satAll,satImp,satEval,satMem,Option.elim]

theorem indexLT (o : LimitOrder E h l) (H : Weak E) (hw : Omega E w)
    (co : Cofinal E w h l i c) (nj : G E c n j) (mk : G E c m k) (kj : G E l k j) :
    E n m := by
  have nw := (co.1.1.1 n).mpr ⟨j,nj⟩
  have mw := (co.1.1.1 m).mpr ⟨k,mk⟩
  have irr := o.1.2.1 k (co.2.1 m k mk).1
  rcases ordCompare H (natFacts H hw n nw).1 (natFacts H hw m mw).1 with rfl|nm|mn
  · exact (irr (same co.1 nj mk ▸ kj)).elim
  · exact nm
  exact (irr (o.1.2.2.2.1 _ _ _ kj (co.2.2.1 m n k j mn mk nj))).elim

theorem seqEq (H : Weak E) (fx : Seq E a n x) (fy : Seq E a n y)
    (fz : Seq E a m z) (xz : setIncl E x z) (yz : setIncl E y z) : x = y :=
  subEq H (commonSub H fx fy fz xz yz (subRefl _)) (commonSub H fy fx fz yz xz (subRefl _))

theorem prefixAt (L : Arena E w a t) (br : Branch E w a t y) (mw : E m w) :
    ∃ z, E z t ∧ Seq E a m z ∧ setIncl E z y := by
  obtain ⟨fy,rs⟩ := (satPlay w a t y id).mp br
  obtain ⟨z,zt,rz⟩ := rs m mw
  have dz := Token.domRestr L.model fy (natFacts L.model L.nat m mw).2 rz
  obtain ⟨n,_,fz,_⟩ := L.tree z zt
  obtain rfl := Token.domEq L.model (seqDom fz) dz
  exact ⟨z,zt,fz,fun q hq => ((rz q).mp hq).1⟩

namespace System
variable (C : System E w h l K D d A T P F U)
variable (S : StableTree E w h l D T d s)
variable (tr : Translations E B w h l D (Side B F U) d s r f)
variable (co : Cofinal E w h l i c)
variable (gr : graphOn E g w) (ok : Valid E (Eligible E w A T P c f X x) g)
include C S tr co ok

theorem term (nj : G E c n j) (ny : G E g n y) :
    ∃ a t Y, G E A j a ∧ G E T j t ∧ setIncl E a d ∧ Arena E w a t ∧
      Strat E B w a t Y ∧ Output E h l D (Side B F U) j X Y ∧ Branch E w a Y y := by
  obtain ⟨k,a,u,Y,nk,ka,ku,xy,br⟩ := (ok n y ny).1
  obtain rfl := same co.1 nj nk
  obtain ⟨t,jt⟩ := (C.trees.1.1 j).mp (co.2.1 n j nj).1
  obtain ⟨ad,_,pr⟩ := C.bounded j a t ka jt
  obtain ⟨st,out⟩ := (tr.2 j u ku).2 X Y xy
  exact ⟨a,t,Y,ka,jt,ad,arenaOf C.model C.nat pr,C.outputStrat S ka jt st out,out,br⟩

omit S tr in
theorem linked (nj : G E c n j) (mk : G E c m k) (kj : G E l k j)
    (ny : G E g n y) (mz : G E g m z) (kt : G E T k t) (hp : Row E P k j p) :
    Projects E t p z y := by
  obtain ⟨k',j',v,q,mk',nj',kv,hq,pr⟩ := (ok m z mz).2.2 n
    (indexLT C.order C.model C.nat co nj mk kj) y ny
  obtain rfl := same co.1 mk mk'
  obtain rfl := same co.1 nj nj'
  obtain rfl := same C.trees kt kv
  obtain rfl := (C.maps j k kj).unique hp hq
  exact pr

theorem persists (nj : G E c n j) (ny : G E g n y) (lj : Late E h l D m j)
    (mw : E m w) (jt : G E T j t) (zt : E z t) (dz : Dom E z m) (zy : setIncl E z y)
    (q : M) (qz : E q z) : Persistent E h l c g q := by
  refine ⟨j,lj.1,?_⟩
  intro b k u bk kj bu
  obtain ⟨a,v,Z,_,kv,_,ar,sz,_,br⟩ := C.term S tr co ok bk bu
  obtain ⟨p,hp⟩ := (C.maps j k kj).exists
  have pr := C.linked co ok nj bk kj ny bu kv hp
  obtain ⟨z',zZ,fz',zu⟩ := prefixAt (arenaOf C.model C.nat (stratIff.mp sz).1) br mw
  obtain ⟨e,pe,ey⟩ := pr z' ((stratIff.mp sz).2.1 z' zZ) zu
  obtain ⟨_,data,fix⟩ := C.projectData kj jt kv hp
  obtain rfl := fix m mw lj z' e pe (depth (seqDom fz'))
  obtain ⟨a',t',Y,_,jt',_,ar',_,_,br'⟩ := C.term S tr co ok nj ny
  obtain rfl := same C.trees jt jt'
  have e := seqEq C.model (Simulation.seqAt ar' zt dz)
    (Simulation.seqAt ar' (data z' z' pe).1 (seqDom fz')) ((satPlay ..).mp br').1 zy ey
  exact zu q (e ▸ qz)

include gr
theorem persistentPlay (st : Strat E B w d s X) :
    ∃ y, Branch E w d X y ∧ ∀ m, E m w → ∃ n j v z, G E c n j ∧ G E l j i ∧
      G E g n v ∧ Late E h l D m j ∧ E z X ∧ Seq E d m z ∧ setIncl E z v ∧ setIncl E z y := by
  obtain ⟨prod,prodSpec⟩ := productWeak C.model w d
  obtain ⟨y,hy⟩ := subsetWeak C.model (persistentForm (u1 (0 : Fin 4)) (u1 1) (u1 2)
    (u1 3) v0) ![h,l,c,g] prod (Persistent E h l c g)
    (by intro q; rw [satPersistent]; rfl)
  have levels (m) (mw : E m w) : ∃ n j v z, G E c n j ∧ G E l j i ∧
      G E g n v ∧ Late E h l D m j ∧ E z X ∧ Seq E d m z ∧ setIncl E z v ∧ setIncl E z y := by
    obtain ⟨e,ew,ee⟩ := C.nat.1.1
    obtain ⟨i',ei⟩ := (co.1.1.1 e).mp ew
    obtain rfl := (co.2.1 e i' ei).2 ee
    obtain ⟨k,lk,ki⟩ := C.beyond mw (co.2.1 e i' ei).1
    obtain ⟨n,j,nw,nj,jk⟩ := co.2.2.2 k lk.1
    have lj := later C.order lk jk
    obtain ⟨v,nv⟩ := (gr.1.1 n).mp nw
    obtain ⟨a,t,Y,_,jt,ad,_,sy,out,br⟩ := C.term S tr co ok nj nv
    obtain ⟨z,zy,fz,zv⟩ := prefixAt (arenaOf C.model C.nat (stratIff.mp sy).1) br mw
    have zx := (C.outputFixed S st out mw lj z (depth (seqDom fz))).mpr zy
    refine ⟨n,j,v,z,nj,C.order.1.2.2.2.1 _ _ _ jk ki,nv,lj,zx,widen ad fz,zv,?_⟩
    intro q qz
    obtain ⟨u,um,b,ba,pair⟩ := fz.1 q qz
    exact (hy q).mpr ⟨(prodSpec q).mpr ⟨u,(natFacts C.model C.nat m mw).2 u um,b,ad b ba,pair⟩,
      C.persists S tr co ok nj nv lj mw jt ((stratIff.mp sy).2.1 z zy) (seqDom fz) zv q qz⟩
  have fy : Seq E d w y := by
    refine ⟨fun q hq => (prodSpec q).mp ((hy q).mp hq).1,?_⟩
    intro m mw
    obtain ⟨k,kw,mk⟩ := C.nat.1.2 m mw
    obtain ⟨_,_,_,z,_,_,_,_,_,fz,_,zy⟩ := levels k kw
    obtain ⟨a,ad,q,qz,qa⟩ := (fz.2 m ((mk m).mpr (.inr rfl))).exists
    have qy := zy q qz
    refine ⟨a,⟨ad,q,qy,qa⟩,?_⟩
    rintro b ⟨bd,p,py,pb⟩
    obtain ⟨u,uh,pu⟩ := ((hy q).mp qy).2
    obtain ⟨v,vh,pv⟩ := ((hy p).mp py).2
    obtain ⟨j,jh,ju,jv⟩ := higher C.order uh vh
    obtain ⟨n,l',nw,nl,lj⟩ := co.2.2.2 j jh
    obtain ⟨t,nt⟩ := (gr.1.1 n).mp nw
    obtain ⟨_,_,_,_,_,ad',_,_,_,br⟩ := C.term S tr co ok nl nt
    have ft := widen ad' ((satPlay ..).mp br).1
    exact (ft.2 m mw).unique ⟨bd,p,pv n l' t nl (C.order.1.2.2.2.1 _ _ _ lj jv) nt,pb⟩
      ⟨ad,q,pu n l' t nl (C.order.1.2.2.2.1 _ _ _ lj ju) nt,qa⟩
  refine ⟨y,(satPlay ..).mpr ⟨fy,?_⟩,levels⟩
  intro m mw
  obtain ⟨_,_,_,z,_,_,_,_,zx,fz,_,zy⟩ := levels m mw
  exact ⟨z,zx,Token.restrict C.model fy fz zy⟩

omit co gr ok in
theorem lifting (bl : Block E d r) (wd : setIncl E w d) (st : Strat E B w d s X)
    (ia : G E A i a) (iu : G E f i u) (xy : G E u X Y) (br : Branch E w a Y x)
    (hp : Projection E h l D P s i p) :
    ∃ y, Branch E w d X y ∧ Projects E s p y x := by
  have ih := (C.alph.1.1 i).mpr ⟨a,ia⟩
  obtain ⟨c,co⟩ := sequence M E C.model w h l K ((satOmega w id).mpr C.nat)
    C.order C.schedule.1 i ih
  obtain ⟨g,gr,ok⟩ := C.lifts S tr co bl wd st ia iu xy br
  obtain ⟨y,by',levels⟩ := C.persistentPlay S tr co gr ok st
  obtain ⟨e,ew,ee⟩ := C.nat.1.1
  obtain ⟨i',ei⟩ := (co.1.1.1 e).mp ew
  have ei' : G E c e i := (co.2.1 e i' ei).2 ee ▸ ei
  obtain ⟨x',ex⟩ := (gr.1.1 e).mp ew
  have ex' : G E g e x := (ok e x' ex).2.1 ee ▸ ex
  refine ⟨y,by',?_⟩
  intro z zs zy
  obtain ⟨m,mw,fz,_⟩ := S.2.1.tree z zs
  obtain ⟨n,j,v,z',nj,ji,nv,lj,_,fz',zv,zy'⟩ := levels m mw
  obtain rfl := seqEq C.model fz fz' ((satPlay ..).mp by').1 zy zy'
  obtain ⟨q,hq⟩ := (C.maps i j ji).exists
  obtain ⟨t,jt⟩ := (C.trees.1.1 j).mp lj.1
  obtain ⟨b,zb,bx⟩ := C.linked co ok ei' nj ji ex' nv jt hq z
    ((S.2.2 m mw j lj t jt z (depth (seqDom fz))).mp zs) zv
  obtain ⟨b',pb⟩ := (hp.1.1.1 z).mp zs
  have eq := C.unique S zs (hp.2 z b' pb) ⟨m,seqDom fz,j,lj,ji,q,hq,zb⟩
  exact ⟨b,eq ▸ pb,bx⟩

omit co gr ok in
theorem transferred (bl : Block E d r) (wd : setIncl E w d) (ia : G E A i a)
    (it : G E T i t) (iu : G E f i u) (hp : Projection E h l D P s i p) :
    ∀ m, E m w → Late E h l D m i → Transfer E B w a t d s p m u := by
  intro m mw li
  refine ⟨(tr.2 i u iu).1,?_,?_⟩
  · intro X Y xy
    obtain ⟨st,out⟩ := (tr.2 i u iu).2 X Y xy
    exact ⟨C.outputStrat S ia it st out,C.outputFixed S st out mw li,
      fun _ br => C.lifting S tr bl wd st ia iu xy br hp⟩
  · intro k kw X Y X' Y' xy xy' ag
    obtain ⟨st,out⟩ := (tr.2 i u iu).2 X Y xy
    obtain ⟨st',out'⟩ := (tr.2 i u iu).2 X' Y' xy'
    exact C.outputLocal S st out li.1 kw st' out' ag
end System

theorem limit : Expected.limit := by
  intro M ne E H w h l K D d r A T P F U hw bl wd hd tower
  have C : System E w h l K D d A T P F U := ⟨tower,H,(satOmega w id).mp hw⟩
  obtain ⟨s,S⟩ := C.tree
  obtain ⟨p,pfam,pro⟩ := C.projections S bl hd
  obtain ⟨f,tr⟩ := C.translations S bl hd .I
  obtain ⟨g,ts⟩ := C.translations S bl hd .II
  refine ⟨s,p,f,g,S.1,smallSubset bl S.1,pfam,tr.1,ts.1,?_,?_⟩
  · intro i a t q u v ia it iq iu iv
    have ih := (C.alph.1.1 i).mpr ⟨a,ia⟩
    have hp : System.Projection E h l D P s i q := pro i q iq
    have tu := C.transferred S tr bl wd ia it iu hp
    have tv := C.transferred S ts bl wd ia it iv hp
    obtain ⟨z,zw,ez⟩ := C.nat.1.1
    have lz : Late E h l D z i := ⟨ih,fun _ n _ nz => (ez n nz).elim⟩
    refine ⟨⟨z,ez,(satPruned ..).mpr ⟨S.2.1.tree,S.2.1.root,S.2.1.next⟩,
      S.2.2 z zw i lz t it,hp.1,?_,tu z zw lz,tv z zw lz⟩,?_⟩
    · intro x y xy
      obtain ⟨yt,fix,dom,pref⟩ := C.project S it hp xy
      exact ⟨yt,fix z zw lz,dom,pref⟩
    · intro m mw late
      have li : Late E h l D m i := ⟨ih,late⟩
      exact ⟨S.2.2 m mw i li t it,fun _ _ xy => (C.project S it hp xy).2.1 m mw li,
        fun X Y xy => ((tu m mw li).2.1 X Y xy).2.1,
        fun X Y xy => ((tv m mw li).2.1 X Y xy).2.1⟩
  · rintro V v (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) i j x y z ji jx hy iz
    · exact C.commute S ji (pro j x jx) hy (pro i z iz)
    · exact C.commutes S tr ji jx hy iz
    · exact C.commutes S ts ji jx hy iz


/- Specialize the schedule to the paper's exact depths. The recursion is
internal so the specialization also works for nonstandard step numbers. -/
def TwiceStep (E : M → M → Prop) (n g y : M) :=
  (WeakRanks.Empty E n ∧ y = n) ∨
  ∃ k a b, Succ E k n ∧ G E g k a ∧ Succ E a b ∧ Succ E b y

def twiceRule : Form (Option (Option (Option (Fin 0)))) :=
  (Core.empty v2 ⊓ Core.eq v0 v2) ⊔ Core.exist (Core.exist (Core.exist
    (Core.successor v2 v5 ⊓ Core.eval v4 v2 v1 ⊓ Core.successor v1 v0 ⊓ Core.successor v0 v3)))

theorem twiceIff (n g y : M) :
    Rule E twiceRule Fin.elim0 n g y ↔ TwiceStep E n g y := by
  simp only [Rule,twiceRule,TwiceStep,satOr,satAnd,WeakStringSize.satZ,satEq,satEx,
    WeakStringSize.satS,satEval,Option.elim,and_assoc]

theorem doubling (H : Weak E) (hw : Omega E w) :
    ∃ g, graphOn E g w ∧ Valid E (TwiceStep E) g ∧
      ∀ n y, G E g n y → E y w ∧ setIncl E n y := by
  obtain ⟨r,wo,rr⟩ := naturalOrder H hw
  have run : ∃ g, Initial E w r w w g ∧ Valid E (Rule E twiceRule Fin.elim0) g := by
    apply recursion M E H w r w wo twiceRule Fin.elim0
    · intro n nw c g _ c' g' _ past y
      rw [twiceIff,twiceIff]
      apply or_congr Iff.rfl
      exact exists_congr fun k => exists_congr fun a => exists_congr fun b =>
        and_congr_right fun kn => and_congr
          (past k ((rr n nw k).mpr ((kn k).mpr (.inr rfl))) a) Iff.rfl
    intro n nw c g A _ dom
    simp only [twiceIff]
    rcases WeakGrafting.natCases H hw nw with en|⟨k,_,kn⟩
    · refine ⟨n,⟨nw,.inl ⟨en,rfl⟩⟩,?_⟩
      rintro y ⟨_,⟨_,eq⟩|⟨j,_,_,jn,_⟩⟩
      · exact eq
      exact (en j ((jn j).mpr (.inr rfl))).elim
    obtain ⟨a,ka⟩ := (A.1.1.1 k).mp ((dom k).mpr ((rr n nw k).mpr ((kn k).mpr (.inr rfl))))
    obtain ⟨b,bw,ab⟩ := hw.1.2 a (rangeMem A ka)
    obtain ⟨y,yw,by'⟩ := hw.1.2 b bw
    refine ⟨y,⟨yw,.inr ⟨k,a,b,kn,ka,ab,by'⟩⟩,?_⟩
    rintro z ⟨_,⟨en,_⟩|⟨j,u,v,jn,ju,uv,vz⟩⟩
    · exact (en k ((kn k).mpr (.inr rfl))).elim
    obtain rfl := WeakStringSize.predEq H kn jn
    obtain rfl := same A.1 ka ju
    obtain rfl := WeakStringSize.succEq H ab uv
    exact WeakStringSize.succEq H vz by'
  obtain ⟨g,A,ok⟩ := run
  have valid : Valid E (TwiceStep E) g := fun n y e => (twiceIff ..).mp (ok n y e)
  refine ⟨g,A.1,valid,?_⟩
  have low : ∀ n, E n w → ∀ y, G E g n y → setIncl E n y := by
    apply inductionWeak H hw (Core.univ ((Core.eval (u2 (0 : Fin 1)) v1 v0).imp
      (Core.subset v1 v0))) ![g] (fun n => ∀ y, G E g n y → setIncl E n y)
      (by intro n; simp only [satAll,satImp,satEval,satSub,Option.elim]; rfl)
    · exact fun n en _ _ i hi => (en i hi).elim
    intro k n kw kn ih y ny
    rcases valid n y ny with ⟨en,_⟩|⟨j,a,b,jn,ja,ab,by'⟩
    · exact (en k ((kn k).mpr (.inr rfl))).elim
    obtain rfl := WeakStringSize.predEq H kn jn
    have sub := ih a ja
    have ka : k = a ∨ E k a := by
      rcases ordCompare H (natFacts H hw k kw).1 (natFacts H hw a (rangeMem A ja)).1 with e|p|q
      · exact .inl e
      · exact .inr p
      exact (noCycle H a a (sub a q) (sub a q)).elim
    intro i hi
    apply (by' i).mpr
    apply Or.inl
    apply (ab i).mpr
    rcases (kn i).mp hi with ik|rfl
    · exact .inl (sub i ik)
    exact ka.symm
  exact fun n y ny => ⟨rangeMem A ny,low n ((A.1.1.1 n).mpr ⟨y,ny⟩) y ny⟩

theorem twiceSchedule (H : Weak E) (hw : Omega E w) (inj : Inj E h w K) :
    ∃ g D, graphOn E g w ∧ Valid E (TwiceStep E) g ∧ Schedule E w h K D ∧
    ∀ i k m, G E K i k → G E D i m → G E g k m := by
  obtain ⟨g,gr,valid,low⟩ := doubling H hw
  obtain ⟨D,gd,sel⟩ := graphWeak H (Core.exist
    (Core.eval (u3 (0 : Fin 2)) v2 v0 ⊓ Core.eval (u3 1) v0 v1))
    ![K,g] h w (fun i m => ∃ k, G E K i k ∧ G E g k m)
    (by intro i m; simp only [satEx,satAnd,satEval,Option.elim]; rfl) (by
      intro i ih
      obtain ⟨k,kw,ik⟩ := inj.2.1 i ih
      obtain ⟨m,km⟩ := (gr.1.1 k).mp kw
      refine ⟨m,⟨(low k m km).1,k,ik,km⟩,?_⟩
      rintro n ⟨_,j,ij,jn⟩
      obtain rfl := same inj.1 ik ij
      exact same gr jn km)
  have data (i k m) (ik : G E K i k) (im : G E D i m) : G E g k m := by
    obtain ⟨n,_,hn,j,ij,jn⟩ := sel i ((gd.1.1 i).mpr ⟨m,im⟩)
    obtain rfl := same inj.1 ik ij
    exact same gd hn im ▸ jn
  exact ⟨g,D,gr,valid,⟨inj,gd,fun i k m ik im => low k m (data i k m ik im)⟩,data⟩


theorem evenRange (H : Weak E) (hw : Omega E w) (gr : graphOn E g w)
    (valid : Valid E (TwiceStep E) g) :
    ∃ e, Sat E (WeakTheory.evenLevels w e) id ∧ ∀ n y, G E g n y → E y e := by
  have atZero (z) (ez : WeakRanks.Empty E z) : G E g z z := by
    obtain ⟨y,zy⟩ := (gr.1.1 z).mp (WeakStringSize.zeroMem H hw ez)
    rcases valid z y zy with ⟨_,rfl⟩|⟨k,_,_,kz,_⟩
    · exact zy
    exact (ez k ((kz k).mpr (.inr rfl))).elim
  have step {n m y} (nm : Succ E n m) (my : G E g m y) :
      ∃ a b, G E g n a ∧ Succ E a b ∧ Succ E b y := by
    rcases valid m y my with ⟨em,_⟩|⟨k,a,b,km,ka,ab,by'⟩
    · exact (em n ((nm n).mpr (.inr rfl))).elim
    obtain rfl := WeakStringSize.predEq H nm km
    exact ⟨a,b,ka,ab,by'⟩
  have ran : ∀ n, E n w → ∀ y, G E g n y → E y w := by
    apply inductionWeak H hw (Core.univ ((Core.eval (u2 (0 : Fin 2)) v1 v0).imp
      (Core.mem v0 (u2 1)))) ![g,w] (fun n => ∀ y, G E g n y → E y w)
      (by intro n; simp only [satAll,satImp,satEval,satMem,Option.elim]; rfl)
    · intro z ez y zy
      exact same gr (atZero z ez) zy ▸ WeakStringSize.zeroMem H hw ez
    intro n m _ nm ih y my
    obtain ⟨a,b,na,ab,by'⟩ := step nm my
    exact WeakStringSize.succMem H hw (WeakStringSize.succMem H hw (ih a na) ab) by'
  obtain ⟨e,he⟩ := subsetWeak H (Core.exist (Core.eval (u2 (0 : Fin 1)) v0 v1))
    ![g] w (fun y => ∃ n, G E g n y) (by intro y; simp only [satEx,satEval,Option.elim]; rfl)
  have mem (n y) (ny : G E g n y) : E y e :=
    (he y).mpr ⟨ran n ((gr.1.1 n).mpr ⟨y,ny⟩) y ny,n,ny⟩
  have back {n m} (nm : Succ E n m) :
      E m e ↔ ∃ a, Succ E a n ∧ E a e := by
    constructor
    · intro me
      obtain ⟨_,j,jm⟩ := (he m).mp me
      rcases valid j m jm with ⟨ej,rfl⟩|⟨k,a,b,_,ka,ab,bm⟩
      · exact (ej n ((nm n).mpr (.inr rfl))).elim
      obtain rfl := WeakStringSize.predEq H nm bm
      exact ⟨a,ab,mem k a ka⟩
    rintro ⟨a,an,ae⟩
    obtain ⟨_,k,ka⟩ := (he a).mp ae
    obtain ⟨j,jw,kj⟩ := hw.1.2 k ((gr.1.1 k).mpr ⟨a,ka⟩)
    obtain ⟨y,jy⟩ := (gr.1.1 j).mp jw
    obtain ⟨u,b,ku,ub,by'⟩ := step kj jy
    obtain rfl := same gr ka ku
    obtain rfl := WeakStringSize.succEq H an ub
    exact WeakStringSize.succEq H by' nm ▸ mem j y jy
  have parity : ∀ n, E n w → ∀ m, Succ E n m → (E m e ↔ ¬ E n e) := by
    apply inductionWeak H hw (Core.univ ((Core.successor v1 v0).imp
      ((Core.mem v0 (u2 (0 : Fin 1))).iff (Core.mem v1 (u2 0)).not)))
      ![e] (fun n => ∀ m, Succ E n m → (E m e ↔ ¬ E n e))
      (by intro n; simp only [satAll,satImp,WeakStringSize.satS,satIff,satMem,satNeg,Option.elim]; rfl)
    · intro z ez m zm
      rw [back zm]
      exact iff_of_false (by rintro ⟨a,az,_⟩; exact ez a ((az a).mpr (.inr rfl)))
        (fun ne => ne (mem z z (atZero z ez)))
    intro k n _ kn ih m nm
    rw [back nm,ih n kn,not_not]
    exact ⟨by rintro ⟨a,an,ae⟩; exact WeakStringSize.predEq H an kn ▸ ae,fun ke => ⟨k,kn,ke⟩⟩
  refine ⟨e,?_,mem⟩
  simp only [WeakTheory.evenLevels,satAnd,satSub,satBex,WeakStringSize.satZ,satBall,
    satImp,WeakStringSize.satS,satIff,satMem,satNeg,Option.elim,id,and_assoc]
  obtain ⟨z,_,ez⟩ := hw.1.1
  exact ⟨fun y hy => ((he y).mp hy).1,⟨z,mem z z (atZero z ez),ez⟩,
    fun n nw m _ => parity n nw m⟩

end PC2D1.FND06.WeakLimits
