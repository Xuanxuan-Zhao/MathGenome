import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCopyRestriction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalDescentDiagram
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
universe u
namespace PC2D1.FND06.InternalCopyRestriction
open InternalIteration InternalDescentDiagram
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}

/-- Retain the information about *all* elements of the actual restriction. -/
theorem cleanRestriction (Z : modelsZF E) (Q K : M) :
    ∃ u, isRestriction E K Q u ∧
      ∀ x y, graphValue E u x y ↔ E x Q ∧ graphValue E K x y := by
  obtain ⟨u,h⟩ := (existsRestriction E Z K Q).exists
  refine ⟨u,h,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,p⟩
    obtain ⟨k,i,hi,j,q⟩ := (h z).mp hz
    exact ⟨(ChangeBase.pairUnique q p).1 ▸ hi,z,k,p⟩
  · rintro ⟨hx,z,hz,p⟩
    exact ⟨z,(h z).mpr ⟨hz,x,hx,y,p⟩,p⟩

/-- For any data before the arbitrary u is chosen, there is a set meeting
the pointwise restriction condition which cannot be an embedding. -/
theorem obstruction (Z : modelsZF E) (I : Machine E o) (law : I.Laws) (Q K R : M) :
    ∃ u, (∀ x y, graphValue E u x y ↔ E x Q ∧ graphValue E K x y) ∧
      ¬ Embedding E I Q R u := by
  obtain ⟨v,_,hv⟩ := cleanRestriction Z Q K
  obtain ⟨u,hu⟩ := Verify.adj Z v I.ops.zero.val
  have impossible (x y : M) : ¬ kuratowski E x y I.ops.zero.val := by
    rintro ⟨a,_,b,_,h⟩
    exact law.empty a ((h a).mpr (.inl rfl))
  refine ⟨u,fun x y => Iff.trans ?_ (hv x y),fun emb => ?_⟩
  · constructor
    · rintro ⟨z,hz,p⟩
      rcases (hu z).mp hz with h|rfl
      · exact ⟨z,h,p⟩
      · exact (impossible x y p).elim
    · rintro ⟨z,hz,p⟩
      exact ⟨z,(hu z).mpr (.inl hz),p⟩
  · obtain ⟨x,_,y,p⟩ := emb.1.1.2 _ ((hu _).mpr (.inr rfl))
    exact impossible x y p

/-- With the actual restriction, the graph requirement follows from the
ambient map and preservation of membership at the cut. -/
theorem restrictionInto (Q K R U S u : M) (tr : Core.transSet E U)
    (into : Into E K U S) (image : graphValue E K Q R)
    (mem : ∀ x y, graphValue E K x y → E x Q → E y R)
    (rest : isRestriction E K Q u) : Into E u Q R := by
  have sub := tr Q ((into.1.1.1 Q).mpr ⟨R,image⟩)
  have iffVal (x y) : graphValue E u x y ↔ E x Q ∧ graphValue E K x y := by
    constructor
    · rintro ⟨z,h,p⟩
      obtain ⟨k,i,hi,j,q⟩ := (rest z).mp h
      exact ⟨(ChangeBase.pairUnique q p).1 ▸ hi,z,k,p⟩
    · rintro ⟨hx,z,h,p⟩
      exact ⟨z,(rest z).mpr ⟨h,x,hx,y,p⟩,p⟩
  have total (x) (hx : E x Q) : ∃! y, graphValue E u x y := by
    obtain ⟨y,h,uniq⟩ := into.1.1.2 x (sub x hx)
    exact ⟨y,(iffVal x y).mpr ⟨hx,h⟩,fun z v => uniq z ((iffVal x z).mp v).2⟩
  exact ⟨⟨⟨fun x => ⟨fun hx => (total x hx).exists,
    fun ⟨y,h⟩ => ((iffVal x y).mp h).1⟩,total⟩,fun z h => ((rest z).mp h).2⟩,
    fun x y h => mem x y ((iffVal x y).mp h).2 ((iffVal x y).mp h).1⟩

theorem restrictedGraph {Q K R U u : M} (tr : Core.transSet E U)
    (gr : graphOn E K U) (image : graphValue E K Q R)
    (atomic : ∀ x y z w, graphValue E K x y → graphValue E K z w →
      (x = z ↔ y = w) ∧ (E x z ↔ E y w))
    (val : ∀ x y, graphValue E u x y ↔ E x Q ∧ graphValue E K x y)
    (rest : isRestriction E K Q u) :
    graphOn E u Q ∧ ∀ x y, graphValue E u x y → E y R := by
  have sub := tr Q ((gr.1.1 Q).mpr ⟨R,image⟩)
  have total (x) (hx : E x Q) : ∃! y, graphValue E u x y := by
    obtain ⟨y,h,uniq⟩ := gr.1.2 x (sub x hx)
    exact ⟨y,(val x y).mpr ⟨hx,h⟩,fun z v => uniq z ((val x z).mp v).2⟩
  refine ⟨⟨⟨fun x => ⟨fun hx => (total x hx).exists,
    fun ⟨y,h⟩ => ((val x y).mp h).1⟩,total⟩,fun z h => ((rest z).mp h).2⟩,?_⟩
  intro x y h
  obtain ⟨hx,v⟩ := (val x y).mp h
  exact (atomic _ _ _ _ v image).2.mp hx


open Core.Hull Codes.Grid
open private noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Core.Truth.emptySeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
variable {D : Machine E o} {P : Programs} {α : Type}
local notation "N" => Num E o
local notation "Z" => D.ops.zero
local notation "S" => D.ops.succ
local notation "nd" a:max x:max y:max => D.ops.mkNode (D.ops.num a) x y
variable (T : Context D P) {n m x y i : Num E o}
include T

lemma impOK (a : D.accepts false n x) (b : D.accepts false n y) :
    D.accepts false n (nd 3 x y) := by
  have z := (T.Lw.maximum Z Z).2 (T.Lw.empty _)
  have m : ¬ E n.val (D.ops.max (D.compute .levels Z Z x) (D.compute .levels Z Z y)).val := by
    by_cases h : E (D.compute .levels Z Z x).val (D.compute .levels Z Z y).val
    · rw [(T.Lw.maximum _ _).1 h]; exact b.2.1
    rw [(T.Lw.maximum _ _).2 h]; exact a.2.1
  have h := a.2.2.resolve_left (by decide)
  have j := b.2.2.resolve_left (by decide)
  simp only [Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [a.1,b.1,h,j,z,m]

lemma allOK (a : D.accepts false (S n) x) :
    D.accepts false n (nd 4 x Z) := by
  have h := a.2.2.resolve_left (by decide)
  have m : ¬ E n.val (D.ops.pred (D.compute .levels Z Z x)).val := by
    have k := a.2.1
    generalize D.compute .levels Z Z x = d at k ⊢
    rcases (base T).casesN d with rfl|⟨j,rfl⟩
    · rw [show D.ops.pred (base T).z = Z from T.Lw.predZero]
      exact T.Lw.empty _
    rw [show D.ops.pred ((base T).s j) = j from T.Lw.predSucc j]
    exact mt ((base T).sLt n j).mpr k
  simp only [Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [a.1,h,m]

lemma botOK (n : N) : D.accepts false n Z := by
  have z (t) : D.compute t Z Z Z = Z := by
    rw [T.Lw.recursion,Ops.step,(T.Lw.select Z Z _ _).1 rfl]
  simp [Machine.accepts,z,T.Lw.empty _]

omit T [Nonempty M] in
def guardCode (D : Machine E o) (n i : Num E o) :=
  D.ops.mkNode (D.ops.num 1) (D.ops.pair (D.ops.succ n) D.ops.zero) (D.ops.pair D.ops.zero i)

lemma guardOK (n i : N) : D.accepts false (S n) (guardCode D n i) := by
  have z := (T.Lw.maximum Z Z).2 (T.Lw.empty _)
  have l := (T.Lw.maximum (S n) Z).2 (T.Lw.empty _)
  simp only [guardCode,Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [Ops.variableStep,T.Lw.fst,T.Lw.snd,(T.Lw.select Z Z _ _).1 rfl,
    (T.Lw.select (S n) Z _ _).2 ((base T).nz n),z,l,noLoop T.H]

variable {A B a b r R s t h g v w : M}
lemma guardTruth (hr : Graph D false B b B R) (hb : Membership E B b)
    (hs : finiteSeq E B o t) (hg : finiteSeq E B (S n).val g)
    (sv : graphValue E t i.val A) (gw : graphValue E g n.val w) :
    Holds E R (guardCode D n i).val t g ↔ E w A := by
  rw [holdsStep T hr (guardOK T n i) hs hg,guardCode,nodeBranch T]
  simp [Branch,T.Lw.inject.eq_iff]
  have nz : ∀ j : N, S j ≠ Z := (base T).nz
  constructor
  · rintro ⟨x,⟨j,⟨p,u⟩|⟨p,u⟩⟩,y,⟨k,⟨q,l⟩|⟨q,l⟩⟩,e⟩
    all_goals
      have c := congrArg D.ops.left p
      have d := congrArg D.ops.left q
      have z := congrArg D.ops.right q
      simp only [T.Lw.fst,T.Lw.snd] at c d z
    all_goals try exact (nz _ c.symm).elim
    all_goals try exact (nz _ d).elim
    have eq : j = n := (base T).inj c
    subst j
    subst k
    obtain rfl := (hg.1.1.2 _ ((base T).self n)).unique gw u
    obtain rfl := (hs.1.1.2 _ i.property).unique l sv
    exact ((hb.2 _ _).mp e).2.2
  · intro e
    exact ⟨_,⟨n,.inr ⟨rfl,gw⟩⟩,_,⟨i,.inl ⟨rfl,sv⟩⟩,
      (hb.2 _ _).mpr ⟨hg.2 _ _ gw,hs.2 _ _ sv,e⟩⟩

def Side (D : Machine E o) (i : Num E o) (A r s R t : M) : Prop :=
  ∃ B a b, Membership E A a ∧ Membership E B b ∧ Graph D false A a A r ∧
    Graph D false B b B R ∧ Omega.incl E A B ∧ finiteSeq E A o s ∧
    finiteSeq E B o t ∧ graphValue E t i.val A

def Matches (D : Machine E o) (A r s R t : M) (n c q : Num E o) :=
  Agree D c s t → ∀ h, finiteSeq E A n.val h →
    (Holds E r c.val s h ↔ Holds E R q.val t h)

def Good (D : Machine E o) (A r s R t B u v U w : M) (d : Num E o) :=
  ∀ c : Num E o, E (depth D c).val d.val → ∀ n : Num E o, ∃ q : Num E o,
    D.accepts false n q ∧ Matches D A r s R t n c q ∧ Matches D B u v U w n c q

local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
def matchF (P : Programs) (w z A r s R t n c q : α) :=
  (Core.ball w ((Core.exist (test P .width (u2 w) (u2 z) (u2 c) v0 ⊓ Core.mem v1 v0)).imp
    ((operation P (.test .occurs) (some w) v0 (some z) (some c) (some z)).not.imp
      (Core.univ ((Core.eval (u2 s) v1 v0).iff (Core.eval (u2 t) v1 v0)))))).imp
    (Core.univ ((mapEntry (some n) (some A) v0).imp
      ((holds (some r) (some c) (some s) v0).iff (holds (some R) (some q) (some t) v0))))

lemma matchSpec (f : α → M) (w z A r s R t n c q : α) (j k l : N)
    (hw : f w = o) (hz : f z = D.ops.zero.val) (hn : f n = j.val) (hc : f c = k.val) (hq : f q = l.val) :
    Core.satisfies E (matchF P w z A r s R t n c q) f ↔
      Matches D (f A) (f r) (f s) (f R) (f t) j k l := by
  have rep := T.R
  unfold Machine.represents at rep
  simp only [matchF,Core.ball,sat_all,sat_imp,Core.Truth.sat_iff,sat_inf,sat_ex,sat_not,
    memClause,sat_eval,satHolds,satMap T,test,show @operation = @call from rfl,
    call_clause,Option.elim,hw,hz,hn,hc,hq,subAll (E := E) (o := o),rep,Machine.exec,
    exists_eq_left,Subtype.val_inj,Matches,Agree,Truth.width]
  simp only [Ne,eq_comm]

def goodF (P : Programs) (o z A r s R t B u v U w d : α) :=
  Core.ball o ((Core.exist (test P .depth (u2 o) (u2 z) v1 v0 ⊓ Core.mem v0 (u2 d))).imp
    (Core.ball (some o) (Core.bex (u2 o) (acceptForm P false (u3 o) (u3 z) v1 v0 ⊓
      (matchF P (u3 o) (u3 z) (u3 A) (u3 r) (u3 s) (u3 R) (u3 t) v1 v2 v0 ⊓
       matchF P (u3 o) (u3 z) (u3 B) (u3 u) (u3 v) (u3 U) (u3 w) v1 v2 v0)))))

lemma goodSpec (f : α → M) (a z A r s R t B u v U w d : α) (j : N)
    (ha : f a = o) (hz : f z = D.ops.zero.val) (hd : f d = j.val) :
    Core.satisfies E (goodF P a z A r s R t B u v U w d) f ↔
      Good D (f A) (f r) (f s) (f R) (f t) (f B) (f u) (f v) (f U) (f w) j := by
  have rep := T.R
  unfold Machine.represents at rep
  simp only [goodF,Core.ball,sat_all,sat_imp,sat_inf,sat_ex,memClause,sat_bex,
    test,show @operation = @call from rfl,call_clause,Option.elim,ha,hz,hd,
    subAll (E := E) (o := o),subEx (E := E) (o := o),rep,Machine.exec,exists_eq_left,Good,depth]
  refine forall_congr' fun c => imp_congr_right fun _ => forall_congr' fun n =>
    exists_congr fun q => and_congr (accepts_clause T.R false _ _ _ _ _ n q
      (by exact ha) (by exact hz) rfl rfl) (and_congr ?_ ?_)
  all_goals exact matchSpec T _ _ _ _ _ _ _ _ _ _ _ n c q (by exact ha) (by exact hz) rfl rfl rfl


variable {c q j k tag : Num E o}
lemma fails (d : Side D i A r s R t)
    (bad : ¬ D.accepts false n c ∨ ¬ ∃ l x y, D.ops.mkNode l x y = c) :
    Matches D A r s R t n c Z := by
  obtain ⟨_,_,_,_,_,ga,gb,_,hs,_⟩ := d
  intro _ h hh
  refine iff_of_false (fun p => ?_) (botFalse T gb t h)
  have a := validOf T ga hh p
  obtain ⟨l,x,y,u,_⟩ := (holdsStep T ga a hs hh).mp p
  exact (bad.resolve_left (not_not.mpr a)) ⟨l,x,y,u⟩

lemma matchImp (d : Side D i A r s R t)
    (a : D.accepts false n (nd 3 x y)) (aj : D.accepts false n j) (ak : D.accepts false n k)
    (mx : Matches D A r s R t n x j) (my : Matches D A r s R t n y k) :
    Matches D A r s R t n (nd 3 x y) (nd 3 j k) := by
  obtain ⟨_,_,_,_,_,ga,gb,sub,hs,ht,_⟩ := d
  intro g h hh
  obtain ⟨_,hw,hu⟩ := node3 T x y
  unfold Agree at g
  simp only [hw,hu] at g
  have lx := mx (fun i u v => g i ((maxMono T _ _).1 i u)
    (fun e => v (maxZero T e).1)) h hh
  have ly := my (fun i u v => g i ((maxMono T _ _).2 i u)
    (fun e => v (maxZero T e).2)) h hh
  rw [holdsStep T ga a hs hh,nodeBranch T,
      holdsStep T gb (impOK T aj ak) ht (liftSeq sub hh),nodeBranch T]
  simpa [Branch,T.Lw.inject.eq_iff] using imp_congr lx ly

lemma matchAll (d : Side D i A r s R t)
    (a : D.accepts false n (nd 4 x y)) (aq : D.accepts false (S n) q)
    (mx : Matches D A r s R t (S n) x q) :
    Matches D A r s R t n (nd 4 x y) (nd 4 (nd 3 (guardCode D n i) q) Z) := by
  obtain ⟨B,_,_,_,mb,ga,gb,sub,hs,ht,atI⟩ := d
  intro ag h hh
  obtain ⟨_,hw,hu⟩ := node4 T x y
  unfold Agree at ag
  simp only [hw,hu] at ag
  have law := mx ag
  have ok := impOK T (guardOK T n i) aq
  rw [nodeAll T ga a hs hh,nodeAll T gb (allOK T ok) ht (liftSeq sub hh)]
  have iffG (v g) (hv : E v B) (p : appended E h n.val v g) :
      Holds E R (nd 3 (guardCode D n i) q).val t g ↔ (E v A → Holds E R q.val t g) := by
    have hg := appendSeq T (liftSeq sub hh) hv p
    rw [holdsStep T gb ok ht hg,nodeBranch T]
    simp [Branch,T.Lw.inject.eq_iff,guardTruth T gb mb ht hg atI (lastRead T p)]
  constructor
  · intro f v hv
    by_cases va : E v A
    · obtain ⟨g,p,l⟩ := f v va
      exact ⟨g,p,(iffG v g hv p).mpr fun _ => (law g (appendSeq T hh va p)).mp l⟩
    obtain ⟨g,⟨p,_⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ n.property).2 h
      (liftSeq sub hh)).2.2 v hv _ (T.Lw.next n)
    exact ⟨g,p,(iffG v g hv p).mpr fun u => (va u).elim⟩
  · intro f v hv
    obtain ⟨g,p,l⟩ := f v (sub _ hv)
    exact ⟨g,p,(law g (appendSeq T hh hv p)).mpr ((iffG v g (sub _ hv) p).mp l hv)⟩


lemma matchAtom (d : Side D i A r s R t)
    (a : D.accepts false n (D.ops.mkNode tag x y))
    (ni : tag ≠ D.ops.num 3) (na : tag ≠ D.ops.num 4) :
    Matches D A r s R t n (D.ops.mkNode tag x y) (D.ops.mkNode tag x y) := by
  obtain ⟨B,_,_,ma,mb,ga,gb,sub,hs,ht,_⟩ := d
  intro ag h hh
  refine Iff.trans ?_ (compareAt T (F := fun _ => True) (G := fun _ => True)
    gb gb (liftSeq sub hs) ht ag (fun _ _ => ⟨trivial,trivial⟩) h)
  rw [holdsStep T ga a hs hh,nodeBranch T,
    holdsStep T gb a (liftSeq sub hs) (liftSeq sub hh),nodeBranch T]
  simp only [Branch,ni,na,false_and,or_false]
  refine or_congr (exists_congr fun v => exists_congr fun w => and_congr_right fun hv =>
    and_congr_right fun hw => or_congr Iff.rfl (and_congr Iff.rfl ?_))
    (and_congr Iff.rfl (exists_congr fun v => and_congr_left fun hv => ?_))
  · have va := readIn hs hh hv
    have wa := readIn hs hh hw
    simp only [ma.2,mb.2,va,wa,sub _ va,sub _ wa,true_and]
  · exact iff_of_true (readIn hs hh hv) (sub _ (readIn hs hh hv))

variable {u U : M}
/-- Both sides must use the very same translated code, even for nonstandard depths. -/
theorem translateBoth (left : Side D i A r s R t) (right : Side D i B u v U w)
    (p n : N) :
    ∃ q : N, D.accepts false n q ∧ Matches D A r s R t n p q ∧ Matches D B u v U w n p q := by
  have ind : ∀ d, Good D A r s R t B u v U w d := by
    refine indN (base T) (Good D A r s R t B u v U w)
      (goodF P (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6)
        (some 7) (some 8) (some 9) (some 10) (some 11) none)
      ![o,D.ops.zero.val,A,r,s,R,t,B,u,v,U,w]
      (fun j => goodSpec T _ _ _ _ _ _ _ _ _ _ _ _ _ _ j rfl rfl rfl)
      (fun _ h => (T.Lw.empty _ h).elim) ?_
    intro j prev c hc m
    have ih : Good D A r s R t B u v U w (depth D c) := by
      intro x hx
      rcases ((base T).ltS _ _).mp hc with l|l
      · exact prev x (transLT T hx l)
      rw [show depth D c = j from l] at hx
      exact prev x hx
    by_cases a : D.accepts false m c
    case neg => exact ⟨_,botOK T m,fails T left (.inl a),fails T right (.inl a)⟩
    by_cases node : ∃ l x y, D.ops.mkNode l x y = c
    case neg => exact ⟨_,botOK T m,fails T left (.inr node),fails T right (.inr node)⟩
    obtain ⟨l,x,y,rfl⟩ := node
    by_cases al : l = D.ops.num 4
    · subst l
      rw [(node4 T x y).1] at ih
      obtain ⟨q,aq,mx,my⟩ := ih x ((base T).self _) (S m)
      exact ⟨_,allOK T (impOK T (guardOK T m i) aq),matchAll T left a aq mx,
        matchAll T right a aq my⟩
    by_cases imp : l = D.ops.num 3
    · subst l
      rw [(node3 T x y).1] at ih
      have bounds (a b : N) : E a.val (S (D.ops.max a b)).val ∧ E b.val (S (D.ops.max a b)).val := by
        by_cases ab : E a.val b.val
        · rw [(T.Lw.maximum a b).1 ab]
          exact ⟨((base T).ltS _ _).mpr (.inl ab),(base T).self _⟩
        rw [(T.Lw.maximum a b).2 ab]
        exact ⟨(base T).self _,((base T).ltS _ _).mpr (leCases T ab)⟩
      have h := bounds (depth D x) (depth D y)
      obtain ⟨f,af,xf,xg⟩ := ih x h.1 m
      obtain ⟨g,ag,yf,yg⟩ := ih y h.2 m
      exact ⟨_,impOK T af ag,matchImp T left a af ag xf yf,matchImp T right a af ag xg yg⟩
    exact ⟨_,a,matchAtom T left a imp al,matchAtom T right a imp al⟩
  exact ind (S (depth D p)) p ((base T).self _) n


/-- Restrict an internal elementary map to a set and its image. The truth
tables here are constructed in the ambient universe. -/
theorem restrictEmbedding {K f : M}
    (emb : Embedding E D U B K) (src : Core.transSet E U) (dst : Core.transSet E B)
    (image : graphValue E K A R) (nonempty : ¬ voidSet E A)
    (into : Into E f A R) (law : ∀ x y, graphValue E f x y ↔ E x A ∧ graphValue E K x y) :
    Embedding E D A R f := by
  obtain ⟨map,a,b,l,m,ma,mb,gl,gm,el⟩ := emb
  have au := (map.1.1.1 A).mpr ⟨R,image⟩
  have rb := map.2 _ _ image
  have sub : Omega.incl E A U := src _ au
  have sub' : Omega.incl E R B := dst _ rb
  have nr : ¬ voidSet E R := by
    intro vr
    apply nonempty
    intro x hx
    obtain ⟨y,hy⟩ := (into.1.1.1 x).mp hx
    exact vr y (into.2 _ _ hy)
  obtain ⟨e,me⟩ := membershipCode T nonempty
  obtain ⟨d,md⟩ := membershipCode T nr
  obtain ⟨p,gp,_⟩ := Core.Truth.graphExists T false A e A
  obtain ⟨q,gq,_⟩ := Core.Truth.graphExists T false R d R
  refine ⟨into,e,d,p,q,me,md,gp,gq,?_⟩
  intro s hs
  have hsU := liftSeq sub hs
  obtain ⟨t,ht,st,_⟩ := el s hsU
  have htR : finiteSeq E R o t := by
    refine ⟨ht.1,?_⟩
    intro j y val
    have jo := (ht.1.1.1 j).mpr ⟨_,val⟩
    obtain ⟨x,hx⟩ := (hs.1.1.1 j).mp jo
    obtain ⟨z,hz⟩ := (into.1.1.1 x).mp (hs.2 _ _ hx)
    have eq := (ht.1.1.2 j jo).unique val (st _ _ _ hx ((law _ _).mp hz).2)
    exact eq.symm ▸ into.2 _ _ hz
  refine ⟨t,htR,fun j x y h v => st _ _ _ h ((law _ _).mp v).2,?_⟩
  intro c _
  obtain ⟨s',hs',slot,ag⟩ := freshValue T hsU au c
  obtain ⟨t',ht',st',truth⟩ := el s' hs'
  have ag' : Agree D c t t' := by
    intro j hj used y
    obtain ⟨x,vx⟩ := (hs.1.1.1 _).mp j.property
    obtain ⟨z,vz⟩ := (map.1.1.1 _).mp (hsU.2 _ _ vx)
    have u := st _ _ _ vx vz
    have v := st' _ _ _ ((ag j hj used x).mp vx) vz
    exact ⟨fun g => ((ht.1.1.2 _ j.property).unique u g) ▸ v,
      fun g => ((ht'.1.1.2 _ j.property).unique v g) ▸ u⟩
  have left : Side D (Truth.width D c) A p s l s' :=
    ⟨U,e,a,me,ma,gp,gl,sub,hs,hs',slot⟩
  have right : Side D (Truth.width D c) R q t m t' :=
    ⟨B,d,b,md,mb,gq,gm,sub',htR,ht',st' _ _ _ slot image⟩
  obtain ⟨z,ok,lz,rz⟩ := translateBoth T left right c Z
  exact (lz ag _ (Core.Truth.emptySeq T A)).trans
    ((truth z ok).trans (rz ag' _ (Core.Truth.emptySeq T R)).symm)

end PC2D1.FND06.InternalCopyRestriction

namespace PC2D1.FND06.InternalCopyRestriction
open InternalIteration InternalCuts InternalDescentDiagram InternalDescentCopy

theorem restrict : Expected.restrict.{u} := by
  intro V inst e zfc o ho tree rows treeOK diagram I p laws rep instances
    v H T q t D reduction i j P σ io next history
    b k r g β A C U J γ B Y Z O d Q G X M N P' s π active row parentRow nextRow
    targetN targetP supplierMap parentMap l φ F images step supplier parent
    fragN fragP legal omegaP agree common coding W S L K quotient range constants
    intoL intoK names atomic lower evaluation square kr closed δ R u cut val image rest
  have zf : modelsZF e := fun ψ h => zfc ψ (Set.mem_insert_of_mem _ h)
  have ctx : Context I p := ⟨zf,ho,laws,rep⟩
  have graph : Into e u Q R := restrictedGraph step.range.1 intoK.1 image atomic val rest
  have below : setIncl e d Q := ordinalsInLevel zf (S := {x | e x U})
    (fun x y xy yu => step.range.1 _ yu x xy) step.cut.2.2.2
  exact restrictEmbedding ctx square.copy step.range.1 range.1 image
    (fun empty => empty r (below r step.cut.2.1)) graph val

end PC2D1.FND06.InternalCopyRestriction

