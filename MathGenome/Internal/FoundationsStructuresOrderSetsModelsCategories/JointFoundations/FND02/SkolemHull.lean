import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SkolemHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C02_02
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Truth Core.Hull Codes Codes.Grid
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Core.Truth.emptySeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
open private cut noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

namespace Core.Hull
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
  {P : Programs} {a m e f r u s h g v : M} {α : Type}
local notation "N" => Num E o
local notation "Z" => D.ops.zero
local notation "S" => D.ops.succ
local notation "nodeT" t:max x:max y:max => D.ops.mkNode (D.ops.num t) x y
local notation:50 a:51 " ≺ " b:51 => E (Subtype.val a) (Subtype.val b)
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)

omit [Nonempty M] in
theorem liftSeq (i : incl E a m) (p : finiteSeq E a h s) : finiteSeq E m h s :=
  ⟨p.1,fun j y q => i y (p.2 j y q)⟩

omit [Nonempty M] in
theorem readIn {n x : N} (hs : finiteSeq E a o s) (hh : finiteSeq E a n.val h)
    (p : readVar D s h x v) : E v a := by
  obtain ⟨i,⟨_,q⟩|⟨_,q⟩⟩ := p
  · exact hs.2 _ _ q
  · exact hh.2 _ _ q

variable (C : Context D P)
include C

theorem appendSeq {n : N} (hh : finiteSeq E a n.val h) (hv : E v a)
    (q : appended E h n.val v g) : finiteSeq E a (S n).val g := by
  obtain ⟨j,⟨p,t⟩,_⟩ :=
    (((finiteSequences E C.H o C.ho a).2 _ n.property).2 h hh).2.2 v hv _ (C.Lw.next n)
  exact (extSet C.H fun z => (p z).trans (q z).symm : j = g) ▸ t

theorem validOf {n c : N} (hr : Graph D false a f a r) (hh : finiteSeq E a n.val h)
    (p : Holds E r c.val s h) : D.accepts false n c := by
  obtain ⟨_,_,i,hi,q,_⟩ := (readRows C (F := fun _ => True) hr c s h).mp p
  have eq : i = n := Subtype.ext
    ((((finiteSequences E C.H o C.ho a).2 _ n.property).2 h hh).1 _ q.1)
  exact eq ▸ hi

theorem nodeAll {n x y : N} (hr : Graph D false a f a r)
    (hc : D.accepts false n (nodeT 4 x y)) (hs : finiteSeq E a o s)
    (hh : finiteSeq E a n.val h) :
    Holds E r (nodeT 4 x y).val s h ↔
      ∀ v, E v a → ∃ g, appended E h n.val v g ∧ Holds E r x.val s g := by
  rw [holdsStep C hr hc hs hh,nodeBranch C]
  simp [Branch,C.Lw.inject.eq_iff]

theorem necessary (sub : Sub E false a f a m e m) (hr : Graph D false a f a r)
    (hu : Graph D false m e m u) (b : MatrixAgreement D r u a) : Witnesses D a u := by
  intro n x y c hc s h hs hh p
  have k := mt (b n c hc s h hs hh).mp p
  rw [nodeAll C hr hc hs hh] at k
  obtain ⟨v,t⟩ := not_forall.mp k
  obtain ⟨hv,l⟩ := not_imp.mp t
  obtain ⟨g,⟨q,hg⟩,_⟩ :=
    (((finiteSequences E C.H o C.ho a).2 _ n.property).2 h hh).2.2 v hv _ (C.Lw.next n)
  refine ⟨v,hv,g,q,fun z => l ⟨g,q,?_⟩⟩
  exact (b (S n) x (validOf C hu (liftSeq sub.2.2.1 hg) z) s g hs hg).mpr z

def BelowMatrices (D : Machine E o) (a r u s : M) (d : N) :=
  ∀ c : N, depth D c ≺ d → ∀ n : N, ∀ h, finiteSeq E a n.val h →
    (Holds E r c.val s h ↔ Holds E u c.val s h)

def belowForm (P : Programs) (w z a r u s d : α) :=
  Core.ball w ((exist (test P .depth (u2 w) (u2 z) v1 v0 ⊓ mem v0 (u2 d))).imp
    (Core.ball (u1 w) (univ ((mapEntry v1 (u3 a) v0).imp
      ((holds (u3 r) v2 (u3 s) v0).iff (holds (u3 u) v2 (u3 s) v0))))))

theorem belowSpec (b : α → M) (w z a r u s d : α) (i : N)
    (hw : b w = o) (hz : b z = D.ops.zero.val) (hd : b d = i.val) :
    satisfies E (belowForm P w z a r u s d) b ↔
      BelowMatrices D (b a) (b r) (b u) (b s) i := by
  have R := C.R
  unfold Machine.represents at R
  simp only [belowForm,Core.ball,sat_all,sat_imp,sat_iff,sat_inf,sat_ex,memClause,
    satMap C,satHolds,test,show @operation = @call from rfl,call_clause,Option.elim,hw,hz,hd,
    subAll (E := E) (o := o),R,Machine.exec,exists_eq_left,BelowMatrices,depth]

theorem matrixStep (sub : Sub E false a f a m e m) (hr : Graph D false a f a r)
    (hu : Graph D false m e m u) (W : Witnesses D a u)
    (hs : finiteSeq E a o s) {n c : N} (hh : finiteSeq E a n.val h)
    (ih : BelowMatrices D a r u s (depth D c)) :
    Holds E r c.val s h ↔ Holds E u c.val s h := by
  have hs' := liftSeq sub.2.2.1 hs
  have hh' := liftSeq sub.2.2.1 hh
  by_cases hc : D.accepts false n c
  · rw [holdsStep C hr hc hs hh,holdsStep C hu hc hs' hh']
    unfold Truth.Step
    refine exists_congr fun t => exists_congr fun x => exists_congr fun y =>
      and_congr_right fun q => ?_
    subst c
    unfold Branch
    refine or_congr (exists_congr fun v => exists_congr fun w =>
      and_congr_right fun hv => and_congr_right fun hw =>
      or_congr Iff.rfl (and_congr_right' ((sub.2.2.2 v (readIn hs hh hv)).2 w
        (readIn hs hh hw)))) (or_congr (and_congr_right fun ht => ?_)
        (or_congr (and_congr_right fun ht => ?_) (and_congr_right fun ht => ?_)))
    · subst t
      have bad := hc.2.2.resolve_left (by decide)
      change D.compute .usesUnary Z Z (nodeT 2 x y) = Z at bad
      rw [computeNode C] at bad
      simp only [Ops.branch,Machine.Laws.zero_num D.ops,
        Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag C] at bad
      simp [C.Lw.inject.eq_iff] at bad
    · subst t
      rw [(node3 C x y).1] at ih
      have lt (i j : N) : i ≺ S (D.ops.max i j) ∧ j ≺ S (D.ops.max i j) := by
        by_cases v : i ≺ j
        · rw [(C.Lw.maximum i j).1 v]
          exact ⟨((base C).ltS _ _).mpr (.inl v),(base C).self _⟩
        rw [(C.Lw.maximum i j).2 v]
        exact ⟨(base C).self _,((base C).ltS _ _).mpr (leCases C v)⟩
      have p := lt (depth D x) (depth D y)
      exact imp_congr (ih x p.1 n h hh) (ih y p.2 n h hh)
    · subst t
      rw [(node4 C x y).1] at ih
      have b (v g) (hv : E v a) (q : appended E h n.val v g) :=
        ih x ((base C).self _) (S n) g (appendSeq C hh hv q)
      constructor
      · intro p
        apply (nodeAll C hu hc hs' hh').mp
        by_contra k
        obtain ⟨v,hv,g,q,l⟩ := W n x y hc s h hs hh k
        obtain ⟨j,t,z⟩ := p v hv
        have eq : j = g := extSet C.H fun i => (t i).trans (q i).symm
        exact l ((b v g hv q).mp (eq ▸ z))
      · intro p v hv
        obtain ⟨g,q,l⟩ := p v (sub.2.2.1 _ hv)
        exact ⟨g,q,(b v g hv q).mpr l⟩
  exact iff_of_false (mt (validOf C hr hh) hc) (mt (validOf C hu hh') hc)

theorem sufficient (sub : Sub E false a f a m e m) (hr : Graph D false a f a r)
    (hu : Graph D false m e m u) (W : Witnesses D a u) : MatrixAgreement D r u a := by
  intro n c _ s h hs hh
  have ind : ∀ d, BelowMatrices D a r u s d := by
    refine indN (base C) (BelowMatrices D a r u s)
      (belowForm P (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) none)
      ![o,D.ops.zero.val,a,r,u,s] (fun i => belowSpec C _ _ _ _ _ _ _ _ i rfl rfl rfl)
      (fun _ l => (C.Lw.empty _ l).elim) ?_
    intro i ih x l j t ht
    apply matrixStep C sub hr hu W hs ht
    intro y hy
    rcases ((base C).ltS _ _).mp l with k|k
    · exact ih y (transLT C hy k)
    · rw [show depth D x = i from k] at hy
      exact ih y hy
  exact ind (S (depth D c)) c ((base C).self _) n h hh

local notation "guardEq" n:max i:max => nodeT 0 (D.ops.pair (S n) Z) (D.ops.pair Z i)
local notation "wrap" n:max i:max c:max => nodeT 4 (nodeT 3 (guardEq n i) c) Z

theorem guardValid (n i : N) :
    D.accepts false (S n) (guardEq n i) := by
  have z := (C.Lw.maximum (S n) Z).2 (C.Lw.empty _)
  have nz : S n ≠ Z := (base C).nz _
  simp only [Machine.accepts,computeNode C,Ops.branch,Ops.variableStep,C.Lw.fst,C.Lw.snd]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag C]
  simp only [← Machine.Laws.zero_num D.ops]
  simp only [ite_true,(C.Lw.select (S n) Z _ _).2 nz,
    (C.Lw.maximum Z Z).2 (C.Lw.empty _),z]
  exact ⟨trivial,noLoop C.H _,.inr trivial⟩

theorem wrapValid {n c : N} (i : N) (hc : D.accepts false (S n) c) :
    D.accepts false (S n) (nodeT 3 (guardEq n i) c) ∧
    D.accepts false n (wrap n i c) := by
  have g := guardValid C n i
  have lv : D.compute .levels Z Z (guardEq n i) = S n := by
    simp only [computeNode C,Ops.branch,Ops.variableStep,C.Lw.fst]
    simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag C]
    simp only [← Machine.Laws.zero_num D.ops]
    exact (C.Lw.maximum (S n) Z).2 (C.Lw.empty _)
  generalize he : guardEq n i = d at g lv ⊢
  have z := (C.Lw.maximum Z Z).2 (C.Lw.empty _)
  have k := (C.Lw.maximum (S n) (D.compute .levels Z Z c)).2 hc.2.1
  have gu := g.2.2.resolve_left (by decide)
  have cu := hc.2.2.resolve_left (by decide)
  simp only [Machine.accepts,computeNode C,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag C]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [g.1,hc.1,gu,cu,lv,z,k,C.Lw.predSucc,noLoop C.H]

theorem lastRead {n : N} (q : appended E h n.val v g) : graphValue E g n.val v := by
  obtain ⟨k,hk,_⟩ := pairExists E C.H n.val v
  exact ⟨k,(q k).mpr (.inr hk),hk⟩

theorem guardTruth (hr : Graph D false a f a r) {n i : N}
    (hs : finiteSeq E a o s) (hg : finiteSeq E a (S n).val g)
    (sv : graphValue E s i.val v) {w : M} (gw : graphValue E g n.val w) :
    Holds E r (guardEq n i).val s g ↔ w = v := by
  rw [holdsStep C hr (guardValid C n i) hs hg,nodeBranch C]
  simp [Branch,C.Lw.inject.eq_iff]
  have nz : ∀ j : N, S j ≠ Z := (base C).nz
  constructor
  · rintro ⟨x,⟨j,⟨p,t⟩|⟨p,t⟩⟩,⟨k,⟨q,l⟩|⟨q,l⟩⟩⟩
    all_goals
      have b := congrArg D.ops.left p
      have d := congrArg D.ops.left q
      have y := congrArg D.ops.right q
      simp only [C.Lw.fst,C.Lw.snd] at b d y
    all_goals try exact (nz _ b.symm).elim
    all_goals try exact (nz _ d).elim
    have eq : j = n := (base C).inj b
    subst j
    subst k
    exact ((hg.1.1.2 _ ((base C).self n)).unique gw t).trans
      ((hs.1.1.2 _ i.property).unique l sv)
  · rintro rfl
    exact ⟨_,⟨n,.inr ⟨rfl,gw⟩⟩,⟨i,.inl ⟨rfl,sv⟩⟩⟩

theorem wrapTruth (hr : Graph D false a f a r) {n i c : N}
    (hc : D.accepts false (S n) c) (hs : finiteSeq E a o s)
    (hh : finiteSeq E a n.val h) (sv : graphValue E s i.val v)
    (q : appended E h n.val v g) :
    Holds E r (wrap n i c).val s h ↔ Holds E r c.val s g := by
  obtain ⟨hi,hw⟩ := wrapValid C i hc
  rw [nodeAll C hr hw hs hh]
  have step (w j : M) (hw : E w a) (p : appended E h n.val w j) :
      Holds E r (nodeT 3 (guardEq n i) c).val s j ↔ (w = v → Holds E r c.val s j) := by
    have hj := appendSeq C hh hw p
    rw [holdsStep C hr hi hs hj,nodeBranch C]
    simp [Branch,C.Lw.inject.eq_iff,guardTruth C hr hs hj sv (lastRead C p)]
  constructor
  · intro all
    obtain ⟨j,p,t⟩ := all v (hs.2 _ _ sv)
    have eq : j = g := extSet C.H fun z => (p z).trans (q z).symm
    subst j
    exact (step _ _ (hs.2 _ _ sv) q).mp t rfl
  · intro t w hw
    obtain ⟨j,⟨p,_⟩,_⟩ :=
      (((finiteSequences E C.H o C.ho a).2 _ n.property).2 h hh).2.2 w hw _ (C.Lw.next n)
    refine ⟨j,p,(step w j hw p).mpr ?_⟩
    rintro rfl
    have eq : j = g := extSet C.H fun z => (p z).trans (q z).symm
    rwa [eq]

theorem splitLast {n : N} (hg : finiteSeq E a (S n).val g) :
    ∃ h v, finiteSeq E a n.val h ∧ E v a ∧ appended E h n.val v g := by
  obtain ⟨v,hv,uniq⟩ := hg.1.1.2 _ ((base C).self n)
  obtain ⟨h,⟨rh,hh⟩,_⟩ := (((finiteSequences E C.H o C.ho a).2 _ (S n).property).2 g hg).2.1
    _ (fun j hj => (C.Lw.next n j).mpr (.inl hj)) n.property
  refine ⟨h,v,hh,hg.2 _ _ hv,fun z => ⟨fun hz => ?_,?_⟩⟩
  · obtain ⟨j,hj,y,p⟩ := hg.1.2 z hz
    rcases (C.Lw.next n j).mp hj with l|rfl
    · exact .inl ((rh z).mpr ⟨hz,j,l,y,p⟩)
    rw [← uniq y ⟨z,hz,p⟩]
    exact .inr p
  · rintro (t|t)
    · exact ((rh z).mp t).1
    obtain ⟨k,hk,p⟩ := hv
    rwa [(pairExists E C.H _ _).unique t p]

theorem freshValue (hs : finiteSeq E a o s) (hv : E v a) (c : N) :
    ∃ t, finiteSeq E a o t ∧ graphValue E t (width D c).val v ∧ Agree D c s t := by
  let i := width D c
  obtain ⟨q,hq,rs⟩ := restrictTuple C hs i
  obtain ⟨j,⟨p,hj⟩,_⟩ :=
    (((finiteSequences E C.H o C.ho a).2 _ i.property).2 q hq).2.2 v hv _ (C.Lw.next i)
  obtain ⟨t,ht,rt⟩ := padTuple C (fun z => z v hv) _ _ hj
  refine ⟨t,ht,(restrictRead rt ((base C).self i) _).mpr (lastRead C p),?_⟩
  intro k hk _ y
  rw [restrictRead rs hk,restrictRead rt ((base C).ltS k i |>.mpr (.inl hk))]
  constructor
  · rintro ⟨z,hz,b⟩
    exact ⟨z,(p z).mpr (.inl hz),b⟩
  · rintro ⟨z,hz,b⟩
    rcases (p z).mp hz with l|l
    · exact ⟨z,l,b⟩
    have eq := ((pairEquality E C.H _ _ _ _ _ _ b l).mp rfl).1
    exact (noLoop C.H _ (eq ▸ hk : E i.val i.val)).elim

/-- Induction is over the model's omega. Invalid inputs are absent from both tables. -/
theorem stackAgreement (sub : Sub E false a f a m e m)
    (tu : TupleAgreement D P false a f a m e m)
    (hr : Graph D false a f a r) (hu : Graph D false m e m u) :
    MatrixAgreement D r u a := by
  let B := fun n : N => ∀ c : N, ∀ s h, finiteSeq E a o s → finiteSeq E a n.val h →
    (Holds E r c.val s h ↔ Holds E u c.val s h)
  have up := sub.2.2.1
  have ind : ∀ n, B n := by
    refine indN (base C) B (Core.ball (some 0) (univ (univ
      ((mapEntry (u3 (some 0)) (u3 (some 1)) v1).imp
       ((mapEntry (u3 v0) (u3 (some 1)) v0).imp
        ((holds (u3 (some 2)) v2 v1 v0).iff (holds (u3 (some 3)) v2 v1 v0)))))))
      ![o,a,r,u] ?_ ?_ ?_
    · intro i
      simp only [B,Core.ball,sat_all,sat_imp,sat_iff,memClause,satMap C,satHolds,Option.elim]
      exact subAll (E := E) (o := o)
    · intro c s h hs hh
      by_cases hc : D.accepts false Z c
      · have eq : h = D.ops.zero.val := by
          apply extSet C.H
          intro z
          refine iff_of_false (fun k => ?_) (C.Lw.empty z)
          obtain ⟨j,l,_⟩ := hh.1.2 z k
          exact C.Lw.empty _ l
        subst h
        have t := (finiteAgreement C sub).mpr tu c hc s hs
        rwa [trueSpec C sub.1 hr,trueSpec C sub.2.1 hu] at t
      exact iff_of_false (mt (validOf C hr hh) hc) (mt (validOf C hu (liftSeq up hh)) hc)
    · intro n ih c s g hs hg
      by_cases hc : D.accepts false (S n) c
      · obtain ⟨h,v,hh,hv,p⟩ := splitLast C hg
        obtain ⟨t,ht,sv,ag⟩ := freshValue C hs hv c
        have l := compareAt C (F := fun _ => True) (G := fun _ => True) hr hr hs ht ag
          (fun _ _ => ⟨trivial,trivial⟩) g
        have b := compareAt C (F := fun _ => True) (G := fun _ => True) hu hu
          (liftSeq up hs) (liftSeq up ht) ag (fun _ _ => ⟨trivial,trivial⟩) g
        rw [l,b,← wrapTruth C hr hc ht hh sv p,
          ← wrapTruth C hu hc (liftSeq up ht) (liftSeq up hh) sv p]
        exact ih _ _ _ ht hh
      exact iff_of_false (mt (validOf C hr hg) hc) (mt (validOf C hu (liftSeq up hg)) hc)
  exact fun n c _ => ind n c

theorem elementaryIffInclusion :
    Elementary D P a m e ↔
      ∃ f, satisfies E (Truth.inclusion P false 0 1 2 3 4 5) ![a,f,a,m,e,m] := by
  have law (f : M) := elementaryTruth E C.H o C.ho D P C.Lw C.R false a f a m e m
  constructor
  · rintro ⟨f,sub,tu,_⟩
    exact ⟨f,(law f).mpr ⟨sub,tu⟩⟩
  · rintro ⟨f,hf⟩
    obtain ⟨sub,tu⟩ := (law f).mp hf
    exact ⟨f,sub,tu,fun _ _ => stackAgreement C sub tu⟩

theorem criterion (hm : StructureOK E false m e m) (hu : Graph D false m e m u)
    (ha : ¬ voidSet E a) (i : incl E a m) : Elementary D P a m e ↔ Witnesses D a u := by
  constructor
  · rintro ⟨f,sub,tu,_⟩
    obtain ⟨r,hr,_⟩ := graphExists C false a f a
    exact necessary C sub hr hu (stackAgreement C sub tu hr hu)
  intro W
  obtain ⟨p,hp,_⟩ := existsProduct E C.H a a
  obtain ⟨f,hf⟩ := cut C.H p (fun z => E z e) (mem none (some 0)) ![e] (fun _ => memClause ..)
  have sub : Sub E false a f a m e m := by
    refine ⟨⟨ha,fun z hz => (hp z).mp ((hf z).mp hz).1,by simp⟩,hm,i,
      fun x hx => ⟨by simp,fun y hy => ?_⟩⟩
    exact ⟨fun ⟨z,hz,t⟩ => ⟨z,((hf z).mp hz).2,t⟩,
      fun ⟨z,hz,t⟩ => ⟨z,(hf z).mpr ⟨(hp z).mpr ⟨x,hx,y,hy,t⟩,hz⟩,t⟩⟩
  obtain ⟨r,hr,_⟩ := graphExists C false a f a
  have b := sufficient C sub hr hu W
  refine ⟨f,sub,(finiteAgreement C sub).mp ?_,?_⟩
  · intro c hc s hs
    rw [trueSpec C sub.1 hr,trueSpec C hm hu]
    exact b Z c hc s _ hs (Core.Truth.emptySeq C a)
  · intro j k hj hk
    rw [(graphExists C false m e m).unique hk hu]
    exact sufficient C sub hj hu W

end Core.Hull


theorem matrixOfTuple : Specs.JointFoundations.FND02.matrixOfTuple_type.{w} := by
  intro M _ E H o ho D P L R a f m e sub tu r u hr hu
  exact stackAgreement ⟨H,ho,L,R⟩ sub tu hr hu

theorem witnessCriterion : Specs.JointFoundations.FND02.witnessCriterion_type.{w} := by
  intro M _ E H o ho D P L R m e hm u hu a ha i
  exact criterion ⟨H,ho,L,R⟩ hm hu ha i

namespace Core.Hull
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
  {P : Programs} {a m e f r u s h g v : M} {α : Type}
local notation "N" => Num E o
local notation "Z" => D.ops.zero
local notation "S" => D.ops.succ
local notation "nodeT" t:max x:max y:max => D.ops.mkNode (D.ops.num t) x y
local notation:50 a:51 " ≺ " b:51 => E (Subtype.val a) (Subtype.val b)
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
variable {F l q : M} (C : Context D P)
omit [Nonempty M] in
theorem memberOf (p : ¬ voidSet E F) : ∃ a, E a F := by
  by_contra k
  exact p (fun x h => k ⟨x,h⟩)

def DirectedFamily (E : M → M → Prop) (F : M) :=
  ∀ a b, E a F → E b F → ∃ c, E c F ∧ incl E a c ∧ incl E b c

include C
theorem capture (ne : ¬ voidSet E F) (dir : DirectedFamily E F)
    (un : ∀ x, E x l ↔ ∃ a, E a F ∧ E x a) {n : N} (hq : finiteSeq E l n.val q) :
    ∃ a, E a F ∧ finiteSeq E a n.val q := by
  let B := fun i : N => ∃ a, E a F ∧
    ∀ j, E j i.val → ∀ y, graphValue E q j y → E y a
  have ind : ∀ i, B i := by
    refine indN (base C) B (Core.bex (some 0) (Core.ball v1
      (univ ((eval (u3 (some 1)) v1 v0).imp (mem v0 v2))))) ![F,q] ?_ ?_ ?_
    · intro i
      simp only [B,sat_bex,Core.ball,sat_all,sat_imp,memClause,sat_eval,Option.elim]
      rfl
    · obtain ⟨a,ha⟩ := memberOf ne
      exact ⟨a,ha,fun j hj => (C.Lw.empty j hj).elim⟩
    · rintro i ⟨a,ha,t⟩
      by_cases hi : E i.val n.val
      · obtain ⟨v,hv,hv'⟩ := hq.1.1.2 _ hi
        obtain ⟨b,hb,hv''⟩ := (un v).mp (hq.2 _ _ hv)
        obtain ⟨c,hc,ac,bc⟩ := dir _ _ ha hb
        refine ⟨c,hc,fun j hj y hy => ?_⟩
        rcases (C.Lw.next i j).mp hj with h|rfl
        · exact ac _ (t j h y hy)
        · rw [hv' y hy]
          exact bc _ hv''
      refine ⟨a,ha,fun j hj y hy => ?_⟩
      rcases (C.Lw.next i j).mp hj with h|rfl
      · exact t j h y hy
      exact (hi ((hq.1.1.1 _).mpr ⟨_,hy⟩)).elim
  obtain ⟨a,ha,t⟩ := ind n
  exact ⟨a,ha,hq.1,fun j y hy => t j ((hq.1.1.1 j).mpr ⟨y,hy⟩) y hy⟩

theorem localMatrix (hu : Graph D false m e m u) (hs : finiteSeq E m o s)
    {t : M} (ht : finiteSeq E m o t) {x : N}
    (rs : isRestriction E s (width D x).val q) (rt : isRestriction E t (width D x).val q)
    (g : M) : Holds E u x.val s g ↔ Holds E u x.val t g :=
  compareAt C (c := x) (F := fun _ => True) (G := fun _ => True) hu hu hs ht
    (fun _ hi _ y => (restrictRead rs hi y).trans (restrictRead rt hi y).symm)
    (fun _ _ => ⟨trivial,trivial⟩) g

theorem unionWitness (hm : StructureOK E false m e m) (hu : Graph D false m e m u)
    (ne : ¬ voidSet E F) (dir : DirectedFamily E F)
    (un : ∀ x, E x l ↔ ∃ a, E a F ∧ E x a)
    (el : ∀ a, E a F → Elementary D P a m e) : Elementary D P l m e := by
  have sub (a) (ha : E a F) : ¬ voidSet E a ∧ incl E a m := by
    obtain ⟨_,b,_⟩ := el a ha
    exact ⟨b.1.1,b.2.2.1⟩
  have li : incl E l m := by
    intro x hx
    obtain ⟨a,ha,t⟩ := (un x).mp hx
    exact (sub a ha).2 _ t
  obtain ⟨a,ha⟩ := memberOf ne
  obtain ⟨b,hb⟩ := memberOf (sub a ha).1
  apply (criterion C hm hu (fun k => k b ((un b).mpr ⟨a,ha,hb⟩)) li).mpr
  intro n x y c hc s h hs hh fail
  obtain ⟨q,hq,rs⟩ := restrictTuple C hs (width D x)
  obtain ⟨j,hj,tj⟩ := capture C ne dir un hq
  obtain ⟨k,hk,tk⟩ := capture C ne dir un hh
  obtain ⟨d,hd,jd,kd⟩ := dir _ _ hj hk
  obtain ⟨nd,di⟩ := sub d hd
  obtain ⟨t,ht,rt⟩ := padTuple C nd _ _ (liftSeq jd tj)
  have loc := localMatrix C hu (liftSeq li hs) (liftSeq di ht) rs rt
  have bad : ¬ Holds E u c.val t h := by
    intro p
    apply fail
    apply (nodeAll C hu hc (liftSeq li hs) (liftSeq li hh)).mpr
    intro v hv
    obtain ⟨g,hg,w⟩ := (nodeAll C hu hc (liftSeq di ht) (liftSeq li hh)).mp p v hv
    exact ⟨g,hg,(loc g).mpr w⟩
  obtain ⟨v,hv,g,hg,w⟩ := (criterion C hm hu nd di).mp (el d hd)
    n x y hc t h ht (liftSeq kd tk) bad
  exact ⟨v,(un v).mpr ⟨d,hd,hv⟩,g,hg,mt (loc g).mp w⟩
end Core.Hull

theorem elementaryUnion : Specs.JointFoundations.FND02.elementaryUnion_type.{w} := by
  intro M _ E H o ho D P L R m e hm F ne el dir l un
  have C : Context D P := ⟨H,ho,L,R⟩
  obtain ⟨u,hu,_⟩ := graphExists C false m e m
  exact unionWitness C hm hu ne dir un el

namespace Core.Hull
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
  {P : Programs} {a m e f r u s h g v : M} {α : Type}
local notation "N" => Num E o
local notation "Z" => D.ops.zero
local notation "S" => D.ops.succ
local notation "nodeT" t:max x:max y:max => D.ops.mkNode (D.ops.num t) x y
local notation:50 a:51 " ≺ " b:51 => E (Subtype.val a) (Subtype.val b)
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "u4" x:max => some (some (some (some (x))))
local notation "u5" x:max => some (some (some (some (some (x)))))
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
variable {k i j b d p t : M}
open private JointFoundations.FND02.Enumeration.fromChoice
  JointFoundations.FND02.Enumeration.selector from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
open private restrOn noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

structure Bound (E : M → M → Prop) (o k : M) : Prop where
  H : modelsZF E
  ho : leastInductive E o
  ac : satisfies E choiceAx default
  hk : isInitial E k
  le : incl E o k

def Small (E : M → M → Prop) (k : M) (R : M → Prop) :=
  ∃ a, injectsInto E a k ∧ ∀ x, R x → E x a

variable (B : Bound E o k)
include B

theorem smallEx (m : M) (hi : injectsInto E i k) (R : M → M → Prop)
    {n} (p : Form (Option (Option (Fin n)))) (v : Fin n → M)
    (sp : ∀ j x, instanceRel E p v j x ↔ R j x)
    (sm : ∀ j, E j i → Small E k (R j)) :
    Small E k (fun x => E x m ∧ ∃ j, E j i ∧ R j x) := by
  let F := fun j a => ∀ x, E x a ↔ E x m ∧ R j x
  let φ : Form (Option (Option (Fin (n+1)))) :=
    univ ((mem v0 v1).iff (mem v0 (u3 0) ⊓
      applyReplacement p v2 v0 (fun l => u3 l.succ)))
  let w := Fin.cons (α := fun _ : Fin (n+1) => M) m v
  have spec (j a) : instanceRel E φ w j a ↔ F j a := by
    simp only [instanceRel,φ,sat_all,sat_iff,sat_inf,memClause,sat_apply,Option.elim]
    exact forall_congr' fun x => iff_congr Iff.rfl (and_congr_right' (sp j x))
  have fn (j) (_ : E j i) : ∃! a, instanceRel E φ w j a := by
    obtain ⟨a,ha⟩ := cut B.H m (R j)
      (applyReplacement p (some 0) none (fun l => some l.succ)) (Fin.cons (α := fun _ : Fin (n+1) => M) j v)
      (fun x => (sat_apply ..).trans (sp j x))
    exact ⟨a,(spec j a).mpr ha,fun b hb => extSet B.H fun x =>
      ((spec j b).mp hb x).trans (ha x).symm⟩
  obtain ⟨f,⟨hf,val⟩,_⟩ := exactGraph E B.H φ w i fn
  have size (j a) (h : graphValue E f j a) : injectsInto E a k := by
    obtain ⟨hj,t⟩ := (val j a).mp h
    obtain ⟨b,hb,l⟩ := sm j hj
    exact injectionTrans B.H (inclusionInjection B.H fun x hx =>
      l x ((((spec j a).mp t) x).mp hx).2) hb
  obtain ⟨u,hu,hk⟩ := boundedUnion E B.H B.ac k o B.hk B.ho B.le i f hf hi size
  refine ⟨u,hk,?_⟩
  rintro x ⟨hx,j,hj,t⟩
  obtain ⟨a,ha⟩ := (hf.1.1 j).mp hj
  exact (hu x).mpr ⟨j,a,ha,(((spec j a).mp ((val j a).mp ha).2) x).mpr ⟨hx,t⟩⟩

omit B
variable {q c x y : M} (C : Context D P)

def Request (E : M → M → Prop) (o m u q h y v : M) :=
  ∃ x, E x o ∧ nextSet E x y ∧ ∃ n, E n o ∧ finiteSeq E m n h ∧
    ∃ s, finiteSeq E m o s ∧ incl E q s ∧
      ∃ g, appended E h n v g ∧ ¬ Holds E u x s g

def requestF (o m u q h y v : α) :=
  Core.bex o (successor v0 (u1 y) ⊓ Core.bex (u1 o)
    (mapEntry v0 (u2 m) (u2 h) ⊓ exist
      (mapEntry (u3 o) (u3 m) v0 ⊓ (Core.subset (u3 q) v0 ⊓ exist
        (appendForm (u4 h) v2 (u4 v) v0 ⊓ (holds (u4 u) v3 v1 v0).not)))))

def Pick (E : M → M → Prop) (o m u c a q h y v : M) :=
  (voidSet E y ∧ E v a) ∨
  ∃ t, (∀ w, E w t ↔ E w m ∧ Request E o m u q h y w) ∧
    (∃ w, E w t) ∧ graphValue E c t v

def pickF (o m u c a q h y v : α) :=
  (Core.empty y ⊓ mem v a) ⊔ exist
    (univ ((mem v0 v1).iff (mem v0 (u2 m) ⊓
      requestF (u2 o) (u2 m) (u2 u) (u2 q) (u2 h) (u2 y) v0)) ⊓
      (exist (mem v0 v1) ⊓ eval (u1 c) v0 (u1 v)))

def Tuple (E : M → M → Prop) (o a q : M) := ∃ n, E n o ∧ finiteSeq E a n q
def tupleF (o a q : α) := Core.bex o (mapEntry v0 (u1 a) (u1 q))

def Values (E : M → M → Prop) (o m u c a q h v : M) :=
  ∃ y, E y o ∧ Pick E o m u c a q h y v
def valuesF (o m u c a q h v : α) :=
  Core.bex o (pickF (u1 o) (u1 m) (u1 u) (u1 c) (u1 a) (u1 q) (u1 h) v0 (u1 v))

def Output (E : M → M → Prop) (o m u c a q v : M) :=
  ∃ h, Tuple E o a h ∧ Values E o m u c a q h v
def outputF (o m u c a q v : α) :=
  exist (tupleF (u1 o) (u1 a) v0 ⊓
    valuesF (u1 o) (u1 m) (u1 u) (u1 c) (u1 a) (u1 q) v0 (u1 v))

def Expand (E : M → M → Prop) (o m u c a b : M) :=
  ∀ v, E v b ↔ E v m ∧ ∃ q, Tuple E o a q ∧ Output E o m u c a q v
def expandF (o m u c a b : α) :=
  univ ((mem v0 (u1 b)).iff (mem v0 (u1 m) ⊓ exist
    (tupleF (u2 o) (u2 a) v0 ⊓ outputF (u2 o) (u2 m) (u2 u) (u2 c) (u2 a) v0 v1)))

include C
theorem requestSpec (b : α → M) (w m u q h y v : α) :
    satisfies E (requestF w m u q h y v) b ↔ Request E (b w) (b m) (b u) (b q) (b h) (b y) (b v) := by
  simp only [requestF,sat_bex,sat_inf,Compiler.sat_succ,satMap C,sat_ex,Core.subset,Core.ball,
    sat_all,sat_imp,memClause,appendForm,sat_iff,sat_or,sat_pair,sat_not,satHolds,Option.elim,
    Request,incl,appended]
theorem pickSpec (b : α → M) (w m u c a q h y v : α) :
    satisfies E (pickF w m u c a q h y v) b ↔
      Pick E (b w) (b m) (b u) (b c) (b a) (b q) (b h) (b y) (b v) := by
  simp only [pickF,sat_or,sat_inf,sat_empty,memClause,sat_ex,sat_all,sat_iff,requestSpec C,
    sat_eval,Option.elim,Pick]
theorem tupleLaw (b : α → M) (w a q : α) :
    satisfies E (tupleF w a q) b ↔ Tuple E (b w) (b a) (b q) := by
  simp only [tupleF,sat_bex,satMap C,Option.elim,Tuple]
theorem valuesSpec (b : α → M) (w m u c a q h v : α) :
    satisfies E (valuesF w m u c a q h v) b ↔
      Values E (b w) (b m) (b u) (b c) (b a) (b q) (b h) (b v) := by
  simp only [valuesF,sat_bex,pickSpec C,Option.elim,Values]
theorem outputSpec (b : α → M) (w m u c a q v : α) :
    satisfies E (outputF w m u c a q v) b ↔
      Output E (b w) (b m) (b u) (b c) (b a) (b q) (b v) := by
  simp only [outputF,sat_ex,sat_inf,tupleLaw C,valuesSpec C,Option.elim,Output]
theorem expandSpec (b : α → M) (w m u c a d : α) :
    satisfies E (expandF w m u c a d) b ↔
      Expand E (b w) (b m) (b u) (b c) (b a) (b d) := by
  simp only [expandF,sat_all,sat_iff,memClause,sat_inf,sat_ex,tupleLaw C,outputSpec C,
    Option.elim,Expand]

open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison

include B
theorem pickSmall (sel : JointFoundations.FND02.Enumeration.selector E m c)
    (ha : injectsInto E a k) (q h y : M) :
    Small E k (Pick E o m u c a q h y) := by
  obtain ⟨t,ht⟩ := cut C.H m (Request E o m u q h y)
    (requestF (u1 0) (u1 1) (u1 2) (u1 3) (u1 4) (u1 5) v0)
    ![o,m,u,q,h,y] (fun _ => requestSpec C ..)
  have aux (v) (hv : Pick E o m u c a q h y v) :
      (voidSet E y ∧ E v a) ∨ ((∃ w, E w t) ∧ graphValue E c t v) := by
    rcases hv with l|⟨d,hd,b⟩
    · exact .inl l
    have eq : d = t := extSet C.H fun w => (hd w).trans (ht w).symm
    exact .inr (eq ▸ b)
  by_cases ne : ∃ w, E w t
  · obtain ⟨w,hw⟩ := ne
    obtain ⟨_,x,_,hx,_⟩ := (ht w).mp hw
    have ny : ¬ voidSet E y := fun p => p x ((hx x).mpr (.inr rfl))
    obtain ⟨⟨v,_,uniq⟩,_⟩ := sel t (fun z hz => ((ht z).mp hz).1) ⟨_,hw⟩
    obtain ⟨d,hd⟩ := two C.H v v
    have eq (z) (hz : E z d) : z = v := ((hd z).mp hz).elim id id
    refine ⟨d,?_,fun z hz => (hd z).mpr (.inl
      (uniq z ((aux z hz).resolve_left (fun p => ny p.1)).2))⟩
    exact (buildInjection C.H d k (fun _ z => z = D.ops.zero.val)
      (Core.eq v0 (u2 0)) ![D.ops.zero.val] (fun _ _ => sat_eq ..)
      (fun _ _ => ⟨_,rfl,fun _ h => h⟩) (fun _ _ _ h => h.symm ▸ B.le _ D.ops.zero.property)
      (fun x y _ hx hy _ _ => (eq x hx).trans (eq y hy).symm)).1
  exact ⟨a,ha,fun v hv => ((aux v hv).resolve_right (fun p => ne p.1)).2⟩

theorem expandSmall (sel : JointFoundations.FND02.Enumeration.selector E m c)
    (ha : injectsInto E a k) (ex : Expand E o m u c a b) : injectsInto E b k := by
  obtain ⟨t,ht,it,_⟩ := (finitePowers E B.H B.ac k o B.hk B.ho B.le a ha).2
  have first (q h) := smallEx B m (inclusionInjection B.H B.le)
    (Pick E o m u c a q h)
    (pickF (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) v1 v0)
    ![o,m,u,c,a,q,h] (fun _ _ => pickSpec C ..) (fun y _ => pickSmall B C sel ha q h y)
  have second (q) := smallEx B m it (fun h v => E v m ∧ Values E o m u c a q h v)
    (mem v0 (u2 1) ⊓ valuesF (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) v1 v0)
    ![o,m,u,c,a,q] (fun _ _ => (sat_inf ..).trans
      (and_congr (memClause ..) (valuesSpec C ..))) (fun h _ => first q h)
  have third := smallEx B m it (fun q v => E v m ∧ Output E o m u c a q v)
    (mem v0 (u2 1) ⊓ outputF (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) v1 v0)
    ![o,m,u,c,a] (fun _ _ => (sat_inf ..).trans
      (and_congr (memClause ..) (outputSpec C ..))) (by
        intro q _
        obtain ⟨d,id',hd⟩ := second q
        refine ⟨d,id',?_⟩
        rintro v ⟨hv,h,th,g⟩
        exact hd v ⟨hv,h,(ht h).mpr th,hv,g⟩)
  obtain ⟨d,id',hd⟩ := third
  refine injectionTrans C.H (inclusionInjection C.H ?_) id'
  intro v hv
  obtain ⟨l,q,tq,z⟩ := (ex v).mp hv
  exact hd v ⟨l,q,(ht q).mpr tq,l,z⟩

omit B

theorem expandExists (o' m u c a : M) : ∃! b, Expand E o' m u c a b := by
  obtain ⟨b,hb⟩ := cut C.H m (fun v => ∃ q, Tuple E o' a q ∧ Output E o' m u c a q v)
    (exist (tupleF (u2 0) (u2 4) v0 ⊓
      outputF (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) v0 v1)) ![o',m,u,c,a] (by
      intro v
      simp only [sat_ex,sat_inf,tupleLaw C,outputSpec C,Option.elim]
      rfl)
  exact ⟨b,hb,fun d hd => extSet C.H fun v => (hd v).trans (hb v).symm⟩

def rule : Form (Option (Option (Fin 4))) :=
  Core.bex (u2 0) (Core.bex (u3 0)
    (successor v1 v0 ⊓ functionGraph v3 v0 ⊓
      exist (eval v4 v2 v0 ⊓ expandF (u5 0) (u5 1) (u5 2) (u5 3) v0 v3)))

omit C in
theorem graphLaw (b : α → M) (x y : α) :
    satisfies E (functionGraph x y) b ↔ graphOn E (b x) (b y) :=
  (graphFormulas E b x y x).2.2.1

theorem ruleSpec {n : N} (hr : graphOn E r (S n).val) (hx : graphValue E r n.val a) :
    instanceRel E rule ![o,m,u,c] r b ↔ Expand E o m u c a b := by
  simp only [instanceRel,rule,sat_bex,sat_inf,Compiler.sat_succ,graphLaw,sat_ex,
    sat_eval,expandSpec C,Option.elim,Matrix.cons_val_zero]
  constructor
  · rintro ⟨i,hi,j,hj,⟨ij,hj'⟩,t,ht,ex⟩
    have e : (⟨j,hj⟩ : N) = S n := Subtype.ext (extSet C.H fun x =>
      (hj'.1.1 x).trans (hr.1.1 x).symm)
    have eq : (⟨i,hi⟩ : N) = n := (base C).inj
      (((nextSpec C ⟨i,hi⟩ ⟨j,hj⟩).mp ij).symm.trans e)
    have it : i = n.val := congrArg Subtype.val eq
    subst i
    rwa [← (hr.1.2 _ ((base C).self n)).unique ht hx]
  exact fun ex => ⟨_,n.property,_,(S n).property,⟨C.Lw.next n,hr⟩,a,hx,ex⟩

structure Iterates (D : Machine E o) (m u c p f : M) : Prop where
  onGraph : graphOn E f o
  start : graphValue E f D.ops.zero.val p
  succ : ∀ n : Num E o, ∀ a b, graphValue E f n.val a → graphValue E f (D.ops.succ n).val b →
    Expand E o m u c a b

theorem iteration (m u c p : M) : ∃ f, Iterates D m u c p f := by
  have total : ∀ j, E j o → ¬ voidSet E j → ∀ r, graphOn E r j →
      ∃! b, instanceRel E rule ![o,m,u,c] r b := by
    intro j hj ne r hr
    obtain ⟨i,hi,hij⟩ := ((omegaOrder E C.H o C.ho).2 _ hj).2.2.1.resolve_left ne
    let n : N := ⟨i,hi⟩
    have eq : j = (S n).val := congrArg Subtype.val ((nextSpec C n ⟨j,hj⟩).mp hij)
    subst j
    obtain ⟨a,ha⟩ := (hr.1.1 _).mp ((base C).self n)
    obtain ⟨b,hb,un⟩ := expandExists C o m u c a
    exact ⟨b,(ruleSpec C hr ha).mpr hb,fun d hd => un d ((ruleSpec C hr ha).mp hd)⟩
  obtain ⟨f,hf⟩ := (omegaRecursion E C.H o C.ho rule ![o,m,u,c] p total).2.1.exists
  refine ⟨f,hf.1,?_,?_⟩
  · obtain ⟨a,ha,_,_,k⟩ := hf.2 _ D.ops.zero.property
    rwa [← (k.resolve_right (fun h => h.1 C.Lw.empty)).2]
  intro n a b ha hb
  obtain ⟨z,hz,r,hr,k⟩ := hf.2 _ (S n).property
  have eq := (hf.1.1.2 _ (S n).property).unique hz hb
  subst z
  have hx : graphValue E r n.val a := by
    obtain ⟨t,ht,g⟩ := ha
    exact ⟨t,(hr t).mpr ⟨ht,_,(base C).self n,_,g⟩,g⟩
  exact (ruleSpec C (restrOn C.H hf.1 ((omegaOrder E C.H o C.ho).1 _ (S n).property) hr) hx).mp
    (k.resolve_left (fun t => t.1 _ ((base C).self n))).2

def injectionF (a k : α) :=
  exist (functionGraph v0 (u1 a) ⊓
    (univ (univ ((eval v2 v1 v0).imp (mem v0 (u3 k)))) ⊓
     univ (univ (univ ((eval v3 v2 v0).imp ((eval v3 v1 v0).imp (Core.eq v2 v1)))))))

omit C in
theorem injectionSpec (b : α → M) (a k : α) :
    satisfies E (injectionF a k) b ↔ injectsInto E (b a) (b k) := by
  simp only [injectionF,sat_ex,sat_inf,graphLaw,sat_all,sat_imp,sat_eval,memClause,
    sat_eq,Option.elim,injectsInto]

def Stage (E : M → M → Prop) (m k f i : M) :=
  ∀ a, graphValue E f i a → incl E a m ∧ injectsInto E a k ∧
    ∀ j, E j i → ∀ b, graphValue E f j b → incl E b a

def stageF (m k f i : α) :=
  univ ((eval (u1 f) (u1 i) v0).imp (Core.subset v0 (u1 m) ⊓
    (injectionF v0 (u1 k) ⊓ Core.ball (u1 i) (univ
      ((eval (u3 f) v1 v0).imp (Core.subset v0 v2))))))

omit C in
theorem stageSpec (b : α → M) (m k f i : α) :
    satisfies E (stageF m k f i) b ↔ Stage E (b m) (b k) (b f) (b i) := by
  simp only [stageF,sat_all,sat_imp,sat_eval,sat_inf,injectionSpec,Core.subset,Core.ball,
    memClause,Option.elim,Stage,incl]

theorem emptyTuple (a : M) : Tuple E o a D.ops.zero.val :=
  ⟨_,D.ops.zero.property,Core.Truth.emptySeq C a⟩

theorem extensive (ex : Expand E o m u c a b) (am : incl E a m) : incl E a b := by
  intro v hv
  exact (ex v).mpr ⟨am v hv,_,emptyTuple C a,_,emptyTuple C a,_,D.ops.zero.property,
    .inl ⟨C.Lw.empty,hv⟩⟩

include B in
theorem stages (sel : JointFoundations.FND02.Enumeration.selector E m c)
    (hp : injectsInto E p k) (pm : incl E p m) (it : Iterates D m u c p f) :
    ∀ i : N, Stage E m k f i.val := by
  refine indN (base C) (fun i => Stage E m k f i.val)
    (stageF (some 0) (some 1) (some 2) none) ![m,k,f] (fun _ => stageSpec ..) ?_ ?_
  · intro a ha
    rw [(it.onGraph.1.2 _ D.ops.zero.property).unique ha it.start]
    exact ⟨pm,hp,fun j hj => (C.Lw.empty j hj).elim⟩
  intro i ih b hb
  obtain ⟨a,ha⟩ := (it.onGraph.1.1 _).mp i.property
  obtain ⟨am,ia,t⟩ := ih a ha
  have ex := it.succ i a b ha hb
  have ab := extensive C ex am
  refine ⟨fun v hv => ((ex v).mp hv).1,expandSmall B C sel ia ex,?_⟩
  intro j hj d hd
  rcases (C.Lw.next i j).mp hj with l|rfl
  · exact fun v hv => ab v (t j l d hd v hv)
  rw [(it.onGraph.1.2 _ i.property).unique hd ha]
  exact ab

theorem chooseRequest (sel : JointFoundations.FND02.Enumeration.selector E m c)
    (ex : Expand E o m u c a b) (tq : Tuple E o a q) (th : Tuple E o a h)
    (hy : E y o) (hv : E v m) (req : Request E o m u q h y v) :
    ∃ z, E z b ∧ Request E o m u q h y z := by
  obtain ⟨t,ht⟩ := cut C.H m (Request E o m u q h y)
    (requestF (u1 0) (u1 1) (u1 2) (u1 3) (u1 4) (u1 5) v0)
    ![o,m,u,q,h,y] (fun _ => requestSpec C ..)
  have ne : ∃ z, E z t := ⟨v,(ht v).mpr ⟨hv,req⟩⟩
  obtain ⟨⟨z,hz,_⟩,mem⟩ := sel t (fun w hw => ((ht w).mp hw).1) ne
  obtain ⟨zm,rq⟩ := (ht z).mp (mem z hz)
  exact ⟨z,(ex z).mpr ⟨zm,q,tq,h,th,y,hy,.inr ⟨t,ht,ne,hz⟩⟩,rq⟩

theorem inhabitedStep (sel : JointFoundations.FND02.Enumeration.selector E m c)
    (ex : Expand E o m u c a b) (hm : ¬ voidSet E m) (hu : Graph D false m e m u) :
    ¬ voidSet E b := by
  obtain ⟨v,hv⟩ := memberOf hm
  obtain ⟨s,hs,_⟩ := padTuple C hm Z _ (Core.Truth.emptySeq C m)
  obtain ⟨g,⟨q,_⟩,_⟩ :=
    (((finiteSequences E C.H o C.ho m).2 _ D.ops.zero.property).2 _ (Core.Truth.emptySeq C m)).2.2
      v hv _ (C.Lw.next Z)
  obtain ⟨z,hz,_⟩ := chooseRequest C sel ex (emptyTuple C a) (emptyTuple C a) (S Z).property hv
    ⟨_,D.ops.zero.property,C.Lw.next Z,_,D.ops.zero.property,Core.Truth.emptySeq C m,
      s,hs,fun x h => (C.Lw.empty x h).elim,g,q,botFalse C hu _ _⟩
  exact fun p => p z hz

theorem realizeRequest (hu : Graph D false m e m u) {n x : N}
    (hs : finiteSeq E m o s) (hh : finiteSeq E m n.val h)
    (hq : finiteSeq E m (width D x).val q) (rs : isRestriction E s (width D x).val q)
    (req : Request E o m u q h (S x).val v) :
    ∃ g, appended E h n.val v g ∧ ¬ Holds E u x.val s g := by
  obtain ⟨y,hy,yn,j,_,jh,t,ht,qt,g,hg,fail⟩ := req
  have eq : (⟨y,hy⟩ : N) = x :=
    (base C).inj ((nextSpec C ⟨y,hy⟩ (S x)).mp yn).symm
  have yx : y = x.val := congrArg Subtype.val eq
  have jn : j = n.val := (((finiteSequences E C.H o C.ho m).2 _ n.property).2 h hh).1 _ jh.1
  subst y j
  refine ⟨g,hg,mt (compareAt C (c := x) (F := fun _ => True) (G := fun _ => True)
    hu hu hs ht ?_ (fun _ _ => ⟨trivial,trivial⟩) g).mp fail⟩
  intro i hi _ w
  rw [restrictRead rs hi]
  have up (d) : graphValue E q i.val d → graphValue E t i.val d :=
    fun ⟨z,hz,hp⟩ => ⟨z,qt _ hz,hp⟩
  refine ⟨up w,fun hw => ?_⟩
  obtain ⟨d,hd⟩ := (hq.1.1.1 _).mp hi
  rwa [(ht.1.1.2 _ i.property).unique hw (up d hd)]

variable {F l : M}

theorem closedUnion (hu : Graph D false m e m u)
    (sel : JointFoundations.FND02.Enumeration.selector E m c)
    (ne : ¬ voidSet E F) (dir : DirectedFamily E F)
    (un : ∀ x, E x l ↔ ∃ a, E a F ∧ E x a) (lm : incl E l m)
    (step : ∀ a, E a F → ∃ b, E b F ∧ Expand E o m u c a b) :
    Witnesses D l u := by
  intro n x y code hc s h hs hh fail
  have hs' := liftSeq lm hs
  have hh' := liftSeq lm hh
  have k := mt (nodeAll C hu hc hs' hh').mpr fail
  obtain ⟨v,t⟩ := not_forall.mp k
  obtain ⟨hv,w⟩ := not_imp.mp t
  obtain ⟨g,⟨hg,_⟩,_⟩ :=
    (((finiteSequences E C.H o C.ho m).2 _ n.property).2 h hh').2.2 v hv _ (C.Lw.next n)
  obtain ⟨q,hq,rs⟩ := restrictTuple C hs (width D x)
  obtain ⟨i,hi,qi⟩ := capture C ne dir un hq
  obtain ⟨j,hj,hj'⟩ := capture C ne dir un hh
  obtain ⟨a,ha,ia,ja⟩ := dir i j hi hj
  obtain ⟨b,hb,ex⟩ := step _ ha
  obtain ⟨z,hz,req⟩ := chooseRequest C sel ex
    ⟨_,(width D x).property,liftSeq ia qi⟩ ⟨_,n.property,liftSeq ja hj'⟩ (S x).property hv
    ⟨_,x.property,C.Lw.next x,_,n.property,hh',s,hs',fun i hi => ((rs i).mp hi).1,
      g,hg,fun p => w ⟨g,hg,p⟩⟩
  exact ⟨z,(un z).mpr ⟨b,hb,hz⟩,realizeRequest C hu hs' hh' (liftSeq lm hq) rs req⟩

include B in
theorem constructHull (hm : StructureOK E false m e m) (pm : incl E p m)
    (hp : injectsInto E p k) :
    ∃ l, incl E p l ∧ injectsInto E l k ∧ Elementary D P l m e := by
  obtain ⟨u,hu,_⟩ := graphExists C false m e m
  obtain ⟨c,sel⟩ := JointFoundations.FND02.Enumeration.fromChoice C.H m B.ac
  obtain ⟨f,it⟩ := iteration C m u c p
  have st := stages B C sel hp pm it
  have atStage (i a) (hi : graphValue E f i a) :=
    st ⟨i,(it.onGraph.1.1 i).mpr ⟨a,hi⟩⟩ a hi
  obtain ⟨l,hl,il⟩ := boundedUnion E C.H B.ac k o B.hk C.ho B.le o f it.onGraph
    (inclusionInjection C.H B.le) (fun i a hi => (atStage i a hi).2.1)
  obtain ⟨F,hF,_⟩ := existsRange E C.H f
  have un (x) : E x l ↔ ∃ a, E a F ∧ E x a := by
    rw [hl]
    exact ⟨fun ⟨i,a,h,hx⟩ => ⟨a,(hF a).mpr ⟨i,h⟩,hx⟩,by
      rintro ⟨a,ha,hx⟩
      obtain ⟨i,h⟩ := (hF a).mp ha
      exact ⟨i,a,h,hx⟩⟩
  have lm : incl E l m := by
    intro x hx
    obtain ⟨i,a,h,t⟩ := (hl x).mp hx
    exact (atStage i a h).1 x t
  have dir : DirectedFamily E F := by
    intro a b ha hb
    obtain ⟨i,hi⟩ := (hF a).mp ha
    obtain ⟨j,hj⟩ := (hF b).mp hb
    have io := (it.onGraph.1.1 i).mpr ⟨a,hi⟩
    have jo := (it.onGraph.1.1 j).mpr ⟨b,hj⟩
    rcases ((omegaOrder E C.H o C.ho).2 _ jo).2.2.2.1 _ io with ij|rfl|ji
    · exact ⟨b,hb,(atStage j b hj).2.2 i ij a hi,fun _ => id⟩
    · have eq := (it.onGraph.1.2 _ io).unique hi hj
      subst b
      exact ⟨a,ha,fun _ => id,fun _ => id⟩
    exact ⟨a,ha,fun _ => id,(atStage i a hi).2.2 j ji b hj⟩
  have step (a) (ha : E a F) : ∃ b, E b F ∧ Expand E o m u c a b := by
    obtain ⟨i,hi⟩ := (hF a).mp ha
    let n : N := ⟨i,(it.onGraph.1.1 i).mpr ⟨a,hi⟩⟩
    obtain ⟨b,hb⟩ := (it.onGraph.1.1 _).mp (S n).property
    exact ⟨b,(hF b).mpr ⟨_,hb⟩,it.succ n a b hi hb⟩
  have pf := (hF p).mpr ⟨_,it.start⟩
  obtain ⟨b,hb,ex⟩ := step p pf
  obtain ⟨z,hz⟩ := memberOf (inhabitedStep C sel ex hm.1 hu)
  have ne : ¬ voidSet E l := fun t => t z ((un z).mpr ⟨b,hb,hz⟩)
  exact ⟨l,fun x hx => (un x).mpr ⟨p,pf,hx⟩,il,(criterion C hm hu ne lm).mpr
    (closedUnion C hu sel (fun t => t p pf) dir un lm step)⟩

end Core.Hull

theorem skolemHull : Specs.JointFoundations.FND02.skolemHull_type.{w} := by
  intro M _ E H ac o ho D P L R m e hm k hk le p pm hp
  exact constructHull (o := o) ⟨H,ho,ac,hk,le⟩ ⟨H,ho,L,R⟩ hm pm hp

end JointFoundations.FND02
