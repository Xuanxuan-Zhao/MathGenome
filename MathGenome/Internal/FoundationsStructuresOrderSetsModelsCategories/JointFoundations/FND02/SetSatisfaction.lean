import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SetSatisfaction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SatisfactionFormula
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.FormulaCodes
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02

theorem externalTruth : Specs.JointFoundations.FND02.externalTruth_type.{w} := by
  intro K M _ _
  obtain ⟨h,u⟩ := FND03.satisfactionUnique K ℕ M
  exact ⟨⟨_,h,u⟩,fun _ p s t b => FND03.formulaLocal p s t b,
    fun _ p q r s b => (FND03.derivedClauses s b p q r).2⟩

namespace Core.Truth
open Omega Codes Codes.Grid
open private seqIff voidEq nextEq noLoop cut restrOn restrOfSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
  {P : Programs} {α : Type}
local notation "N" => Num E o
local notation "Z" => D.ops.zero
local notation "S" => D.ops.succ
local notation "A" => D.ops
local notation:50 a:51 " ≺ " b:51 => E (Subtype.val a) (Subtype.val b)
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))
local notation "u5" x:max => some (some (some (some (some (x)))))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))

structure Context (D : Machine E o) (P : Programs) : Prop where
  H : modelsZF E
  ho : leastInductive E o
  Lw : D.Laws
  R : D.represents P

variable (C : Context D P)
def base : Base E o := ⟨C.H,C.ho,Z,S,C.Lw.empty,C.Lw.next⟩

theorem sat_iff (v : α → M) (p q : Form α) :
    satisfies E (p.iff q) v ↔ (satisfies E p v ↔ satisfies E q v) := by
  let _ := interpret E
  exact Formula.realize_iff

theorem satKey (v : α → M) (c s h k : α) :
    satisfies E (key c s h k) v ↔ Key E (v c) (v s) (v h) (v k) := by
  simp only [key,sat_ex,sat_inf,sat_pair,Option.elim,Key]

theorem satHolds (v : α → M) (r c s h : α) :
    satisfies E (holds r c s h) v ↔ Holds E (v r) (v c) (v s) (v h) := by
  simp only [holds,sat_bex,satKey,Option.elim,Holds]

include C
theorem satMap (v : α → M) (n m s : α) :
    satisfies E (mapEntry n m s) v ↔ finiteSeq E (v m) (v n) (v s) :=
  (graphFormulas E v n m s).2.2.2.2.2.2.2.2.trans (seqIff C.H _ _ _).symm

theorem numSpec (v : α → M) (i : ℕ) (x : α) :
    satisfies E (numeral i x) v ↔ v x = (D.ops.num i).val := by
  induction i generalizing α with
  | zero =>
    rw [numeral,sat_empty]
    exact ⟨fun h => voidEq C.H h C.Lw.empty,fun h => h.symm ▸ C.Lw.empty⟩
  | succ i ih =>
    simp only [numeral,sat_ex,sat_inf,ih,Compiler.sat_succ,Option.elim,exists_eq_left]
    exact ⟨fun h => nextEq C.H h (C.Lw.next _),fun h => h.symm ▸ C.Lw.next _⟩

omit C [Nonempty M] in
theorem subEx {F : M → Prop} : (∃ x, E x o ∧ F x) ↔ ∃ x : N, F x.val :=
  ⟨fun ⟨x,h,p⟩ => ⟨⟨x,h⟩,p⟩,fun ⟨x,p⟩ => ⟨x.val,x.property,p⟩⟩

theorem nextSpec (i j : N) : nextSet E i.val j.val ↔ j = S i :=
  ⟨fun h => Subtype.ext (nextEq C.H h (C.Lw.next i)),by rintro rfl; exact C.Lw.next i⟩

theorem lookupSpec (v : α → M) (d z s h x a : α) (i : N)
    (hd : v d = o) (hz : v z = D.ops.zero.val) (hx : v x = i.val) :
    satisfies E (lookupVar P d z s h x a) v ↔ readVar D (v s) (v h) i (v a) := by
  have R := C.R
  unfold Machine.represents at R
  simp only [lookupVar,sat_bex,sat_or,sat_inf,paired,show @operation = @call from rfl,
    call_clause,sat_eval,Compiler.sat_succ,Option.elim,hd,hz,hx,subEx (E := E) (o := o),R,Machine.exec,
    nextSpec C,Subtype.val_inj,and_assoc,exists_eq_left,readVar]
  simp only [eq_comm]

theorem branchSpec (v : α → M) (d z m e a r n s h t x y : α) (j k i l : N)
    (hd : v d = o) (hz : v z = D.ops.zero.val) (hn : v n = j.val)
    (ht : v t = k.val) (hx : v x = i.val) (hy : v y = l.val) :
    satisfies E (branchForm P d z m e a r n s h t x y) v ↔
    Branch D (v m) (v e) (v a) (v r) j (v s) (v h) k i l := by
  have lu {β : Type} (w : β → M) (d' z' s' h' x' a' : β)
      (hd' : w d' = o) (hz' : w z' = D.ops.zero.val) (hx' : w x' = i.val) :=
    lookupSpec C w d' z' s' h' x' a' i hd' hz' hx'
  have lv {β : Type} (w : β → M) (d' z' s' h' x' a' : β)
      (hd' : w d' = o) (hz' : w z' = D.ops.zero.val) (hx' : w x' = l.val) :=
    lookupSpec C w d' z' s' h' x' a' l hd' hz' hx'
  simp (disch := simp only [Option.elim,hd,hz,hx,hy]) only [branchForm,binaryAtom,
    universalRow,appendForm,Core.ball,sat_all,sat_iff,sat_ex,sat_or,sat_inf,sat_imp,sat_bex,
    sat_eq,sat_pair,sat_eval,satHolds,memClause,numSpec C,lu,lv,Option.elim,hn,ht,hx,hy,
    Subtype.val_inj,and_assoc,or_assoc,Branch,appended]

theorem stepSpec (v : α → M) (d z m e a r n c s h : α) (j i : N)
    (hd : v d = o) (hz : v z = D.ops.zero.val) (hn : v n = j.val) (hc : v c = i.val) :
    satisfies E (stepForm P d z m e a r n c s h) v ↔
      Step D (v m) (v e) (v a) (v r) j i (v s) (v h) := by
  have R := C.R
  unfold Machine.represents at R
  simp only [stepForm,sat_bex,sat_inf,paired,show @operation = @call from rfl,call_clause,
    Compiler.sat_succ,Option.elim,hd,hc,subEx (E := E) (o := o),R,Machine.exec,nextSpec C,Subtype.val_inj]
  refine Iff.trans (b := ∃ p : N, i = S p ∧ ∃ t u : N, p = D.ops.pair t u ∧
    ∃ x y : N, u = D.ops.pair x y ∧ Branch D (v m) (v e) (v a) (v r) j (v s) (v h) t x y) ?_ ?_
  · exact exists_congr fun p => and_congr_right' (exists_congr fun t => exists_congr fun u =>
      and_congr_right' (exists_congr fun x => exists_congr fun y => and_congr_right'
        (branchSpec C _ _ _ _ _ _ _ _ _ _ _ _ _ j t x y hd hz hn rfl rfl rfl)))
  · constructor
    · rintro ⟨p,rfl,t,u,rfl,x,y,rfl,hb⟩
      exact ⟨t,x,y,rfl,hb⟩
    · rintro ⟨t,x,y,rfl,hb⟩
      exact ⟨_,rfl,t,_,rfl,x,y,rfl,hb⟩

def below (D : Machine E o) (d c : N) := ¬ d ≺ depth D c
def Table (D : Machine E o) (b : Bool) (m e a : M) (d : N) (r : M) :=
  ∀ k, E k r ↔ Rows D b m e a (below D d) r k

theorem depthSpec (v : α → M) (d z c y : α) (i : N)
    (hd : v d = o) (hz : v z = D.ops.zero.val) (hc : v c = i.val) :
    satisfies E (test P .depth d z c y) v ↔ v y = (depth D i).val := by
  exact (call_clause (P := P) _ (.test .depth) d z z c y).trans
    (by rw [hd,hz,hc]; exact C.R _ Z Z i _)

theorem rowSpec (b : Bool) (v : α → M) (w z m e a d r k : α) (l : N)
    (hw : v w = o) (hz : v z = D.ops.zero.val) (hd : v d = l.val) :
    satisfies E (row P b w z m e a d r k) v ↔
      Rows D b (v m) (v e) (v a) (below D l) (v r) (v k) := by
  have R := C.R
  unfold Machine.represents at R
  simp only [row,sat_bex,sat_inf,sat_ex,satKey,satMap C,Option.elim,hw,subEx (E := E) (o := o),and_assoc,Rows]
  refine exists_congr fun n => exists_congr fun c => and_congr
    (accepts_clause C.R b _ _ _ _ _ n c hw hz rfl rfl) (and_congr ?_ ?_)
  · simp only [inDepth,test,show @operation = @call from rfl,sat_ex,sat_inf,call_clause,
      sat_not,memClause,Option.elim,hw,hz,hd,R,Machine.exec,exists_eq_left,below,depth]
  · refine exists_congr fun s => exists_congr fun h => and_congr_right' (and_congr_right'
      (and_congr_right' (stepSpec C _ _ _ _ _ _ _ _ _ _ _ n c ?_ ?_ ?_ ?_)))
    all_goals first | exact hw | exact hz | rfl

theorem tableSpec (b : Bool) (v : α → M) (w z m e a d r : α) (l : N)
    (hw : v w = o) (hz : v z = D.ops.zero.val) (hd : v d = l.val) :
    satisfies E (table P b w z m e a d r) v ↔ Table D b (v m) (v e) (v a) l (v r) := by
  simp only [table,exactSet,sat_all,sat_iff,memClause,Option.elim,Table]
  exact forall_congr' fun k => iff_congr Iff.rfl (rowSpec C b _ _ _ _ _ _ _ _ _ l hw hz hd)

variable {b : Bool} {m e a r r' s h k : M} {n c d : Num E o}

theorem keyInj {c' s' h' x : M} (p : Key E x s h k) (q : Key E c' s' h' k) :
    x = c' ∧ s = s' ∧ h = h' := by
  obtain ⟨u,hu,pu⟩ := p
  obtain ⟨v,hv,pv⟩ := q
  obtain ⟨hx,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ pu pv).mp rfl
  exact ⟨hx,(pairEquality E C.H _ _ _ _ _ _ hu hv).mp rfl⟩

theorem makeKey (x s h : M) : ∃ k, Key E x s h k := by
  obtain ⟨u,hu⟩ := (pairExists E C.H s h).exists
  obtain ⟨k,hk⟩ := (pairExists E C.H x u).exists
  exact ⟨k,u,hu,hk⟩

theorem boundedRows (m : M) : ∃ B, ∀ {b e a cut r k}, Rows D b m e a cut r k → E k B := by
  obtain ⟨f,hf,_⟩ := existsMaps E C.H o m
  obtain ⟨g,hg,_⟩ := (finiteSequences E C.H o C.ho m).1
  obtain ⟨u,hu,_⟩ := existsProduct E C.H f g
  obtain ⟨B,hB,_⟩ := existsProduct E C.H o u
  refine ⟨B,?_⟩
  rintro b e a cut r k ⟨n,c,_,_,s,h,⟨p,hp,hk⟩,hs,hh,_⟩
  exact (hB k).mpr ⟨_,c.property,p,(hu p).mpr ⟨s,(hf s).mpr ((seqIff C.H _ _ _).mp hs),
    h,(hg h).mpr ⟨_,n.property,hh⟩,hp⟩,hk⟩

theorem oneStep (b : Bool) (m e a : M) (d : N) (r : M) :
    ∃ u, ∀ k, E k u ↔ Rows D b m e a (below D d) r k := by
  obtain ⟨B,hB⟩ := boundedRows C m
  obtain ⟨u,hu⟩ := cut C.H B (Rows D b m e a (below D d) r)
    (row P b (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) none)
    ![o,D.ops.zero.val,m,e,a,d.val,r] (fun k => rowSpec C b _ _ _ _ _ _ _ _ _ d rfl rfl rfl)
  exact ⟨u,fun k => (hu k).trans (and_iff_right_of_imp fun h => hB h)⟩

-- Comparing only names that occur and lie below the width gives both
-- free-variable locality and the finite-tuple result in one induction.
def Agree (D : Machine E o) (c : N) (s t : M) :=
  ∀ i : N, i ≺ width D c → D.compute .occurs i D.ops.zero c ≠ D.ops.zero →
    ∀ v, graphValue E s i.val v ↔ graphValue E t i.val v

theorem transLT {x y z : N} (u : x ≺ y) (v : y ≺ z) : x ≺ z :=
  ((omegaOrder E C.H o C.ho).2 _ z.property).1 _ v _ u

theorem leCases {x y : N} (u : ¬ y ≺ x) : x ≺ y ∨ x = y :=
  ((base C).cmp x y).elim Or.inl fun h => .inr (h.resolve_right u)

theorem maxMono (x y : N) :
    (∀ i : N, i ≺ x → i ≺ D.ops.max x y) ∧ (∀ i : N, i ≺ y → i ≺ D.ops.max x y) := by
  by_cases u : x ≺ y
  · rw [(C.Lw.maximum _ _).1 u]
    exact ⟨fun _ v => transLT C v u,fun _ => id⟩
  rw [(C.Lw.maximum _ _).2 u]
  rcases leCases C u with h|rfl
  · exact ⟨fun _ => id,fun _ v => transLT C v h⟩
  exact ⟨fun _ => id,fun _ => id⟩

theorem maxZero {x y : N} (h : D.ops.max x y = Z) : x = Z ∧ y = Z := by
  have aux (i : N) (g : ∀ j : N, j ≺ i → j ≺ D.ops.max x y) : i = Z := by
    rcases (base C).casesN i with e|⟨j,rfl⟩
    · exact e
    rw [h] at g
    exact (C.Lw.empty _ (g _ ((base C).self j))).elim
  exact ⟨aux x (maxMono C x y).1,aux y (maxMono C x y).2⟩

theorem computeNode (m : Test) (i t x y : N) :
    D.compute m i Z (D.ops.mkNode t x y) =
    D.ops.branch m i Z t x y (D.compute m i Z x) (D.compute m i Z y) := by
  rw [C.Lw.recursion,Ops.step,(C.Lw.select (D.ops.mkNode t x y) Z _ _).2 ((base C).nz _)]
  simp only [Ops.tag,Ops.xArg,Ops.yArg,Ops.mkNode,C.Lw.predSucc,C.Lw.fst,C.Lw.snd]

theorem selTag (i j : ℕ) (x y : N) : D.ops.sel (D.ops.num i) (D.ops.num j) x y =
    if i = j then x else y := by
  split
  · exact (C.Lw.select _ _ _ _).1 (congrArg _ ‹_›)
  · exact (C.Lw.select _ _ _ _).2 (mt C.Lw.inject.eq_iff.mp ‹_›)

local notation "nodeT" t:max x:max y:max => D.ops.mkNode (D.ops.num t) x y
local notation "occ" i:max c:max => D.compute Test.occurs i Z c
local notation "vo" i:max x:max => D.ops.variableStep Test.occurs i Z x
local notation "vw" x:max => D.ops.variableStep Test.width Z Z x

theorem node0 (x y : N) :
    depth D (nodeT 0 x y) = Z ∧
    width D (nodeT 0 x y) = D.ops.max (vw x) (vw y) ∧
    ∀ i : N, occ i (nodeT 0 x y) = D.ops.max (vo i x) (vo i y) := by
  simp only [depth,width,computeNode C,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,
    Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag C]
  simp

theorem node1 (x y : N) :
    depth D (nodeT 1 x y) = Z ∧
    width D (nodeT 1 x y) = D.ops.max (vw x) (vw y) ∧
    ∀ i : N, occ i (nodeT 1 x y) = D.ops.max (vo i x) (vo i y) := by
  simp only [depth,width,computeNode C,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,
    Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag C]
  simp

theorem node2 (x y : N) :
    depth D (nodeT 2 x y) = Z ∧
    width D (nodeT 2 x y) = vw x ∧
    ∀ i : N, occ i (nodeT 2 x y) = vo i x := by
  simp only [depth,width,computeNode C,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,
    Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag C]
  simp

theorem node3 (x y : N) :
    depth D (nodeT 3 x y) = S (D.ops.max (depth D x) (depth D y)) ∧
    width D (nodeT 3 x y) = D.ops.max (width D x) (width D y) ∧
    ∀ i : N, occ i (nodeT 3 x y) = D.ops.max (occ i x) (occ i y) := by
  simp only [depth,width,computeNode C,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,
    Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag C]
  simp

theorem node4 (x y : N) :
    depth D (nodeT 4 x y) = S (depth D x) ∧
    width D (nodeT 4 x y) = width D x ∧
    ∀ i : N, occ i (nodeT 4 x y) = occ i x := by
  simp only [depth,width,computeNode C,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,
    Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag C]
  simp

variable {t : M}
theorem readTransfer {x : N} (g : ∀ i : N, i ≺ vw x → vo i x ≠ Z →
    ∀ v, graphValue E s i.val v ↔ graphValue E t i.val v) {v : M} :
    readVar D s h x v → readVar D t h x v := by
  rintro ⟨i,⟨rfl,hv⟩|u⟩
  · have w : vw (D.ops.pair Z i) = S i := by
      simp only [Ops.variableStep,C.Lw.fst,C.Lw.snd,(C.Lw.select Z Z _ _).1 rfl]
    have u : vo i (D.ops.pair Z i) = S Z := by
      simp only [Ops.variableStep,C.Lw.fst,C.Lw.snd,(C.Lw.select Z Z _ _).1 rfl,
        (C.Lw.select i i _ _).1 rfl]
    exact ⟨i,.inl ⟨rfl,(g i (w.symm ▸ (base C).self i) (u.symm ▸ (base C).nz Z) v).mp hv⟩⟩
  · exact ⟨i,.inr u⟩

def SameBelow (D : Machine E o) (d : N) (r r' s t : M) :=
  ∀ c : N, depth D c ≺ d → Agree D c s t → ∀ h, Holds E r c.val s h ↔ Holds E r' c.val t h

theorem transfer (g : Agree D c s t) (ih : SameBelow D (depth D c) r r' s t) :
    Step D m e a r n c s h → Step D m e a r' n c t h := by
  rintro ⟨l,x,y,rfl,p⟩
  refine ⟨l,x,y,rfl,?_⟩
  rcases p with ⟨v,w,hv,hw,f⟩|⟨rfl,v,u,hv⟩|⟨rfl,f⟩|⟨rfl,f⟩
  · have aux (q : width D (D.ops.mkNode l x y) = D.ops.max (vw x) (vw y) ∧
        ∀ i : N, occ i (D.ops.mkNode l x y) = D.ops.max (vo i x) (vo i y)) :
        readVar D t h x v ∧ readVar D t h y w := by
      unfold Agree at g
      simp only [q.1,q.2] at g
      exact ⟨readTransfer C (fun i u v' => g i ((maxMono C _ _).1 i u)
        (fun e' => v' (maxZero C e').1)) hv,
        readTransfer C (fun i u v' => g i ((maxMono C _ _).2 i u)
        (fun e' => v' (maxZero C e').2)) hw⟩
    have q := aux (by rcases f with ⟨rfl,_⟩|⟨rfl,_⟩
                      · exact (node0 C x y).2
                      · exact (node1 C x y).2)
    exact .inl ⟨v,w,q.1,q.2,f⟩
  · unfold Agree at g
    simp only [(node2 C x y).2.1,(node2 C x y).2.2] at g
    exact .inr (.inl ⟨rfl,v,u,readTransfer C g hv⟩)
  · obtain ⟨hd,hw,hu⟩ := node3 C x y
    unfold Agree at g
    simp only [hw,hu] at g
    rw [hd] at ih
    have lt (i j : N) : i ≺ S (D.ops.max i j) ∧ j ≺ S (D.ops.max i j) := by
      by_cases v : i ≺ j
      · rw [(C.Lw.maximum i j).1 v]
        exact ⟨(base C).ltS _ _ |>.mpr (.inl v),(base C).self _⟩
      rw [(C.Lw.maximum i j).2 v]
      exact ⟨(base C).self _,((base C).ltS _ _).mpr (leCases C v)⟩
    have u := lt (depth D x) (depth D y)
    have hx := ih x u.1 (fun i j k => g i ((maxMono C _ _).1 i j)
      (fun e' => k (maxZero C e').1)) h
    have hy := ih y u.2 (fun i j k => g i ((maxMono C _ _).2 i j)
      (fun e' => k (maxZero C e').2)) h
    exact .inr (.inr (.inl ⟨rfl,fun p => hy.mp (f (hx.mpr p))⟩))
  · obtain ⟨hd,hw,hu⟩ := node4 C x y
    unfold Agree at g
    simp only [hw,hu] at g
    rw [hd] at ih
    refine .inr (.inr (.inr ⟨rfl,fun v u => ?_⟩))
    obtain ⟨l,hl,p⟩ := f v u
    exact ⟨l,hl,(ih x ((base C).self _) g l).mp p⟩

omit C [Nonempty M] in
theorem flipAgree (g : Agree D c s t) : Agree D c t s :=
  fun i u v w => (g i u v w).symm

omit C [Nonempty M] in
theorem reflAgree (D : Machine E o) (c : N) (s : M) : Agree D c s s :=
  fun _ _ _ _ => Iff.rfl

omit C [Nonempty M] in
theorem flipSame (g : SameBelow D d r r' s t) : SameBelow D d r' r t s :=
  fun i u v w => (g i u (flipAgree v) w).symm

theorem stepCongr (g : Agree D c s t) (ih : SameBelow D (depth D c) r r' s t) :
    Step D m e a r n c s h ↔ Step D m e a r' n c t h :=
  ⟨transfer C g ih,transfer C (flipAgree g) (flipSame ih)⟩

variable {F G : Num E o → Prop} {u : M}
def ExactRows (D : Machine E o) (b : Bool) (m e a : M) (F : N → Prop) (r u : M) :=
  ∀ k, E k r ↔ Rows D b m e a F u k

theorem readRows (hr : ExactRows D b m e a F r u) (c : N) (s h : M) :
    Holds E r c.val s h ↔ F c ∧ finiteSeq E m o s ∧
      ∃ n : N, D.accepts b n c ∧ finiteSeq E m n.val h ∧ Step D m e a u n c s h := by
  constructor
  · rintro ⟨k,hk,p⟩
    obtain ⟨n,x,hx,f,y,z,q,hs,hh,hp⟩ := (hr k).mp hk
    obtain ⟨e1,rfl,rfl⟩ := keyInj C p q
    obtain rfl := Subtype.ext e1
    exact ⟨f,hs,n,hx,hh,hp⟩
  · rintro ⟨f,hs,n,hx,hh,hp⟩
    obtain ⟨k,hk⟩ := makeKey C c.val s h
    exact ⟨k,(hr k).mpr ⟨n,c,hx,f,s,h,hk,hs,hh,hp⟩,hk⟩

theorem small {x y z : N} (h : x ≺ y) (g : ¬ z ≺ y) : x ≺ z := by
  rcases leCases C g with v|rfl
  · exact transLT C h v
  exact h

theorem extendTable {d : N} (hr : Table D b m e a d r)
    (hu : ExactRows D b m e a (below D (S d)) u r) : Table D b m e a (S d) u := by
  have eq (c : N) (hc : below D d c) (s h : M) : Holds E r c.val s h ↔ Holds E u c.val s h := by
    rw [readRows C (show ExactRows D b m e a (below D d) r r from hr),readRows C hu,
      and_iff_right hc,and_iff_right (show below D (S d) c from fun f =>
        hc (transLT C ((base C).self d) f))]
  intro k
  rw [hu]
  unfold Rows
  refine exists_congr fun n => exists_congr fun c => and_congr_right' (and_congr_right fun hc =>
    exists_congr fun s => exists_congr fun h => and_congr_right' (and_congr_right'
      (and_congr_right' (stepCongr C (reflAgree D c s) ?_))))
  intro x hx _ h'
  have l := small C hx hc
  refine eq x ?_ s h'
  intro f
  rcases ((base C).ltS _ _).mp l with v|v
  · exact (base C).asymm f v
  · rw [show depth D x = d from v] at f
    exact noLoop C.H _ f

-- The successor table uses a single Separation with the preceding table
-- as parameter. Agreement below the new depth makes this a fixed point.
theorem tables (b : Bool) (m e a : M) (d : N) : ∃ r, Table D b m e a d r := by
  refine indN (base C) (fun i => ∃ r, Table D b m e a i r)
    (exist (table P b (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) v1 v0))
    ![o,D.ops.zero.val,m,e,a] ?_ ?_ ?_ d
  · intro i
    rw [sat_ex]
    exact exists_congr fun r => tableSpec C b _ _ _ _ _ _ _ _ i rfl rfl rfl
  · obtain ⟨r,hr⟩ := oneStep C b m e a Z o
    refine ⟨r,fun k => (hr k).trans ?_⟩
    unfold Rows
    refine exists_congr fun n => exists_congr fun c => and_congr_right' (and_congr_right fun hc =>
      exists_congr fun s => exists_congr fun h => and_congr_right' (and_congr_right'
        (and_congr_right' (stepCongr C (reflAgree D c s) ?_))))
    exact fun x hx => (C.Lw.empty _ (small C hx hc)).elim
  · intro i hi
    obtain ⟨r,hr⟩ := hi
    obtain ⟨u,hu⟩ := oneStep C b m e a (S i) r
    exact ⟨u,extendTable C hr hu⟩

def sameForm (P : Programs) (w z r u s t d : α) :=
  Core.ball w ((exist (test P .depth (u2 w) (u2 z) v1 v0 ⊓ mem v0 (u2 d))).imp
    ((Core.ball (u1 w) ((exist (test P .width (u3 w) (u3 z) v2 v0 ⊓ mem v1 v0)).imp
      ((operation P (.test .occurs) (u2 w) v0 (u2 z) v1 (u2 z)).not.imp
        (univ ((eval (u3 s) v1 v0).iff (eval (u3 t) v1 v0)))))).imp
      (univ ((holds (u2 r) v1 (u2 s) v0).iff (holds (u2 u) v1 (u2 t) v0)))))

omit C [Nonempty M] in
theorem subAll {F : M → Prop} : (∀ x, E x o → F x) ↔ ∀ x : N, F x.val :=
  ⟨fun f x => f x.val x.property,fun f x h => f ⟨x,h⟩⟩

theorem sameSpec (v : α → M) (w z r u s t d : α) (i : N)
    (hw : v w = o) (hz : v z = D.ops.zero.val) (hd : v d = i.val) :
    satisfies E (sameForm P w z r u s t d) v ↔ SameBelow D i (v r) (v u) (v s) (v t) := by
  have R := C.R
  unfold Machine.represents at R
  simp only [sameForm,Core.ball,sat_all,sat_imp,sat_iff,sat_inf,sat_ex,sat_not,memClause,
    sat_eval,satHolds,test,show @operation = @call from rfl,call_clause,Option.elim,hw,hz,hd,
    subAll (E := E) (o := o),R,Machine.exec,exists_eq_left,Subtype.val_inj,
    SameBelow,Agree,depth,width]
  simp only [Ne,eq_comm]

-- Induct inside the model with the two tables and assignments fixed.
-- This does not require external well-foundedness of the model.
theorem compareRows (hr : ExactRows D b m e a F r r) (hu : ExactRows D b m e a G u u)
    (hs : finiteSeq E m o s) (ht : finiteSeq E m o t) (d : N)
    (all : ∀ x, depth D x ≺ d → F x ∧ G x) : SameBelow D d r u s t := by
  have ind : ∀ i : N, (¬ d ≺ i) → SameBelow D i r u s t := by
    refine indN (base C) (fun i => (¬ d ≺ i) → SameBelow D i r u s t)
      ((mem (some 0) v0).not.imp (sameForm P (some 1) (some 2) (some 3)
        (some 4) (some 5) (some 6) v0)) ![d.val,o,D.ops.zero.val,r,u,s,t] ?_ ?_ ?_
    · intro i
      rw [sat_imp,sat_not]
      exact imp_congr Iff.rfl (sameSpec C _ _ _ _ _ _ _ _ i rfl rfl rfl)
    · exact fun _ x hx => (C.Lw.empty _ hx).elim
    · intro i ih l x hx g h
      have z := all x (small C hx l)
      rw [readRows C hr,readRows C hu,and_iff_right z.1,and_iff_right z.2,
        and_iff_right hs,and_iff_right ht]
      have k := ih (fun p => l (transLT C p ((base C).self i)))
      refine exists_congr fun j => and_congr_right' (and_congr_right' (stepCongr C g ?_))
      intro y hy
      rcases ((base C).ltS _ _).mp hx with a'|a'
      · exact k y (transLT C hy a')
      · rw [show depth D x = i from a'] at hy
        exact k y hy
  exact ind d (noLoop C.H _)

theorem downward {x y : N} (h : x ≺ S y) : ¬ y ≺ x := by
  intro k
  rcases ((base C).ltS _ _).mp h with l|l
  · exact (base C).asymm k l
  · rw [show x = y from l] at k
    exact noLoop C.H _ k

theorem compareAt {c : N} (hr : ExactRows D b m e a F r r) (hu : ExactRows D b m e a G u u)
    (hs : finiteSeq E m o s) (ht : finiteSeq E m o t) (g : Agree D c s t)
    (all : ∀ x, below D (depth D c) x → F x ∧ G x) (h : M) :
    Holds E r c.val s h ↔ Holds E u c.val t h :=
  compareRows C hr hu hs ht (S (depth D c)) (fun x l => all x (downward C l))
    c ((base C).self _) g h

def UnionTables (D : Machine E o) (b : Bool) (m e a r : M) :=
  ∀ k, E k r ↔ ∃ d : N, ∃ u, Table D b m e a d u ∧ E k u

-- A single bounded Separation collects the entries of all depth tables.
theorem unionExists (b : Bool) (m e a : M) : ∃ r, UnionTables D b m e a r := by
  obtain ⟨B,hB⟩ := boundedRows C m
  obtain ⟨r,hr⟩ := cut C.H B (fun k => ∃ d : N, ∃ u, Table D b m e a d u ∧ E k u)
    (bex (some 0) (exist (table P b (u3 0) (u3 1) (u3 2) (u3 3) (u3 4) v1 v0 ⊓ mem v2 v0)))
    ![o,D.ops.zero.val,m,e,a] (by
      intro k
      refine (sat_bex ..).trans ?_
      refine (subEx (E := E) (o := o)).trans ?_
      refine exists_congr fun d => ?_
      rw [sat_ex]
      refine exists_congr fun u => (sat_inf ..).trans (and_congr ?_ Iff.rfl)
      exact tableSpec C b _ _ _ _ _ _ _ _ d rfl rfl rfl)
  refine ⟨r,fun k => (hr k).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨d,u,h,hk⟩
  exact hB ((h k).mp hk)

theorem belowTrans {d : N} (h : below D d c) {x : N} (l : below D (depth D c) x) :
    below D d x := fun k => h (small C k l)

theorem unionSame {c d : N} (hr : UnionTables D b m e a r) (hu : Table D b m e a d u)
    (hs : finiteSeq E m o s) (hc : below D d c) (h : M) :
    Holds E r c.val s h ↔ Holds E u c.val s h := by
  constructor
  · rintro ⟨k,hk,p⟩
    obtain ⟨i,v,hv,q⟩ := (hr k).mp hk
    have w : Holds E v c.val s h := ⟨k,q,p⟩
    have l := ((readRows C (show ExactRows D b m e a (below D i) v v from hv) c s h).mp w).1
    exact (compareAt C (F := below D i) (G := below D d) hv hu hs hs (reflAgree D c s)
      (fun _ j => ⟨belowTrans C l j,belowTrans C hc j⟩) h).mp w
  · rintro ⟨k,hk,p⟩
    exact ⟨k,(hr k).mpr ⟨d,u,hu,hk⟩,p⟩

theorem unionIsGraph (hr : UnionTables D b m e a r) : Graph D b m e a r := by
  have same {i : N} {v : M} (hv : Table D b m e a i v) {x : N} (hx : below D i x)
      {s : M} (hs : finiteSeq E m o s) : SameBelow D (depth D x) r v s s :=
    fun _ h _ => unionSame C hr hv hs (belowTrans C hx ((base C).asymm h))
  intro k
  rw [hr]
  constructor
  · rintro ⟨i,v,hv,j⟩
    obtain ⟨n,x,q,l,s,h,p,hs,hh,w⟩ := (hv k).mp j
    exact ⟨n,x,q,trivial,s,h,p,hs,hh,(stepCongr C (reflAgree D x s) (same hv l hs)).mpr w⟩
  · rintro ⟨n,x,q,_,s,h,p,hs,hh,w⟩
    obtain ⟨v,hv⟩ := tables C b m e a (depth D x)
    have l : below D (depth D x) x := noLoop C.H _
    exact ⟨_,v,hv,(hv k).mpr ⟨n,x,q,l,s,h,p,hs,hh,
      (stepCongr C (reflAgree D x s) (same hv l hs)).mp w⟩⟩

theorem graphExists (b : Bool) (m e a : M) : ∃! r, Graph D b m e a r := by
  obtain ⟨r,h⟩ := unionExists C b m e a
  have hr := unionIsGraph C h
  refine ⟨r,hr,fun u hu => extSet C.H fun k => (hu k).trans (Iff.trans ?_ (hr k).symm)⟩
  unfold Rows
  refine exists_congr fun n => exists_congr fun x => and_congr_right' (and_congr_right'
    (exists_congr fun s => exists_congr fun h => and_congr_right' (and_congr_right fun hs =>
    and_congr_right' (stepCongr C (reflAgree D x s) ?_))))
  exact compareRows C (F := fun _ => True) (G := fun _ => True) hu hr hs hs _
    (fun _ _ => ⟨trivial,trivial⟩)

omit C in
theorem structSpec (b : Bool) (v : α → M) (m e a : α) :
    satisfies E (structureForm b m e a) v ↔ StructureOK E b (v m) (v e) (v a) := by
  cases b <;> simp [structureForm,sat_inf,sat_not,sat_empty,Core.ball,Core.subset,
    productEntry,sat_all,sat_imp,sat_bex,sat_pair,memClause,sat_eq,Option.elim,
    StructureOK,incl,and_assoc]

theorem omegaSpec (v : α → M) (w : α) : satisfies E (omegaForm w) v ↔ v w = o := by
  have h : satisfies E (omegaForm w) v ↔ leastInductive E (v w) := by
    simp only [omegaForm,inductiveForm,Core.ball,Core.subset,sat_all,sat_imp,sat_inf,
      sat_bex,sat_empty,Compiler.sat_succ,memClause,Option.elim,leastInductive,inductiveSet,incl]
  exact h.trans ⟨fun l => extSet C.H fun x => ⟨l.2 _ C.ho.1 x,C.ho.2 _ l.1 x⟩,
    fun e => e.symm ▸ C.ho⟩

theorem withOmega (v : α → M) (p : Form (Option (Option α))) :
    satisfies E (exist (omegaForm v0 ⊓ bex v0 (empty v0 ⊓ p))) v ↔
    satisfies E p (fun i => i.elim D.ops.zero.val (fun j => j.elim o v)) := by
  have h : ∀ x, voidSet E x ↔ x = D.ops.zero.val :=
    fun x => ⟨fun u => voidEq C.H u C.Lw.empty,fun e => e.symm ▸ C.Lw.empty⟩
  simp only [sat_ex,sat_inf,sat_bex,omegaSpec C,sat_empty,Option.elim,h,exists_eq_left]
  exact ⟨fun ⟨_,_,rfl,p⟩ => p,fun g => ⟨_,D.ops.zero.property,rfl,g⟩⟩

theorem atSpec (b : Bool) (v : α → M) (w z m e a c s : α)
    (hw : v w = o) (hz : v z = D.ops.zero.val)
    (hr : Graph D b (v m) (v e) (v a) r) :
    satisfies E (atOmega P b w z m e a c s) v ↔ Holds E r (v c) (v s) D.ops.zero.val := by
  by_cases f : E (v c) o
  · let x : N := ⟨v c,f⟩
    have val : satisfies E (validAt P b w z z c) v ↔ D.accepts b Z x :=
      accepts_clause C.R b v w z z c Z x hw hz hz rfl
    have dep : ∀ i : N, satisfies E (test P .depth (u1 w) (u1 z) (u1 c) v0)
        (fun j => j.elim i.val v) ↔ i = depth D x :=
      fun i => (depthSpec C (fun j : Option α => j.elim i.val v) (some w) (some z) (some c) none x hw hz rfl).trans Subtype.val_inj
    have last : ∀ (i : N) (u : M), satisfies E
        (table P b (u2 w) (u2 z) (u2 m) (u2 e) (u2 a) v1 v0 ⊓ holds v0 (u2 c) (u2 s) (u2 z))
        (fun j => j.elim u (fun k => k.elim i.val v)) ↔
        Table D b (v m) (v e) (v a) i u ∧ Holds E u (v c) (v s) D.ops.zero.val := by
      intro i u
      rw [sat_inf,satHolds]
      exact and_congr (tableSpec C b _ _ _ _ _ _ _ _ i hw hz rfl) (by simp only [Option.elim,hz])
    have ev : satisfies E (atOmega P b w z m e a c s) v ↔
        D.accepts b Z x ∧ finiteSeq E (v m) o (v s) ∧
          ∃ u, Table D b (v m) (v e) (v a) (depth D x) u ∧ Holds E u (v c) (v s) D.ops.zero.val := by
      rw [atOmega,sat_inf,sat_inf,sat_inf,val,satMap C,sat_bex,hw]
      have fw : satisfies E (mem c w) v := by change E (v c) (v w); rwa [hw]
      rw [and_iff_right fw,and_assoc]
      refine and_congr_right' (and_congr_right' ?_)
      refine (subEx (E := E) (o := o)).trans ?_
      refine Iff.trans (b := ∃ i : N, i = depth D x ∧ ∃ u, Table D b (v m) (v e) (v a) i u ∧ Holds E u (v c) (v s) D.ops.zero.val) ?_ (by rw [exists_eq_left])
      exact exists_congr fun i => (sat_inf ..).trans (and_congr (dep i) ((sat_ex ..).trans (exists_congr (last i))))
    have same (u : M) (hu : Table D b (v m) (v e) (v a) (depth D x) u)
        (hs : finiteSeq E (v m) o (v s)) :=
      compareAt C (F := fun _ => True) (G := below D (depth D x)) hr hu hs hs
        (reflAgree D x (v s)) (fun _ h => ⟨trivial,h⟩) D.ops.zero.val
    rw [ev]
    constructor
    · rintro ⟨_,hs,u,hu,g⟩
      exact (same u hu hs).mpr g
    · intro g
      obtain ⟨_,hs,n,hn,hh,_⟩ := (readRows C (F := fun _ => True) hr x _ _).mp g
      have j : n = Z := Subtype.ext (extSet C.H fun i =>
        iff_of_false (fun j => by
          obtain ⟨y,_,k,p⟩ := (hh.1.1.1 i).mp j
          exact C.Lw.empty _ k) (C.Lw.empty i))
      obtain ⟨u,hu⟩ := tables C b (v m) (v e) (v a) (depth D x)
      exact ⟨j ▸ hn,hs,u,hu,(same u hu hs).mp g⟩
  · refine iff_of_false (fun p => f ?_) ?_
    · rw [atOmega,sat_inf,sat_inf,sat_inf] at p
      rw [← hw]
      exact p.1.1.1
    rintro ⟨k,hk,q⟩
    obtain ⟨_,x,_,_,_,_,u,_⟩ := (hr k).mp hk
    exact f ((keyInj C q u).1.symm ▸ x.property)

theorem trueSpec (hm : StructureOK E b m e a) (hr : Graph D b m e a r) (x s : M) :
    TrueAt E P b m e a x s ↔ Holds E r x s D.ops.zero.val := by
  unfold TrueAt satisfaction
  rw [sat_inf,structSpec,withOmega C]
  exact (and_iff_right hm).trans (atSpec C b _ _ _ _ _ _ _ _ rfl rfl hr)

theorem padTuple (hm : ¬ voidSet E m) (n : N) (q : M) (hq : finiteSeq E m n.val q) :
    ∃ s, finiteSeq E m o s ∧ isRestriction E s n.val q := by
  obtain ⟨a,ha⟩ := not_forall.mp hm
  have ha' := Classical.not_not.mp ha
  let p : Form (Option (Option (Fin 3))) :=
    (mem v1 (u2 0) ⊓ eval (u2 1) v1 v0) ⊔ ((mem v1 (u2 0)).not ⊓ Core.eq v0 (u2 2))
  let v := ![n.val,q,a]
  have spec (x y : M) : instanceRel E p v x y ↔
      (E x n.val ∧ graphValue E q x y) ∨ (¬ E x n.val ∧ y = a) := by
    simp only [instanceRel,p,sat_or,sat_inf,sat_eval,sat_not,sat_eq,memClause,Option.elim]
    rfl
  have tot (x : M) (_ : E x o) : ∃! y, instanceRel E p v x y := by
    by_cases h : E x n.val
    · simpa only [spec,h,true_and,not_true,false_and,or_false] using
        (show ∃! y, graphValue E q x y from hq.1.1.2 x h)
    · simp only [spec,h,false_and,not_false_eq_true,true_and,false_or]
      exact ⟨a,rfl,fun _ e => e⟩
  obtain ⟨s,⟨hs,he⟩,_⟩ := exactGraph E C.H p v o tot
  refine ⟨s,⟨hs,?_⟩,restrOfSub C.H hs hq.1 ?_⟩
  · intro x y h
    rcases (spec x y).mp ((he x y).mp h).2 with ⟨_,u⟩|⟨_,rfl⟩
    · exact hq.2 _ _ u
    exact ha'
  · intro z h
    obtain ⟨x,hx,y,u⟩ := hq.1.2 z h
    obtain ⟨k,hk,t⟩ := (he x y).mpr ⟨(omegaOrder E C.H o C.ho).1 _ n.property x hx,
      (spec x y).mpr (.inl ⟨hx,z,h,u⟩)⟩
    rwa [(pairEquality E C.H _ _ _ _ _ _ u t).mpr ⟨rfl,rfl⟩]

theorem restrictTuple (hs : finiteSeq E m o s) (n : N) :
    ∃ q, finiteSeq E m n.val q ∧ isRestriction E s n.val q := by
  obtain ⟨q,hq,_⟩ := existsRestriction E C.H s n.val
  refine ⟨q,⟨restrOn C.H hs.1 ((omegaOrder E C.H o C.ho).1 _ n.property) hq,?_⟩,hq⟩
  rintro x y ⟨z,h,p⟩
  exact hs.2 x y ⟨z,((hq z).mp h).1,p⟩

omit C [Nonempty M] in
theorem restrictRead {q : M} {i : N} (hr : isRestriction E s n.val q) (l : i ≺ n) (v : M) :
    graphValue E s i.val v ↔ graphValue E q i.val v := by
  exact ⟨fun ⟨k,h,p⟩ => ⟨k,(hr k).mpr ⟨h,i.val,l,v,p⟩,p⟩,
    fun ⟨k,h,p⟩ => ⟨k,((hr k).mp h).1,p⟩⟩

theorem truthCongr (hm : StructureOK E b m e a) (hs : finiteSeq E m o s)
    (ht : finiteSeq E m o t) (g : Agree D c s t) :
    TrueAt E P b m e a c.val s ↔ TrueAt E P b m e a c.val t := by
  obtain ⟨r,hr,_⟩ := graphExists C b m e a
  rw [trueSpec C hm hr,trueSpec C hm hr]
  exact compareAt C (F := fun _ => True) (G := fun _ => True) hr hr hs ht g
    (fun _ _ => ⟨trivial,trivial⟩) _

theorem tupleSpec (hm : StructureOK E b m e a) (c : N) {q : M} (hs : finiteSeq E m o s)
    (hq : isRestriction E s (width D c).val q) :
    OnTuple D P b m e a c q ↔ TrueAt E P b m e a c.val s := by
  refine ⟨?_,fun h => ⟨s,hs,hq,h⟩⟩
  rintro ⟨t,ht,hr,h⟩
  exact (truthCongr C hm ht hs (c := c) (fun i l _ v =>
    (restrictRead hr l v).trans (restrictRead hq l v).symm)).mp h

omit C in
theorem subSpec (b : Bool) (v : α → M) (m e a l f u : α) :
    satisfies E (substructureForm b m e a l f u) v ↔ Sub E b (v m) (v e) (v a) (v l) (v f) (v u) := by
  cases b <;> simp [substructureForm,sat_inf,structSpec,Core.subset,Core.ball,
    sat_all,sat_iff,sat_imp,sat_eval,sat_eq,memClause,Option.elim,Sub,incl,and_assoc]

theorem atTrue (b : Bool) (v : α → M) (w z m e a c s : α)
    (hw : v w = o) (hz : v z = D.ops.zero.val)
    (hm : StructureOK E b (v m) (v e) (v a)) :
    satisfies E (atOmega P b w z m e a c s) v ↔ TrueAt E P b (v m) (v e) (v a) (v c) (v s) := by
  obtain ⟨r,hr,_⟩ := graphExists C b (v m) (v e) (v a)
  exact (atSpec C b v w z m e a c s hw hz hr).trans (trueSpec C hm hr _ _).symm

def TotalAgreement (D : Machine E o) (P : Programs) (b : Bool) (m e a l f u : M) :=
  ∀ c : N, D.accepts b D.ops.zero c → ∀ s, finiteSeq E m o s →
    (TrueAt E P b m e a c.val s ↔ TrueAt E P b l f u c.val s)

theorem agreementSpec (b : Bool) (v : α → M) (w z m e a l f u : α)
    (hw : v w = o) (hz : v z = D.ops.zero.val)
    (h : Sub E b (v m) (v e) (v a) (v l) (v f) (v u)) :
    satisfies E (agreement P b w z m e a l f u) v ↔
      TotalAgreement D P b (v m) (v e) (v a) (v l) (v f) (v u) := by
  simp only [agreement,Core.ball,sat_all,sat_imp,sat_iff,satMap C,memClause,Option.elim,
    hw,subAll (E := E) (o := o),TotalAgreement]
  refine forall_congr' fun c => imp_congr (accepts_clause C.R b _ _ _ _ _ Z c ?_ ?_ ?_ ?_)
    (forall_congr' fun s => imp_congr Iff.rfl (iff_congr
      (atTrue C b _ _ _ _ _ _ _ _ ?_ ?_ ?_) (atTrue C b _ _ _ _ _ _ _ _ ?_ ?_ ?_)))
  all_goals first | exact hw | exact hz | rfl | exact h.1 | exact h.2.1

theorem finiteAgreement {l f u : M} (h : Sub E b m e a l f u) :
    TotalAgreement D P b m e a l f u ↔ TupleAgreement D P b m e a l f u := by
  have up (s : M) (hs : finiteSeq E m o s) : finiteSeq E l o s :=
    ⟨hs.1,fun i y t => h.2.2.1 y (hs.2 i y t)⟩
  constructor
  · intro g c hc q hq
    obtain ⟨s,hs,hr⟩ := padTuple C h.1.1 _ _ hq
    rw [tupleSpec C h.1 c hs hr,tupleSpec C h.2.1 c (up s hs) hr]
    exact g c hc s hs
  · intro g c hc s hs
    obtain ⟨q,hq,hr⟩ := restrictTuple C hs (width D c)
    rw [← tupleSpec C h.1 c hs hr,← tupleSpec C h.2.1 c (up s hs) hr]
    exact g c hc q hq


/-- An assignment graph determines its bound level, so at a valid input
the exact extension condition reduces to a single evaluation step. -/
theorem holdsStep (hr : Graph D b m e a r) (hc : D.accepts b n c)
    (hs : finiteSeq E m o s) (hh : finiteSeq E m n.val h) :
    Holds E r c.val s h ↔ Step D m e a r n c s h := by
  rw [readRows C (F := fun _ => True) hr]
  refine ⟨?_,fun p => ⟨trivial,hs,n,hc,hh,p⟩⟩
  rintro ⟨_,_,i,_,hi,p⟩
  have eq : i = n := Subtype.ext
    ((((finiteSequences E C.H o C.ho m).2 _ n.property).2 h hh).1 _ hi.1)
  exact eq ▸ p

theorem nodeBranch (t x y : N) :
    Step D m e a r n (D.ops.mkNode t x y) s h ↔ Branch D m e a r n s h t x y := by
  refine ⟨?_,fun p => ⟨t,x,y,rfl,p⟩⟩
  rintro ⟨l,i,j,q,p⟩
  have u := congrArg D.ops.tag q
  have v := congrArg D.ops.xArg q
  have w := congrArg D.ops.yArg q
  simp only [Ops.tag,Ops.xArg,Ops.yArg,Ops.mkNode,C.Lw.predSucc,C.Lw.fst,C.Lw.snd] at u v w
  rwa [← u,← v,← w]

theorem botFalse (hr : Graph D b m e a r) (s h : M) :
    ¬ Holds E r D.ops.zero.val s h := by
  intro p
  obtain ⟨_,_,_,_,_,t,x,y,q,_⟩ := (readRows C (F := fun _ => True) hr Z s h).mp p
  exact (base C).nz _ q

/-- The existential witness clause in the primitive universal syntax.
The body on the right is the negation of the quantified subformula. -/
theorem negatedUniversal (hr : Graph D b m e a r) (x : N)
    (hc : D.accepts b n (nodeT 4 x Z))
    (hs : finiteSeq E m o s) (hh : finiteSeq E m n.val h) :
    (¬ Holds E r (nodeT 4 x Z).val s h) ↔
    ∃ v, E v m ∧ ∃ g, appended E h n.val v g ∧ finiteSeq E m (S n).val g ∧
      ¬ Holds E r x.val s g := by
  rw [holdsStep C hr hc hs hh,nodeBranch C]
  have form : Branch D m e a r n s h (D.ops.num 4) x Z ↔
      ∀ v, E v m → ∃ g, appended E h n.val v g ∧ Holds E r x.val s g := by
    simp [Branch,C.Lw.inject.eq_iff]
  rw [form]
  constructor
  · intro p
    obtain ⟨v,hv⟩ := not_forall.mp p
    obtain ⟨l,f⟩ := not_imp.mp hv
    obtain ⟨g,⟨u,w⟩,_⟩ :=
      (((finiteSequences E C.H o C.ho m).2 _ n.property).2 h hh).2.2 v l _ (C.Lw.next n)
    exact ⟨v,l,g,u,w,fun q => f ⟨g,u,q⟩⟩
  · rintro ⟨v,hv,g,u,_,q⟩ p
    obtain ⟨j,w,l⟩ := p v hv
    have eq : j = g := extSet C.H fun z => (w z).trans (u z).symm
    exact q (eq ▸ l)

end Core.Truth
open Core Core.Truth

theorem internalTruth : Specs.JointFoundations.FND02.internalTruth_type.{w} := by
  intro M _ E H o ho D P Lw R b m e a hm
  have C : Context D P := ⟨H,ho,Lw,R⟩
  refine ⟨graphExists C b m e a, fun _ hr => trueSpec C hm hr,fun c _ => ⟨?_,?_⟩⟩
  · intro s t hs ht g
    exact truthCongr C hm hs ht (c := c) (fun i _ => g i)
  · intro q hq
    exact ⟨padTuple C hm.1 _ _ hq, fun _ hs hr => tupleSpec C hm c hs hr⟩

theorem elementaryTruth : Specs.JointFoundations.FND02.elementaryTruth_type.{w} := by
  intro M _ E H o ho D P Lw R b m e a l f u
  have C : Context D P := ⟨H,ho,Lw,R⟩
  unfold inclusion
  refine (Codes.sat_inf ..).trans ?_
  rw [subSpec,withOmega C]
  refine and_congr_right fun h =>
    (agreementSpec C b _ _ _ _ _ _ _ _ _ ?_ ?_ ?_).trans (finiteAgreement C h)
  all_goals first | rfl | exact h

end JointFoundations.FND02
