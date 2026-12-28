import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Scott
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureTrace
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureCondensation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureGCHAbove
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureGCHBelow
universe w
namespace JointFoundations.FND02
open Core Core.Truth Core.Constructible Core.Absolute Core.Omega Codes Codes.Grid
open Core.Canonical
theorem measurableNotConstructible_conditional :
    Specs.JointFoundations.FND02.measurableNotConstructible_type.{w} := by
  obtain ⟨P,L⟩ := leastInnerModel.{w}
  obtain ⟨q,Q⟩ := ordersExist.{w} P false
  refine ⟨P,?_⟩
  intro M _ E H
  obtain ⟨machine,_,_,_,least⟩ := L E H
  refine ⟨machine,?_⟩
  intro meas vl
  obtain ⟨o,ho,D,l,r,_⟩ := machine
  have C : Context D P := ⟨H,ho,l,r⟩
  rw [Core.Constructible.vEqualsL,sat_all] at vl
  have cover (x : M) := (inL_iff_level C _ _ o).mp (vl x)
  have ac := choiceOfLevelCover H (hierarchyLaws C false false o)
    (orderLaws C (Q C o)) cover
  have Z : ∀ σ ∈ ZFC, Core.satisfies E σ default := by
    intro σ hs
    rcases (memZFC σ).mp hs with rfl|h
    · exact ac
    exact H σ h
  obtain ⟨W,model,proper⟩ := properInnerModelOfMeasurable Z meas
  exact proper fun x => (least W model).1 ((inL_iff_level C (fun _ => x) () o).mpr (cover x))

/- The programs may use different pairing functions on nonstandard integers.
Compare formula codes by their three relevant syntax tests and the rows of
their truth tables. The comparison itself is expressible in the model. -/
namespace Recoding
open private voidEq nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M}
  {D B : Machine E o} {P Q : Programs} (C : Context D P) (J : Context B Q)
local notation "N" => Num E o
include C J
private theorem zero : D.ops.zero = B.ops.zero :=
  Subtype.ext (voidEq C.H C.Lw.empty J.Lw.empty)
private theorem succ : D.ops.succ = B.ops.succ :=
  funext fun x => Subtype.ext (nextEq C.H (C.Lw.next x) (J.Lw.next x))
private theorem num : D.ops.num = B.ops.num := by
  funext n
  induction n with
  | zero => exact zero C J
  | succ n ih => change D.ops.succ (D.ops.num n) = B.ops.succ (B.ops.num n)
                 rw [succ C J,ih]
private theorem pred : D.ops.pred = B.ops.pred := by
  funext n
  rcases (base C).casesN n with h|⟨x,h⟩
  · change n = D.ops.zero at h
    rw [h,C.Lw.predZero,zero C J,J.Lw.predZero]
  change n = D.ops.succ x at h
  rw [h,C.Lw.predSucc,succ C J,J.Lw.predSucc]
private theorem maximum : D.ops.max = B.ops.max := by
  funext x y
  by_cases h : E x.val y.val
  · exact ((C.Lw.maximum x y).1 h).trans ((J.Lw.maximum x y).1 h).symm
  exact ((C.Lw.maximum x y).2 h).trans ((J.Lw.maximum x y).2 h).symm
private theorem selectFn : D.ops.sel = B.ops.sel := by
  funext x y a b
  by_cases h : x = y
  · exact ((C.Lw.select x y a b).1 h).trans ((J.Lw.select x y a b).1 h).symm
  exact ((C.Lw.select x y a b).2 h).trans ((J.Lw.select x y a b).2 h).symm

omit C J in
private def recode (D B : Machine E o) (x : N) :=
  B.ops.pair (D.ops.left x) (D.ops.right x)

private theorem pairEq (a b x : N) :
    B.ops.pair a b = recode D B x ↔ D.ops.pair a b = x := by
  constructor
  · intro h
    have l := congrArg B.ops.left h
    have r := congrArg B.ops.right h
    simp only [recode,J.Lw.fst,J.Lw.snd] at l r
    rw [l,r,C.Lw.rebuild]
  · rintro rfl
    simp only [recode,C.Lw.fst,C.Lw.snd]

private theorem recodeZero (x : N) :
    recode D B x = B.ops.zero ↔ x = D.ops.zero := by
  have z (A : Machine E o) (h : A.Laws) : A.ops.pair A.ops.zero A.ops.zero = A.ops.zero :=
    h.standardPair 0 0
  rw [← z B J.Lw,eq_comm,pairEq C J,← zero C J,z D C.Lw,eq_comm]

private theorem read (x : N) (s h v : M) :
    readVar B s h (recode D B x) v ↔ readVar D s h x v := by
  simp only [readVar,pairEq C J,zero C J,succ C J]

omit C J in
private def statEq (D B : Machine E o) (x y : N) (t : Test) :=
  D.compute t D.ops.zero D.ops.zero x = B.compute t B.ops.zero B.ops.zero y

omit C J in
private def Matches (D B : Machine E o) (r u : M) (x y : N) :=
  statEq D B x y .malformed ∧ statEq D B x y .levels ∧ statEq D B x y .width ∧
  ∀ s h, Holds E r x.val s h ↔ Holds E u y.val s h

variable {r u m e a : M} {x y x' y' : Num E o}
private theorem accepts (hx : Matches D B r u x x') (n : N) :
    D.accepts true n x ↔ B.accepts true n x' := by
  have h := hx.1
  have g := hx.2.1
  unfold statEq at h g
  simp only [Machine.accepts,h,g,true_or,and_true]
  rw [zero C J]

private theorem branchMatch (t : N)
    (hx : t = D.ops.num 3 ∨ t = D.ops.num 4 → Matches D B r u x x')
    (hy : t = D.ops.num 3 → Matches D B r u y y')
    (vx : t ≠ D.ops.num 3 → t ≠ D.ops.num 4 → x' = recode D B x)
    (vy : t ≠ D.ops.num 3 → y' = recode D B y)
    (n : N) (s h : M) :
    Branch D m e a r n s h t x y ↔ Branch B m e a u n s h t x' y' := by
  by_cases h3 : t = D.ops.num 3
  · subst t
    have ix := (hx (.inl rfl)).2.2.2 s h
    have iy := (hy rfl).2.2.2 s h
    simp [Branch,← num C J,C.Lw.inject.eq_iff,ix,iy]
  by_cases h4 : t = D.ops.num 4
  · subst t
    have ix := (hx (.inr rfl)).2.2.2
    simp [Branch,← num C J,C.Lw.inject.eq_iff,ix]
  rw [vx h3 h4,vy h3]
  simp only [Branch,← num C J,h3,h4,read C J,false_and]

private theorem selZero (x a b : N) :
    B.ops.sel (recode D B x) B.ops.zero a b = D.ops.sel x D.ops.zero a b := by
  by_cases h : x = D.ops.zero
  · rw [(J.Lw.select _ _ _ _).1 ((recodeZero C J x).mpr h),(C.Lw.select _ _ _ _).1 h]
  rw [(J.Lw.select _ _ _ _).2 (mt (recodeZero C J x).mp h),(C.Lw.select _ _ _ _).2 h]

set_option maxHeartbeats 1000000 in
private theorem nodeStats (t : N)
    (hx : t = D.ops.num 3 ∨ t = D.ops.num 4 → Matches D B r u x x')
    (hy : t = D.ops.num 3 → Matches D B r u y y')
    (vx : t ≠ D.ops.num 3 → t ≠ D.ops.num 4 → x' = recode D B x)
    (vy : t ≠ D.ops.num 3 → y' = recode D B y)
    (j : Test) (hj : j = .malformed ∨ j = .levels ∨ j = .width) :
    statEq D B (D.ops.mkNode t x y) (B.ops.mkNode t x' y') j := by
  have ix (h : t = D.ops.num 3 ∨ t = D.ops.num 4) : statEq D B x x' j := by
    rcases hj with rfl|rfl|rfl
    · exact (hx h).1
    · exact (hx h).2.1
    · exact (hx h).2.2.1
  have iy (h : t = D.ops.num 3) : statEq D B y y' j := by
    rcases hj with rfl|rfl|rfl
    · exact (hy h).1
    · exact (hy h).2.1
    · exact (hy h).2.2.1
  unfold statEq at *
  rw [computeNode C,computeNode J]
  by_cases h3 : t = D.ops.num 3
  · rw [ix (.inl h3),iy h3]
    subst t
    rcases hj with rfl|rfl|rfl <;>
      simp only [Ops.branch,← num C J,← zero C J,← succ C J,← maximum C J,← selectFn C J,
        Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,
        selTag C] <;> simp
  rw [vy h3]
  by_cases h4 : t = D.ops.num 4
  · rw [ix (.inr h4)]
    subst t
    rcases hj with rfl|rfl|rfl <;>
      simp only [Ops.branch,← num C J,← zero C J,← succ C J,← pred C J,
        ← maximum C J,← selectFn C J,Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,
        show natOps.succ 0 = 1 from rfl,selTag C] <;> simp
    simpa only [← selectFn C J,← zero C J,Machine.Laws.zero_num D.ops] using (selZero C J y (B.compute .malformed D.ops.zero D.ops.zero x') (D.ops.num 1)).symm
  rw [vx h3 h4]
  have sz (p q : N) : D.ops.sel (recode D B y) D.ops.zero p q = D.ops.sel y D.ops.zero p q := by
    simpa only [← selectFn C J,← zero C J] using selZero C J y p q
  rcases hj with rfl|rfl|rfl <;>
    simp only [Ops.branch,Ops.variableStep,← num C J,← zero C J,← succ C J,← pred C J,
      ← maximum C J,← selectFn C J,(C.Lw.select t _ _ _).2 h3,(C.Lw.select t _ _ _).2 h4,sz] <;>
    simp only [recode,J.Lw.fst,J.Lw.snd]

private theorem nodeMatch (hr : Graph D true m e a r) (hu : Graph B true m e a u)
    (t : N)
    (hx : t = D.ops.num 3 ∨ t = D.ops.num 4 → Matches D B r u x x')
    (hy : t = D.ops.num 3 → Matches D B r u y y')
    (vx : t ≠ D.ops.num 3 → t ≠ D.ops.num 4 → x' = recode D B x)
    (vy : t ≠ D.ops.num 3 → y' = recode D B y) :
    Matches D B r u (D.ops.mkNode t x y) (B.ops.mkNode t x' y') := by
  have h := nodeStats C J t hx hy vx vy
  have f := h .malformed (.inl rfl)
  have g := h .levels (.inr (.inl rfl))
  refine ⟨f,g,h .width (.inr (.inr rfl)),?_⟩
  intro s l
  rw [readRows C (F := fun _ => True) hr,readRows J (F := fun _ => True) hu]
  refine and_congr_right' (and_congr_right' (exists_congr fun n => and_congr ?_
    (and_congr_right' ?_)))
  · unfold statEq at f g
    simp only [Machine.accepts,f,g,true_or,and_true]
    rw [zero C J]
  rw [nodeBranch C,nodeBranch J]
  exact branchMatch C J t hx hy vx vy n s l

omit C J in
private def sameTest {α : Type} (P Q : Programs) (j : Test) (w z x y : α) :=
  Core.univ ((call P (.test j) (some w) (some z) (some z) (some x) none).iff
    (call Q (.test j) (some w) (some z) (some z) (some y) none))

private theorem sameTestReal {α : Type} (j : Test) (v : α → M) (w z i k : α)
    (hw : v w = o) (hz : v z = D.ops.zero.val) (hi : v i = x.val) (hk : v k = y.val) :
    Core.satisfies E (sameTest P Q j w z i k) v ↔ statEq D B x y j := by
  have q := J.R (.test j) B.ops.zero B.ops.zero y
  rw [← zero C J] at q
  simp only [sameTest,sat_all,sat_iff,call_clause,Option.elim,hw,hz,hi,hk,C.R (.test j) D.ops.zero D.ops.zero x,q,Machine.exec]
  exact ⟨fun h => by unfold statEq; rw [← zero C J]; exact Subtype.ext ((h _).mp rfl),fun h => by
    unfold statEq at h
    rw [← zero C J] at h
    exact fun _ => by rw [h]⟩

-- Induct in the model. Implications translate both children, quantifiers
-- translate the body, and atomic nodes re-pair the variable coordinates.
private theorem translate (hr : Graph D true m e a r) (hu : Graph B true m e a u) :
    ∀ x : N, ∃ y : N, Matches D B r u x y := by
  let p : Form (Option (Fin 4)) := Core.bex (some 0)
    (sameTest P Q .malformed (some (some 0)) (some (some 1)) (some none) none ⊓
     (sameTest P Q .levels (some (some 0)) (some (some 1)) (some none) none ⊓
     (sameTest P Q .width (some (some 0)) (some (some 1)) (some none) none ⊓
     Core.univ (Core.univ
       ((holds (some (some (some (some 2)))) (some (some (some none))) (some none) none).iff
        (holds (some (some (some (some 3)))) (some (some none)) (some none) none))))))
  let v := ![o,D.ops.zero.val,r,u]
  refine Condensation.numInduction C (fun x => ∃ y, Matches D B r u x y) p v ?_ ?_
  · intro n
    simp only [p,v,sat_bex,Option.elim,Matrix.cons_val_zero,subEx (E := E) (o := o),sat_inf,sat_all,sat_iff,
      satHolds,Matches]
    refine exists_congr fun y => and_congr ?_ ?_
    · apply sameTestReal C J <;> rfl
    refine and_congr ?_ (and_congr_left' ?_)
    all_goals apply sameTestReal C J <;> rfl
  intro n ih
  rcases (base C).casesN n with hn|⟨k,hk⟩
  · change n = D.ops.zero at hn
    subst n
    have h (j : Test) : statEq D B D.ops.zero B.ops.zero j := by
      unfold statEq
      rw [C.Lw.recursion,J.Lw.recursion,Ops.step,Ops.step,(C.Lw.select _ _ _ _).1 rfl,
        (J.Lw.select _ _ _ _).1 rfl,zero C J]
    exact ⟨B.ops.zero,h _,h _,h _,fun s l => iff_of_false (botFalse C hr s l) (botFalse J hu s l)⟩
  let t := D.ops.left k
  let x := D.ops.left (D.ops.right k)
  let y := D.ops.right (D.ops.right k)
  have hn : n = D.ops.mkNode t x y := by
    simp only [Ops.mkNode,t,x,y,C.Lw.rebuild]
    exact hk
  rw [hn] at ih ⊢
  have lt := Condensation.nodeSmaller C t x y
  obtain ⟨i,hi⟩ := ih x lt.1
  obtain ⟨j,hj⟩ := ih y lt.2
  by_cases h3 : t = D.ops.num 3
  · exact ⟨_,nodeMatch C J hr hu t (fun _ => hi) (fun _ => hj)
      (fun h => (h h3).elim) (fun h => (h h3).elim)⟩
  by_cases h4 : t = D.ops.num 4
  · exact ⟨_,nodeMatch C J hr hu t (fun _ => hi) (fun h => (h3 h).elim)
      (fun _ h => (h h4).elim) (fun _ => rfl)⟩
  exact ⟨_,nodeMatch C J hr hu t (fun h => (h.elim h3 h4).elim) (fun h => (h3 h).elim)
    (fun _ _ => rfl) (fun _ => rfl)⟩

open private Section SyntaxOK Pad stepClause levelSpec segmentSpec nextOrd Clause
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

private theorem sectionTransfer {d : M} (ok : StructureOK E true m e a)
    (h : Section D P true m e a d) : Section B Q true m e a d := by
  obtain ⟨k,c,⟨hc,w⟩,t,ht,hd⟩ := h
  obtain ⟨r,hr,_⟩ := graphExists C true m e a
  obtain ⟨u,hu,_⟩ := graphExists J true m e a
  obtain ⟨j,hj⟩ := translate C J hr hu c
  have ac := (accepts C J hj D.ops.zero).mp hc
  rw [zero C J] at ac
  refine ⟨k,j,⟨ac,?_⟩,t,ht,?_⟩
  · unfold Truth.width at w ⊢
    have hw := hj.2.2.1
    unfold statEq at hw
    rw [succ C J,hw] at w
    exact w
  intro z
  refine (hd z).trans (and_congr_right' (exists_congr fun s => and_congr ?_ ?_))
  · rw [zero C J]
  rw [trueSpec C ok hr,trueSpec J ok hu]
  exact (hj.2.2.2 s _).trans (by rw [zero C J])

private theorem operationTransfer {d : M}
    (h : Constructible.operation E P true a m d) :
    Constructible.operation E Q true a m d := by
  apply (stepClause J true ![a,m,d] 0 1 2).mpr
  rcases (stepClause C true ![a,m,d] 0 1 2).mp h with z|⟨ne,l,hl,f,hf,q⟩
  · exact .inl z
  have ok : StructureOK E true m f l := by
    refine ⟨ne,?_,fun _ x hx => ((hl x).mp hx).1⟩
    intro p hp
    obtain ⟨x,hx,y,hy,_,ht⟩ := (hf p).mp hp
    exact ⟨x,hx,y,hy,ht⟩
  exact .inr ⟨ne,l,hl,f,hf,fun x => (q x).trans
    ⟨sectionTransfer C J ok,sectionTransfer J C ok⟩⟩

/-- The same stage sequence works after changing the syntax program. -/
theorem levelTransfer {i : M} (h : level E P false true a i m) :
    level E Q false true a i m := by
  obtain ⟨hi,k,hk,f,g,v⟩ := (levelSpec C ![a,i,m] false true 0 1 2).mp h
  have ko := nextOrd C.H hi hk
  obtain ⟨gf,hf⟩ := (segmentSpec C false true a f k ko).mp g
  refine (levelSpec J ![a,i,m] false true 0 1 2).mpr
    ⟨hi,k,hk,f,(segmentSpec J false true a f k ko).mpr ⟨gf,?_⟩,v⟩
  intro j hj
  obtain ⟨y,hy,q⟩ := hf j hj
  refine ⟨y,hy,?_⟩
  rcases q with (z|⟨l,lj,n,b,hb,op⟩)|lim
  · exact .inl (.inl z)
  · exact .inl (.inr ⟨l,lj,n,b,hb,operationTransfer C J op⟩)
  exact .inr lim

end Recoding

namespace MeasureGCH
open private power extSet graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private initialTwo allMaps mapsTo realTwo realMaps realInitial from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {l z b t S p : M}

-- Send each binary function to the inverse image of zero. Both this
-- bijection and the characteristic functions witnessing surjectivity are sets.
private theorem binarySize (H : modelsZF E) (ne : z ≠ b) (ht : twoSet E z b t)
    (hs : ∀ f, E f S ↔ mapsTo E l t f) (hp : ∀ x, E x p ↔ setIncl E x l) :
    sameSize E S p := by
  let R := fun f d => ∀ x, E x d ↔ E x l ∧ graphValue E f x z
  let q : BinaryForm (Fin 2) := Core.univ ((Core.mem none (some none)).iff
    (Core.mem none (some (some (some 0))) ⊓
      Core.eval (some (some none)) none (some (some (some 1)))))
  have real (f d) : instanceRel E q ![l,z] f d ↔ R f d := by
    simp only [instanceRel,q,sat_all,sat_iff,sat_inf,memClause,sat_eval,Option.elim,R]
    rfl
  have fn (f) (_ : E f S) : ∃! d, R f d := by
    obtain ⟨d,h⟩ := cut H l (fun x => graphValue E f x z)
      (Core.eval (some 0) none (some 1)) ![f,z] (fun x => sat_eval _ _ _ _)
    exact ⟨d,h,fun y hy => extSet H fun x => (hy x).trans (h x).symm⟩
  have into (f d) (_ : E f S) (h : R f d) : E d p :=
    (hp d).mpr fun x hx => ((h x).mp hx).1
  have inj (f g d) (hf : E f S) (hg : E g S) (u : R f d) (v : R g d) : f = g := by
    obtain ⟨F,a⟩ := (hs f).mp hf
    obtain ⟨G,c⟩ := (hs g).mp hg
    apply graphExt H F G
    intro x y
    by_cases h : E x l
    · have iffZ : graphValue E f x z ↔ graphValue E g x z := by
        simpa only [h,true_and] using (u x).symm.trans (v x)
      obtain ⟨i,hi,fi⟩ := a x h
      obtain ⟨j,hj,gj⟩ := c x h
      have eq : i = j := by
        rcases (ht i).mp hi with rfl|ib
        · exact (G.1.2 x h).unique (iffZ.mp fi) gj
        rcases (ht j).mp hj with rfl|jb
        · exact (F.1.2 x h).unique fi (iffZ.mpr gj)
        exact ib.trans jb.symm
      subst j
      exact ⟨fun w => (F.1.2 x h).unique fi w ▸ gj,fun w => (G.1.2 x h).unique gj w ▸ fi⟩
    exact iff_of_false (fun w => h ((F.1.1 x).mpr ⟨y,w⟩)) (fun w => h ((G.1.1 x).mpr ⟨y,w⟩))
  apply (buildInjection H S p R q ![l,z] real fn into inj).2
  intro d hd
  let c : BinaryForm (Fin 3) :=
    (Core.mem (some none) (some (some 0)) ⊓ Core.eq none (some (some 1))) ⊔
    ((Core.mem (some none) (some (some 0))).not ⊓ Core.eq none (some (some 2)))
  have hc (x y) : instanceRel E c ![d,z,b] x y ↔
      (E x d ∧ y = z) ∨ (¬ E x d ∧ y = b) := by
    simp only [instanceRel,c,sat_or,sat_inf,memClause,sat_eq,sat_not,Option.elim]
    rfl
  obtain ⟨f,⟨g,h⟩,_⟩ := exactGraph E H c ![d,z,b] l (by
    intro x _
    simp only [hc]
    by_cases hx : E x d <;> simp [hx])
  simp only [hc] at h
  refine ⟨f,(hs f).mpr ⟨g,?_⟩,?_⟩
  · intro x hx
    by_cases k : E x d
    · exact ⟨z,(ht _).mpr (.inl rfl),(h _ _).mpr ⟨hx,.inl ⟨k,rfl⟩⟩⟩
    exact ⟨b,(ht _).mpr (.inr rfl),(h _ _).mpr ⟨hx,.inr ⟨k,rfl⟩⟩⟩
  intro x
  simp only [h,ne,and_false,or_false,and_true,and_self_left]
  exact ⟨fun hx => ⟨(hp d).mp hd x hx,hx⟩,And.right⟩

private theorem powerReal {α : Type} (v : α → M) (i j : α) :
    Core.satisfies E (Core.twoPower i j) v ↔
    ∃ t, (∃ b, (∃ z, voidSet E z ∧ nextSet E z b) ∧ nextSet E b t) ∧
      isInitial E t ∧ isInitial E (v i) ∧
      ∃ S, (∀ f, E f S ↔ mapsTo E (v i) t f) ∧ isCardOf E S (v j) := by
  let _ := interpret E
  simp only [Core.satisfies,Core.twoPower,Core.cardinalPow,existClause,
    FirstOrder.Language.Formula.realize_inf,realInitial,realTwo,realMaps,realCard,
    Option.elim,and_assoc]

private theorem powerOfSize (H : modelsZF E) {s : M} (hl : isInitial E l)
    (ho : leastInductive E z) (hs : isInitial E s)
    (size : ∀ p, (∀ x, E x p ↔ setIncl E x l) → sameSize E p s) :
    Core.satisfies E (Core.twoPower 0 1) ![l,s] := by
  obtain ⟨a,az,ha⟩ := ho.1.1
  obtain ⟨b,hb,h1⟩ := ho.1.2 a az
  obtain ⟨t,ht,h2⟩ := ho.1.2 b hb
  have two : twoSet E a b t := by
    intro x
    rw [h2,h1,or_iff_right (ha x)]
  have it := initialTwo H (ordMember (Verify.omegaOrd H ho) ht) ha h1 two
  obtain ⟨S,hS⟩ := allMaps H l t
  obtain ⟨p,hp⟩ := power H l
  have ne : a ≠ b := fun h => ha a (h.symm ▸ (h1 a).mpr (.inr rfl))
  have e := sizeTrans H (binarySize H ne two hS hp) (size p hp)
  have inv := sizeInjections H e
  have rev := cantorBernstein E H s S inv.2 inv.1
  exact (powerReal _ _ _).mpr ⟨t,⟨b,⟨a,ha,h1⟩,h2⟩,it,hl,S,hS,hs.1,e,
    fun x hx h => hs.2 x hx (sizeTrans H rev h)⟩

private theorem gchOfCases
    (above : Specs.JointFoundations.FND02.measureGCHAbove_type.{w})
    (below : Specs.JointFoundations.FND02.measureGCHBelow_type.{w})
    {P : Programs} {o k U : M} {D : Machine E o} (C : Context D P)
    (ac : Core.satisfies E choiceAx default) (h : Core.normalMeasure E k U)
    (cover : ∀ x, ∃ i m, level E P false true U i m ∧ E x m) :
    Core.satisfies E Core.GCH default := by
  have H := C.H
  obtain ⟨A,ha⟩ := above
  obtain ⟨B,hb⟩ := below
  have transfer (Q : Programs) (T : Machine E o) (laws : T.Laws) (rep : T.represents Q)
      (x : M) : ∃ i m, level E Q false true U i m ∧ E x m := by
    obtain ⟨i,m,g,v⟩ := cover x
    have J : Context T Q := ⟨H,C.ho,laws,rep⟩
    exact ⟨i,m,Recoding.levelTransfer C J g,v⟩
  have ik := (sizeRealize E (fun _ => k) () ()).2.2.1.mp h.1.1
  rw [Core.GCH,sat_all]
  intro l
  rw [sat_imp,sat_ex]
  intro inf
  obtain ⟨il,w,hw,wl⟩ := (sizeRealize E _ none none).2.2.2.mp inf
  have ex : ∃ s, isSuccessorCardinal E l s ∧ Core.satisfies E (Core.twoPower 0 1) ![l,s] := by
    by_cases lt : E l k
    · obtain ⟨T,t,r,_⟩ := (hb E H).1 o C.ho
      exact (hb E H).2 ac k U h (transfer B T t r) l lt
        ((sizeRealize E (fun _ => l) () ()).2.2.2.mpr ⟨il,w,hw,wl⟩)
    have kl : setIncl E k l := by
      rcases (ordinalComparison E H k l ik.1 il.1).1 with e|e|e
      · exact il.1.1 k e
      · exact fun _ hx => e ▸ hx
      exact (lt e).elim
    obtain ⟨T,t,r,_⟩ := (ha E H).1 o C.ho
    obtain ⟨s,hs,_⟩ := hartogsSuccessor E H l il
    exact ⟨s,hs,powerOfSize H il hw hs.2.1
      ((ha E H).2 ac k U h (transfer A T t r) w l s hw hs wl kl).2⟩
  obtain ⟨s,hs,hp⟩ := ex
  refine ⟨s,?_⟩
  rw [sat_inf]
  exact ⟨(successorRealize E _ _ _).1.mpr hs,(powerReal _ _ _).mpr
    ((powerReal _ _ _).mp hp)⟩

end MeasureGCH

theorem normalMeasureInnerGCH_conditional
    (above : Specs.JointFoundations.FND02.measureGCHAbove_type.{w})
    (below : Specs.JointFoundations.FND02.measureGCHBelow_type.{w}) :
    Specs.JointFoundations.FND02.normalMeasureInnerGCH_type.{w} := by
  obtain ⟨P,q,c,R⟩ := measureTrace.{w}
  refine ⟨P,?_⟩
  intro M _ E H
  refine ⟨(R E H).1,?_⟩
  intro κ U h K
  obtain ⟨Z,_,k,t,hk,tr,insideK⟩ := (R E H).2 κ U h
  refine ⟨Z,k,t,hk,tr,?_⟩
  intro _
  let I := sub E K
  have F : modelsZF I := fun σ hs => Z.2.2 σ ((memZFC σ).mpr (.inr hs))
  have ac : Core.satisfies I choiceAx default := Z.2.2 _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists I F
  obtain ⟨D,l,r,_⟩ := (R I F).1 o ho
  have C : Context D P := ⟨F,ho,l,r⟩
  obtain ⟨normal,_,cover,_⟩ := insideK
  exact ⟨normal,MeasureGCH.gchOfCases above below C ac normal cover⟩

end JointFoundations.FND02

universe v8_closure_96bf845894140048_u0
theorem _root_.«JointFoundations».«FND02».«measurableNotConstructible» : _root_.«Specs».«JointFoundations».«FND02».«measurableNotConstructible_type».{v8_closure_96bf845894140048_u0} :=
  @_root_.«JointFoundations».«FND02».«measurableNotConstructible_conditional».{v8_closure_96bf845894140048_u0}
theorem _root_.«JointFoundations».«FND02».«normalMeasureInnerGCH» : _root_.«Specs».«JointFoundations».«FND02».«normalMeasureInnerGCH_type».{v8_closure_96bf845894140048_u0} :=
  @_root_.«JointFoundations».«FND02».«normalMeasureInnerGCH_conditional».{v8_closure_96bf845894140048_u0} (@_root_.«JointFoundations».«FND02».«measureGCHAbove».{v8_closure_96bf845894140048_u0}) (@_root_.«JointFoundations».«FND02».«measureGCHBelow».{v8_closure_96bf845894140048_u0})
