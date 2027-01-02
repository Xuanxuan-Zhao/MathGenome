import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSubspace
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSubspaceReverse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_05

namespace PC2D1.FND05.D03_09
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMTrees RMProjection Function
open RMVector RMSubspace
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def outputSpace (f : Bool) := if f then Formula.conj nonzeroProper hasFiniteBasis else nonzeroProper

theorem forward (f : Bool) :
    Proves (if f then ACA0 else WKL0) (principle false f) := by
  let b := if f then Formula.conj separates (.conj multiples singletonBasis) else separates
  have h : Derives (if f then ACA0 else WKL0) (.imp givenSpace (.exSet 6 b)) := by
    cases f
    · exact binary
    · exact line
  have k : Derives RCA0 (.imp givenSpace (.imp b (outputSpace f))) := by
    apply prove
    intro W r
    cases f
    · simp only [b,outputSpace,Bool.false_eq_true,ite_false,separates,sImp,sAnd]
      exact fun _ g => g.1
    · simp only [b,outputSpace,ite_true,separates,sImp,sAnd,singletonBasis,hasFiniteBasis,sEx]
      rintro _ ⟨⟨a,_⟩,_,i,e,_⟩
      exact ⟨a,i,e⟩
  have u := RMSubspaceReverse.liftSet (i := 6) (by decide) k
  have base : RCA0 ⊆ if f then ACA0 else WKL0 := by cases f <;> exact Set.subset_union_left
  apply closeD (a := .imp givenSpace (.exSet 6 (outputSpace f)))
  refine cut (RMLogic.weaken base (prove _ ?_)) h
  intro W r
  simp only [sImp]
  exact fun g a => (sImp ..).mp ((sImp ..).mp (sound W r u) a) (g a)

theorem restrictQ (f : Bool) :
    provesScheme (RCA0 ∪ {principle false f}) {principle true f} := by
  rintro _ (rfl : _ = principle true f)
  have d : Derives (RCA0 ∪ {principle false f}) (.imp givenSpace (.exSet 6 (outputSpace f))) :=
    RMLogic.specializeClosure ⟨.premise _ (Or.inr rfl)⟩
  apply closeD (a := .imp (.conj rationalField givenSpace) (.exSet 6 (outputSpace f)))
  refine cut (RMLogic.weaken Set.subset_union_left (prove _ ?_)) d
  intro W r
  simp only [sImp,sAnd]
  exact fun g a => g a.2

open RMLogic.Derivation
open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
variable {T : Theory} (U : Full T)
local notation "W" => U.toWorld
local notation "N" => U.toWorld.Num
variable (r : Env U.toWorld) (τ : Nat → Nat)
/-- Interpret free set parameters by arbitrary names in a full Henkin world. -/
def X (U : Full T) (r : Env U.toWorld) (τ : Nat → Nat) (a : Formula) := S U.toWorld r (a.subst v τ)
theorem valid {a : Formula} (d : Derives T a) : X U r τ a :=
  U.valid (RMLogic.parameters (rep W ∘ r) id (RMLogic.parameters v τ d))
theorem xId (a) : X U r id a ↔ S W r a := by
  unfold X v
  rw [unchanged]
theorem xCong (a : Formula) (g : Nat → Nat) (h : ∀ i ∈ a.fs, τ i = g i) :
    X U r τ a ↔ X U r g a :=
  U.alpha (substCongr _ _ _ _ _ _ (substCongr a a v v τ g rfl (by intros; rfl) h)
    (by intros; rfl) (by intros; rfl))
theorem pureX (a : Formula) (h : a.fs = ∅) : X U r τ a ↔ S W r a :=
  (xCong U r τ a id (by simp [h])).trans (xId ..)
theorem xSet (i : Nat) (a : Formula) :
    X U r τ (.exSet i a) ↔ ∃ j, X U r (update τ i j) a := by
  let k := Formula.binder i ((a.fs.erase i).image τ)
  change S W r (.exSet k (a.subst v (update τ i k))) ↔ _
  rw [sExistsSet]
  apply exists_congr
  intro j
  apply U.alpha
  apply substCongr _ _ _ _ _ _ _ (by intros; rfl) (by intros; rfl)
  refine Eq.trans (substComp ..) (substCongr _ _ _ _ _ _ rfl (by intros; rfl) ?_)
  intro z hz
  by_cases e : z = i
  · simp [e]
  have ne : τ z ≠ k := by
    have m : τ z ∈ (a.fs.erase i).image τ :=
      Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨e,hz⟩,rfl⟩
    unfold k Formula.binder
    split
    · exact fun t => (freshGt _ _ m).ne t
    · rename_i l; exact fun t => l (t ▸ m)
  simp [e,ne]
theorem xAll (i : Nat) (a : Formula) :
    X U r τ (.all i a) ↔ ∀ n, X U (update r i n) τ a := by
  unfold X
  rw [Formula.subst]
  simp [v,Formula.binder,FirstOrder.Language.Term.varFinset,sAll,show update v i (FirstOrder.Language.Term.var i) = v from update_eq_self i v]
theorem xNeg (a) : X U r τ (.neg a) ↔ ¬ X U r τ a := sNeg ..
theorem xImp (a b) : X U r τ (.imp a b) ↔ (X U r τ a → X U r τ b) := sImp ..
theorem xAnd (a b) : X U r τ (.conj a b) ↔ X U r τ a ∧ X U r τ b := sAnd ..
theorem xIff (a b) : X U r τ (.iff a b) ↔ (X U r τ a ↔ X U r τ b) := sIff ..
theorem xEx (i a) : X U r τ (.ex i a) ↔ ∃ n, X U (update r i n) τ a := by
  simp only [Formula.ex,xNeg,xAll,not_forall,not_not]
theorem xMem (t i) : X U r τ (.mem t i) ↔ belongs W (τ i) (E W r t) := by
  unfold X v
  rw [Formula.subst,tid,sMem]
theorem xEq (t u) : X U r τ (.equal t u) ↔ E W r t = E W r u := by
  unfold X v
  rw [Formula.subst,tid,tid,sEq]
theorem derive {a : Formula} (base : RCA0 ⊆ T)
    (g : ∀ U : Full T, ∀ r, S U.toWorld r a) : Derives T a :=
  RMLogic.specializeClosure (viaFull base g)


open RMProtection RMSubspaceReverse
def second := graphAt 4 (v 1) (v 0)
def dis := Formula.all 0 (.imp (.ex 1 injectionRange) (Formula.ex 1 second).neg)
def revTheory (f : Bool) : Theory := RCA0 ∪ {principle true f}

/-- Compress a positive existential block to a single witness and code the bounded matrix by a binary relation. -/
theorem representedTest (x : Nat) {a : Formula} (d : Sigma1 a) :
    ∃ j, ∀ n, S W (update r x n) a ↔ ∃ m, edge W j m n := by
  obtain ⟨l,e⟩ := approx (sigma a d)
  obtain ⟨y,h⟩ := RMProjection.outside (insert x l)
  simp only [Finset.mem_insert,not_or] at h
  obtain ⟨b,db,k⟩ := e y h.2
  obtain ⟨j,f⟩ := paired W (boundedCA U) b db y x h.1 r
  refine ⟨j,fun n => (k W _).1.trans (exists_congr fun m => ?_)⟩
  rw [edge,f,update_comm h.1]

theorem separationOf (base : RCA0 ⊆ T)
    (d : Derives T (.imp dis (sep injectionRange second))) :
    provesScheme T RMSeparation.separation := by
  rintro _ ⟨x,u,a,b,da,db,ha,hb,rfl⟩
  apply viaFull base
  intro V s
  obtain ⟨i,h⟩ := representedTest V s x da
  obtain ⟨j,k⟩ := representedTest V s x db
  let g := update (update id 3 i) 4 j
  have l := valid V s g d
  simp (disch := decide) [dis,RMSubspaceReverse.sep,injectionRange,second,holds,graphAt,pairMem,xImp,xAll,xNeg,
    xSet,xEx,xAnd,xMem,ep,g] at l
  rw [sImp]
  intro p
  simp [RMSeparation.disjointTests,sAll,sImp,sNeg,h,k] at p
  obtain ⟨t,f⟩ := l p
  rw [← xId V s,xSet]
  refine ⟨t,?_⟩
  have e (c : Formula) (hc : u ∉ c.fs) (n) :
      X V (update s x n) (update id u t) c ↔ S V.toWorld (update s x n) c :=
    (xCong V (update s x n) (update id u t) c id (fun z hz => update_of_ne (fun (eq : z = u) => hc (eq ▸ hz)) ..)).trans (xId ..)
  simp [RMSeparation.separates,xAll,xAnd,xImp,xMem,xNeg,e a ha,e b hb,ev,update_self,h,k]
  exact f

theorem rangeOf (base : RCA0 ⊆ T) (d : Derives T (ran injectionRange)) :
    provesScheme T RMProjection.ranges := by
  rintro _ (rfl : _ = close (.imp (injection 0) (imageExists 0)))
  apply viaFull base
  intro V s
  rw [sImp]
  intro _
  have l := valid V s (fun _ => 0) d
  simp (disch := decide) [ran,injectionRange,holds,graphAt,pairMem,xIff,xAll,xSet,xEx,xMem,ep] at l
  apply (sCollect V s 1 1 (.ex 0 (graphAt 0 (v 0) (v 1))) (by decide)).mpr
  simpa [Has,sEx,graphAt,pairMem,RMProjection.sMem,ep] using l

theorem finish (a : Derives (revTheory false) (.imp dis (sep injectionRange second)))
    (b : Derives (revTheory true) (ran injectionRange)) : Expected := by
  have wk : provesScheme (revTheory false) {weakKonig} :=
    RMLogic.transfer Set.subset_union_left (separationOf Set.subset_union_left a)
      D03_03.equivalence.2
  have ac : provesScheme (revTheory true) arithmeticComprehension :=
    RMLogic.transfer Set.subset_union_left (rangeOf Set.subset_union_left b)
      D03.rangesAndJumps.1.2
  refine ⟨⟨?_,RMLogic.transfer Set.subset_union_left (restrictQ false) wk⟩,
    ⟨?_,RMLogic.transfer Set.subset_union_left (restrictQ true) ac⟩,wk _ rfl,ac⟩
  · rintro _ (rfl : _ = principle false false)
    exact forward false
  · rintro _ (rfl : _ = principle false true)
    exact forward true


open RMArithmetic RMReduction D03_08
abbrev QN (w : World) := (1 : Scalar w).val
def rel (w : World) (g : Nat) (x y z : w.Num) :=
  belongs w g (pairN w (pairN w x y) z)
def ratResult (w : World) (b : Bool) (x y : w.Num) :=
  (applyQ w b (scalar w x) (scalar w y)).val

theorem ratSat (w : World) (s : Env w) (b : Bool)
    (x : Canon w true (s 3)) (y : Canon w true (s 4)) :
    S w s (rationalOp b 3 4 5) ↔ s 5 = ratResult w b (s 3) (s 4) := by
  have a := rId w (scalar w (s 3))
  have b' := rId w (scalar w (s 4))
  have d := named w (a.plus b') (s 5)
  have e := named w (a.times b') (s 5)
  simp only [rawQ,valScalar w x,valScalar w y,valF] at d e
  cases b <;> simp [rationalOp,sUnpack _ _ 3 50 _ (by decide),sUnpack _ _ 4 60 _ (by decide),
    sNameAt _ _ 5 (by decide),evA,evM,evalRaw,put,ratResult,applyQ] <;> assumption

def tripleTest (b : Bool) :=
  boundedEx false 3 (v 9) (boundedEx false 4 (v 9) (boundedEx false 5 (v 9)
    (.conj (.equal (v 9) (pair (pair (v 3) (v 4)) (v 5))) (rationalOp b 3 4 5))))
theorem tripleD (b) : Delta0 (tripleTest b) := by
  refine .ex false _ _ (by decide) (.ex false _ _ (by decide) (.ex false _ _ (by decide)
    (dc (.equal ..) (unpackD (by decide) (unpackD (by decide) ?_)))))
  exact unpackD (by decide) (dc (minD _ _ _ (by decide)) (.equal ..))

theorem ratGraph (b : Bool) :
    ∃ g, ∀ x y z, Canon W true x → Canon W true y →
      (rel W g x y z ↔ z = ratResult W b x y) := by
  obtain ⟨g,e⟩ := boundedCA U _ (tripleD b) 9 (fun _ => 0)
  refine ⟨g,fun x y z a c => ?_⟩
  rw [rel,e]
  simp (disch := decide) only [tripleTest,RMGraphs.sBound,sAnd,sEq,ep,ev,update_self,update_of_ne]
  have l := pBound W (pairN W x y) z
  have m := pBound W x y
  have t := ratSat W (update (update (update (update (fun _ => 0) 9
    (pairN W (pairN W x y) z)) 3 x) 4 y) 5 z) b (by simpa using a) (by simpa using c)
  simp only [update_self,update_of_ne (by decide : 3 ≠ 5),update_of_ne (by decide : 3 ≠ 4),
    update_of_ne (by decide : 4 ≠ 5)] at t
  constructor
  · rintro ⟨i,_,j,_,k,_,h,f⟩
    obtain ⟨p,rfl⟩ := pInj W h
    obtain ⟨rfl,rfl⟩ := pInj W p
    exact t.mp f
  exact fun f => ⟨x,m.1.trans l.1,y,m.2.trans l.1,z,l.2,rfl,t.mpr f⟩

/-- The six set names giving the rational field and the fixed-point quotient. -/
structure Presented (w : World) (A : Data w) (g : Nat → Nat) : Prop where
  fieldSet : ∀ x, belongs w (g 0) x ↔ Canon w true x
  vecSet : ∀ x, belongs w (g 1) x ↔ Img A x x
  add : ∀ x y z, Canon w true x → Canon w true y →
    (rel w (g 2) x y z ↔ z = ratResult w false x y)
  mul : ∀ x y z, Canon w true x → Canon w true y →
    (rel w (g 3) x y z ↔ z = ratResult w true x y)
  sum : ∀ x y z, rel w (g 4) x y z ↔ OpV A false x y z
  act : ∀ x y z, rel w (g 5) x y z ↔ OpV A true x y z

variable (A : Data U.toWorld)
theorem satisfied : S W A.r (hyp A.p A.q) :=
  (sHyp W A.r A.hp A.hq).mpr ⟨A.e,A.d⟩
theorem operationGraph (b : Bool) :
    ∃ g, ∀ x y z, rel W g x y z ↔ OpV A b x y z := by
  have d := (sImp ..).mp (sound W A.r (opSet A.hp A.hq b)) (satisfied U A)
  have f : 0 ∉ (opCode A.p A.q b).fs := by
    cases b <;> simp only [opCode,RMGraphs.code,RMReduction.bind,witness,Formula.ex,Formula.conj,Formula.fs,
      D03_08.operation,carrier,Finset.mem_union,not_or,imgFresh A.hp A.hq,ite_true,ite_false,Bool.false_eq_true]
    all_goals repeat' apply And.intro
    all_goals decide
  obtain ⟨g,e⟩ := (sCollect U A.r 9 0 _ f).mp d
  refine ⟨g,fun x y z => ?_⟩
  rw [rel,e]
  have a : D03_08.Same A A.r := rfl
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [opCode,RMGraphs.code,ite_true,sEx,sAnd,sEq,ep,ev,sBind,sOpV A,update_self,update_of_ne]
  constructor
  · rintro ⟨i,j,k,h,f'⟩
    obtain ⟨p,rfl⟩ := pInj W h
    obtain ⟨rfl,rfl⟩ := pInj W p
    exact f'
  exact fun f' => ⟨x,y,z,rfl,f'⟩

theorem present : ∃ g, Presented W A g := by
  obtain ⟨i,hi⟩ := boundedCA U _ (domainD true) 0 A.r
  have d := (sImp ..).mp (sound W A.r (carrierSet A.hp A.hq)) (satisfied U A)
  have f : 0 ∉ (RMReduction.bind 220 9 (carrier A.p A.q 220)).fs := by
    simp [RMReduction.bind,witness,Formula.ex,Formula.conj,Formula.fs,carrier,imgFresh A.hp A.hq,sameCode]
  obtain ⟨j,hj⟩ := (sCollect U A.r 9 0 _ f).mp d
  obtain ⟨a,ha⟩ := ratGraph U false
  obtain ⟨m,hm⟩ := ratGraph U true
  obtain ⟨s,hs⟩ := operationGraph U A false
  obtain ⟨t,ht⟩ := operationGraph U A true
  refine ⟨fun n => [i,j,a,m,s,t][n]?.getD 0,?_,?_,ha,hm,hs,ht⟩
  · intro x
    exact (hi x).trans (by simp (disch := decide) [sDomain])
  · intro x
    have h : D03_08.Same A A.r := rfl
    exact (hj x).trans (by
      simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
        [sBind,carrier,sImg A,update_self])


theorem xHold (i j) : X U r τ (holds i j) ↔ belongs W (τ i) (r j) := by
  simp [holds,xMem]
theorem xOp (g i j k) : X U r τ (op g i j k) ↔ rel W (τ g) (r i) (r j) (r k) := by
  simp [op,graphAt,pairMem,xMem,ep,rel]
theorem xSame (i j) : X U r τ (sameCode i j) ↔ r i = r j := by simp [sameCode,xEq]
theorem xLt (i j) : X U r τ (lt (v i) (v j)) ↔ r i < r j := by
  rw [pureX U r τ _ (by rfl),sLt,ev,ev]
theorem xGraph (g i j k) : X U r τ (binaryGraph g i j k) ↔
    ∀ x, belongs W (τ i) x → ∀ y, belongs W (τ j) y →
      ∃ z, rel W (τ g) x y z ∧ belongs W (τ k) z ∧ ∀ a, rel W (τ g) x y a → z = a := by
  simp [binaryGraph,bothIn,within,witness,xAll,xImp,xEx,xAnd,xHold,xOp,xSame]

variable (P : Presented U.toWorld A τ)
include P
theorem plus (x y : Scalar W) (z) : rel W (τ 2) x.val y.val z ↔ z = (x+y).val := by
  rw [P.add _ _ _ x.property y.property,ratResult,ofVal,ofVal]; rfl
theorem times (x y : Scalar W) (z) : rel W (τ 3) x.val y.val z ↔ z = (x*y).val := by
  rw [P.mul _ _ _ x.property y.property,ratResult,ofVal,ofVal]; rfl
omit P in
theorem allRat (w : World) (p : w.Num → Prop) :
    (∀ x, Canon w true x → p x) ↔ ∀ x : Scalar w, p x.val :=
  ⟨fun h x => h _ x.property,fun h x a => h ⟨x,a⟩⟩

set_option maxHeartbeats 700000
theorem fieldProof (z : r 0 = 0) (o : r 1 = QN W) : X U r τ fieldPresentation := by
  have n : (0 : N) ≠ QN W := fun e => oneNZ (w := W) (Subtype.ext e.symm)
  simp only [fieldPresentation,additiveGroup,xAnd,xGraph,P.fieldSet,xHold,xSame,xNeg,z,o]
  refine ⟨⟨?_,(zeroName W).1,?_,?_,?_⟩,?_,(1 : Scalar W).property,n,?_,?_,?_,?_⟩
  · intro x a y b
    exact ⟨_,(P.add x y _ a b).mpr rfl,(applyQ W false (scalar W x) (scalar W y)).property,fun t e => ((P.add x y t a b).mp e).symm⟩
  · simp (disch := decide) only [update_self,update_of_ne,commutative,bothIn,within,xAll,xImp,xOp,xHold,P.fieldSet,allRat]
    intro x y
    simp [plus U τ A P,add_comm]
  · simp (disch := decide) only [update_self,update_of_ne,associative,tripleIn,bothIn,within,witness,xAll,xImp,xEx,xAnd,xOp,xHold,
      P.fieldSet,allRat]
    intro x y z1
    simp [plus U τ A P,add_assoc]
  · simp only [within,witness,xAll,xImp,xAnd,xEx,xHold,xOp,P.fieldSet,allRat,
      update_self,update_of_ne (by decide : 3 ≠ 4),update_of_ne (by decide : 0 ≠ 3),
      update_of_ne (by decide : 0 ≠ 4),z]
    intro x
    refine ⟨(P.add _ _ _ x.property (zeroName W).1).mpr (by simp [ratResult,ofVal,applyQ]),
      (-x).val,(-x).property,(plus U τ A P x (-x) _).mpr ?_⟩
    rw [add_neg_cancel]
    rfl
  · intro x a y b
    exact ⟨_,(P.mul x y _ a b).mpr rfl,(applyQ W true (scalar W x) (scalar W y)).property,fun t e => ((P.mul x y t a b).mp e).symm⟩
  · simp (disch := decide) only [update_self,update_of_ne,commutative,bothIn,within,xAll,xImp,xOp,xHold,P.fieldSet,allRat]
    intro x y
    simp [times U τ A P,mul_comm]
  · simp (disch := decide) only [update_self,update_of_ne,associative,tripleIn,bothIn,within,witness,xAll,xImp,xEx,xAnd,xOp,xHold,
      P.fieldSet,allRat]
    intro x y z1
    simp [times U τ A P,mul_assoc]
  · simp (disch := decide) only [update_self,update_of_ne,distributes,tripleIn,bothIn,within,witness,xAll,xImp,xEx,xAnd,xOp,xHold,
      P.fieldSet,allRat]
    intro x y z1
    simp [times U τ A P,plus U τ A P,mul_add]
  · simp (disch := decide) only [within,witness,xAll,xImp,xAnd,xEx,xHold,xOp,P.fieldSet,allRat,
      update_self,update_of_ne,z,o,xNeg,xSame]
    intro x
    refine ⟨(times U τ A P x 1 _).mpr (by rw [mul_one]),?_⟩
    intro a
    obtain ⟨y,e⟩ := inverse x (fun t => a (congrArg Subtype.val t))
    exact ⟨_,y.property,(times U τ A P x y _).mpr (by rw [mul_comm,e])⟩


theorem rational (z : r 0 = 0) (o : r 1 = QN W) :
    X U r τ rationalField ∧ X U r τ infiniteField := by
  have f := fieldProof U r τ A P z o
  simp only [rationalField,infiniteField,xAnd]
  refine ⟨⟨f,?_,?_,?_,?_⟩,f,?_⟩
  · rw [pureX _ _ _ _ (by decide),sZero _ _ _ (by decide)]; exact z
  · rw [pureX _ _ _ _ (by decide),sNameAt _ _ _ (by decide)]
    simp [RMArithmetic.U,natF,evalF,named W (rOne W),o,QN]
  · simp (disch := decide) [xAll,xIff,xHold,P.fieldSet,pureX U _ _ (domain true 3) (by decide),sDomain]
  · simp [bothIn,within,xAll,xImp,xHold,P.fieldSet,xAnd,xIff,xOp]
    intro x a y b t
    rw [P.add _ _ _ a b,P.mul _ _ _ a b]
    constructor <;> symm <;> rw [pureX _ _ _ _ (by decide)] <;>
      exact ratSat _ _ _ (by simpa using a) (by simpa using b)
  · simp [witness,xAll,xEx,xAnd,xHold,P.fieldSet,xLt]
    intro x
    have d := sound W (update r 0 x) (infiniteCodes true)
    simpa (disch := decide) [sEx,sAnd,sDomain,sLt] using d

omit P
theorem img0 : Img A 0 0 :=
  ⟨reflR A (rowZero W),fun i l => ((U.nn i).not_gt l).elim⟩

theorem liftCalc (b : Bool) {x y u t}
    (a : if b then Canon W true x ∧ x = u else Img A x u) (c : Img A y t) :
    ∃ z Z, Calc W b x y z ∧ Img A z Z ∧ OpV A b u t Z := by
  have i : In1 W b x := by
    cases b
    · exact (show Img A x u from a).1.choose_spec.1.2.2.1
    exact (show Canon W true x ∧ x = u from a).1
  obtain ⟨z,p⟩ := calcExists W i c.1.choose_spec.1.2.2.1
  obtain ⟨Z,k⟩ := existsImg A p.2.2.1
  refine ⟨z,Z,p,k,(desc A p (X := u) ?_ c).mp k⟩
  cases b
  · exact a
  exact (show Canon W true x ∧ x = u from a).2

include P
theorem vectors (z : r 0 = 0) (o : r 1 = QN W) (v0 : r 2 = 0) :
    X U r τ vectorSpace := by
  simp only [vectorSpace,additiveGroup,xAnd,xGraph,xHold,P.fieldSet,P.vecSet,P.act,P.sum,v0]
  refine ⟨fieldProof U r τ A P z o,⟨?_,img0 U A,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro x a y b
    obtain ⟨t,h,g,e⟩ := func A (b := false) (x := x) a b
    exact ⟨t,h,g,fun i l => (e i l).symm⟩
  · simp [commutative,bothIn,within,xAll,xImp,xOp,xHold,P.vecSet,P.sum]
    rintro x a y b u ⟨_,_,t,s,h⟩
    exact ⟨b,a,t,⟨s.2.1,s.1,s.2.2.1,fun i => by simp [applyQ,sumEq W s,add_comm]⟩,h⟩
  · simp [associative,tripleIn,bothIn,within,witness,xAll,xImp,xEx,xAnd,xOp,xHold,P.vecSet,P.sum]
    intro x a y b t d
    obtain ⟨i,I,p,h,e⟩ := liftCalc U A false (x := x) (u := x) a b
    obtain ⟨j,J,q,k,f⟩ := liftCalc U A false (x := y) (u := y) b d
    obtain ⟨l,L,m,n,g⟩ := liftCalc U A false (x := i) (u := I) h d
    have c' : RMReduction.Sum W x j l := ⟨p.1,q.2.2.1,m.2.2.1,fun s => by
      simp [applyQ,sumEq W m,sumEq W p,sumEq W q,add_assoc]⟩
    exact ⟨I,e,J,f,L,g,(desc A c' (X := x) a k).mp n⟩
  · simp [within,witness,xAll,xImp,xEx,xAnd,xOp,xHold,P.vecSet,P.sum,v0]
    intro x a
    have h := imgRow A a
    obtain ⟨y,g⟩ := diffExists (rowZero W) h
    obtain ⟨j,k⟩ := existsImg A g.1
    have t : RMReduction.Sum W x y 0 :=
      ⟨h,g.1,rowZero W,fun i => by simp [applyQ,sumEq W g,add_comm]⟩
    exact ⟨⟨a,img0 U A,x,⟨h,rowZero W,h,fun i => by simp [applyQ]⟩,a⟩,
      j,fixed A k,(desc A t (X := x) a k).mp (img0 U A)⟩
  · intro x a y b
    obtain ⟨t,h,g,e⟩ := func A (b := true) (x := x) a b
    exact ⟨t,h,g,fun i l => (e i l).symm⟩
  · simp [within,xAll,xImp,xOp,xHold,P.vecSet,P.act,o]
    intro x a
    have h := imgRow A a
    exact ⟨(1 : Scalar W).property,a,x,⟨(1 : Scalar W).property,h,h,
      fun i => by simp [applyQ,QN,ofVal]⟩,a⟩
  · simp [associative,tripleIn,bothIn,within,witness,xAll,xImp,xEx,xAnd,xOp,xHold,
      P.vecSet,P.fieldSet,P.act]
    intro x a y b t d
    let k := ratResult W true x y
    obtain ⟨i,I,p,h,e⟩ := liftCalc U A true (x := y) (u := y) ⟨b,rfl⟩ d
    obtain ⟨j,J,q,l,f⟩ := liftCalc U A true (x := x) (u := x) ⟨a,rfl⟩ h
    have s : Scale W k t j := ⟨(scalar W x * scalar W y).property,p.2.1,q.2.2.1,
      fun u => by simp [applyQ,scaleEq W q,scaleEq W p,k,ratResult,ofVal,mul_assoc]⟩
    exact ⟨k,(P.mul _ _ _ a b).mpr rfl,I,e,J,(desc A s (X := k) rfl d).mp l,f⟩
  · simp [distributes,tripleIn,bothIn,within,witness,xAll,xImp,xEx,xAnd,xOp,xHold,
      P.vecSet,P.fieldSet,P.act,P.sum]
    intro x a y b t d
    obtain ⟨i,I,p,h,e⟩ := liftCalc U A false (x := y) (u := y) b d
    obtain ⟨j,J,q,k,f⟩ := liftCalc U A true (x := x) (u := x) ⟨a,rfl⟩ b
    obtain ⟨l,L,m,n,g⟩ := liftCalc U A true (x := x) (u := x) ⟨a,rfl⟩ d
    obtain ⟨u,v',c',w',r'⟩ := liftCalc U A true (x := x) (u := x) ⟨a,rfl⟩ h
    have s : RMReduction.Sum W j l u := ⟨q.2.2.1,m.2.2.1,c'.2.2.1,
      fun o' => by simp [applyQ,scaleEq W c',sumEq W p,scaleEq W q,scaleEq W m,mul_add]⟩
    exact ⟨I,e,J,f,L,g,v',r',(desc A s (X := J) k n).mp w'⟩
  · simp [tripleIn,bothIn,within,witness,xAll,xImp,xEx,xAnd,xOp,xHold,
      P.vecSet,P.fieldSet,P.act,P.sum]
    intro x a y b t d
    let k := ratResult W false x y
    obtain ⟨i,I,p,h,e⟩ := liftCalc U A true (x := x) (u := x) ⟨a,rfl⟩ d
    obtain ⟨j,J,q,l,f⟩ := liftCalc U A true (x := y) (u := y) ⟨b,rfl⟩ d
    obtain ⟨u,v',c',w',r'⟩ := liftCalc U A false (x := i) (u := I) h l
    have s : Scale W k t u := ⟨(scalar W x + scalar W y).property,p.2.1,c'.2.2.1,
      fun o' => by simp [applyQ,sumEq W c',scaleEq W p,scaleEq W q,k,ratResult,ofVal,add_mul]⟩
    exact ⟨k,(P.add _ _ _ a b).mpr rfl,I,e,J,f,v',(desc A s (X := k) rfl d).mp w',r'⟩


theorem independentInput :
    ∃ s, X U s τ (.conj rationalField givenSpace) ∧ s 2 = 0 := by
  obtain ⟨x,hx⟩ := basisExists W 0
  obtain ⟨y,hy⟩ := basisExists W 1
  obtain ⟨i,hi⟩ := existsImg A hx.1
  obtain ⟨j,hj⟩ := existsImg A hy.1
  let s : Env W := fun k => [0,QN W,0,i,j][k]?.getD 0
  have f := rational U s τ A P rfl rfl
  refine ⟨s,(xAnd ..).mpr ⟨f.1,(xAnd ..).mpr ⟨f.2,(xAnd ..).mpr
    ⟨vectors U s τ A P rfl rfl rfl,?_⟩⟩⟩,rfl⟩
  simp [independentPair,within,xAll,xImp,xHold,xAnd,xSame,xOp,P.fieldSet,P.vecSet,P.sum,P.act]
  refine ⟨fixed A hi,fixed A hj,?_⟩
  intro l a m b z t e g k
  obtain ⟨u,p⟩ := calcExists W (p := true) (x := l) a hx.1
  obtain ⟨v',q⟩ := calcExists W (p := true) (x := m) b hy.1
  obtain ⟨c',d⟩ := calcExists W (p := false) (x := u) p.2.2.1 q.2.2.1
  have h := (desc A p (X := l) rfl hi).mpr e
  have h' := (desc A q (X := m) rfl hj).mpr g
  exact independentRows A hx hy p q d ((desc A d (X := z) h h').mpr k) rfl

omit P
def Proper (w : World) (D : Data w) (t : Nat) :=
  belongs w t 0 ∧
  (∀ y, belongs w t y → Img D y y ∧ ∀ x z,
    (belongs w t x → OpV D false x y z → belongs w t z) ∧
    (OpV D true x y z → belongs w t z)) ∧
  (∃ y, belongs w t y ∧ y ≠ 0) ∧ ∃ y, Img D y y ∧ ¬ belongs w t y

include P in
theorem readProper (h : X U r τ nonzeroProper) (z : r 2 = 0) : Proper W A (τ 6) := by
  simp [nonzeroProper,RMVector.subspace,closedUnder,bothIn,within,witness,xAll,xImp,xAnd,xHold,
    xOp,xEx,xNeg,xSame,z,P.fieldSet,P.vecSet,P.act,P.sum] at h
  obtain ⟨⟨s,e,a,b⟩,l,k⟩ := h
  exact ⟨e,fun y hy => ⟨s y hy,fun x u => ⟨fun hx => a x hx y hy u,
    fun op' => b x op'.1 y hy u op'⟩⟩,l,k⟩

theorem freshImage (p q : Formula) (hp : 2 ∉ p.fs) (hq : 2 ∉ q.fs) (i j) :
    2 ∉ (image p q i j).fs := by
  have k : 2 ∉ (kernelTest p q).fs := by
    simp only [kernelTest,RMProtection.test,RMProtection.history,tick,visit,seen,RMProtection.splitAt,unpackBook,witness,
      boundedEx,boundedAll,Formula.ex,Formula.conj,Formula.disj,Formula.fs,
      Finset.mem_union,not_or,hp,hq]
    repeat' apply And.intro
    all_goals decide
  simp only [image,relatedRows,RMReduction.bind,witness,boundedAll,Formula.ex,Formula.conj,Formula.fs,
    Finset.mem_union,not_or,k]
  repeat' apply And.intro
  all_goals exact of_decide_eq_true rfl

theorem untouched (t : Nat) (a : Formula) (h : 2 ∉ a.fs) :
    X U r (update id 2 t) a ↔ S W r a :=
  (xCong U r _ a id (fun z hz => update_of_ne (fun (e : z = 2) => h (e ▸ hz)) ..)).trans (xId ..)

theorem writeProper (hp : 2 ∉ A.p.fs) (hq : 2 ∉ A.q.fs) (t : Nat) (h : Proper W A t) :
    X U A.r (update id 2 t) (proper A.p A.q) := by
  have a : D03_08.Same A A.r := rfl
  have opF (b i j k) : 2 ∉ (D03_08.operation A.p A.q b i j k).fs := by
    cases b <;> simp only [D03_08.operation,carrier,witness,Formula.ex,Formula.conj,Formula.fs,
      Finset.mem_union,not_or,freshImage _ _ hp hq,ite_true,ite_false,Bool.false_eq_true]
    all_goals repeat' apply And.intro
    all_goals exact of_decide_eq_true rfl
  have im (s i j) := untouched U s t _ (freshImage _ _ hp hq i j)
  have opT (s b i j k) := untouched U s t _ (opF b i j k)
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [proper,carrier,witness,emptyRow,xMem,xHold,xAnd,xAll,xImp,xNeg,xEx,xEq,ez,ev,
      im,opT,sImg A,sOpV A,
      update_self,update_of_ne]
  exact h


/-- Translation from the general list basis to the quotient basis with a distinguished head and a beta-coded tail. -/
def FinBridge (w : Full T) (D : Data w.toWorld) :=
  ∀ (s : Env w.toWorld) (g : Nat → Nat), Presented w.toWorld D g →
    s 0 = 0 → s 2 = 0 → Proper w.toWorld D (g 6) → X w s g hasFiniteBasis →
    X w D.r (update id 2 (g 6)) (.ex 240 (.ex 241 (.ex 242 (.ex 243 (finite D.p D.q)))))

theorem applyQPrinciple (f : Bool) (V : Full (revTheory f)) (D : Data V.toWorld)
    (hp : 2 ∉ D.p.fs) (hq : 2 ∉ D.q.fs) (fin : f = true → FinBridge V D) :
    S V.toWorld D.r (hasSpace D.p D.q f) := by
  obtain ⟨g,p⟩ := present V D
  obtain ⟨s,h,z⟩ := independentInput V g D p
  have a : Derives (revTheory f)
      (.imp (.conj rationalField givenSpace) (.exSet 6 (outputSpace f))) :=
    RMLogic.specializeClosure ⟨.premise _ (Or.inr rfl)⟩
  obtain ⟨t,k⟩ := (xSet ..).mp ((xImp ..).mp (valid V s g a) h)
  have pt : Presented V.toWorld D (update g 6 t) :=
    ⟨p.fieldSet,p.vecSet,p.add,p.mul,p.sum,p.act⟩
  rw [← xId V D.r,hasSpace,xSet]
  refine ⟨t,(xAnd ..).mpr ?_⟩
  have z0 : s 0 = 0 := by
    have j := ((xAnd ..).mp ((xAnd ..).mp h).1).2
    have eq := ((xAnd ..).mp j).1
    exact (sZero V.toWorld s 0 (by decide)).mp ((pureX V s g (names true 0 Z) (by decide)).mp eq)
  have both : X V s (update g 6 t) nonzeroProper ∧ (f = true → X V s (update g 6 t) hasFiniteBasis) := by
    unfold outputSpace at k
    split at k
    · exact ⟨((xAnd ..).mp k).1,fun _ => ((xAnd ..).mp k).2⟩
    · exact ⟨k,fun e => False.elim (by contradiction)⟩
  have m := readProper V s _ D pt both.1 z
  have m1 : Proper V.toWorld D t := by simpa using m
  refine ⟨writeProper V D hp hq t m1,?_⟩
  split
  · rename_i e
    have k1 := fin e s _ pt z0 z m (both.2 e)
    rw [update_self] at k1
    exact k1
  · exact (xEq V D.r _ Arithmetic.zero Arithmetic.zero).mpr rfl

theorem secondOK : admissibleMatrix second := by
  refine ⟨⟨.mem ..,by decide,?_⟩,by decide,by decide⟩
  simp [second,graphAt,pairMem,pair,Formula.fv,Arithmetic.succ,Arithmetic.add,
    Arithmetic.mul,v,FirstOrder.Language.Term.varFinset]
  grind

theorem reverseWeak : Derives (revTheory false) (.imp dis (sep injectionRange second)) := by
  have base : RCA0 ⊆ revTheory false := Set.subset_union_left
  have k : Derives (revTheory false) (.imp dis (.imp enumeration (sep injectionRange second))) := by
    apply derive base
    intro V s
    rw [sImp,sImp]
    intro d e
    have a : S V.toWorld s (hyp injectionRange second) := (sAnd ..).mpr ⟨e,d⟩
    obtain ⟨en,m⟩ := (sHyp _ _ injectionAdmissible.1 secondOK.1).mp a
    let D : Data V.toWorld := ⟨en,s,_,_,injectionAdmissible.1,secondOK.1,m⟩
    exact (sImp ..).mp ((sImp ..).mp (sound _ s (reversals.2.1 _ _
      injectionAdmissible secondOK)) a)
        (applyQPrinciple false V D injectionAdmissible.2.2 secondOK.2.2 (by simp))
  have l := useSet base (i := 1) (by decide) (by decide) k
  refine cut (cut (RMLogic.weaken base (prove _ ?_)) l) (RMLogic.weaken base enumerate)
  intro w s
  simp only [sImp]
  exact fun g x y => g y x

theorem reverseStrong
    (bridge : ∀ (V : Full (revTheory true)) (D : Data V.toWorld),
      2 ∉ D.p.fs → 2 ∉ D.q.fs → FinBridge V D) :
    Derives (revTheory true) (ran injectionRange) := by
  have base : RCA0 ⊆ revTheory true := Set.subset_union_left
  have k : Derives (revTheory true) (.imp enumeration (ran injectionRange)) := by
    apply derive base
    intro V s
    rw [sImp]
    intro e
    have h : Matrix never :=
      ⟨.neg (.equal ..),by decide,by simp [never,Formula.fv,Arithmetic.zero]⟩
    let D : Data V.toWorld := ⟨(sEnum _ _).mp e,s,_,_,injectionAdmissible.1,h,
      by simp [DisjointAt,Pred,never,sNeg,sEq]⟩
    exact (sImp ..).mp ((sImp ..).mp (sound _ s reversals.2.2.2.2) e)
      (applyQPrinciple true V D injectionAdmissible.2.2 (show 2 ∉ never.fs by decide)
        (fun _ => bridge V D injectionAdmissible.2.2 (show 2 ∉ never.fs by decide)))
  have t := RMLogic.weaken base enumerate
  have b := useSet base (a := Formula.equal Arithmetic.zero Arithmetic.zero)
    (b := enumeration) (c := ran injectionRange) (i := 1) (by decide) (by decide)
    (cut (RMLogic.weaken base (prove _ (by intro w s; simp only [sImp]; exact fun g _ => g))) k)
  exact cut (cut b (RMLogic.weaken base (prove _ (fun _ _ => (sEq ..).mpr rfl)))) t


open RMArithmetic RMReduction D03_08 RMProtection RMSubspaceReverse
open Arithmetic (zero succ)
section Records
variable (w : World)
local notation "M₀" => w.Num
local notation "B" => RMGraphs.entry w
set_option maxHeartbeats 900000

def Step (op' : Bool → M₀ → M₀ → M₀ → Prop) (b d t i u v' : M₀) :=
  ∃ z, op' true (coeff w t i) (B b d i) z ∧ op' false u z v'

def stepF (op' : Bool → Nat → Nat → Nat → Formula) :=
  witness 211 (cell 205 210 211) (witness 212 (atQ 207 210 212)
   (witness 213 (op' true 212 211 213) (witness 214 (cell 208 210 214)
    (witness 215 (read (v 208) (v 209) (succ (v 210)) (v 215)) (op' false 214 213 215)))))

def TraceSum (op' : Bool → M₀ → M₀ → M₀ → Prop) (b d t x n u v' : M₀) :=
  x = B u v' 0 ∧ ∀ i, i < n → Step w op' b d t i (B u v' i) (B u v' (i+1))

/-- Construct partial sums up to an internal length by positive induction, for either row or quotient operations. -/
theorem traceExists (op' : Bool → M₀ → M₀ → M₀ → Prop) (b d t x n : M₀)
    (form : Bool → Nat → Nat → Nat → Formula)
    (p : ∀ f i j k, Pos (form f i j k))
    (sem : ∀ r f i j k, 200 < i → 200 < j → 200 < k →
      (S w r (form f i j k) ↔ op' f (r i) (r j) (r k)))
    (ok : M₀ → Prop) (start : ok x)
    (total : ∀ i, i < n → ∀ u, ok u → ∃ y, Step w op' b d t i u y)
    (out : ∀ i u y, Step w op' b d t i u y → ok y) :
    ∃ u v', TraceSum w op' b d t x n u v' := by
  let r : Env w := update (update (update (update (fun _ => b) 206 d) 207 t) 216 x) 217 n
  let f := Formula.disj (lt (v 217) (v 218)) (.ex 208 (.ex 209
    (.conj (read (v 208) (v 209) zero (v 216)) (boundedAll true 210 (v 218) (stepF form)))))
  have h : Pos f := .either (.basic (.cmp true ..)) (.ex _ (.ex _ (.both (.basic (readD ..))
    (.loop _ _ (by decide) (.ex _ (.both (.basic (readD ..)) (.ex _ (.both (atP ..)
      (.ex _ (.both (p ..) (.ex _ (.both (.basic (readD ..)) (.ex _ (.both (.basic (readD ..))
        (p ..)))))))))))))))
  suffices n < n ∨ ∃ u v', TraceSum w op' b d t x n u v' from this.resolve_left (lt_irrefl _)
  refine D03.ind w r 218 h (fun m => n < m ∨ ∃ u v', TraceSum w op' b d t x m u v') ?_ ?_ ?_ n
  · intro m
    simp (disch := decide) [f,r,sOr,sLt,sEx,sAnd,sLoop,stepF,cell,witness,sRead,sAt,sem,TraceSum,Step]
  · obtain ⟨u,v',_,e⟩ := push w 0 0 0 x
    exact .inr ⟨u,v',e.symm,fun i l => ((w.nn i).not_gt l).elim⟩
  · intro i ih
    by_cases l : i < n
    · obtain ⟨u,v',e,g⟩ := ih.resolve_left l.asymm
      have o : ok (B u v' i) := by
        rcases D03.splitN w i with rfl|⟨j,rfl⟩
        · rwa [← e]
        exact out _ _ _ (g j ((w.discrete ..).mp le_rfl))
      obtain ⟨y,a⟩ := total i l _ o
      obtain ⟨s,q,k,m⟩ := push w u v' (i+1) y
      refine .inr ⟨s,q,e.trans (k _ (pos w i)).symm,fun j hj => ?_⟩
      rw [k j hj]
      rcases below w hj with z|rfl
      · rw [k _ ((D03.ltNext w).mpr ((w.discrete ..).mpr z))]
        exact g j z
      rw [m]; exact a
    exact .inl ((D03.ltNext w).mpr (le_of_not_gt l))


variable (D : Data w)
def Link (h u y : M₀) := ∃ z, RMReduction.Sum w h u z ∧ Img D z y

def linkedF (p q : Formula) :=
  witness 209 (.conj (.imp (le (v 200) (v 208)) (sameCode 209 200))
      (.imp (lt (v 208) (v 200)) (sameCode 209 208)))
    (witness 210 (cell 205 209 210) (witness 211 (checked false false 207 210 211)
      (testI p q 211 204)))

theorem linkedP : Pos (linkedF D.p D.q) :=
  .ex _ (.both (.basic (dc (.imp (.cmp false ..) (.equal ..)) (.imp (.cmp true ..) (.equal ..))))
   (.ex _ (.both (.basic (readD ..)) (.ex _ (.both (checkedP ..) (testIP D.hp D.hq _ _ (by decide)))))))

theorem linkedS (s : Env w) (h : D03_08.Same D s) :
    S w s (linkedF D.p D.q) ↔
      Link w D (s 207) (B (s 205) (s 206) (min (s 200) (s 208))) (s 204) := by
  have test (j : M₀) : ((s 200 ≤ s 208 → j = s 200) ∧ (s 208 < s 200 → j = s 208)) ↔
      j = min (s 200) (s 208) := by
    rcases le_or_gt (s 200) (s 208) with a|a
    · simp [a,a.not_gt]
    simp [a,a.not_ge,min_eq_right a.le]
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption))
    [linkedF,witness,sEx,sAnd,sLe,sLt,sImp,sameCode,sEq,cell,sRead,sChecked,sTestI D,test,Link,
      RMReduction.Sum]

/-- The raw record starts at zero and stops at the trimmed length. The quotient record starts at the projected head term and continues through the zero padding. -/
theorem matchTraces {b d t h n u v' x s q}
    (a : TraceSum w (Calc w) b d t 0 (size w t) u v')
    (c' : TraceSum w (OpV D) b d t x n s q)
    (small : size w t ≤ n) (head : Img D h x) :
    Link w D h (B u v' (size w t)) (B s q n) := by
  let r := update (update (update (update D.r 205 u) 206 v') 207 h) 208 (size w t)
  rw [← min_eq_right small]
  refine along w r n s q (linkedP w D)
    (fun i y => Link w D h (B u v' (min i (size w t))) y) ?_ ?_ ?_
  · intro i y
    rw [linkedS w D _ (by simp (disch := decide) [r,D03_08.Same])]
    simp [r]
  · rw [min_eq_left (w.nn _),← a.1,← c'.1]
    have m := head.1.choose_spec.1.2.2.1
    exact ⟨h,⟨m,rowZero w,m,fun i => by simp [applyQ]⟩,head⟩
  · rintro i l ⟨z,g,e⟩
    obtain ⟨y,f,j⟩ := c'.2 i l
    rcases lt_or_ge i (size w t) with lt|ge
    · rw [min_eq_left lt.le] at g
      rw [min_eq_left ((w.discrete ..).mpr lt)]
      obtain ⟨p,k,m⟩ := a.2 i lt
      have im := (desc D k (X := coeff w t i) rfl f.2.1).mpr f
      obtain ⟨v'',o⟩ := calcExists w (p := false) (x := z) g.2.2.1 k.2.2.1
      refine ⟨v'',⟨g.1,m.2.2.1,o.2.2.1,fun n' => ?_⟩,(desc D o (X := B s q i) e im).mpr j⟩
      simp [applyQ,sumEq w g,sumEq w o,sumEq w m,add_assoc]
    · rw [min_eq_right ge] at g
      rw [min_eq_right (ge.trans (le_add_of_nonneg_right zero_le_one))]
      have o : Scale w (coeff w t i) (B b d i) 0 :=
        ⟨f.1,imgRow D f.2.1,rowZero w,fun n' => by simp [applyQ,RMReduction.outside w ge]⟩
      have im := (desc D o (X := coeff w t i) rfl f.2.1).mpr f
      have v'' : RMReduction.Sum w z 0 z :=
        ⟨g.2.2.1,rowZero w,g.2.2.1,fun n' => by simp [applyQ]⟩
      exact ⟨z,g,(desc D v'' (X := B s q i) e im).mpr j⟩

theorem rawTrace {b d t : M₀} (a : Row w t) (g : ∀ i, i < size w t → Row w (B b d i)) :
    ∃ u v', TraceSum w (Calc w) b d t 0 (size w t) u v' := by
  refine traceExists w _ _ _ _ _ _ (checked false) (checkedP false)
    (fun r f i j k hi hj hk => sChecked w r f i j k (by omega) (by omega) (by omega))
    (Row w) (rowZero w) ?_ ?_
  · intro i l u h
    obtain ⟨z,e⟩ := calcExists w (p := true) (x := coeff w t i) (can w a i) (g i l)
    obtain ⟨y,j⟩ := calcExists w (p := false) (x := u) h e.2.2.1
    exact ⟨y,z,e,j⟩
  rintro _ _ _ ⟨_,_,h⟩
  exact h.2.2.1

theorem quotientTrace {g} (p : Presented w D g) {b d t x n : M₀} (a : Row w t)
    (h : Img D x x) (m : ∀ i, i < n → Img D (B b d i) (B b d i)) :
    ∃ s q, TraceSum w (OpV D) b d t x n s q := by
  let F := fun (f : Bool) => op (g (if f then 5 else 4))
  refine traceExists w _ _ _ _ _ _ F (fun _ _ _ _ => .basic (.mem ..)) ?_
    (fun y => Img D y y) h ?_ ?_
  · intro r f i j k _ _ _
    cases f <;> simp [F,op,graphAt,pairMem,RMProjection.sMem,ep,← rel.eq_def,p.act,p.sum]
  · intro i l u e
    obtain ⟨z,j,k,_⟩ := func D (b := true) (x := coeff w t i) (can w a i) (m i l)
    obtain ⟨y,o,_⟩ := func D (b := false) (x := u) e k
    exact ⟨y,z,j,o⟩
  rintro _ _ _ ⟨_,_,_,_,_,_,j⟩
  exact fixed D j


theorem tailData (l n : M₀) :
    ∃ b d, ∀ i, i < n → B b d i = digitAt w l (i+1) := by
  let r := update (fun _ : Nat => dividend w l) 1 (stride w l)
  refine D03.tabulate w r (.basic (readD (v 0) (v 1) (succ (v 14)) (v 15)))
    (fun i y => y = digitAt w l (i+1)) ?_ (fun _ => ⟨_,rfl⟩) n
  intros
  simp [sRead,r,digitAt]

theorem tailRow {l n : M₀} (a : ∀ i, i < n → Canon w true (digitAt w l (i+1))) :
    ∃ t, Row w t ∧ size w t ≤ n ∧ ∀ i, i < n → coeff w t i = digitAt w l (i+1) := by
  obtain ⟨b,d,e⟩ := tailData w l n
  obtain ⟨k,h,m,g⟩ := trim w b d n
  obtain ⟨t,p⟩ := D03.encode w false k b d
  have s := D03.lenEq w (packed w t) p
  have j (i) (l' : i < size w t) : digitAt w t i = B b d i := D03.dataEq w (packed w t) p i l'
  refine ⟨t,?_,s.le.trans h,?_⟩
  · intro i hi
    rw [j i hi]
    refine ⟨(e i (hi.trans_le (s.le.trans h))).symm ▸ a _ (hi.trans_le (s.le.trans h)),fun eq => ?_⟩
    rcases m with rfl|⟨i',hi',e'⟩
    · exact ((w.nn i).not_gt (hi.trans_eq s)).elim
    rwa [add_right_cancel ((eq.trans s).trans hi'.symm)]
  · intro i hi
    rw [← e i hi]
    rcases lt_or_ge i (size w t) with lt|ge
    · rw [coeff,ite_eq_left lt,j i lt]
    rw [RMReduction.outside w ge,g i hi (s.ge.trans ge)]

theorem untrim (t l n : M₀) :
    ∃ y, size w y = n+1 ∧ digitAt w y 0 = l ∧
      ∀ i, i < n → digitAt w y (i+1) = coeff w t i := by
  let r := fun _ : Nat => t
  obtain ⟨a,c',h⟩ := D03.tabulate w r (atP 16 14 15) (fun i z => z = coeff w t i)
    (by intros; simp (disch := decide) [sAt,r]) (fun _ => ⟨_,rfl⟩) n
  obtain ⟨b,d,e,k⟩ := D03.shift w a c' l n
  obtain ⟨y,p⟩ := D03.encode w false (n+1) b d
  have f := D03.dataEq w p (packed w y)
  exact ⟨y,D03.lenEq w (packed w y) p,(f 0 (pos w n)).symm.trans e,
    fun i hi => (f _ ((D03.ltNext w).mpr ((w.discrete ..).mpr hi))).symm.trans
      ((k i hi).trans (h i hi))⟩

def Comb (l y z : M₀) :=
  size w y = size w l ∧
  (∀ i, i < size w l → Canon w true (digitAt w y i)) ∧ Img D z z ∧
  ∃ b d, 0 = B b d 0 ∧ (∀ i, i < size w l →
    ∃ u, OpV D true (digitAt w y i) (digitAt w l i) u ∧
      OpV D false (B b d i) u (B b d (i+1))) ∧ z = B b d (size w l)

def HeadTail (l n b d : M₀) :=
  size w l = n+1 ∧ Img D (digitAt w l 0) (digitAt w l 0) ∧
    ∀ i, i < n → B b d i = digitAt w l (i+1) ∧ Img D (B b d i) (B b d i)

theorem zeroProjection : Img D 0 0 :=
  ⟨reflR D (rowZero w),fun i l => ((w.nn i).not_gt l).elim⟩
theorem leftZero {x : M₀} (a : Img D x x) : OpV D false 0 x x :=
  ⟨zeroProjection w D,a,x,⟨rowZero w,imgRow D a,imgRow D a,fun _ => by simp [applyQ]⟩,a⟩
theorem opUniq {f x y u v'} (a : OpV D f x y u) (b : OpV D f x y v') : u = v' := by
  obtain ⟨_,_,_,h⟩ := func D a.1 a.2.1
  exact (h _ a).trans (h _ b).symm

/-- Transfer a spanning expression to the trimmed coordinates of the reversal. -/
theorem toExp {l y z n b d} (p : HeadTail w D l n b d) (a : Comb w D l y z) :
    ∃ j t, Exp D (digitAt w l 0) n b d z j t := by
  obtain ⟨_,g,_,s,q,e,k,rfl⟩ := a
  rw [p.1] at g k ⊢
  obtain ⟨t,rt,small,ct⟩ := tailRow w (l := y) (n := n)
    (fun i hi => g _ ((D03.ltNext w).mpr ((w.discrete ..).mpr hi)))
  obtain ⟨u,v',raw⟩ := rawTrace w rt (b := b) (d := d) (fun i hi =>
    imgRow D (p.2.2 _ (hi.trans_le small)).2)
  obtain ⟨x,op',j⟩ := k 0 (pos w n)
  rw [← e] at j
  have e' := opUniq w D (leftZero w D (fixed D op'.2.2.choose_spec.2)) j
  obtain ⟨h,hh⟩ := calcExists w (p := true) (x := digitAt w y 0) (g 0 (pos w n)) (imgRow D p.2.1)
  have proj := (desc D hh (X := digitAt w y 0) rfl p.2.1).mpr op'
  obtain ⟨s',q',f⟩ := D03.tabulate w (update (fun _ => s) 1 q)
    (.basic (readD (v 0) (v 1) (succ (v 14)) (v 15)))
    (fun i z' => z' = B s q (i+1)) (by intros; simp [sRead]) (fun _ => ⟨_,rfl⟩) (n+1)
  have tr : TraceSum w (OpV D) b d t x n s' q' := by
    refine ⟨e'.trans (f _ (pos w n)).symm,fun i hi => ?_⟩
    have m := (D03.ltNext w).mpr ((w.discrete ..).mpr hi)
    rw [f _ ((D03.ltNext w).mpr hi.le),f _ m,Step,ct i hi,(p.2.2 _ hi).1]
    exact k _ m
  obtain ⟨c',m,o⟩ := matchTraces w D raw tr small proj
  rw [f n ((D03.ltNext w).mpr le_rfl)] at o
  exact ⟨_,t,⟨rt,small⟩,u,v',raw.1,raw.2,h,hh,c',m,o⟩


/-- Restore trailing zeros and prepend the head coefficient for the independence test. -/
theorem fromExp {g} (p : Presented w D g) {l n b d z j t}
    (a : HeadTail w D l n b d) (f : Exp D (digitAt w l 0) n b d z j t) :
    ∃ y, Comb w D l y z ∧ digitAt w y 0 = j ∧
      ∀ i, i < n → digitAt w y (i+1) = coeff w t i := by
  obtain ⟨⟨rt,small⟩,u,v',start,steps,h,hh,c',m,o⟩ := f
  obtain ⟨x,hx⟩ := existsImg D hh.2.2.1
  obtain ⟨s,q,tr⟩ := quotientTrace w D p (b := b) (d := d) (n := n) rt (fixed D hx)
    (fun i hi => (a.2.2 _ hi).2)
  have raw : TraceSum w (Calc w) b d t 0 (size w t) u v' := ⟨start,steps⟩
  obtain ⟨c'',m',o'⟩ := matchTraces w D raw tr small hx
  have ec := calcUnique m m'
  subst c''
  have last := firstUnique w o o'
  obtain ⟨y,sy,head,tail⟩ := untrim w t j n
  obtain ⟨r',d',e,k⟩ := D03.shift w s q 0 (n+1)
  refine ⟨y,?_,head,tail⟩
  rw [Comb,a.1]
  refine ⟨sy,?_,fixed D o,r',d',e.symm,?_,last.trans (k n ((D03.ltNext w).mpr le_rfl)).symm⟩
  · intro i l'
    rcases D03.splitN w i with rfl|⟨i,rfl⟩
    · rw [head]; exact hh.1
    rw [tail i ((w.discrete ..).mp ((D03.ltNext w).mp l'))]
    exact can w rt i
  · intro i hi
    rw [k i hi]
    rcases D03.splitN w i with rfl|⟨i,rfl⟩
    · rw [head,e,← tr.1]
      exact ⟨x,(desc D hh (X := j) rfl a.2.1).mp hx,leftZero w D (fixed D hx)⟩
    have lt := (w.discrete ..).mp ((D03.ltNext w).mp hi)
    rw [tail _ lt,← (a.2.2 _ lt).1,k _ ((D03.ltNext w).mpr lt.le)]
    exact tr.2 _ lt

theorem basisTransfer {g} (p : Presented w D g) {l : M₀} (t : Nat) (s : Proper w D t)
    (inside' : ∀ i, i < size w l → belongs w t (digitAt w l i))
    (span' : ∀ y, belongs w t y → ∃ c', Comb w D l c' y)
    (free' : ∀ c', Comb w D l c' 0 → ∀ i, i < size w c' → digitAt w c' i = 0) :
    ∃ x n b d, belongs w t x ∧ (∀ i, i < n → belongs w t (B b d i)) ∧
      (∀ y, belongs w t y → ∃ j u, Exp D x n b d y j u) ∧
      ∀ j u, Exp D x n b d 0 j u → j = 0 ∧ u = 0 := by
  rcases D03.splitN w (size w l) with e|⟨n,e⟩
  · obtain ⟨z,h,nz⟩ := s.2.2.1
    obtain ⟨_,_,_,_,b,d,a,_,k⟩ := span' z h
    rw [e] at k
    exact (nz (k.trans a.symm)).elim
  obtain ⟨b,d,k⟩ := tailData w l n
  have m := inside' 0 (by rw [e]; exact pos w n)
  have r (i) (hi : i < n) : belongs w t (B b d i) := by
    rw [k _ hi]
    exact inside' _ (by rw [e]; exact (D03.ltNext w).mpr ((w.discrete ..).mpr hi))
  have h : HeadTail w D l n b d :=
    ⟨e,(s.2.1 _ m).1,fun i hi => ⟨k _ hi,(s.2.1 _ (r _ hi)).1⟩⟩
  refine ⟨_,n,b,d,m,r,fun y hy => ?_,fun j u f => ?_⟩
  · obtain ⟨c',a⟩ := span' y hy
    exact toExp w D h a
  · obtain ⟨y,a,z,g'⟩ := fromExp w D p h f
    have l' := a.1.trans e
    refine ⟨z.symm.trans (free' y a 0 (by rw [l']; exact pos w n)),?_⟩
    apply rowExt w f.1.1 (rowZero w)
    intro i
    rw [RMReduction.outside w (x := 0) (by rw [sizeZero]; exact w.nn _)]
    rcases lt_or_ge i n with lt|ge
    · rw [← g' i lt]
      exact free' y a _ (by rw [l']; exact (D03.ltNext w).mpr ((w.discrete ..).mpr lt))
    exact RMReduction.outside w (f.1.2.trans ge)
end Records


set_option maxHeartbeats 1200000
theorem xLoop (i j : Nat) (a : Formula) (h : i ≠ j) :
    X U r τ (boundedAll true i (v j) a) ↔
      ∀ m, m < r j → X U (update r i m) τ a := by
  change X U r τ (.all i (.imp (lt (v i) (v j)) a)) ↔ _
  simp [xAll,xImp,xLt,h.symm]

theorem xEntry (l i x : Nat) (hl : l < 16) (hi : i < 16) (hx : x < 16) :
    X U r τ (RMVector.entry l i x) ↔ r i < size W (r l) ∧ r x = digitAt W (r l) (r i) := by
  rw [pureX _ _ _ _ (by rfl),sEntry _ _ _ _ _ hl hi hx]

theorem xRead (b d i y : Tm) :
    X U r τ (read b d i y) ↔ E W r y = RMGraphs.entry W (E W r b) (E W r d) (E W r i) := by
  rw [pureX _ _ _ _ (by rfl),sRead]

theorem xList (s l : Nat) (hl : l < 10) :
    X U r τ (listIn s l 9) ↔ r 9 = size W (r l) ∧
      ∀ i, i < r 9 → belongs W (τ s) (digitAt W (r l) i) := by
  rw [listIn,xAnd,pureX U r τ (lengthIs l 9) (by rfl),sLen _ _ _ _ (by omega) (by decide)]
  simp (disch := omega) [xLoop,witness,xEx,xAnd,xEntry,xHold,update_of_ne]
  grind

include P in
theorem xComb (z : r 2 = 0) :
    X U r τ combination ↔ Comb W A (r 6) (r 7) (r 8) ∧
      (∀ i, i < size W (r 6) → Img A (digitAt W (r 6) i) (digitAt W (r 6) i)) := by
  simp (disch := decide) [combination,witness,xEx,xAnd,xList,xHold,P.vecSet,P.fieldSet,
    xLoop,sumStep,xOp,P.act,P.sum,xEntry,xRead,z,Comb]
  constructor
  · rintro ⟨a,⟨e,g⟩,m,b,d,h,s,f⟩
    exact ⟨⟨e.symm,g,m,b,d,h,fun i l => (s i l).2.2,f⟩,a⟩
  · rintro ⟨⟨e,g,m,b,d,h,s,f⟩,a⟩
    exact ⟨a,⟨e.symm,g⟩,m,b,d,h,fun i l => ⟨l,l.trans_eq e.symm,s i l⟩,f⟩


theorem writeFinite (hp : 2 ∉ A.p.fs) (hq : 2 ∉ A.q.fs) (t : Nat)
    (x n b d : N)
    (h : belongs W t x ∧ (∀ i, i < n → belongs W t (RMGraphs.entry W b d i)) ∧
      (∀ y, belongs W t y → ∃ j u, Exp A x n b d y j u) ∧
      ∀ j u, Exp A x n b d 0 j u → j = 0 ∧ u = 0) :
    X U A.r (update id 2 t) (.ex 240 (.ex 241 (.ex 242 (.ex 243 (finite A.p A.q))))) := by
  have fresh : 2 ∉ (coordinates A.p A.q 220).fs := by
    simp only [coordinates,expansion,witness,Formula.ex,Formula.conj,Formula.fs,
      Finset.mem_union,not_or,freshImage _ _ hp hq]
    repeat' apply And.intro
    all_goals decide
  have j (s : Env W) (e : D03_08.Same A s) :
      X U s (update id 2 t) (coordinates A.p A.q 220) ↔
        Exp A (s 240) (s 241) (s 242) (s 243) (s 220) (s 230) (s 231) :=
    (untouched U s t _ fresh).trans (sExp A s e 220 (by decide) false)
  have k (s : Env W) : X U s (update id 2 t) (nullQ 230) ↔ s 230 = 0 :=
    (pureX _ _ _ _ (by rfl)).trans (sNull _ _ _ (by decide))
  simp only [xEx]
  refine ⟨x,n,b,d,?_⟩
  have a : D03_08.Same A A.r := rfl
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption))
    [finite,xAnd,xHold,xLoop,witness,xEx,cell,xRead,xAll,xImp,emptyRow,xEq,k,j]
  exact h


theorem finiteTransfer (hp : 2 ∉ A.p.fs) (hq : 2 ∉ A.q.fs) : FinBridge U A := by
  intro s g p z v0 h fb
  obtain ⟨l,a⟩ := (xEx ..).mp fb
  have f := ((xAnd ..).mp ((xAnd ..).mp a).2)
  have m := f.1
  have n := f.2
  have c' (ρ : Env W) (e : ρ 2 = 0) := xComb U ρ g A p e
  have c1 (i j : N) := c' (update (update (update s 6 l) 8 i) 7 j) (by simp [v0])
  have c2 (i j : N) := c' (update (update (update s 6 l) 7 i) 8 j) (by simp [v0])
  simp (disch := decide)
    [spans,inSpan,within,xAnd,xEx,xAll,xImp,xHold,xList,c1] at n
  simp (disch := decide)
    [RMVector.independent,xAnd,xEx,xAll,xImp,xSame,xEntry,xList,c2,z,p.vecSet] at m
  have b : ∀ i, i < size W l → belongs W (g 6) (digitAt W l i) := n.1
  have span' (y) (hy : belongs W (g 6) y) : ∃ t, Comb W A l t y := by
    exact (n.2 y hy).1
  have ind (t) (k : Comb W A l t 0) (i) (hi : i < size W t) : digitAt W t i = 0 := by
    exact m.2 t 0 k m.1 v0.symm i hi
  obtain ⟨x,len,d,e,y⟩ := basisTransfer W A p (g 6) h b span' ind
  exact writeFinite U A hp hq _ x len d e y

theorem subspaces : Expected :=
  finish reverseWeak (reverseStrong (fun V D => finiteTransfer V D))

end
end PC2D1.FND05.D03_09
