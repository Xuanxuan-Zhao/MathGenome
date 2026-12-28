import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperLevelRecognition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperForcedTests
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperLevels
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Proper
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorRegularity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MasterCriteria
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ProperForcedTests
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ProperLevelRecognition
open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02.ProperLevels
open Core Core.Forcing Core.Names Core.ForcingSyntax
open Specs.JointFoundations.FND02.ProperLevels
open Specs.JointFoundations.FND02.SmallNames (regularUncountable)
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
variable (s : α → A) (K : SyntaxPrograms.{w})

private theorem evalReal (f x y : α) :
    @Formula.Realize L A (interpret E) α (Core.eval f x y) s ↔ graphValue E (s f) (s x) (s y) :=
  (graphFormulas E s f x y).2.1

private theorem pairReal (x y z : α) :
    @Formula.Realize L A (interpret E) α (pair x y z) s ↔ kuratowski E (s x) (s y) (s z) :=
  (graphFormulas E s x y z).1

private theorem fnReal (f x : α) :
    @Formula.Realize L A (interpret E) α (functionGraph f x) s ↔ graphOn E (s f) (s x) :=
  (graphFormulas E s f x x).2.2.1

private theorem countReal (x : α) :
    @Formula.Realize L A (interpret E) α (countF x) s ↔ atMostCountable E (s x) := by
  let _ := interpret E
  simp only [countF,Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,Core.successor,
    Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,Formula.realize_sup,
    Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim,Omega.leastInductive,
    Omega.inductiveSet,Omega.voidSet,Omega.nextSet,Omega.incl,fnReal,evalReal,atMostCountable]

private theorem edgesReal (x y : α) :
    @Formula.Realize L A (interpret E) α (edgesF x y) s ↔
      Core.Forcing.membershipGraph E (s x) (s y) := by
  let _ := interpret E
  simp only [edgesF,univClause,existClause,Formula.realize_inf,Formula.realize_iff,memReal,
    pairReal,Option.elim,Core.Forcing.membershipGraph]

private theorem modelReal (P R k N : α) :
    @Formula.Realize L A (interpret E) α (modelF K.val P R k N) s ↔
      properModel E K (s P) (s R) (s k) (s N) := by
  let _ := interpret E
  simp only [modelF,properModel,Core.satisfies,existClause,Formula.realize_inf,memReal,
    countReal,edgesReal,Formula.realize_relabel,Option.elim]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun h => exists_congr fun f => exists_congr fun g => ?_
  apply and_congr
  · apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl
  · refine and_congr_right fun _ => and_congr_right fun _ => ?_
    apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl

private theorem masterReal (P R N q : α) :
    @Formula.Realize L A (interpret E) α (masterF P R N q) s ↔
      master E (s P) (s R) (s N) (s q) := by
  let _ := interpret E
  simp only [masterF,denseF,openF,predenseF,compatibleF,Core.subset,Core.ball,Core.bex,
    univClause,existClause,Formula.realize_inf,Formula.realize_imp,Formula.realize_iff,
    memReal,evalReal,Option.elim,master,dense,isOpen,predenseBelow,compatible,stronger,Omega.incl]

private theorem localReal (P R k : α) :
    @Formula.Realize L A (interpret E) α (localF K.val P R k) s ↔
      atLevel E K (s P) (s R) (s k) := by
  let _ := interpret E
  simp only [localF,Core.ball,univClause,existClause,Formula.realize_imp,Formula.realize_inf,
    modelReal _ K,memReal,masterReal,evalReal,Option.elim,atLevel,stronger]

theorem formulas_conditional : formulas_type.{w} := by
  intro M _ e J
  let _ := interpret e
  have one {β : Type} (v : β → M) (i : β) :
      v ∘ (![i] : Fin 1 → β) = ![v i] := by funext j; fin_cases j; rfl
  constructor
  · intro β v P R
    simp only [Core.satisfies,properF,existClause,Formula.realize_inf,Formula.realize_relabel,
      univClause,Formula.realize_imp,memReal,localReal _ J,one,Option.elim,proper,atLevel]
  · intro v
    simp only [Core.satisfies,testF,Formula.realize_inf,Formula.realize_relabel,one,localReal _ J]

-- Actual extensions of preorder stages
open Core.Reduction ExtensionProof NameProof
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private Reduction.sameValue from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private TwoStep.pack from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private AtomicProof.regularity from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
variable {C : Atomic.Codes} {N : Names.Codes}

theorem actualOfDefinitions (law : laws (M := ZFSet.{u}) Vmem N)
    (defs : SmallNamesProof.Definitions.{u} C N)
    {M : ZFSet.{u}} [Nonempty ↥M] (tr : transSet Vmem M) (z : modelsZF (B M))
    (m : laws (B M) N) (ab : absolute Vmem N M)
    (cl : ∀ P R, Atomic.clauses (B M) C P R)
    (J : SyntaxPrograms.{u+1}) : actual C N J M := by
  intro k P R q s pre ex nq ns stage G gen
  obtain ⟨o,top⟩ := ex
  obtain ⟨t,chk,nt,forced⟩ := stage o top
  have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  obtain ⟨p,hp⟩ := g.1.2.1
  have og : o.val ∈ G := g.1.2.2.1 p hp o top.1 (top.2 p (g.1.1 p hp))
  obtain ⟨Q,S,f,j,pos,corr⟩ := Reduction.quotientOrder _ z P R o pre top
  obtain ⟨a,fa⟩ := (j.fn.1.1 o).mp top.1
  have ord := (ExternalGround.groundPoset M tr Q S a).mp (pos a fa)
  obtain ⟨d,b,trans⟩ := Reduction.transport.{u+1}
  obtain ⟨mapsF,inv⟩ := trans _ z P R Q S f pre j
  obtain ⟨H,genH,he⟩ := TwoStep.pack tr Q S _ ((corr.2.2.2.1 _ g.1).2.2.mp g)
  have ah : a.val ∈ H := (Set.ext_iff.mp he a).mpr ⟨o,og,fa⟩
  let v : Fin 3 → ↥M := ![q,s,t]
  have nv : ∀ i, isName (B M) P (v i) := by
    intro i
    fin_cases i
    · exact nq
    · exact ns
    · exact nt
  choose u hu using fun i => (mapsF.1.1 (v i)).exists
  have nameAbs (D x : ↥M) : isName (B M) D x ↔ name Vmem N D.val x.val :=
    (m.1 D x).symm.trans (ab.1 D x)
  have nu (i) := (nameAbs Q _).mp (mapsF.1.2 _ _ (nv i) (hu i)).1
  obtain ⟨code,T,sub,support⟩ := defs (testF J.val)
  have truthQ := (support M tr (fun σ h => z σ (sub h))).2 Q S a.val ord u nu
  have forceQ := (inv C (cl P R) (cl Q S) (testF J.val) v u
    (fun i => ⟨nv i,hu i⟩) o a fa).mp (forced o top.1)
  obtain ⟨W,ext,w,vw,tw⟩ := (truthQ.2.2.1 H genH).mpr ⟨a,ah,forceQ⟩
  have eqv := Reduction.sameValue tr z law j mapsF.1 g.1 he
  have ev (i) : val Vmem N G (v i).val (w i).val := by
    obtain ⟨r,hr,_⟩ := (law.2.2.2.2.1 G).1 (v i).val
    exact eqv r _ _ (nv i) (hu i) _ hr (vw i) ▸ hr
  have levelEq : (w 2).val = k.val :=
    ((law.2.2.2.2.1 G).1 t.val).unique (ev 2)
      (checkFacts ambient law P.val o.val G top.1 og k.val t.val ((ab.2.1 o k t).mp chk)).2
  let : Nonempty ↥W := ⟨w 2⟩
  have tests := ((formulas_conditional (B W) J).2 w).mp tw
  have ew : (![w 0,w 1,w 2] : Fin 3 → ↥W) = w := by funext i; fin_cases i <;> rfl
  refine ⟨W,?_,w 0,w 1,w 2,ev 0,ev 1,levelEq,tests.1,?_,?_,tests.2.2.2⟩
  · intro y
    refine (ext y).trans ?_
    constructor
    · rintro ⟨x,hx,nx,vx⟩
      let X : ↥M := ⟨x,hx⟩
      have nX := (nameAbs Q X).mpr nx
      obtain ⟨Y,l,_⟩ := mapsF.2.1.1 X
      have nY := (mapsF.2.1.2 _ _ nX l).1
      obtain ⟨r,vr,_⟩ := (law.2.2.2.2.1 G).1 Y.val
      exact ⟨Y.val,Y.property,(nameAbs P Y).mp nY,
        eqv r Y X nY (mapsF.2.2 X Y nX l) y vr vx ▸ vr⟩
    · rintro ⟨x,hx,nx,vx⟩
      let X : ↥M := ⟨x,hx⟩
      have nX := (nameAbs P X).mpr nx
      obtain ⟨Y,l,_⟩ := mapsF.1.1 X
      obtain ⟨r,vr,_⟩ := (law.2.2.2.2.1 H).1 Y.val
      exact ⟨Y.val,Y.property,(nameAbs Q Y).mp (mapsF.1.2 _ _ nX l).1,
        (eqv y X Y nX l r vx vr).symm ▸ vr⟩
  · rw [ew]; exact tests.2.1
  · rw [ew]; exact tests.2.2.1

open HProof SmallNamesProof
open Core.Iterations

private lemma upper (z : modelsZF E) {a b : A} (ha : isOrdSet E a) (hb : isOrdSet E b) :
    ∃ c, isOrdSet E c ∧ ∀ k, isOrdSet E k → E c k → E a k ∧ E b k := by
  rcases (ordinalComparison E z a b ha hb).1 with l|rfl|l
  · exact ⟨b,hb,fun _ h u => ⟨h.1 _ u _ l,u⟩⟩
  · exact ⟨a,ha,fun _ _ u => ⟨u,u⟩⟩
  · exact ⟨a,ha,fun _ h u => ⟨u,h.1 _ u _ l⟩⟩

/-- A single ordinal bound on the hereditary sizes of a finite tuple of parameters. -/
theorem hereditaryBound (z : modelsZF E) (ac : satisfies E choiceAx default) (xs : List A) :
    ∃ b, isOrdSet E b ∧ ∀ k, E b k → Reg E k → ∀ x ∈ xs, InH E k x := by
  induction xs with
  | nil =>
    obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E z
    exact ⟨o,(omegaInitial z ac ho).1,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha,h⟩ := ih
    obtain ⟨t,ht,_⟩ := closureExists E z x
    obtain ⟨b,⟨cb,_⟩,_⟩ := cardinalExists E z ac t
    obtain ⟨c,hc,u⟩ := upper z ha cb.1
    refine ⟨c,hc,?_⟩
    intro k ck r y hy
    obtain ⟨w,d⟩ := dataOfReg z ac r
    obtain ⟨ak,bk⟩ := u k d.hk.1 ck
    rcases List.mem_cons.mp hy with rfl|l
    · exact (realH d ![y,k] 0 1 rfl).mpr ⟨t,ht,b,cb,bk⟩
    · exact h k ak r y l

theorem regularCover (z : modelsZF E) (ac : satisfies E choiceAx default)
    {a : A} (ha : isOrdSet E a) (xs : List A) :
    ∃ k, E a k ∧ Reg E k ∧ ∀ x ∈ xs, InH E k x := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E z
  obtain ⟨b,hb,h⟩ := hereditaryBound z ac xs
  obtain ⟨c,hc,f⟩ := upper z ha hb
  obtain ⟨d,hd,g⟩ := upper z hc (omegaInitial z ac ho).1
  obtain ⟨k,dk,ik,inf,reg⟩ := regularAbove E z ac d hd
  obtain ⟨ck,ok⟩ := g k ik.1 dk
  obtain ⟨ak,bk⟩ := f k ik.1 ck
  have r : Reg E k := (regularReal ![k] 0).mpr ⟨⟨ik,inf⟩,reg,o,ho,ok⟩
  exact ⟨k,ak,r,h k bk r⟩

/-- Every sufficiently large enclosing level contains the selected Hχ. -/
theorem enclosingBound (z : modelsZF E) (ac : satisfies E choiceAx default)
    {k : A} (r : Reg E k) :
    ∃ H b, satisfies E (hLevel 0 1) ![k,H] ∧ isOrdSet E b ∧
      ∀ θ, E b θ → Reg E θ → InH E θ H := by
  obtain ⟨w,d⟩ := dataOfReg z ac r
  obtain ⟨H,l⟩ := level d
  obtain ⟨b,hb,h⟩ := hereditaryBound z ac [H]
  exact ⟨H,b,(levelReal d l ![k,H] 0 1 rfl).mpr rfl,hb,fun θ e t => h θ e t H (by simp)⟩

open DecisionProof SyntaxProof
open private code CodesFor atF atReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private useOne oneReal nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private Iterations.Construction.stageF Iterations.Construction.stageReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations

local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "u5" x:max => some (some (some (some (some (x)))))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))

private def stageTestF (N : Names.Codes) (t : TupleForm 6) (k P R q r : α) : Form α :=
  univ ((mem v0 (some P) ⊓ ball (some P) (Core.eval (u2 R) v0 v1)).imp
    (exist (useOne N.checkF v1 (u2 k) v0 ⊓ (app nameCode Fin.elim0 (u2 P) v0 ⊓
      ball (u2 P) (atF t (u3 P) (u3 R) v0 (u3 q) (u3 r) v1)))))

private lemma stageTestReal {t : TupleForm 6} (h : CodesFor.{w} C (testF K.val) t)
    (k P R q r : α) :
    @Formula.Realize L A (interpret E) α (stageTestF N t k P R q r) s ↔
      stageTest E K C N (s k) (s P) (s R) (s q) (s r) := by
  let _ := interpret E
  simp only [stageTestF,univClause,existClause,Formula.realize_imp,Formula.realize_inf,
    Core.ball,memReal,evalReal,oneReal,nameAt,atReal h,Option.elim,stageTest,greatest,
    stronger,check,Specs.JointFoundations.FND02.Decisions.forced]

def above (E : A → A → Prop) (J : SyntaxPrograms.{w}) (C : Atomic.Codes) (N : Names.Codes)
    (Q S F i b : A) :=
  ∀ P R D q r, stage E F i P R D → graphValue E Q i q → graphValue E S i r →
    ∀ k, E b k → Reg E k → stageTest E J C N k P R q r

private def aboveF (N : Names.Codes) (t : TupleForm 6) (Q S F i b : α) : Form α :=
  univ (univ (univ (univ (univ
    ((Iterations.Construction.stageF (u5 F) (u5 i) v4 v3 v2).imp
      ((Core.eval (u5 Q) (u5 i) v1).imp ((Core.eval (u5 S) (u5 i) v0).imp
        (univ ((mem (some (u5 b)) v0).imp ((regAt v0).imp
          (stageTestF N t v0 (some v4) v4 v2 v1)))))))))))

theorem aboveDef (C : Atomic.Codes) (N : Names.Codes) (Q S F : A) :
    Reflection.Def₂ E (above E K C N Q S F) := by
  obtain ⟨t,h⟩ := code.{w} C (testF K.val)
  intro β x y
  refine ⟨Fin 5,inferInstance,aboveF N t 0 1 2 3 4,
    ![.inr Q,.inr S,.inr F,.inl x,.inl y],?_⟩
  intro v
  let _ := interpret E
  simp only [Core.satisfies,aboveF,univClause,Formula.realize_imp,
    Iterations.Construction.stageReal,evalReal,memReal,regAtReal,stageTestReal _ K h,Option.elim]
  rfl

/-- The individual ordinal thresholds need not initially be supplied as a set.
Use internal Replacement on their least values. -/
theorem uniformLevel (z : modelsZF E) (ac : satisfies E choiceAx default)
    (a Q S T F : A)
    (bounds : ∀ i, E i a → ∃ b, isOrdSet E b ∧ above E K C N Q S F i b) :
    ∃ k, suitable E K C N a Q S T F k := by
  obtain ⟨b,hb,test⟩ := Reflection.collect z a (aboveDef K C N Q S F) bounds (by
    intro i _ x y _ _ xy hx P R D q r st g h k yk reg
    obtain ⟨w,d⟩ := dataOfReg z ac reg
    exact hx P R D q r st g h k (d.hk.1.1 y yk x xy) reg)
  obtain ⟨k,bk,r,sm⟩ := regularCover z ac hb [a,Q,S,T,F]
  refine ⟨k,r,fun x hx => sm x (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx),?_⟩
  intro i hi P R D q s st g h
  exact test i hi P R D q s st g h k bk r

open BasicProof FormulaTruth
open Specs.JointFoundations.FND02 (forcingConclusion extensionFacts)
open Specs.JointFoundations.FND02.Decisions (forced)
open private TruthProof.transfer from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private evaluate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

def thresholdF (J : Truth.Programs) : TupleForm 3 :=
  univ ((mem (some 2) v0).imp (((regularCardinal (0 : Fin 1)).relabel ![v0]).imp
    (localF J (some 0) (some 1) v0)))

lemma thresholdReal (P R b : A) :
    satisfies E (thresholdF K.val) ![P,R,b] ↔
      ∀ k, E b k → satisfies E (regularCardinal 0) ![k] → atLevel E K P R k := by
  let _ := interpret E
  simp only [Core.satisfies,thresholdF,univClause,Formula.realize_imp,memReal,
    Formula.realize_relabel,localReal _ K,Option.elim]
  apply forall_congr'
  intro k
  have e : (fun i : Option (Fin 3) => i.elim k ![P,R,b]) ∘ (![none] : Fin 1 → _) = ![k] := by
    funext i; fin_cases i; rfl
  rw [← e]
  rfl

def succeeds (E : A → A → Prop) (J : SyntaxPrograms.{w}) (C : Atomic.Codes) (N : Names.Codes)
    (P R o q s p b : A) :=
  ∀ k, E b k → Reg E k → InH E k P → InH E k q → InH E k s →
    ∀ c, check E N o k c → ∃ r, E r P ∧ stronger E R r p ∧ forced E C (testF J.val) P R q s c r

def localBound (E : A → A → Prop) (J : SyntaxPrograms.{w}) (C : Atomic.Codes) (N : Names.Codes)
    (P R o q s p : A) :=
  isForcing E P R o → isName E P q → isName E P s → E p P →
    forces E C P R Set.univ ![q,s] (parse (properF J.val (0 : Fin 2) 1)) Fin.elim0 p →
    ∃ b, PreOrd E b ∧ succeeds E J C N P R o q s p b

private theorem ordUp {W : ZFSet.{u}} (tw : transSet Vmem W) {x : ↥W}
    (h : isOrdSet (B W) x) : isOrdSet Vmem x.val := by
  have tr {y : ↥W} (hy : transSet (B W) y) : transSet Vmem y.val := by
    intro a ha b hb
    have aw := tw _ y.property _ ha
    exact hy ⟨a,aw⟩ ha ⟨b,tw _ aw _ hb⟩ hb
  exact ordOfTransitiveMembers ambient (tr h.1) fun a ha =>
    tr (ordMember h (i := ⟨a,tw _ x.property _ ha⟩) ha).1

private theorem ordDown {M : ZFSet.{u}} {x : ↥M} (h : isOrdSet Vmem x.val) :
    PreOrd (B M) x :=
  ⟨fun _ ha _ hb => h.1 _ ha _ hb,fun _ ha _ hb _ hc => (ordMember h ha).1 _ hb _ hc⟩

variable {M : ZFSet.{u}} [Nonempty ↥M]

open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
private theorem inHSlots (v : α → A) (i j : α) :
    satisfies E (Core.memHLevel i j) v ↔ InH E (v j) (v i) := by
  let _ := interpret E
  simp only [InH,Core.satisfies,Core.memHLevel,existClause,Formula.realize_inf,Core.unordered,
    univClause,Formula.realize_iff,memReal,Formula.realize_sup,eqReal,Core.bex,
    tcReal,realCard,Option.elim]
  rfl

private theorem localBoundOfTruth (J : SyntaxPrograms.{u+1})
    (tr : transSet Vmem M) [Countable ↥M] (cl : Closed M)
    (l : laws (M := ZFSet.{u}) Vmem N) (m : laws (B M) N) (ab : absolute Vmem N M)
    (ex : extensionFacts N M) (sem : semantics N M)
    {f g h} (fp : forcingConclusion C N (properF J.val (0 : Fin 2) 1) f M)
    (fb : forcingConclusion C N (thresholdF J.val) g M)
    (ft : forcingConclusion C N (testF J.val) h M)
    (P R o q s p : ↥M) : localBound (B M) J C N P R o q s p := by
  intro pos nq ns hp properForced
  have po := (ExternalGround.groundPoset M tr P R o).mp pos
  have nq' := (ab.1 P q).mp ((m.1 P q).mpr nq)
  have ns' := (ab.1 P s).mp ((m.1 P s).mpr ns)
  obtain ⟨G,gen,pg⟩ := genericThrough M _ _ o.val p.val P.property po hp
  obtain ⟨W,ext,tw,inc,_,ords⟩ := ex _ _ o.val G P.property R.property po gen.1
  have ctx : Context N M P R o.val G W := ⟨tr,cl,l,po,gen,ext,tw,inc⟩
  obtain ⟨x,vx⟩ := ctx.value (x := q) nq'
  obtain ⟨y,vy⟩ := ctx.value (x := s) ns'
  let : Nonempty ↥W := ⟨x⟩
  have pr := (ctx.truth fp ![q,s] ![x,y] (by
    intro i; fin_cases i
    · exact nq'
    · exact ns') (by
    intro i; fin_cases i
    · exact vx
    · exact vy)).mpr ⟨p,pg,properForced⟩
  obtain ⟨b,ob,bd⟩ := ((formulas_conditional (B W) J).1 ![x,y] 0 1).mp pr
  have bo := ordUp tw (((ordinalRealize (B W) ![b] 0).2.1).mp ob)
  let a : ↥M := ⟨b.val,(ords b.val bo).mp b.property⟩
  obtain ⟨d,hd,_⟩ := (m.2.2.1 o).1 a
  have chk := (ab.2.1 o a d).mp hd
  have nd := (evaluate ambient l).1 _ _ po.2.1 _ _ chk
  have names (c : ↥M) (nc : Nm N P c) :
      ∀ i, Nm N P ((![q,s,c] : Fin 3 → ↥M) i) := by
    intro i; fin_cases i
    · exact nq'
    · exact ns'
    · exact nc
  obtain ⟨u,ug,fu⟩ := (ctx.truth fb ![q,s,d] ![x,y,b] (names d nd) (by
    intro i; fin_cases i
    · exact vx
    · exact vy
    · exact (checkFacts ambient l P.val o.val G po.2.1 ctx.topMem _ _ chk).2)).mp
      ((thresholdReal J x y b).mpr bd)
  have fil := (TruthProof.transfer tr P R o.val G po gen).2.1
  obtain ⟨r,rg,rp,ru⟩ := fil.2.2.2 p pg u ug
  have hr := fil.1 r rg
  refine ⟨a,ordDown (x := a) bo,?_⟩
  intro k ak reg pk qk sk c ck
  have cc := (ab.2.1 o k c).mp ck
  have nc := (evaluate ambient l).1 _ _ po.2.1 _ _ cc
  refine ⟨r,hr,rp,((ft P R o.val po ![q,s,c] (names c nc)).2.2.2 inferInstance r hr).mpr ?_⟩
  intro H genH rh
  have uh := (TruthProof.transfer tr P R o.val H po genH).2.1.2.2.1 r rh u (fil.1 u ug) ru
  obtain ⟨U,extU,tu,incU,_⟩ := ex _ _ o.val H P.property R.property po genH.1
  have j : Context N M P R o.val H U := ⟨tr,cl,l,po,genH,extU,tu,incU⟩
  obtain ⟨v,vq⟩ := j.value (x := q) nq'
  obtain ⟨w,vs⟩ := j.value (x := s) ns'
  let : Nonempty ↥U := ⟨v⟩
  have t := (j.truth fb ![q,s,d] ![v,w,lift j a] (names d nd) (by
    intro i; fin_cases i
    · exact vq
    · exact vs
    · exact (checkFacts ambient l P.val o.val H po.2.1 j.topMem _ _ chk).2)).mpr ⟨u,uh,fu⟩
  obtain ⟨regU,sm⟩ := sem P R o k H U j reg pk (lift j k) rfl
  have step := (thresholdReal J v w (lift j a)).mp t (lift j k) ak
    (show satisfies (B U) (regularCardinal 0) ![lift j k] from
      (show satisfies (B U) (regularCardinal 0) ![lift j k] ∧ _ from
        (@Formula.realize_inf L _ (interpret (B U)) _ _ _ _).mp regU).1)
  refine ⟨U,extU,![v,w,lift j k],?_,((formulas_conditional (B U) J).2 _).mpr
    ⟨regU,?_,?_,step⟩⟩
  · intro i; fin_cases i
    · exact vq
    · exact vs
    · exact (checkFacts ambient l P.val o.val H po.2.1 j.topMem _ _ cc).2
  · apply (inHSlots _ _ _).mpr
    exact (show InH (B U) (lift j k) v from (sm v).mpr ⟨q,⟨nq,qk⟩,vq⟩)
  · apply (inHSlots _ _ _).mpr
    exact (show InH (B U) (lift j k) w from (sm w).mpr ⟨s,⟨ns,sk⟩,vs⟩)

open private posF posReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private ambientChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets

private def successF (N : Names.Codes) (t : TupleForm 6) (P R o q s p b : α) : Form α :=
  univ ((mem (some b) v0 ⊓ regAt v0 ⊓ memAt (some P) v0 ⊓
    memAt (some q) v0 ⊓ memAt (some s) v0).imp
    (univ ((useOne N.checkF (u2 o) v1 v0).imp
      (bex (u2 P) (Core.eval (u3 R) v0 (u3 p) ⊓
        atF t (u3 P) (u3 R) v0 (u3 q) (u3 s) v1)))))

private theorem successReal {t : TupleForm 6} (h : CodesFor.{w} C (testF K.val) t)
    (P R o q a p b : α) :
    @Formula.Realize L A (interpret E) α (successF N t P R o q a p b) s ↔
      succeeds E K C N (s P) (s R) (s o) (s q) (s a) (s p) (s b) := by
  let _ := interpret E
  simp only [successF,univClause,Core.bex,existClause,Formula.realize_imp,Formula.realize_inf,
    memReal,evalReal,regAtReal,memAtReal,oneReal,atReal h,Option.elim,and_imp,succeeds,
    Reg,InH,stronger,check]

private theorem preReal (b : α) :
    @Formula.Realize L A (interpret E) α (boundedOrdinal b) s ↔ PreOrd E (s b) :=
  (ordinalRealize E s b).2.2

private theorem boundCode (C : Atomic.Codes) (N : Names.Codes) :
    ∃ t : TupleForm 6, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) (v : Fin 6 → A),
      Core.truth E t v ↔ localBound E K C N (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  obtain ⟨t,h⟩ := code.{w} C (testF K.val)
  obtain ⟨f,hf⟩ := forcingFormula.{w} C (parse (properF K.val (0 : Fin 2) 1))
    (0 : Fin 6) 1 5 ⊤ ![3,4] Fin.elim0
  refine ⟨(posF 0 1 2 ⊓ app nameCode Fin.elim0 0 3 ⊓ app nameCode Fin.elim0 0 4 ⊓
    mem 5 0 ⊓ f).imp (exist (boundedOrdinal v0 ⊓
      successF N t (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) v0)),?_⟩
  intro A _ E v
  let _ := interpret E
  have e : v ∘ ![3,4] = ![v 3,v 4] := by funext i; fin_cases i <;> rfl
  have d : {x | satisfies E (⊤ : Form (Option (Fin 6))) (fun i => i.elim x v)} = Set.univ := by
    ext; simp [Core.satisfies]
  have a := hf E v
  rw [d,e,Subsingleton.elim (v ∘ (Fin.elim0 : Fin 0 → Fin 6)) (Fin.elim0 : Fin 0 → A)] at a
  unfold Core.satisfies at a
  simp only [Core.truth,Formula.realize_imp,Formula.realize_inf,posReal,memReal,nameAt,
    a,existClause,preReal,successReal _ K h,Option.elim,and_imp,localBound]

def hasBounds (E : A → A → Prop) (J : SyntaxPrograms.{w}) (C : Atomic.Codes) (N : Names.Codes) :=
  ∀ P R o q s p, localBound E J C N P R o q s p

theorem boundTransfer (J : SyntaxPrograms.{u+1})
    (r : Specs.JointFoundations.FND02.Decisions.result (A := ZFSet.{u}) Vmem C N)
    (base : BaseLaws.{u} C N) (defs : Definitions.{u} C N) :
    hasBounds (A := ZFSet.{u}) Vmem J C N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
      satisfies (B M) choiceAx default → hasBounds (B M) J C N := by
  classical
  obtain ⟨_,sp⟩ := defs (properF J.val (0 : Fin 2) 1)
  obtain ⟨_,sb⟩ := defs (thresholdF J.val)
  obtain ⟨_,st⟩ := defs (testF J.val)
  obtain ⟨S,hS,run⟩ := FormulaTruth.join closedSupport (FormulaTruth.join base
    (FormulaTruth.join (localResult r base defs) (FormulaTruth.join sp (FormulaTruth.join sb st))))
  obtain ⟨t,ht⟩ := boundCode J C N
  have transferTest := LocalTest.liftTest.{u} (insert choiceAx S) t (by
    intro M a v
    let _ := a.1
    let _ := a.2.2.1
    have H := a.2.2.2.1
    obtain ⟨cl,⟨m,ab⟩,sem,⟨ex,fp⟩,⟨_,fb⟩,_,ft⟩ :=
      run M a.2.1 (fun σ hs => H σ (Finset.mem_insert_of_mem hs))
    exact (ht (B M) v).mpr (localBoundOfTruth J a.2.1 cl r.1 m.1 ab ex
      (sem a.2.2.1 (H _ (Finset.mem_insert_self _ _))) fp fb ft _ _ _ _ _ _))
  have supp {A : Type (u+1)} [Nonempty A] {E : A → A → Prop} (z : modelsZF E)
      (ac : satisfies E choiceAx default) : ∀ σ ∈ insert choiceAx S, Core.truth E σ default := by
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl|hs
    · exact ac
    · exact z σ (hS hs)
  have build {A : Type (u+1)} [Nonempty A] {E : A → A → Prop} (h : ∀ v, Core.truth E t v) :
      hasBounds E J C N := fun P R o q s p => (ht E ![P,R,o,q,s,p]).mp (h _)
  exact ⟨build (E := Vmem) (transferTest.2 (by intro σ hs; convert supp ambient ambientChoice σ hs using 1)),
    fun M _ tr z ac => build (E := B M) (transferTest.1 M tr (supp z ac))⟩

private lemma successDef (C : Atomic.Codes) (N : Names.Codes) (P R o q a : A) :
    Reflection.Def₂ E (succeeds E K C N P R o q a) := by
  obtain ⟨t,h⟩ := code.{w} C (testF K.val)
  intro β i j
  exact ⟨Fin 7,inferInstance,successF N t 0 1 2 3 4 5 6,
    ![.inr P,.inr R,.inr o,.inr q,.inr a,.inl i,.inl j],
    fun _ => successReal _ K h _ _ _ _ _ _ _⟩

def eventual (E : A → A → Prop) (J : SyntaxPrograms.{w}) (C : Atomic.Codes) (N : Names.Codes)
    (P R q s : A) :=
  ∃ b, isOrdSet E b ∧ ∀ k, E b k → Reg E k → stageTest E J C N k P R q s

theorem posetBound (z : modelsZF E) (ac : satisfies E choiceAx default)
    (m : laws E N) (d : hasBounds E K C N)
    (valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    {P R o q a : A} (pos : isForcing E P R o) (nq : isName E P q) (na : isName E P a)
    (pr : ∀ p, E p P → forces E C P R Set.univ ![q,a]
      (parse (properF K.val (0 : Fin 2) 1)) Fin.elim0 p) : eventual E K C N P R q a := by
  have ex (p) (hp : E p P) : ∃ b, isOrdSet E b ∧ succeeds E K C N P R o q a p b := by
    obtain ⟨b,ob,h⟩ := d P R o q a p pos nq na hp (pr p hp)
    exact ⟨b,ordOfTransitiveMembers z ob.1 ob.2,h⟩
  obtain ⟨b,hb,h⟩ := Reflection.collect z P (successDef K C N P R o q a) ex (by
    intro p _ x y _ _ xy hx k yk reg
    obtain ⟨_,D⟩ := dataOfReg z ac reg
    exact hx k (D.hk.1.1 _ yk _ xy) reg)
  obtain ⟨c,hc,small⟩ := hereditaryBound z ac [P,q,a]
  obtain ⟨e,he,u⟩ := upper z hb hc
  refine ⟨e,he,?_⟩
  intro k ek reg t top
  obtain rfl : o = t := pos.1.2 o t pos.2.1 top.1 (top.2 o pos.2.1) (pos.2.2 t top.1)
  obtain ⟨_,D⟩ := dataOfReg z ac reg
  obtain ⟨bk,ck⟩ := u k D.hk.1 ek
  obtain ⟨v,hv,_⟩ := (m.2.2.1 o).1 k
  refine ⟨v,hv,(m.1 P v).mp ((evaluate z m).1 _ _ pos.2.1 _ _ hv),?_⟩
  intro p hp
  have ok := valid P R pos.1.1
  apply ((forcingLaws _ P R pos.1.1 C ok.2.1 ok.2.2 Set.univ ![q,a,v]
    (parse (testF K.val)) Fin.elim0).2.1 p hp).mp
  intro r hr rp
  exact h r hr k bk reg (small k ck reg P (by simp)) (small k ck reg q (by simp))
    (small k ck reg a (by simp)) v hv

open private inductionOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Reduction.mapF Reduction.mapReal Reduction.uniq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions

/-- Pushing a check name through a quotient gives the check name at the image top. -/
theorem pushCheck (z : modelsZF E) (m : laws E N)
    {P R Q S f o a : A} {c : ClassRec.Rel 1}
    (j : Core.Reduction.Projection E P R Q S f) (op : E o P) (fa : graphValue E f o a)
    (push : translates E P Q (graphValue E f) (trName E c f)) (x : A) :
    ∀ y w, check E N o x y → check E N a x w → trName E c f y w := by
  refine inductionOn z (fun t => ∀ y w, check E N o t y → check E N a t w → trName E c f y w)
    (univ (univ ((useOne N.checkF (u3 (0 : Fin 3)) v2 v1).imp
      ((useOne N.checkF (u3 1) v2 v0).imp (Reduction.mapF c (u3 2) v1 v0))))) ![o,a,f] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [ClassRec.point,Core.satisfies,univClause,Formula.realize_imp,oneReal,
      Reduction.mapReal,Option.elim,check]
    rfl
  intro t ih y w hy hw
  obtain ⟨u,hu,_⟩ := push.1 y
  have ny := (m.1 P y).mp ((evaluate z m).1 P o op _ _ hy)
  obtain ⟨nu,eq⟩ := push.2 y u ny hu
  suffices u = w from this ▸ hu
  apply extSet z
  intro i
  rw [(m.2.2.1 a).2 _ _ hw]
  constructor
  · intro hi
    obtain ⟨s,_,b,_,pair⟩ := (m.2.1 Q u).mp ((m.1 Q u).mpr nu) i hi
    obtain ⟨v,p,⟨l,hl,pl⟩,vs,pb⟩ := (eq s b).mp ⟨i,hi,pair⟩
    obtain ⟨r,hr,v',hv,pv⟩ := ((m.2.2.1 o).2 _ _ hy l).mp hl
    obtain ⟨rfl,rfl⟩ := (pairEquality E z _ _ _ _ _ _ pv pl).mp rfl
    obtain ⟨s',hs,_⟩ := (m.2.2.1 a).1 r
    obtain rfl := (push.1 v').unique vs (ih r (.inl hr) v' s' hv hs)
    obtain rfl := Reduction.uniq j pb fa
    exact ⟨r,hr,s,hs,pair⟩
  · rintro ⟨r,hr,s,hs,pair⟩
    obtain ⟨v,hv,_⟩ := (m.2.2.1 o).1 r
    obtain ⟨l,pl,_⟩ := pairExists E z v o
    obtain ⟨i',hi',pi'⟩ := (eq s a).mpr ⟨v,o,
      ⟨l,((m.2.2.1 o).2 _ _ hy l).mpr ⟨r,hr,v,hv,pl⟩,pl⟩,ih r (.inl hr) v s hv hs,fa⟩
    exact (pairExists E z s a).unique pi' pair ▸ hi'
open private Reduction.topImage from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions

theorem preorderBound (z : modelsZF E) (ac : satisfies E choiceAx default)
    (m : laws E N) (d : hasBounds E K C N)
    (valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    {P R o q a : A} (pre : isPreorder E P R) (top : greatest E P R o)
    (nq : isName E P q) (na : isName E P a)
    (pr : ∀ p, E p P → forces E C P R Set.univ ![q,a]
      (parse (properF K.val (0 : Fin 2) 1)) Fin.elim0 p) : eventual E K C N P R q a := by
  obtain ⟨Q,S,f,j,pos,_⟩ := Reduction.quotientOrder _ z P R o pre top
  obtain ⟨t,ot⟩ := (j.fn.1.1 o).mp top.1
  obtain ⟨c,b,h⟩ := Reduction.transport.{w}
  obtain ⟨⟨push,_⟩,inv⟩ := h _ z P R Q S f pre j
  obtain ⟨v,qv,_⟩ := push.1 q
  obtain ⟨y,ay,_⟩ := push.1 a
  have eqv {β : Type} (φ : Form β) := inv C (valid P R pre).1 (valid Q S j.pos.1).1 φ
  have properQ (x) (hx : E x Q) : forces E C Q S Set.univ ![v,y]
      (parse (properF K.val (0 : Fin 2) 1)) Fin.elim0 x := by
    obtain ⟨p,px⟩ := (j.onto x).mp hx
    apply (eqv (properF K.val (0 : Fin 2) 1) ![q,a] ![v,y] ?_ p x px).mp (pr p ((j.fn.1.1 p).mpr ⟨x,px⟩))
    intro i; fin_cases i
    · exact ⟨nq,qv⟩
    · exact ⟨na,ay⟩
  obtain ⟨l,ol,test⟩ := posetBound K z ac m d valid (pos t ot)
    (push.2 q v nq qv).1 (push.2 a y na ay).1 properQ
  refine ⟨l,ol,?_⟩
  intro k lk reg u hu
  obtain ⟨r,ur⟩ := (j.fn.1.1 u).mp hu.1
  obtain ⟨e,he,_,th⟩ := test k lk reg r (Reduction.topImage j hu ur).2
  obtain ⟨g,hg,_⟩ := (m.2.2.1 u).1 k
  have ng := (m.1 P g).mp ((evaluate z m).1 _ _ hu.1 _ _ hg)
  refine ⟨g,hg,ng,?_⟩
  intro p hp
  obtain ⟨s,ps⟩ := (j.fn.1.1 p).mp hp
  apply (eqv (testF K.val) ![q,a,g] ![v,y,e] ?_ p s ps).mpr (th s ((j.onto s).mpr ⟨p,ps⟩))
  intro i; fin_cases i
  · exact ⟨nq,qv⟩
  · exact ⟨na,ay⟩
  · exact ⟨ng,pushCheck z m j hu.1 ur push k g e hg he⟩

theorem iterationLevel (z : modelsZF E) (ac : satisfies E choiceAx default)
    (m : laws E N) (d : hasBounds E K C N)
    (valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    {U V a Q S T F : A} (it : presentation E C U V a Q S T F)
    (pr : forcedProper E K C a Q S F) : ∃ k, suitable E K C N a Q S T F k := by
  obtain ⟨ord,inp,sys,fac,_⟩ := it
  have res := Iterations.verification _ z ac C valid true a Q S T F ord inp sys fac
  apply uniformLevel K z ac
  intro i hi
  obtain ⟨P,R,D,st⟩ := sys.full i (.inl hi)
  obtain ⟨q,iq,uq⟩ := inp.1.1.2 i hi
  obtain ⟨s,is,us⟩ := inp.2.1.1.2 i hi
  obtain ⟨t,it,_⟩ := inp.2.2.1.2 i hi
  obtain ⟨pre,o,top,_⟩ := res.pre i P R D st
  have factor := fac i P R D q s t st iq is it pre ⟨o,top⟩
  obtain ⟨b,ob,test⟩ := preorderBound K z ac m d valid pre top factor.carrier factor.order
    (pr i hi P R D q s st iq is)
  refine ⟨b,ob,?_⟩
  intro X Y Z x y st' ix iy
  obtain ⟨rfl,rfl,rfl⟩ := Iterations.stageUnique z sys st st'
  obtain rfl := uq x ix
  obtain rfl := us y iy
  exact test

section Elementarity
open Core.Truth

private theorem edgeValue (z : modelsZF E) {X F : A} (h : Core.Forcing.membershipGraph E X F)
    (x y : Elem E X) : graphValue E F x.val y.val ↔ inner E X x y := by
  constructor
  · rintro ⟨t,ht,p⟩
    obtain ⟨a,b,_,_,ab,q⟩ := (h t).mp ht
    obtain ⟨rfl,rfl⟩ := (pairEquality E z _ _ _ _ _ _ p q).mp rfl
    exact ab
  · intro e
    obtain ⟨t,p,_⟩ := pairExists E z x.val y.val
    exact ⟨t,(h t).mpr ⟨_,_,x.property,y.property,e,p⟩,p⟩

def embed {X Y : A} (sub : Omega.incl E X Y) (x : Elem E X) : Elem E Y :=
  ⟨x.val,sub _ x.property⟩

theorem standardElementary (z : modelsZF E) {X Y F G : A}
    (fx : Core.Forcing.membershipGraph E X F) (gy : Core.Forcing.membershipGraph E Y G)
    (el : Core.satisfies E (Core.Truth.elementary K.val (0 : Fin 4) 1 2 3) ![X,F,Y,G]) :
    ∃ sub : Omega.incl E X Y, ∀ {n} (p : TupleForm n) (v : Fin n → Elem E X),
      Core.truth (inner E X) p v ↔ Core.truth (inner E Y) p (embed sub ∘ v) := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E z
  obtain ⟨D,hd,rep,_⟩ := K.property E z o ho
  have ctx : Core.Truth.Context D K.val := ⟨z,ho,hd,rep⟩
  unfold Core.Truth.elementary Core.Truth.inclusion at el
  rw [Codes.sat_inf,subSpec,withOmega ctx] at el
  have h : Sub E false X F X Y G Y := el.1
  have agree : TotalAgreement D K.val false X F X Y G Y :=
    by
      have ha := el.2
      rw [agreementSpec ctx false _ _ _ _ _ _ _ _ _ (by rfl) (by rfl) h] at ha
      exact ha
  refine ⟨h.2.2.1,?_⟩
  intro n p v
  let c := D.ops.num (Codes.code (Codes.tree Fin.val p))
  have hc : D.accepts false D.ops.zero c :=
    (hd.accept_num false 0 _).mpr ((treeAgreement.2.2 false 0 _).mpr
      ⟨_,rfl,Codes.plain Fin.val p⟩)
  obtain ⟨s,hs,hv⟩ := (finiteSat E z o ho D K.val hd rep X F h.1 n p v).1
  have sy : Omega.finiteSeq E Y o s := ⟨hs.1,fun i y t => h.2.2.1 y (hs.2 i y t)⟩
  exact (standardSat E z o ho D K.val hd rep X F h.1 _ (edgeValue z fx) p Fin.val v s hs hv).symm.trans
    ((agree c hc s hs).trans (standardSat E z o ho D K.val hd rep Y G h.2.1 _
      (edgeValue z gy) p Fin.val (embed h.2.2.1 ∘ v) s sy hv))

end Elementarity

private def six (p : TupleForm 8) : TupleForm 2 :=
  exist (exist (exist (exist (exist (exist (p.relabel
    ![some (u5 0),some (u5 1),some v4,v4,v3,v2,v1,v0]))))))

omit [Nonempty A] in
private theorem sixReal (p : TupleForm 8) (v : Fin 2 → A) :
    Core.truth E (six p) v ↔ ∃ a b c d e f, Core.truth E p ![v 0,v 1,a,b,c,d,e,f] := by
  let _ := interpret E
  simp only [Core.truth,six,existClause,Formula.realize_relabel]
  refine exists_congr fun a => exists_congr fun b => exists_congr fun c =>
    exists_congr fun d => exists_congr fun e => exists_congr fun f => ?_
  apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl

/-- Reflect six witnesses using just the carrier and the order as parameters. -/
theorem reflectSix (z : modelsZF E) {X Y F G : A}
    (fx : Core.Forcing.membershipGraph E X F) (gy : Core.Forcing.membershipGraph E Y G)
    (el : Core.satisfies E (Core.Truth.elementary K.val (0 : Fin 4) 1 2 3) ![X,F,Y,G])
    (p : TupleForm 8) (u v : Elem E Y) (ux : E u.val X) (vx : E v.val X)
    (h : ∃ a b c d e f, Core.truth (inner E Y) p ![u,v,a,b,c,d,e,f]) :
    ∃ a b c d e f : Elem E Y,
      E a.val X ∧ E b.val X ∧ E c.val X ∧ E d.val X ∧ E e.val X ∧ E f.val X ∧
      Core.truth (inner E Y) p ![u,v,a,b,c,d,e,f] := by
  obtain ⟨sub,t⟩ := standardElementary K z fx gy el
  let i : Elem E X := ⟨u.val,ux⟩
  let j : Elem E X := ⟨v.val,vx⟩
  have e : embed sub ∘ ![i,j] = ![u,v] := by funext k; fin_cases k <;> rfl
  have r := t (six p) ![i,j]
  rw [e,sixReal,sixReal] at r
  obtain ⟨a,b,c,d,g,f,hp⟩ := r.mpr h
  refine ⟨embed sub a,embed sub b,embed sub c,embed sub d,embed sub g,embed sub f,
    a.property,b.property,c.property,d.property,g.property,f.property,?_⟩
  have eq : embed sub ∘ ![i,j,a,b,c,d,g,f] =
      ![u,v,embed sub a,embed sub b,embed sub c,embed sub d,embed sub g,embed sub f] := by
    funext k; fin_cases k <;> rfl
  rw [← eq]
  exact (t p _).mp hp

/-- A local definition in enclosing levels. The soundness direction is needed
for arbitrary witnesses, including presentations different from the initial one. -/
def recognizes (E : A → A → Prop) (J : SyntaxPrograms.{w}) (C : Atomic.Codes) (N : Names.Codes) :=
  ∃ p : TupleForm 8,
    (∀ θ Y, Reg E θ → satisfies E (hLevel 0 1) ![θ,Y] →
      ∀ u v a q s t f k : Elem E Y,
      Core.truth (inner E Y) p ![u,v,a,q,s,t,f,k] →
      presentation E C u.val v.val a.val q.val s.val t.val f.val ∧
      suitable E J C N a.val q.val s.val t.val f.val k.val ∧
      ∃ H, satisfies E (hLevel 0 1) ![k.val,H] ∧ InH E θ H) ∧
    ∀ U V a Q S T F k, presentation E C U V a Q S T F → suitable E J C N a Q S T F k →
      ∃ b, isOrdSet E b ∧ ∀ θ Y, E b θ → Reg E θ → satisfies E (hLevel 0 1) ![θ,Y] →
        ∀ u v x q s t f l : Elem E Y,
          u.val = U → v.val = V → x.val = a → q.val = Q → s.val = S → t.val = T →
          f.val = F → l.val = k → Core.truth (inner E Y) p ![u,v,x,q,s,t,f,l]

theorem groundOfRecognition (z : modelsZF E) (ac : satisfies E choiceAx default)
    (m : laws E N) (d : hasBounds E K C N)
    (valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    (localDef : recognizes E K C N) : ground E K C N := by
  intro U V a Q S T F it pr
  obtain ⟨k,test⟩ := iterationLevel K z ac m d valid it pr
  obtain ⟨p,sound,complete⟩ := localDef
  obtain ⟨b,hb,cmp⟩ := complete U V a Q S T F k it test
  obtain ⟨c,hc,small⟩ := hereditaryBound z ac [U,V,a,Q,S,T,F,k]
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E z
  obtain ⟨e,he,both⟩ := upper z hb hc
  obtain ⟨l,hl,up⟩ := upper z he (omegaInitial z ac ho).1
  refine ⟨⟨k,test⟩,l,((ordinalRealize E ![l] 0).2.1).mpr hl,?_⟩
  intro θ lθ reg X mod
  have inf := (sizeRealize E ![θ] 0 0).2.2.2.mp ((cofinalRealize E ![θ] 0 0).2.2.mp reg).1
  have ord : isOrdSet E θ := inf.1.1
  obtain ⟨eθ,oθ⟩ := up θ ord lθ
  obtain ⟨bθ,cθ⟩ := both θ ord eθ
  have r : Reg E θ := (regularReal (E := E) ![θ] 0).mpr
    ⟨inf,
      ((cofinalRealize E ![θ] 0 0).2.2.mp reg).2,o,ho,oθ⟩
  obtain ⟨ux,vx,_,Y,L,G,hy,fx,gy,el⟩ := mod
  obtain ⟨w,D⟩ := dataOfReg z ac r
  obtain ⟨Y',lY⟩ := level D
  have yy : Y = Y' := (levelReal D lY ![θ,Y] 0 1 rfl).mp hy
  subst Y'
  have inc (x) (h : x ∈ [U,V,a,Q,S,T,F,k]) : E x Y :=
    (lY x).mpr ((realH D ![x,θ] 0 1 rfl).mp (small θ cθ r x h))
  let u : Elem E Y := ⟨U,inc U (by simp)⟩
  let v : Elem E Y := ⟨V,inc V (by simp)⟩
  have h : ∃ i q s t f j, Core.truth (inner E Y) p ![u,v,i,q,s,t,f,j] := by
    refine ⟨⟨a,inc a (by simp)⟩,⟨Q,inc Q (by simp)⟩,⟨S,inc S (by simp)⟩,
      ⟨T,inc T (by simp)⟩,⟨F,inc F (by simp)⟩,⟨k,inc k (by simp)⟩,?_⟩
    exact cmp θ Y bθ r hy _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨i,q,s,t,f,j,hi,hq,hs,ht,hf,hj,ok⟩ := reflectSix K z fx gy el p u v ux vx h
  obtain ⟨it',su,H,hH,sm⟩ := sound θ Y r hy u v i q s t f j ok
  exact ⟨_,_,_,_,_,_,H,hi,hq,hs,ht,hf,hj,hH,sm,it',su⟩

def common (E : A → A → Prop) (J : SyntaxPrograms.{w}) (C : Atomic.Codes) (N : Names.Codes) :=
  ∀ U V a Q S T F, presentation E C U V a Q S T F → forcedProper E J C a Q S F →
    ∃ k, suitable E J C N a Q S T F k

private theorem validOfClauses (z : modelsZF E) (cl : ∀ P R, Atomic.clauses E C P R) :
    ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R := by
  intro P R pre
  obtain ⟨m,_,e⟩ := AtomicProof.regularity z pre C (cl P R)
  exact ⟨cl P R,m,e⟩

/-- Assemble both ground interpretations and the actual-extension conclusion
with the very same forcing and valuation programs. -/
theorem commonLevels :
    ∃ (D : Atomic.Codes) (L : Names.Codes),
      Specs.JointFoundations.FND02.Decisions.result (A := ZFSet.{u}) Vmem D L ∧
      BaseLaws.{u} D L ∧ Definitions.{u} D L ∧
      (∀ P R : ZFSet.{u}, isPreorder Vmem P R → Core.Mixing.valid Vmem D P R) ∧
      (∀ J : SyntaxPrograms.{u+1}, common (A := ZFSet.{u}) Vmem J D L ∧
        (recognizes (A := ZFSet.{u}) Vmem J D L → ground (A := ZFSet.{u}) Vmem J D L)) ∧
      ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
        modelsZF (B M) → satisfies (B M) choiceAx default →
        laws (B M) L ∧ (∀ P R, Atomic.clauses (B M) D P R) ∧
        (∀ P R, isPreorder (B M) P R → Core.Mixing.valid (B M) D P R) ∧
        ∀ J : SyntaxPrograms.{u+1}, common (B M) J D L ∧ actual D L J M ∧
          (recognizes (B M) J D L → ground (B M) J D L) := by
  obtain ⟨D,L,r,b,defs⟩ := ordinalDecisions.{u}
  have v := validOfClauses ambient r.2.1
  refine ⟨D,L,r,b,defs,v,?_,?_⟩
  · intro J
    have bound := (boundTransfer J r b defs).1
    exact ⟨fun _ _ _ _ _ _ _ => iterationLevel J ambient ambientChoice r.1 bound v,
      groundOfRecognition J ambient ambientChoice r.1 bound v⟩
  intro M _ tr z ac
  obtain ⟨S,hS,run⟩ := b
  obtain ⟨m,ab⟩ := run M tr (fun σ hs => z σ (hS hs))
  have valid := validOfClauses z m.2.1
  refine ⟨m.1,m.2.1,valid,?_⟩
  intro J
  have bound := (boundTransfer J r ⟨S,hS,run⟩ defs).2 M tr z ac
  exact ⟨fun _ _ _ _ _ _ _ => iterationLevel J z ac m.1 bound valid,
    actualOfDefinitions r.1 defs tr z m.1 ab m.2.1 J,
    groundOfRecognition J z ac m.1 bound valid⟩

open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private closureIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure
open private coords from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private Iterations.Construction.enclosed from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations

set_option maxHeartbeats 1000000
variable {θ w₀ Y : A}
local notation "Y₀" => Elem E Y
local notation "EY" => inner E Y

/- Work inside Y = Hθ. The ground forcing programs are only known to
satisfy their recursion in the ground. The local programs instead quantify
over a graph on a transitive cover of the two arguments. Each row is a
subset of P. Both the cover and this graph belong to Y. -/
namespace LocalAtomic
open Core.Atomic
open private AtomicProof.eqF AtomicProof.subF AtomicProof.memF AtomicProof.eqSpec
  AtomicProof.subSpec AtomicProof.memSpec AtomicProof.sourceRel AtomicProof.conditionSet
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing

/-- The table is only required to obey the atomic clauses on the transitive set U. -/
def table (E : A → A → Prop) (P R U g : A) :=
  let F := lookup E (graphValue E g)
  transSet E U ∧ ∀ x, E x U → ∀ y, E y U → ∀ p, E p P →
    (F x y p ↔ both (subStep E P R (memberStep E P R F)) x y p)

private def tableF (P R U g : α) : Form α :=
  membershipTransitive U ⊓ ball U (ball (some U) (ball (u2 P)
    ((AtomicProof.eqF none (u3 P) (u3 R) (u3 g) v2 v1 v0).iff
     (AtomicProof.subF none (u3 P) (u3 R) (u3 g) v2 v1 v0 ⊓
      AtomicProof.subF none (u3 P) (u3 R) (u3 g) v1 v2 v0))))

private theorem tableReal (P R U g : α) :
    @Formula.Realize L A (interpret E) α (tableF P R U g) s ↔
      table E (s P) (s R) (s U) (s g) := by
  let _ := interpret E
  simp only [tableF,table,Core.membershipTransitive,Core.subset,Core.ball,univClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_iff,memReal,AtomicProof.eqSpec,AtomicProof.subSpec,
    AtomicProof.sourceRel,Option.elim,transSet,setIncl,both]

private def probe (b : Bool) (P R g x y p : α) :=
  if b then AtomicProof.memF none P R g x y p else AtomicProof.eqF none P R g x y p

private def query (b : Bool) : Atomic.Test :=
  exist (exist (mem (u2 2) v1 ⊓ (mem (u2 3) v1 ⊓
    (tableF (u2 0) (u2 1) v1 v0 ⊓ probe b (u2 0) (u2 1) v0 (u2 2) (u2 3) (u2 4)))))

def codes : Atomic.Codes where
  equal := query false
  member := query true
  inclusion := univ (univ ((Core.eval (u2 2) v1 v0).imp (ball (u2 0)
    ((Core.eval (u3 1) v0 (u3 4)).imp ((Core.eval (u3 1) v0 v1).imp
      ((query true).relabel ![u3 0,u3 1,v2,u3 3,v0]))))))

private theorem queryReal (b : Bool) (P R x y p : A) :
    test E (query b) P R x y p ↔
      ∃ U g, E x U ∧ E y U ∧ table E P R U g ∧
        (if b then memberStep E P R (lookup E (graphValue E g)) x y p
         else lookup E (graphValue E g) x y p) := by
  let _ := interpret E
  cases b <;> simp only [test,Core.satisfies,query,probe,existClause,Formula.realize_inf,memReal,
    tableReal,AtomicProof.memSpec,AtomicProof.eqSpec,AtomicProof.sourceRel,Option.elim,
    Bool.false_eq_true,ite_false,ite_true] <;> rfl

variable (D : Data E θ w₀) (l : ∀ x, E x Y ↔ HProof.good E θ x)
include D l

lemma subsetIn {x a : A} (ha : E a Y) (inc : setIncl E x a) : E x Y :=
  close D l (sub D inc (sm D l ha)) (fun y hy => HProof.tr D l _ ha y (inc y hy))

lemma transCover (x y : Y₀) : ∃ U : Y₀, transSet E U.val ∧ E x.val U.val ∧ E y.val U.val := by
  obtain ⟨a,ha⟩ := two D.z x.val y.val
  obtain ⟨U,c,h⟩ := (l a).mp (pairIn D l x.property y.property ha)
  obtain ⟨⟨t,i⟩,_⟩ := (closureIff _ _).mp c
  exact ⟨⟨U,(l _).mpr (covered D t (fun _ e => e) h)⟩,t,
    i _ ((ha _).mpr (.inl rfl)),i _ ((ha _).mpr (.inr rfl))⟩

lemma nameInLevel (P x : Y₀) : isName EY P x ↔ isName E P.val x.val := by
  have T := HProof.tr D l
  constructor
  · rintro ⟨d,xd,h⟩
    refine ⟨d.val,xd,fun t ht z hz => ?_⟩
    have th := T _ d.property _ ht
    obtain ⟨a,ha,p,hp,k⟩ := h ⟨t,th⟩ ht ⟨z,T _ th _ hz⟩ hz
    exact ⟨a.val,ha,p.val,hp,(pairIff D l _ _ _).mp k⟩
  · rintro ⟨d,xd,h⟩
    obtain ⟨U,t,xu,_⟩ := transCover D l x x
    obtain ⟨b,hb⟩ := cut D.z U.val (fun a => E a d) (mem v0 (some 0)) ![d] (fun _ => Iff.rfl)
    let b' : Y₀ := ⟨b,subsetIn D l U.property (fun _ e => ((hb _).mp e).1)⟩
    refine ⟨b',(hb _).mpr ⟨xu,xd⟩,?_⟩
    intro a ha z hz
    obtain ⟨au,ad⟩ := (hb _).mp ha
    obtain ⟨s,sd,p,hp,k⟩ := h a.val ad z.val hz
    obtain ⟨sh,ph⟩ := components D l z.property k
    exact ⟨⟨s,sh⟩,(hb _).mpr ⟨(coords t (t _ au _ hz) k).1,sd⟩,
      ⟨p,ph⟩,hp,(pairIff D l _ _ _).mpr k⟩

lemma transIff (a : Y₀) : transSet EY a ↔ transSet E a.val := by
  have T := HProof.tr D l
  refine ⟨fun h x hx y hy => ?_,fun h x hx y hy => h _ hx _ hy⟩
  have xh := T _ a.property _ hx
  exact h ⟨x,xh⟩ hx ⟨y,T _ xh _ hy⟩ hy

lemma lookupIff (g x y p : Y₀) :
    lookup EY (graphValue EY g) x y p ↔
      lookup E (graphValue E g.val) x.val y.val p.val := by
  constructor
  · rintro ⟨i,d,k,h,a⟩
    exact ⟨i.val,d.val,(pairIff D l _ _ _).mp k,(valueIff D l _ _ _).mp h,a⟩
  · rintro ⟨i,d,k,h,a⟩
    obtain ⟨hi,hd⟩ := values D l g.property h
    exact ⟨⟨i,hi⟩,⟨d,hd⟩,(pairIff D l _ _ _).mpr k,(valueIff D l _ _ _).mpr h,a⟩

lemma denseIff (P R p : Y₀) {f : Y₀ → Prop} {g : A → Prop}
    (a : ∀ q : Y₀, EY q P → (f q ↔ g q.val)) :
    denseAt EY P R f p ↔ denseAt E P.val R.val g p.val := by
  have T := HProof.tr D l
  constructor
  · intro h q hq e
    let q' : Y₀ := ⟨q,T _ P.property _ hq⟩
    obtain ⟨r,hr,b,c⟩ := h q' hq ((valueIff D l R q' p).mpr e)
    exact ⟨r.val,hr,(valueIff D l R r q').mp b,(a r hr).mp c⟩
  · intro h q hq e
    obtain ⟨r,hr,b,c⟩ := h q.val hq ((valueIff D l R q p).mp e)
    let r' : Y₀ := ⟨r,T _ P.property _ hr⟩
    exact ⟨r',hr,(valueIff D l R r' q).mpr b,(a r' hr).mpr c⟩

lemma memberIff (P R g x y p : Y₀) :
    memberStep EY P R (lookup EY (graphValue EY g)) x y p ↔
      memberStep E P.val R.val (lookup E (graphValue E g.val)) x.val y.val p.val := by
  apply denseIff D l
  intro r _
  constructor
  · rintro ⟨t,a,h,k,e⟩
    exact ⟨t.val,a.val,(valueIff D l _ _ _).mp h,(valueIff D l R r a).mp k,
      (lookupIff D l _ _ _ _).mp e⟩
  · rintro ⟨t,a,h,k,e⟩
    obtain ⟨ht,ha⟩ := values D l y.property h
    exact ⟨⟨t,ht⟩,⟨a,ha⟩,(valueIff D l _ _ _).mpr h,(valueIff D l _ _ _).mpr k,
      (lookupIff D l _ _ _ _).mpr e⟩

lemma subIff (P R g x y p : Y₀) :
    subStep EY P R (memberStep EY P R (lookup EY (graphValue EY g))) x y p ↔
      subStep E P.val R.val (memberStep E P.val R.val (lookup E (graphValue E g.val)))
        x.val y.val p.val := by
  constructor
  · intro h t a v q hq b c
    obtain ⟨ht,ha⟩ := values D l x.property v
    let q' : Y₀ := ⟨q,HProof.tr D l _ P.property _ hq⟩
    exact (memberIff D l P R g ⟨t,ht⟩ y q').mp
      (h _ ⟨a,ha⟩ ((valueIff D l _ _ _).mpr v) _ hq
        ((valueIff D l _ _ _).mpr b) ((valueIff D l _ _ _).mpr c))
  · intro h t a v q hq b c
    exact (memberIff D l P R g t y q).mpr
      (h _ _ ((valueIff D l _ _ _).mp v) _ hq
        ((valueIff D l R q p).mp b) ((valueIff D l R q a).mp c))

lemma tableIff (P R U g : Y₀) :
    table EY P R U g ↔ table E P.val R.val U.val g.val := by
  have T := HProof.tr D l
  refine and_congr (transIff D l U) ?_
  have step (x y p : Y₀) := iff_congr (lookupIff D l g x y p)
    (and_congr (subIff D l P R g x y p) (subIff D l P R g y x p))
  constructor
  · intro h x hx y hy p hp
    let x' : Y₀ := ⟨x,T _ U.property _ hx⟩
    let y' : Y₀ := ⟨y,T _ U.property _ hy⟩
    let p' : Y₀ := ⟨p,T _ P.property _ hp⟩
    exact (step x' y' p').mp (h x' hx y' hy p' hp)
  · exact fun h x hx y hy p hp => (step x y p).mpr (h _ hx _ hy _ hp)

omit D l in
private lemma stepAgreement {P R x y p : A} {G : Pred A} (cl : clauses E C P R)
    (ih : ∀ a b, subname E a x → subname E b y →
      ∀ r, E r P → (G a b r ↔ test E C.equal P R a b r)) :
    subStep E P R (memberStep E P R G) x y p ↔ test E C.inclusion P R x y p := by
  rw [cl.2.1]
  refine forall_congr' fun a => forall_congr' fun s => forall_congr' fun ha =>
    forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [cl.1]
  exact forall_congr' fun v => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun r => and_congr_right fun hr => and_congr_right' (exists_congr fun b =>
      exists_congr fun t => and_congr_right fun hb =>
        and_congr_right' (ih a b ⟨s,ha⟩ ⟨t,hb⟩ r hr))

omit D l [Nonempty A] in
lemma childIn {U x t : A} (tu : transSet E U) (hx : E x U) (a : subname E t x) : E t U :=
  (Iterations.Construction.enclosed tu hx a.choose_spec).1

/- Both arguments descend to subnames in one equality step. Induction
on the first suffices because the two inclusions give symmetry. -/
omit D l in
lemma uniqueTable (wf : WellFounded E) {P R U g : A} (cl : clauses E C P R)
    (h : table E P R U g) (x : A) :
    E x U → ∀ y, E y U → ∀ p, E p P →
      (lookup E (graphValue E g) x y p ↔ test E C.equal P R x y p) := by
  induction x using wf.transGen.induction with
  | h x ih =>
    intro hx y hy p hp
    have step (t : A) (a : subname E t x) : ∀ b, E b U → ∀ p, E p P →
        (lookup E (graphValue E g) t b p ↔ test E C.equal P R t b p) := by
      have ht := childIn h.1 hx a
      obtain ⟨u,i,hi,j,hj,b,_,hb⟩ := a
      exact ih t (.tail (.tail (.single ((hj t).mpr (.inl rfl))) ((hb j).mpr (.inl rfl))) hi) ht
    rw [h.2 x hx y hy p hp,cl.2.2 _ _ _ hp]
    refine and_congr (stepAgreement cl fun t b a c => step t a b (childIn h.1 hy c))
      (stepAgreement cl ?_)
    intro b t c a q hq
    have ht := childIn h.1 hx a
    have hb := childIn h.1 hy c
    have e := step t a b hb q hq
    rw [h.2 t ht b hb q hq,cl.2.2 _ _ _ hq] at e
    rw [h.2 b hb t ht q hq,cl.2.2 _ _ _ hq]
    exact and_comm.trans (e.trans and_comm)

lemma buildTable (P R U : Y₀) (tu : transSet E U.val)
    (cl : clauses E C P.val R.val) :
    ∃ g : Y₀, table E P.val R.val U.val g.val := by
  obtain ⟨I,prod,si⟩ := productSmall D (sm D l U.property) (sm D l U.property)
  let f : ClassRec.Rel 2 := exist (exist (pair v1 v0 v3 ⊓
    univ ((mem v0 v3).iff (mem v0 (u5 0) ⊓ C.equal.relabel ![u5 0,u5 1,v2,v1,v0]))))
  let row (i d : A) := ∃ a b, kuratowski E a b i ∧
    ∀ p, E p d ↔ E p P.val ∧ test E C.equal P.val R.val a b p
  have spec (i d : A) : instanceRel E f ![P.val,R.val] i d ↔ row i d := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,f,existClause,Formula.realize_inf,pairReal,univClause,
      Formula.realize_iff,memReal,atomAt,Option.elim,row]
    rfl
  have get (i) (hi : E i I) : ∃! d, instanceRel E f ![P.val,R.val] i d := by
    simp only [spec]
    obtain ⟨x,_,y,_,k⟩ := (prod i).mp hi
    obtain ⟨d,hd⟩ := AtomicProof.conditionSet D.z C.equal P.val R.val x y
    refine ⟨d,⟨x,y,k,hd⟩,?_⟩
    rintro e ⟨a,b,k',he⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E D.z _ _ _ _ _ _ k k').mp rfl
    exact extSet D.z fun p => (he p).trans (hd p).symm
  obtain ⟨g,⟨hg,q⟩,_⟩ := exactGraph E D.z f ![P.val,R.val] I get
  simp only [spec] at q
  have gy : E g Y := by
    apply close D l (graphSmall D hg si)
    intro z hz
    obtain ⟨i,hi,d,k⟩ := hg.2 z hz
    obtain ⟨a,ha,b,hb,t⟩ := (prod i).mp hi
    obtain ⟨_,_,_,v⟩ := ((q i d).mp ⟨z,hz,k⟩).2
    have T := HProof.tr D l
    exact kp D l (kp D l (T _ U.property _ ha) (T _ U.property _ hb) t)
      (subsetIn D l P.property (fun p ep => ((v p).mp ep).1)) k
  have eq (x) (hx : E x U.val) (y) (hy : E y U.val) (p) (hp : E p P.val) :
      lookup E (graphValue E g) x y p ↔ test E C.equal P.val R.val x y p := by
    constructor
    · rintro ⟨i,d,k,r,m⟩
      obtain ⟨a,b,j,v⟩ := ((q i d).mp r).2
      obtain ⟨rfl,rfl⟩ := (pairEquality E D.z _ _ _ _ _ _ k j).mp rfl
      exact ((v p).mp m).2
    · intro e
      obtain ⟨i,k,_⟩ := pairExists E D.z x y
      obtain ⟨d,hd⟩ := AtomicProof.conditionSet D.z C.equal P.val R.val x y
      exact ⟨i,d,k,(q i d).mpr ⟨(prod i).mpr ⟨x,hx,y,hy,k⟩,x,y,k,hd⟩,(hd p).mpr ⟨hp,e⟩⟩
  refine ⟨⟨g,gy⟩,tu,?_⟩
  intro x hx y hy p hp
  exact (eq x hx y hy p hp).trans ((cl.2.2 _ _ _ hp).trans
    (and_congr (stepAgreement cl fun a b u v => eq a (childIn tu hx u) b (childIn tu hy v))
      (stepAgreement cl fun a b u v => eq a (childIn tu hy u) b (childIn tu hx v))).symm)

lemma queryIff [ny : Nonempty (Elem E Y)] (wf : WellFounded E) (P R x y p : Y₀) (hp : EY p P)
    (cl : clauses E C P.val R.val) (b : Bool) :
    test EY (query b) P R x y p ↔
      test E (if b then C.member else C.equal) P.val R.val x.val y.val p.val := by
  have agree (U g : Y₀) (hx : EY x U) (hy : EY y U) (h : table EY P R U g) :
      (if b then memberStep EY P R (lookup EY (graphValue EY g)) x y p
        else lookup EY (graphValue EY g) x y p) ↔
        test E (if b then C.member else C.equal) P.val R.val x.val y.val p.val := by
    have e := (tableIff D l _ _ _ _).mp h
    have un := uniqueTable wf cl e x.val hx
    cases b
    · exact (lookupIff D l _ _ _ _).trans (un _ hy _ hp)
    · refine (memberIff D l P R g x y p).trans (Iff.trans ?_ (cl.1 _ _ _).symm)
      exact forall_congr' fun v => forall_congr' fun _ => forall_congr' fun _ =>
        exists_congr fun r => and_congr_right fun hr => and_congr_right' (exists_congr fun a =>
          exists_congr fun t => and_congr_right fun ha =>
            and_congr_right' (un a (childIn e.1 hy ⟨t,ha⟩) r hr))
  rw [queryReal]
  constructor
  · rintro ⟨U,g,hx,hy,h,t⟩
    exact (agree U g hx hy h).mp t
  · intro t
    obtain ⟨U,tu,hx,hy⟩ := transCover D l x y
    obtain ⟨g,r⟩ := buildTable D l P R U tu cl
    have h := (tableIff D l P R U g).mpr r
    exact ⟨U,g,hx,hy,h,(agree U g hx hy h).mpr t⟩

lemma absoluteForces [ny : Nonempty (Elem E Y)] (wf : WellFounded E) (P R : Y₀)
    (cl : clauses E C P.val R.val) (S₀ : Set A) (inc : ∀ x ∈ S₀, E x Y)
    (v : α → Y₀) {n : ℕ} (t : Tree α n) :
    ∀ (b : Fin n → Y₀) (p : Y₀), EY p P →
      (forces EY codes P R {x | x.val ∈ S₀} v t b p ↔
        forces E C P.val R.val S₀ (Subtype.val ∘ v) t (Subtype.val ∘ b) p.val) := by
  induction t with
  | bot => exact fun _ _ _ => Iff.rfl
  | equal i j =>
    intro b p hp
    cases i <;> cases j <;> exact queryIff D l wf P R _ _ _ hp cl false
  | member i j =>
    intro b p hp
    cases i <;> cases j <;> exact queryIff D l wf P R _ _ _ hp cl true
  | conj _ _ i j => exact fun b p hp => and_congr (i b p hp) (j b p hp)
  | neg t ih =>
    intro b p hp
    constructor
    · intro h q hq e f
      let q' : Y₀ := ⟨q,HProof.tr D l _ P.property _ hq⟩
      exact h q' hq ((valueIff D l R q' p).mpr e) ((ih b q' hq).mpr f)
    · intro h q hq e f
      exact h _ hq ((valueIff D l R q p).mp e) ((ih b q hq).mp f)
  | ex t ih =>
    intro b p hp
    rw [forces,forces]
    apply denseIff D l
    intro q hq
    have a (x : Y₀) := ih (Fin.snoc b x) q hq
    simp only [Fin.comp_snoc] at a
    constructor
    · rintro ⟨x,n,m,h⟩
      exact ⟨x.val,(nameInLevel D l _ _).mp n,m,(a x).mp h⟩
    · rintro ⟨x,n,m,h⟩
      let x' : Y₀ := ⟨x,inc x m⟩
      exact ⟨x',(nameInLevel D l P x').mpr n,m,(a x').mpr h⟩

omit D l in
theorem agreement (z : modelsZF E) (ac : satisfies E choiceAx default)
    (wf : WellFounded E) (cl : ∀ P R, clauses E C P R) :
    Specs.JointFoundations.FND02.ProperForcedTests.agreement E C codes := by
  intro k H hk hH ne
  obtain ⟨o,d⟩ := dataOfReg z ac hk
  obtain ⟨H',Lh⟩ := level d
  have he : H = H' := (levelReal d Lh ![k,H] 0 1 rfl).mp hH
  subst H'
  exact ⟨nameInLevel d Lh,fun P R _ S inc _ v _ t => absoluteForces d Lh wf P R (cl _ _) S inc v t⟩

end LocalAtomic

/- The unbounded quantifiers in the iterand order formula require a
separate argument. Replace the witnesses for the Kuratowski pair by
explicit names with all entries tagged by the testing condition. -/
namespace LocalPair
open Core.Atomic Core.TwoStep
open private Reduction.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private TwoStep.Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private Mixing.Context.bothEq Mixing.Context.substTree from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private unfoldName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

variable {P R p q x y z t : A}
local notation "IN" => test E C.member P R
local notation "EQ" => test E C.equal P R
local notation "LE" => stronger E R
local notation "NM" => isName E P

/-- A name for an unordered pair on the cone at p. -/
def duo (E : A → A → Prop) (p x y t : A) :=
  ∃ a b, kuratowski E x p a ∧ kuratowski E y p b ∧ twoSet E a b t

lemma create (h : modelsZF E) (p x y : A) : ∃ t, duo E p x y t := by
  obtain ⟨a,k,_⟩ := pairExists E h x p
  obtain ⟨b,j,_⟩ := pairExists E h y p
  obtain ⟨t,w⟩ := two h a b
  exact ⟨t,a,b,k,j,w⟩

lemma nameDuo (h : modelsZF E) (hp : E p P) (nx : NM x) (ny : NM y)
    (u : duo E p x y t) : NM t := by
  obtain ⟨a,b,k,j,w⟩ := u
  apply (unfoldName h _ _).mpr
  intro v hv
  rcases (w v).mp hv with rfl|rfl
  · exact ⟨_,nx,_,hp,k⟩
  · exact ⟨_,ny,_,hp,j⟩

variable (d : TwoStep.Data E C P R)
include d

lemma witness {n} (v : Fin 3 → A) (b : Fin n → A) (f : T (n+1)) (hp : E p P)
    (nx : NM x) (h : forces E C P R Set.univ v f (Fin.snoc b x) p) :
    forces E C P R Set.univ v (.ex f) b p := by
  intro q hq l
  exact ⟨q,hq,d.refl hq,x,nx,Set.mem_univ _,(d.goodF _ _ _).1 _ _ hp hq l h⟩

/-- A forced biconditional at all names is agreement on every strengthening. -/
lemma allIff {n} (v : Fin 3 → A) (b : Fin n → A) (f g : T (n+1)) (hp : E p P) :
    forces E C P R Set.univ v (.neg (.ex (.neg (.conj
      (.neg (.conj f (.neg g))) (.neg (.conj g (.neg f))))))) b p ↔
    ∀ q, E q P → LE q p → ∀ z, NM z →
      (forces E C P R Set.univ v f (Fin.snoc b z) q ↔
       forces E C P R Set.univ v g (Fin.snoc b z) q) := by
  let H := fun (a : T (n+1)) (z : A) => forces E C P R Set.univ v a (Fin.snoc b z)
  let bad : T (n+1) := .neg (.conj (.neg (.conj f (.neg g))) (.neg (.conj g (.neg f))))
  constructor
  · intro h q hq qp z nz
    have step (a b' : T (n+1))
        (pick : ∀ r, E r P → H a z r → negative E P R (H b' z) r → H bad z r)
        (u : H a z q) : H b' z q := by
      apply ((d.goodF v b' (Fin.snoc b z)).2.1 q hq).mp
      intro r hr rq
      by_contra no
      have neg : negative E P R (H b' z) r := fun s hs sr hs' => no ⟨s,hs,sr,hs'⟩
      exact h r hr (d.tr hr hq hp rq qp) (witness d v b bad hr nz
        (pick r hr ((d.goodF v a _).1 q r hq hr rq u) neg))
    refine ⟨step f g ?_,step g f ?_⟩
    · intro r hr a ng s hs sr h'
      exact h'.1 s hs (d.refl hs)
        ⟨(d.goodF v f _).1 _ _ hr hs sr a,
          fun t ht ts => ng t ht (d.tr ht hs hr ts sr)⟩
    · intro r hr a nf s hs sr h'
      exact h'.2 s hs (d.refl hs)
        ⟨(d.goodF v g _).1 _ _ hr hs sr a,
          fun t ht ts => nf t ht (d.tr ht hs hr ts sr)⟩
  · intro h q hq qp e
    obtain ⟨r,hr,rq,z,nz,_,no⟩ := e q hq (d.refl hq)
    have eq (s) (hs : E s P) (sr : LE s r) := h s hs (d.tr hs hr hp sr (d.tr hr hq hp rq qp)) z nz
    exact no r hr (d.refl hr)
      ⟨fun s hs sr u => u.2 s hs (d.refl hs) ((eq s hs sr).mp u.1),
       fun s hs sr u => u.2 s hs (d.refl hs) ((eq s hs sr).mpr u.1)⟩

lemma duoMember (hp : E p P) (u : duo E p x y t) (hq : E q P) (l : LE q p) (z : A) :
    IN z t q ↔ negative E P R (fun r =>
      negative E P R (EQ z x) r ∧ negative E P R (EQ z y) r) q := by
  obtain ⟨a,b,k,j,w⟩ := u
  rw [d.V.1.1]
  constructor
  · intro h r hr rq n
    obtain ⟨s,hs,sr,m,o,⟨i,hi,g⟩,_,e⟩ := h r hr rq
    rcases (w i).mp hi with rfl|rfl
    · obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ g k).mp rfl
      exact n.1 s hs sr e
    · obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ g j).mp rfl
      exact n.2 s hs sr e
  · intro h r hr rq
    by_contra no
    have a₀ : graphValue E t x p := ⟨a,(w _).mpr (.inl rfl),k⟩
    have b₀ : graphValue E t y p := ⟨b,(w _).mpr (.inr rfl),j⟩
    have f (s) (hs : E s P) (sr : LE s r) := d.tr hs hr hp sr (d.tr hr hq hp rq l)
    exact h r hr rq ⟨fun s hs sr e => no ⟨s,hs,sr,x,p,a₀,f s hs sr,e⟩,
      fun s hs sr e => no ⟨s,hs,sr,y,p,b₀,f s hs sr,e⟩⟩

lemma twoIffEq {n} (v : Fin 3 → A) (b : Fin n → A) (i j k : Fin n)
    (hp : E p P) (nz : NM (b k)) (nt : NM t) (u : duo E p (b i) (b j) t) :
    forces E C P R Set.univ v (Core.TwoStep.two i j k) b p ↔ EQ (b k) t p := by
  unfold Core.TwoStep.two
  rw [allIff d v b _ _ hp]
  simp only [forces,Sum.elim_inr,Fin.snoc_last,Fin.snoc_castSucc]
  have key (q) (hq : E q P) (l : LE q p) (z) := duoMember d hp u hq l z
  constructor
  · intro h
    have dir {a c} (na : NM a)
        (he : ∀ q, E q P → LE q p → ∀ z, NM z → IN z a q → IN z c q) :
        subStep E P R (IN) a c p := by
      have s := (d.V.1.2.1 a a p).mp ((d.V.1.2.2 a a p hp).mp (d.selfEq hp a)).1
      intro z r g q hq l m
      exact he q hq l z (Reduction.childName d.H na g).1 (s z r g q hq l m)
    exact Mixing.Context.bothEq (TwoStep.Data.ctx d) hp
      (dir nz fun q hq l z hn => ((h q hq l z hn).trans (key q hq l z).symm).mp)
      (dir nt fun q hq l z hn => ((h q hq l z hn).trans (key q hq l z).symm).mpr)
  · intro e q hq l z _
    have f := (d.V.2.2 _ _).2.1 _ _ hp hq l e
    have subst {a c} (eq : EQ a c q) (m : IN z a q) : IN z c q := by
      let v' : Fin 3 → A := ![z,z,z]
      exact Mixing.Context.substTree (TwoStep.Data.ctx d) v'
        (Tree.member (.inl 0) (.inr 0) : T 1) ![a] ![c] q hq
        (by intro i; fin_cases i; exact eq) m
    exact Iff.trans ⟨subst f,subst (d.symEq hq f)⟩ (key q hq l z)

lemma belowIff {Q S a b c : A} (hp : E p P) (nx : NM x) (ny : NM y)
    (ha : duo E p x x a) (hb : duo E p x y b) (hc : duo E p a b c) :
    Core.TwoStep.below E C P R Q S x y p ↔ IN c S p := by
  let v := ![S,Q,Q]
  let f : T 5 := .conj (Core.TwoStep.two 1 0 4) (Core.TwoStep.two 3 4 2)
  let g : T 4 := .conj (Core.TwoStep.two 1 1 3) (.ex f)
  let h : T 3 := .conj (.member (.inr 2) (.inl 0)) (.ex g)
  let s := ![y,x]
  let r := fun w => Fin.snoc (α := fun _ => A) s w
  let t := fun w u => Fin.snoc (α := fun _ => A) (r w) u
  let m := fun w u l => Fin.snoc (α := fun _ => A) (t w u) l
  have na := nameDuo d.H hp nx nx ha
  have nb := nameDuo d.H hp nx ny hb
  have nc := nameDuo d.H hp na nb hc
  change forces E C P R Set.univ v (.ex h) s p ↔ _
  constructor
  · have max {n} (s : Fin n → A) := (Mixing.ground E d.H d.ac C P R d.ord d.V).2.1 v s
    intro e
    obtain ⟨w,nw,mw,hg⟩ := max s h p hp e
    obtain ⟨u,nu,tu,hf⟩ := max (r w) g p hp hg
    obtain ⟨l,nl,tl,tw⟩ := max (t w u) f p hp hf
    have eu : EQ u a p := (twoIffEq d v (t w u) 1 1 3 hp nu na ha).mp tu
    have el : EQ l b p := (twoIffEq d v (m w u l) 1 0 4 hp nl nb hb).mp tl
    have e' := Mixing.Context.substTree (TwoStep.Data.ctx d) v
      (Core.TwoStep.two (3 : Fin 5) 4 2) (m w u l) (m w a b) p hp (by
        intro i; fin_cases i
        · exact d.selfEq hp y
        · exact d.selfEq hp x
        · exact d.selfEq hp w
        · exact eu
        · exact el) tw
    exact d.substMem hp ((twoIffEq d v (m w a b) 3 4 2 hp nw nc hc).mp e') mw
  · intro e
    exact witness d v s h hp nc ⟨e,witness d v (r c) g hp na
      ⟨(twoIffEq d v (t c a) 1 1 3 hp na na ha).mpr (d.selfEq hp a),
        witness d v (t c a) f hp nb
          ⟨(twoIffEq d v (m c a b) 1 0 4 hp nb nb hb).mpr (d.selfEq hp b),
           (twoIffEq d v (m c a b) 3 4 2 hp nc nc hc).mpr (d.selfEq hp c)⟩⟩⟩

/-- A local order test whose only forcing subformula is atomic. -/
def edgeTest (E : A → A → Prop) (C : Atomic.Codes) (P R S x y p : A) :=
  ∃ a b c, duo E p x x a ∧ duo E p x y b ∧ duo E p a b c ∧ test E C.member P R c S p

private def duoF (p x y a : α) :=
  exist (exist (pair (u2 x) (u2 p) v1 ⊓
    (pair (u2 y) (u2 p) v0 ⊓ Core.unordered v1 v0 (u2 a))))

def edgeF (C : Atomic.Codes) (P R S x y p : α) :=
  exist (exist (exist (duoF (u3 p) (u3 x) (u3 x) v2 ⊓
    (duoF (u3 p) (u3 x) (u3 y) v1 ⊓ (duoF (u3 p) v2 v1 v0 ⊓
      C.member.relabel ![u3 P,u3 R,v0,u3 S,u3 p])))))

omit d in
private lemma duoReal (p x y a : α) :
    @Formula.Realize L A (interpret E) α (duoF p x y a) s ↔ duo E (s p) (s x) (s y) (s a) := by
  let _ := interpret E
  simp only [duoF,duo,Core.unordered,existClause,univClause,pairReal,Formula.realize_inf,
    Formula.realize_iff,Formula.realize_sup,memReal,eqReal,twoSet,Option.elim]

omit d in
lemma edgeReal (C : Atomic.Codes) (P R S x y p : α) :
    @Formula.Realize L A (interpret E) α (edgeF C P R S x y p) s ↔
      edgeTest E C (s P) (s R) (s S) (s x) (s y) (s p) := by
  let _ := interpret E
  simp only [edgeF,edgeTest,existClause,Formula.realize_inf,duoReal,atomAt,Option.elim]

omit d
variable (D : Data E θ w₀) (l : ∀ x, E x Y ↔ HProof.good E θ x)
include D l

lemma duoIn (p x y : Y₀) :
    ∃ t : Y₀, duo EY p x y t ∧ duo E p.val x.val y.val t.val := by
  obtain ⟨t,a,b,k,j,h⟩ := create D.z p.val x.val y.val
  let i : Y₀ := ⟨a,kp D l x.property p.property k⟩
  let u : Y₀ := ⟨b,kp D l y.property p.property j⟩
  let w : Y₀ := ⟨t,pairIn D l i.property u.property h⟩
  exact ⟨w,⟨i,u,(pairIff D l _ _ _).mpr k,(pairIff D l _ _ _).mpr j,
    (HProof.twoIff D l _ _ _).mpr h⟩,a,b,k,j,h⟩

lemma duoUp {p x y t : Y₀} (h : duo EY p x y t) : duo E p.val x.val y.val t.val := by
  obtain ⟨a,b,k,j,w⟩ := h
  exact ⟨a.val,b.val,(pairIff D l _ _ _).mp k,(pairIff D l _ _ _).mp j,
    (HProof.twoIff D l _ _ _).mp w⟩

theorem edgeIff [Nonempty (Elem E Y)] (wf : WellFounded E) (P R Q S x y p : Y₀)
    (d : TwoStep.Data E C P.val R.val) (hp : EY p P)
    (nx : isName E P.val x.val) (ny : isName E P.val y.val) :
    edgeTest EY LocalAtomic.codes P R S x y p ↔
      Core.TwoStep.below E C P.val R.val Q.val S.val x.val y.val p.val := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,m⟩
    exact (belowIff d hp nx ny (duoUp D l ha) (duoUp D l hb) (duoUp D l hc)).mpr
      ((LocalAtomic.queryIff D l wf P R c S p hp d.V.1 true).mp m)
  · intro e
    obtain ⟨a,ha,ja⟩ := duoIn D l p x x
    obtain ⟨b,hb,jb⟩ := duoIn D l p x y
    obtain ⟨c,hc,jc⟩ := duoIn D l p a b
    exact ⟨a,b,c,ha,hb,hc,(LocalAtomic.queryIff D l wf P R c S p hp d.V.1 true).mpr
      ((belowIff d hp nx ny ja jb jc).mp e)⟩

end LocalPair

local notation "u4" x:max => some (some (some (some (x))))
local notation "u6" x:max => some (some (some (some (some (some (x))))))
local notation "u7" x:max => some (some (some (some (some (some (some (x)))))))
local notation "u8" x:max => some (some (some (some (some (some (some (some (x))))))))
local notation "v5" => some (some (some (some (some none))))
local notation "v6" => some (some (some (some (some (some none)))))
local notation "v7" => some (some (some (some (some (some (some none))))))

namespace LocalStage
open Core.Atomic LocalAtomic LocalPair
open private Iterations.Construction.coverage Iterations.Construction.allowed
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
open private TwoStep.Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private Mixing.Context.compose from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing

def coordinate (E : A → A → Prop) (C : Atomic.Codes) (P R W q r t : A) :=
  Core.TwoStep.Factor E C P R q r t ∧ E t W ∧ (∀ x, E x W → isName E P x) ∧
    ∀ p x, E p P → isName E P x → test E C.member P R x q p →
      ∃ y, E y W ∧ test E C.equal P R x y p

def stepTest (E : A → A → Prop) (C : Atomic.Codes) (P R W q r t : A) :=
  let m := fun x p => test E C.member P R x q p
  let e := edgeTest E C P R r
  isName E P q ∧ isName E P r ∧ E t W ∧ (∀ x, E x W → isName E P x) ∧
    ∀ p, E p P → m t p ∧
      (∀ x, isName E P x → m x p →
        (∃ y, E y W ∧ test E C.equal P R x y p) ∧ e x t p ∧ e x x p) ∧
      ∀ x y z, isName E P x → isName E P y → isName E P z →
        m x p → m y p → m z p → e x y p → e y z p → e x z p

private def nm (P x : α) := app nameCode Fin.elim0 P x
private def belongs (C : Atomic.Codes) (P R x q p : α) := C.member.relabel ![P,R,x,q,p]
private def tripleF (C : Atomic.Codes) (P R q r p : α) :=
  univ (univ (univ ((nm (u3 P) v2 ⊓ nm (u3 P) v1 ⊓ nm (u3 P) v0 ⊓
    belongs C (u3 P) (u3 R) v2 (u3 q) (u3 p) ⊓
    belongs C (u3 P) (u3 R) v1 (u3 q) (u3 p) ⊓
    belongs C (u3 P) (u3 R) v0 (u3 q) (u3 p) ⊓
    edgeF C (u3 P) (u3 R) (u3 r) v2 v1 (u3 p) ⊓
    edgeF C (u3 P) (u3 R) (u3 r) v1 v0 (u3 p)).imp
    (edgeF C (u3 P) (u3 R) (u3 r) v2 v0 (u3 p)))))

private def stepF (C : Atomic.Codes) (P R W q r t : α) :=
  nm P q ⊓ (nm P r ⊓ (mem t W ⊓ (ball W (nm (some P) v0) ⊓
    ball P (belongs C (some P) (some R) (some t) (some q) v0 ⊓
      (univ ((nm (u2 P) v0).imp ((belongs C (u2 P) (u2 R) v0 (u2 q) v1).imp
        (bex (u2 W) (C.equal.relabel ![u3 P,u3 R,v1,v0,v2]) ⊓
          (edgeF C (u2 P) (u2 R) (u2 r) v0 (u2 t) v1 ⊓
           edgeF C (u2 P) (u2 R) (u2 r) v0 v0 v1)))) ⊓
      tripleF C (some P) (some R) (some q) (some r) v0)))))

private lemma stepReal (C : Atomic.Codes) (P R W q r t : α) :
    @Formula.Realize L A (interpret E) α (stepF C P R W q r t) s ↔
      stepTest E C (s P) (s R) (s W) (s q) (s r) (s t) := by
  let _ := interpret E
  simp only [stepF,tripleF,nm,belongs,stepTest,Core.ball,Core.bex,univClause,existClause,
    Formula.realize_imp,Formula.realize_inf,memReal,nameAt,atomAt,edgeReal,Option.elim,and_imp]

variable (D : Data E θ w₀) (l : ∀ x, E x Y ↔ HProof.good E θ x)
include D l

/-- Each name forced to belong to q has a representative *in the level*
even when the original name is arbitrarily large. -/
lemma smallRepresentative (P R q p : Y₀) (d : TwoStep.Data E C P.val R.val)
    (hp : EY p P) (nq : isName E P.val q.val) {x : A}
    (nx : isName E P.val x) (m : test E C.member P.val R.val x q.val p.val) :
    ∃ y : Y₀, isName E P.val y.val ∧ test E C.equal P.val R.val x y.val p.val := by
  obtain ⟨U,tu,hq,_⟩ := transCover D l q q
  obtain ⟨y,⟨ny,hy⟩,e⟩ := Iterations.Construction.coverage D.z D.ac d.ord d.V tu hq nq hp nx m
  suffices a : E y Y from ⟨⟨y,a⟩,ny,e⟩
  have T := HProof.tr D l
  rcases hy with h|h
  · exact T _ U.property _ h
  obtain ⟨I,prod,si⟩ := productSmall D (sm D l U.property) (sm D l P.property)
  have part : setIncl E y I := by
    intro z hz
    obtain ⟨a,r,ha,hr,k⟩ := h z hz
    exact (prod z).mpr ⟨a,ha,r,hr,k⟩
  apply close D l (sub D part si)
  intro z hz
  obtain ⟨a,r,ha,hr,k⟩ := h z hz
  exact kp D l (T _ U.property _ ha) (T _ P.property _ hr) k

lemma coordinateCode [Nonempty (Elem E Y)] (wf : WellFounded E) (P R W q r t : Y₀)
    (d : TwoStep.Data E C P.val R.val) :
    stepTest EY LocalAtomic.codes P R W q r t ↔
      coordinate E C P.val R.val W.val q.val r.val t.val := by
  let liftP := fun p (hp : E p P.val) => (⟨p,HProof.tr D l _ P.property _ hp⟩ : Y₀)
  let n := isName E P.val
  let m := fun x p => test E C.member P.val R.val x q.val p
  let eq := test E C.equal P.val R.val
  let e := Core.TwoStep.below E C P.val R.val q.val r.val
  have name := nameInLevel D l P
  have mem' (x p : Y₀) (hp : EY p P) :
      test EY LocalAtomic.codes.member P R x q p ↔ m x.val p.val :=
    queryIff D l wf P R x q p hp d.V.1 true
  have eq' (x y p : Y₀) (hp : EY p P) :
      test EY LocalAtomic.codes.equal P R x y p ↔ eq x.val y.val p.val :=
    queryIff D l wf P R x y p hp d.V.1 false
  have edge (x y p : Y₀) (hp : EY p P) := edgeIff D l wf P R q r x y p d hp
  constructor
  · rintro ⟨nq,nr,tw,nw,info⟩
    have hq := (name q).mp nq
    have ht := (name t).mp (nw t tw)
    have small (p : Y₀) (hp : EY p P) (x : A) (nx : n x) (mx : m x p.val) :
        ∃ y : Y₀, n y.val ∧ m y.val p.val ∧ eq x y.val p.val := by
      obtain ⟨y,ny,a⟩ := smallRepresentative D l P R q p d hp hq nx mx
      exact ⟨y,ny,d.substMem hp a mx,a⟩
    have single (p : Y₀) (hp : EY p P) (x : A) (nx : n x) (mx : m x p.val) :
        (∃ y, E y W.val ∧ eq x y p.val) ∧ e x t.val p.val ∧ e x x p.val := by
      obtain ⟨y,ny,my,a⟩ := small p hp x nx mx
      obtain ⟨⟨z,hz,b⟩,le,refl⟩ := (info p hp).2.1 y ((name y).mpr ny) ((mem' y p hp).mpr my)
      have c := d.symEq hp a
      exact ⟨⟨z.val,hz,Mixing.Context.compose (TwoStep.Data.ctx d) _ _ _ _ hp a
          ((eq' y z p hp).mp b)⟩,
        d.substLE hp c (d.selfEq hp _) ((edge y t p hp ny ht).mp le),
        d.substLE hp c c ((edge y y p hp ny ny).mp refl)⟩
    refine ⟨⟨hq,(name r).mp nr,ht,fun p hp =>
        (mem' t (liftP p hp) hp).mp (info _ hp).1,
      fun p x hp nx mx => (single (liftP p hp) hp x nx mx).2.1,
      fun p x hp nx mx => (single (liftP p hp) hp x nx mx).2.2,?_⟩,tw,?_,
      fun p x hp nx mx => (single (liftP p hp) hp x nx mx).1⟩
    · intro p x y z hp nx ny nz mx my mz xy yz
      let p' := liftP p hp
      obtain ⟨i,ni,mi,a⟩ := small p' hp x nx mx
      obtain ⟨j,nj,mj,b⟩ := small p' hp y ny my
      obtain ⟨k,nk,mk,c⟩ := small p' hp z nz mz
      have h := (info p' hp).2.2 i j k ((name i).mpr ni) ((name j).mpr nj) ((name k).mpr nk)
        ((mem' i _ hp).mpr mi) ((mem' j _ hp).mpr mj) ((mem' k _ hp).mpr mk)
        ((edge i j p' hp ni nj).mpr (d.substLE hp a b xy))
        ((edge j k p' hp nj nk).mpr (d.substLE hp b c yz))
      exact d.substLE hp (d.symEq hp a) (d.symEq hp c) ((edge i k p' hp ni nk).mp h)
    · intro x hx
      let y : Y₀ := ⟨x,HProof.tr D l _ W.property _ hx⟩
      exact (name y).mp (nw y hx)
  · rintro ⟨f,tw,nw,cov⟩
    refine ⟨(name _).mpr f.carrier,(name _).mpr f.order,tw,
      fun x hx => (name x).mpr (nw _ hx),fun p hp =>
      ⟨(mem' t p hp).mpr (f.mem _ hp),?_,?_⟩⟩
    · intro x nx mx
      have a := (name x).mp nx
      have b := (mem' x p hp).mp mx
      obtain ⟨y,hy,k⟩ := cov _ _ hp a b
      let y' : Y₀ := ⟨y,HProof.tr D l _ W.property _ hy⟩
      exact ⟨⟨y',hy,(eq' x y' p hp).mpr k⟩,(edge x t p hp a f.top).mpr
        (f.greatest _ _ hp a b),(edge x x p hp a a).mpr (f.refl _ _ hp a b)⟩
    · intro x y z nx ny nz mx my mz xy yz
      have a := (name x).mp nx
      have b := (name y).mp ny
      have c := (name z).mp nz
      exact (edge x z p hp a c).mpr (f.trans _ _ _ _ hp a b c
        ((mem' _ _ hp).mp mx) ((mem' _ _ hp).mp my) ((mem' _ _ hp).mp mz)
        ((edge x y p hp a b).mp xy) ((edge y z p hp b c).mp yz))

/- All projections of a stage record are in any transitive set containing F. -/
omit D l [Nonempty A] in
lemma fields {F i P R W Z : A} (T : transSet E Z) (hf : E F Z)
    (st : stage E F i P R W) : E i Z ∧ E P Z ∧ E R Z ∧ E W Z := by
  obtain ⟨z,d,g,k,j⟩ := st
  obtain ⟨hi,hz⟩ := Iterations.Construction.enclosed T hf g
  obtain ⟨hd,hw⟩ := coords T hz j
  exact ⟨hi,(coords T hd k).1,(coords T hd k).2,hw⟩

lemma graphIff (f i : Y₀) :
    graphOn EY f i ↔ graphOn E f.val i.val := by
  obtain ⟨U,t,hf,_⟩ := transCover D l f f
  have s := seqAbs D l U i f
  constructor
  · intro h
    exact (s.mp ⟨h,fun x y v => (Iterations.Construction.enclosed t hf
      ((valueIff D l f x y).mp v)).2⟩).1
  · intro h
    exact (s.mpr ⟨h,fun _ _ v => (Iterations.Construction.enclosed t hf v).2⟩).1

lemma restrictionIff (p i v : Y₀) :
    isRestriction EY p i v ↔ isRestriction E p.val i.val v.val := by
  have T := HProof.tr D l
  constructor
  · intro h z
    constructor
    · intro hz
      obtain ⟨m,x,hx,y,k⟩ := (h ⟨z,T _ v.property _ hz⟩).mp hz
      exact ⟨m,x.val,hx,y.val,(pairIff D l _ _ _).mp k⟩
    · rintro ⟨m,x,hx,y,k⟩
      let z' : Y₀ := ⟨z,T _ p.property _ m⟩
      obtain ⟨a,b⟩ := components D l z'.property k
      exact (h z').mpr ⟨m,⟨x,a⟩,hx,⟨y,b⟩,(pairIff D l _ _ _).mpr k⟩
  · intro h z
    constructor
    · intro hz
      obtain ⟨m,x,hx,y,k⟩ := (h z.val).mp hz
      obtain ⟨a,b⟩ := components D l z.property k
      exact ⟨m,⟨x,a⟩,hx,⟨y,b⟩,(pairIff D l _ _ _).mpr k⟩
    · rintro ⟨m,x,hx,y,k⟩
      exact (h z.val).mpr ⟨m,x.val,hx,y.val,(pairIff D l _ _ _).mp k⟩

lemma stageIff (F i P R W : Y₀) :
    stage EY F i P R W ↔ stage E F.val i.val P.val R.val W.val := by
  constructor
  · rintro ⟨z,d,g,k,j⟩
    exact ⟨z.val,d.val,(valueIff D l _ _ _).mp g,(pairIff D l _ _ _).mp k,
      (pairIff D l _ _ _).mp j⟩
  · rintro ⟨z,d,g,k,j⟩
    have hz := (values D l F.property g).2
    have hd := (components D l hz j).1
    exact ⟨⟨z,hz⟩,⟨d,hd⟩,(valueIff D l _ _ _).mpr g,(pairIff D l _ _ _).mpr k,
      (pairIff D l _ _ _).mpr j⟩

lemma stagesIff (F : Y₀) {f : Y₀ → Y₀ → Y₀ → Y₀ → Prop} {g : A → A → A → A → Prop}
    (h : ∀ i P R W : Y₀, stage E F.val i.val P.val R.val W.val →
      (f i P R W ↔ g i.val P.val R.val W.val)) :
    (∀ i P R W, stage EY F i P R W → f i P R W) ↔
      ∀ i P R W, stage E F.val i P R W → g i P R W := by
  constructor
  · intro a i P R W st
    obtain ⟨m,n,u,v⟩ := fields (HProof.tr D l) F.property st
    apply (h ⟨i,m⟩ ⟨P,n⟩ ⟨R,u⟩ ⟨W,v⟩ st).mp
    exact a _ _ _ _ ((stageIff D l _ _ _ _ _).mpr st)
  · intro a i P R W st
    have j := (stageIff D l _ _ _ _ _).mp st
    exact (h _ _ _ _ j).mpr (a _ _ _ _ j)

lemma preIff (P R : Y₀) :
    (isPreorder EY P R ∧ ∃ o, greatest EY P R o) ↔
    (isPreorder E P.val R.val ∧ ∃ o, greatest E P.val R.val o) := by
  let x := fun p (h : E p P.val) => (⟨p,HProof.tr D l _ P.property _ h⟩ : Y₀)
  have v (a b : Y₀) : stronger EY R a b ↔ stronger E R.val a.val b.val :=
    valueIff D l R a b
  constructor
  · rintro ⟨⟨_,pairs,refl,tran⟩,o,ho,top⟩
    refine ⟨⟨⟨o.val,ho⟩,?_,fun p hp => (v (x p hp) _).mp (refl _ hp),?_⟩,
      o.val,ho,fun p hp => (v (x p hp) o).mp (top _ hp)⟩
    · intro z hz
      obtain ⟨a,ha,b,hb,k⟩ := pairs ⟨z,HProof.tr D l _ R.property _ hz⟩ hz
      exact ⟨a.val,ha,b.val,hb,(pairIff D l _ _ _).mp k⟩
    · intro a b c ha hb hc ab bc
      exact (v (x a ha) (x c hc)).mp
        (tran _ (x b hb) _ ha hb hc ((v _ _).mpr ab) ((v _ _).mpr bc))
  · rintro ⟨⟨_,pairs,refl,tran⟩,o,ho,top⟩
    refine ⟨⟨⟨x o ho,ho⟩,?_,fun p hp => (v p p).mpr (refl _ hp),?_⟩,
      x o ho,ho,fun p hp => (v p _).mpr (top _ hp)⟩
    · intro z hz
      obtain ⟨a,ha,b,hb,k⟩ := pairs z.val hz
      exact ⟨x a ha,ha,x b hb,hb,(pairIff D l _ _ _).mpr k⟩
    · intro a b c ha hb hc ab bc
      exact (v _ _).mpr (tran _ _ _ ha hb hc ((v _ _).mp ab) ((v _ _).mp bc))

def frame (E : A → A → Prop) (U V a Q S T F : A)
    (rule : A → A → A → A → A → A → Prop) :=
  PreOrd E a ∧ Core.Iterations.inputs E a Q S T ∧
    (∃ b, Omega.nextSet E a b ∧ graphOn E F b) ∧
    (∀ i, E i a ∨ i = a → ∃ P R W, stage E F i P R W) ∧
    (∃ W, stage E F a U V W) ∧
    ∀ i P R W, stage E F i P R W →
      (isPreorder E P R ∧ ∃ o, greatest E P R o) ∧
      ∀ q r t, graphValue E Q i q → graphValue E S i r → graphValue E T i t →
        rule P R W q r t

lemma frameIff [Nonempty (Elem E Y)] (wf : WellFounded E)
    (valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    (U V a Q S T F : Y₀) :
    frame EY U V a Q S T F (stepTest EY LocalAtomic.codes) ↔
      frame E U.val V.val a.val Q.val S.val T.val F.val (coordinate E C) := by
  have trY := HProof.tr D l
  have ord : PreOrd EY a ↔ PreOrd E a.val := by
    refine and_congr (transIff D l _) ⟨?_,?_⟩
    · intro h x hx
      let x' : Y₀ := ⟨x,trY _ a.property _ hx⟩
      exact (transIff D l x').mp (h x' hx)
    · exact fun h x hx => (transIff D l x).mpr (h _ hx)
  refine and_congr ord (and_congr (and_congr (graphIff D l Q a)
    (and_congr (graphIff D l S a) (graphIff D l T a)))
    (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · constructor
    · rintro ⟨b,n,g⟩
      exact ⟨b.val,(MasterProof.nextH D l _ _).mp n,(graphIff D l _ _).mp g⟩
    · rintro ⟨b,n,g⟩
      obtain ⟨W,t,hf,_⟩ := transCover D l F F
      have bw : setIncl E b W.val := by
        intro x hx
        obtain ⟨y,h⟩ := (g.1.1 x).mp hx
        exact (Iterations.Construction.enclosed t hf h).1
      let b' : Y₀ := ⟨b,subsetIn D l W.property bw⟩
      exact ⟨b',(MasterProof.nextH D l _ _).mpr n,(graphIff D l _ _).mpr g⟩
  · constructor
    · intro h i hi
      have m : E i Y := hi.elim (trY _ a.property _) (fun e => e.symm ▸ a.property)
      let i' : Y₀ := ⟨i,m⟩
      obtain ⟨P,R,W,st⟩ := h i' (hi.imp id Subtype.ext)
      exact ⟨P.val,R.val,W.val,(stageIff D l _ _ _ _ _).mp st⟩
    · intro h i hi
      obtain ⟨P,R,W,st⟩ := h i.val (hi.imp id (congrArg Subtype.val))
      obtain ⟨_,b,c,d⟩ := fields trY F.property st
      exact ⟨⟨P,b⟩,⟨R,c⟩,⟨W,d⟩,(stageIff D l _ _ _ _ _).mpr st⟩
  · constructor
    · rintro ⟨W,st⟩
      exact ⟨W.val,(stageIff D l _ _ _ _ _).mp st⟩
    · rintro ⟨W,st⟩
      exact ⟨⟨W,(fields trY F.property st).2.2.2⟩,(stageIff D l _ _ _ _ _).mpr st⟩
  · apply stagesIff D l
    intro i P R W _
    rw [preIff D l]
    refine and_congr_right fun pre => ?_
    have step := fun q r t => coordinateCode D l wf P R W q r t
      ⟨D.z,D.ac,pre.1,valid _ _ pre.1⟩
    constructor
    · intro h q r t iq ir it
      let q' : Y₀ := ⟨q,(values D l Q.property iq).2⟩
      let r' : Y₀ := ⟨r,(values D l S.property ir).2⟩
      let t' : Y₀ := ⟨t,(values D l T.property it).2⟩
      exact (step q' r' t').mp (h _ _ _ ((valueIff D l _ _ _).mpr iq)
        ((valueIff D l _ _ _).mpr ir) ((valueIff D l _ _ _).mpr it))
    · intro h q r t iq ir it
      exact (step q r t).mpr (h _ _ _ ((valueIff D l _ _ _).mp iq)
        ((valueIff D l _ _ _).mp ir) ((valueIff D l _ _ _).mp it))

open private Iterations.Construction.fits Iterations.Construction.fitsIff
  Iterations.Construction.cond Iterations.Construction.condF Iterations.Construction.condReal
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations

lemma fitsAbs (o T p i : Y₀) (ho : o.val = w₀) (g : graphOn E p.val i.val) :
    Iterations.Construction.fits EY true o T p ↔ Core.Iterations.small E true T.val p.val := by
  have least : Omega.leastInductive E o.val := ho.symm ▸ D.ho
  rw [← Iterations.Construction.fitsIff D.z least]
  unfold Iterations.Construction.fits
  simp only [ite_true]
  have T' := HProof.tr D l
  have supp (a : Y₀) :
      (∀ j, EY j a ↔ ∃ x, graphValue EY p j x ∧ ¬ graphValue EY T j x) ↔
      (∀ j, E j a.val ↔ ∃ x, graphValue E p.val j x ∧ ¬ graphValue E T.val j x) := by
    constructor
    · intro h j
      constructor
      · intro hj
        obtain ⟨x,v,m⟩ := (h ⟨j,T' _ a.property _ hj⟩).mp hj
        exact ⟨x.val,(valueIff D l _ _ _).mp v,fun e => m ((valueIff D l _ _ _).mpr e)⟩
      · rintro ⟨x,v,m⟩
        obtain ⟨hj,hx⟩ := values D l p.property v
        exact (h ⟨j,hj⟩).mpr ⟨⟨x,hx⟩,(valueIff D l _ _ _).mpr v,
          fun e => m ((valueIff D l _ _ _).mp e)⟩
    · intro h j
      constructor
      · intro hj
        obtain ⟨x,v,m⟩ := (h j.val).mp hj
        exact ⟨⟨x,(values D l p.property v).2⟩,(valueIff D l _ _ _).mpr v,
          fun e => m ((valueIff D l _ _ _).mp e)⟩
      · rintro ⟨x,v,m⟩
        exact (h j.val).mpr ⟨x.val,(valueIff D l _ _ _).mp v,fun e => m ((valueIff D l _ _ _).mpr e)⟩
  have inj (f : Y₀) :
      (∀ a b c, graphValue EY f a c → graphValue EY f b c → a = b) ↔
      (∀ a b c, graphValue E f.val a c → graphValue E f.val b c → a = b) := by
    constructor
    · intro h a b c u v
      obtain ⟨ha,hc⟩ := values D l f.property u
      exact congrArg Subtype.val (h ⟨a,ha⟩ ⟨b,(values D l f.property v).1⟩ ⟨c,hc⟩
        ((valueIff D l _ _ _).mpr u) ((valueIff D l _ _ _).mpr v))
    · intro h a b c u v
      exact Subtype.ext (h _ _ _ ((valueIff D l _ _ _).mp u) ((valueIff D l _ _ _).mp v))
  constructor
  · rintro ⟨a,n,f,h,hn,hf,hv,hj⟩
    subst n
    have b := (seqAbs D l o a f).mp ⟨hf,hv⟩
    exact ⟨a.val,o.val,f.val,(supp a).mp h,rfl,b.1,b.2,(inj f).mp hj⟩
  · rintro ⟨a,n,f,h,hn,hf,hv,hj⟩
    subst n
    have ah : E a Y := by
      apply subsetIn D l i.property
      intro j hj
      obtain ⟨x,v,_⟩ := (h j).mp hj
      exact (g.1.1 j).mpr ⟨x,v⟩
    let a' : Y₀ := ⟨a,ah⟩
    let f' : Y₀ := ⟨f,seqIn D l o.property ah ⟨hf,hv⟩⟩
    have b := (seqAbs D l o a' f').mpr ⟨hf,hv⟩
    exact ⟨a',o,f',(supp a').mpr h,rfl,b.1,b.2,(inj f').mpr hj⟩

lemma legalIff [Nonempty (Elem E Y)] (wf : WellFounded E) (cl : ∀ P R, clauses E C P R)
    (F Q i p : Y₀) :
    legal EY LocalAtomic.codes F Q i p ↔ legal E C F.val Q.val i.val p.val := by
  constructor
  · rintro ⟨P,R,W,q,x,v,st,iq,ix,xw,a,h,m⟩
    exact ⟨P.val,R.val,W.val,q.val,x.val,v.val,(stageIff D l _ _ _ _ _).mp st,
      (valueIff D l _ _ _).mp iq,(valueIff D l _ _ _).mp ix,xw,
      (restrictionIff D l _ _ _).mp a,h,(queryIff D l wf P R x q v h (cl _ _) true).mp m⟩
  · rintro ⟨P,R,W,q,x,v,st,iq,ix,xw,a,h,m⟩
    have T := HProof.tr D l
    obtain ⟨_,b,c,d⟩ := fields T F.property st
    let P' : Y₀ := ⟨P,b⟩
    let R' : Y₀ := ⟨R,c⟩
    let q' : Y₀ := ⟨q,(values D l Q.property iq).2⟩
    let x' : Y₀ := ⟨x,(values D l p.property ix).2⟩
    let v' : Y₀ := ⟨v,T _ b _ h⟩
    exact ⟨P',R',⟨W,d⟩,q',x',v',(stageIff D l _ _ _ _ _).mpr st,(valueIff D l _ _ _).mpr iq,
      (valueIff D l _ _ _).mpr ix,xw,(restrictionIff D l _ _ _).mpr a,h,
      (queryIff D l wf P' R' x' q' v' h (cl _ _) true).mpr m⟩

def carriers (E : A → A → Prop) (C : Atomic.Codes) (Q T F : A) :=
  ∀ i P R W, stage E F i P R W → ∀ p, E p P ↔
    graphOn E p i ∧ Core.Iterations.small E true T p ∧ ∀ k, E k i → legal E C F Q k p

def innerCarriers (E : A → A → Prop) (C : Atomic.Codes) (o Q T F : A) :=
  ∀ i P R W, stage E F i P R W → ∀ p, E p P ↔ Iterations.Construction.cond E C true o T Q F i p

/-- For the reverse carrier inclusion, every coordinate of a legal
function lies in a transitive cover of F. Thus the whole function is
available to the local universal quantifier. -/
lemma carriersIff [Nonempty (Elem E Y)] (wf : WellFounded E) (cl : ∀ P R, clauses E C P R)
    (o Q T F : Y₀) (ho : o.val = w₀) :
    innerCarriers EY LocalAtomic.codes o Q T F ↔ carriers E C Q.val T.val F.val := by
  unfold innerCarriers carriers
  apply stagesIff D l
  intro i P R W _
  let prop := fun p => graphOn E p i.val ∧ Core.Iterations.small E true T.val p ∧
    ∀ k, E k i.val → legal E C F.val Q.val k p
  have eq (p : Y₀) : Iterations.Construction.cond EY LocalAtomic.codes true o T Q F i p ↔ prop p.val := by
    unfold Iterations.Construction.cond prop
    rw [graphIff D l]
    refine and_congr_right fun h => and_congr (fitsAbs D l o T p i ho h) ⟨?_,?_⟩
    · intro a k hk
      let k' : Y₀ := ⟨k,HProof.tr D l _ i.property _ hk⟩
      exact (legalIff D l wf cl F Q k' p).mp (a k' hk)
    · intro a k hk
      exact (legalIff D l wf cl F Q k p).mpr (a _ hk)
  constructor
  · intro h p
    constructor
    · intro hp
      let p' : Y₀ := ⟨p,HProof.tr D l _ P.property _ hp⟩
      exact (eq p').mp ((h p').mp hp)
    · intro a
      obtain ⟨U,t,hf,_⟩ := transCover D l F F
      have ph : E p Y := by
        apply seqIn D l U.property i.property
        refine ⟨a.1,?_⟩
        intro k x ix
        have hk := (a.1.1.1 k).mpr ⟨x,ix⟩
        obtain ⟨P₀,R₀,W₀,_,y,_,st,_,iy,yw,_⟩ := a.2.2 k hk
        obtain rfl := (a.1.1.2 k hk).unique ix iy
        exact t _ (fields t hf st).2.2.2 _ yw
      exact (h ⟨p,ph⟩).mpr ((eq _).mpr a)
  · intro h p
    exact (h p.val).trans (eq p).symm

def orderTest (E : A → A → Prop) (C : Atomic.Codes) (F Q S k p q : A) :=
  ∃ P R W u r x y v, stage E F k P R W ∧ graphValue E Q k u ∧ graphValue E S k r ∧
    graphValue E p k x ∧ graphValue E q k y ∧ isRestriction E p k v ∧
      edgeTest E C P R r x y v

def orders (E : A → A → Prop) (Q S F : A) (cmp : A → A → A → A → A → A → Prop) :=
  ∀ i P R W, stage E F i P R W → ∀ z, E z R ↔
    ∃ p q, kuratowski E p q z ∧ E p P ∧ E q P ∧ ∀ k, E k i → cmp F Q S k p q

variable {U V a Q S T F i P R W : A}

omit D l in
lemma parameters (z : modelsZF E)
    (fr : frame E U V a Q S T F (coordinate E C))
    (ca : carriers E C Q T F) (st : stage E F i P R W)
    {k P' R' W' p x : A} (hk : E k i) (st' : stage E F k P' R' W')
    (hp : E p P) (hx : graphValue E p k x) :
    isName E P' x ∧ ∀ v, isRestriction E p k v → E v P' := by
  obtain ⟨_,inp,⟨b,_,fn⟩,_,_,data⟩ := fr
  obtain ⟨g,_,c⟩ := (ca _ _ _ _ st p).mp hp
  obtain ⟨L,M,X,u,y,v,h,ku,ky,ym,res,vl,_⟩ := c k hk
  obtain rfl := (g.1.2 k hk).unique hx ky
  have uniq : L = P' ∧ X = W' := by
    obtain ⟨w,d,m,j,l⟩ := h
    obtain ⟨w',d',m',j',l'⟩ := st'
    have e := (fn.1.2 k ((fn.1.1 k).mpr ⟨w,m⟩)).unique m m'
    obtain ⟨e',ex⟩ := (pairEquality E z _ _ _ _ _ _ l l').mp e
    exact ⟨((pairEquality E z _ _ _ _ _ _ j j').mp e').1,ex⟩
  obtain ⟨rfl,rfl⟩ := uniq
  have ka := (inp.1.1.1 k).mpr ⟨u,ku⟩
  obtain ⟨r,kr⟩ := (inp.2.1.1.1 k).mp ka
  obtain ⟨t,kt⟩ := (inp.2.2.1.1 k).mp ka
  have co := (data _ _ _ _ st').2 _ _ _ ku kr kt
  exact ⟨co.2.2.1 x ym,fun w e => (existsRestriction E z p k).unique res e ▸ vl⟩

lemma compareIff [Nonempty (Elem E Y)] (wf : WellFounded E)
    (valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    (U V a Q S T F i P R W p q k : Y₀)
    (fr : frame E U.val V.val a.val Q.val S.val T.val F.val (coordinate E C))
    (ca : carriers E C Q.val T.val F.val)
    (st : stage E F.val i.val P.val R.val W.val) (hp : EY p P) (hq : EY q P) (hk : EY k i) :
    orderTest EY LocalAtomic.codes F Q S k p q ↔
      compares E C F.val Q.val S.val k.val p.val q.val := by
  have edge (I J X u r x y v : Y₀) (s : stage E F.val k.val I.val J.val X.val)
      (hx : graphValue E p.val k.val x.val) (hy : graphValue E q.val k.val y.val)
      (h : isRestriction E p.val k.val v.val) :
      edgeTest EY LocalAtomic.codes I J r x y v ↔
        Core.TwoStep.below E C I.val J.val u.val r.val x.val y.val v.val := by
    have pre := (fr.2.2.2.2.2 _ _ _ _ s).1.1
    obtain ⟨nx,vp⟩ := parameters D.z fr ca st hk s hp hx
    have ny := (parameters D.z fr ca st hk s hq hy).1
    exact edgeIff D l wf I J u r x y v ⟨D.z,D.ac,pre,valid _ _ pre⟩ (vp _ h) nx ny
  constructor
  · rintro ⟨I,J,X,u,r,x,y,v,s,ku,kr,hx,hy,h,e⟩
    have s' := (stageIff D l _ _ _ _ _).mp s
    have j := (valueIff D l _ _ _).mp hx
    have m := (valueIff D l _ _ _).mp hy
    have t := (restrictionIff D l _ _ _).mp h
    exact ⟨I.val,J.val,X.val,u.val,r.val,x.val,y.val,v.val,s',
      (valueIff D l _ _ _).mp ku,(valueIff D l _ _ _).mp kr,j,m,t,
      (edge I J X u r x y v s' j m t).mp e⟩
  · rintro ⟨I,J,X,u,r,x,y,v,s,ku,kr,hx,hy,h,e⟩
    obtain ⟨_,b,c,d⟩ := fields (HProof.tr D l) F.property s
    let I' : Y₀ := ⟨I,b⟩
    let J' : Y₀ := ⟨J,c⟩
    let X' : Y₀ := ⟨X,d⟩
    let u' : Y₀ := ⟨u,(values D l Q.property ku).2⟩
    let r' : Y₀ := ⟨r,(values D l S.property kr).2⟩
    let x' : Y₀ := ⟨x,(values D l p.property hx).2⟩
    let y' : Y₀ := ⟨y,(values D l q.property hy).2⟩
    let v' : Y₀ := ⟨v,subsetIn D l p.property fun z hz => ((h z).mp hz).1⟩
    exact ⟨I',J',X',u',r',x',y',v',(stageIff D l _ _ _ _ _).mpr s,
      (valueIff D l _ _ _).mpr ku,(valueIff D l _ _ _).mpr kr,
      (valueIff D l _ _ _).mpr hx,(valueIff D l _ _ _).mpr hy,(restrictionIff D l _ _ _).mpr h,
      (edge I' J' X' u' r' x' y' v' s hx hy h).mpr e⟩

lemma ordersIff [Nonempty (Elem E Y)] (wf : WellFounded E)
    (valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    (U V a Q S T F : Y₀)
    (fr : frame E U.val V.val a.val Q.val S.val T.val F.val (coordinate E C))
    (ca : carriers E C Q.val T.val F.val) :
    orders EY Q S F (orderTest EY LocalAtomic.codes) ↔
      orders E Q.val S.val F.val (compares E C) := by
  unfold orders
  apply stagesIff D l
  intro i P R W st
  have T' := HProof.tr D l
  have step (p q : Y₀) (hp : EY p P) (hq : EY q P) :
      (∀ k, EY k i → orderTest EY LocalAtomic.codes F Q S k p q) ↔
        ∀ k, E k i.val → compares E C F.val Q.val S.val k p.val q.val := by
    have e (k : Y₀) := compareIff D l wf valid U V a Q S T F i P R W p q k fr ca st hp hq
    exact ⟨fun h k hk => (e ⟨k,T' _ i.property _ hk⟩ hk).mp (h _ hk),
      fun h k hk => (e k hk).mpr (h _ hk)⟩
  constructor
  · intro h z
    constructor
    · intro hz
      obtain ⟨p,q,pair,hp,hq,m⟩ := (h ⟨z,T' _ R.property _ hz⟩).mp hz
      exact ⟨p.val,q.val,(pairIff D l _ _ _).mp pair,hp,hq,(step p q hp hq).mp m⟩
    · rintro ⟨p,q,pair,hp,hq,m⟩
      let p' : Y₀ := ⟨p,T' _ P.property _ hp⟩
      let q' : Y₀ := ⟨q,T' _ P.property _ hq⟩
      let z' : Y₀ := ⟨z,kp D l p'.property q'.property pair⟩
      exact (h z').mpr ⟨p',q',(pairIff D l _ _ _).mpr pair,hp,hq,(step _ _ hp hq).mpr m⟩
  · intro h z
    constructor
    · intro hz
      obtain ⟨p,q,pair,hp,hq,m⟩ := (h z.val).mp hz
      let p' : Y₀ := ⟨p,T' _ P.property _ hp⟩
      let q' : Y₀ := ⟨q,T' _ P.property _ hq⟩
      exact ⟨p',q',(pairIff D l _ _ _).mpr pair,hp,hq,(step _ _ hp hq).mpr m⟩
    · rintro ⟨p,q,pair,hp,hq,m⟩
      exact (h z.val).mpr ⟨p.val,q.val,(pairIff D l _ _ _).mp pair,hp,hq,(step p q hp hq).mp m⟩

omit D l
lemma split (z : modelsZF E) (ac : satisfies E choiceAx default)
    (valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) :
    presentation E C U V a Q S T F ↔
      frame E U V a Q S T F (coordinate E C) ∧
      carriers E C Q T F ∧ orders E Q S F (compares E C) := by
  constructor
  · rintro ⟨ha,inp,sys,fac,last⟩
    have results := Iterations.verification E z ac C valid true a Q S T F ha inp sys fac
    refine ⟨⟨⟨ha.1,fun _ hi => (ordMember ha hi).1⟩,inp,sys.dom,sys.full,last,?_⟩,
      sys.carrier,sys.order⟩
    intro i P R W st
    obtain ⟨pre,o,top,_⟩ := results.pre _ _ _ _ st
    refine ⟨⟨pre,o,top⟩,?_⟩
    intro q r t iq ir it
    have f := fac _ _ _ _ _ _ _ st iq ir it pre ⟨o,top⟩
    exact ⟨f,sys.reps _ _ _ _ _ _ _ st iq ir it pre f⟩
  · rintro ⟨⟨ha,inp,dom,full,last,info⟩,ca,order⟩
    exact ⟨ordOfTransitiveMembers z ha.1 ha.2,inp,⟨dom,full,ca,order,
      fun _ _ _ _ _ _ _ st iq ir it _ _ => ((info _ _ _ _ st).2 _ _ _ iq ir it).2⟩,
      fun _ _ _ _ _ _ _ st iq ir it _ _ => ((info _ _ _ _ st).2 _ _ _ iq ir it).1,last⟩

open private realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

/- Formula codes for the three parts of split. The arity of every
auxiliary test is independent of the iteration length. -/
private def orderTestF (C : Atomic.Codes) (F Q S k p q : α) :=
  exist (exist (exist (exist (exist (exist (exist (exist (
    Iterations.Construction.stageF (u8 F) (u8 k) v7 v6 v5 ⊓
    (Core.eval (u8 Q) (u8 k) v4 ⊓ (Core.eval (u8 S) (u8 k) v3 ⊓
    (Core.eval (u8 p) (u8 k) v2 ⊓ (Core.eval (u8 q) (u8 k) v1 ⊓
    (Core.restriction (u8 p) (u8 k) v0 ⊓ edgeF C v7 v6 v3 v2 v1 v0)))))))))))))

private lemma orderTestReal (C : Atomic.Codes) (F Q S k p q : α) :
    @Formula.Realize L A (interpret E) α (orderTestF C F Q S k p q) s ↔
    orderTest E C (s F) (s Q) (s S) (s k) (s p) (s q) := by
  let _ := interpret E
  simp only [orderTestF,orderTest,existClause,Formula.realize_inf,
    Iterations.Construction.stageReal,evalReal,realRestr,edgeReal,Option.elim]

private def ordersF (C : Atomic.Codes) (Q S F : α) :=
  univ (univ (univ (univ ((Iterations.Construction.stageF (u4 F) v3 v2 v1 v0).imp
    (univ ((mem v0 v2).iff (exist (exist (pair v1 v0 v2 ⊓
      (mem v1 v5 ⊓ (mem v0 v5 ⊓ ball v6
        (orderTestF C (u8 F) (u8 Q) (u8 S) v0 v2 v1))))))))))))

private lemma ordersReal (C : Atomic.Codes) (Q S F : α) :
    @Formula.Realize L A (interpret E) α (ordersF C Q S F) s ↔
      orders E (s Q) (s S) (s F) (orderTest E C) := by
  let _ := interpret E
  simp only [ordersF,orders,univClause,existClause,Core.ball,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_inf,Iterations.Construction.stageReal,pairReal,memReal,orderTestReal,Option.elim]

private def carriersF (C : Atomic.Codes) (o Q T F : α) :=
  univ (univ (univ (univ ((Iterations.Construction.stageF (u4 F) v3 v2 v1 v0).imp
    (univ ((mem v0 v3).iff
      (Iterations.Construction.condF C true (u5 o) (u5 T) (u5 Q) (u5 F) v4 v0)))))))

private lemma carriersReal (C : Atomic.Codes) (o Q T F : α) :
    @Formula.Realize L A (interpret E) α (carriersF C o Q T F) s ↔
    innerCarriers E C (s o) (s Q) (s T) (s F) := by
  let _ := interpret E
  simp only [carriersF,innerCarriers,univClause,Formula.realize_imp,Formula.realize_iff,
    Iterations.Construction.stageReal,memReal,Iterations.Construction.condReal,Option.elim]

private def preF (P R : α) :=
  (exist (mem v0 (some P)) ⊓
    (ball R (bex (some P) (bex (u2 P) (pair v1 v0 v2))) ⊓
    (ball P (Core.eval (some R) v0 v0) ⊓
    univ (univ (univ ((mem v2 (u3 P) ⊓ mem v1 (u3 P) ⊓ mem v0 (u3 P) ⊓
      Core.eval (u3 R) v2 v1 ⊓ Core.eval (u3 R) v1 v0).imp (Core.eval (u3 R) v2 v0))))))) ⊓
  exist (mem v0 (some P) ⊓ ball (some P) (Core.eval (u2 R) v0 v1))

private lemma preSpec (P R : α) :
    @Formula.Realize L A (interpret E) α (preF P R) s ↔
      isPreorder E (s P) (s R) ∧ ∃ o, greatest E (s P) (s R) o := by
  let _ := interpret E
  simp only [preF,Core.ball,Core.bex,univClause,existClause,Formula.realize_imp,Formula.realize_inf,
    memReal,pairReal,evalReal,Option.elim,and_imp,isPreorder,stronger,greatest]

private def dataF (C : Atomic.Codes) (Q S T F : α) :=
  univ (univ (univ (univ ((Iterations.Construction.stageF (u4 F) v3 v2 v1 v0).imp
    (preF v2 v1 ⊓ univ (univ (univ
      ((Core.eval (u7 Q) v6 v2 ⊓ Core.eval (u7 S) v6 v1 ⊓ Core.eval (u7 T) v6 v0).imp
        (stepF C v5 v4 v3 v2 v1 v0)))))))))

private def frameF (C : Atomic.Codes) (U V a Q S T F : α) :=
  boundedOrdinal a ⊓
    ((functionGraph Q a ⊓ (functionGraph S a ⊓ functionGraph T a)) ⊓
    (exist (Core.successor (some a) v0 ⊓ functionGraph (some F) v0) ⊓
    (univ ((mem v0 (some a) ⊔ Core.eq v0 (some a)).imp (exist (exist (exist
      (Iterations.Construction.stageF (u4 F) v3 v2 v1 v0))))) ⊓
    (exist (Iterations.Construction.stageF (some F) (some a) (some U) (some V) v0) ⊓
      dataF C Q S T F))))

private lemma frameReal (C : Atomic.Codes) (U V a Q S T F : α) :
    @Formula.Realize L A (interpret E) α (frameF C U V a Q S T F) s ↔
      frame E (s U) (s V) (s a) (s Q) (s S) (s T) (s F) (stepTest E C) := by
  let _ := interpret E
  simp only [frameF,frame,dataF,Core.Iterations.inputs,Core.successor,Omega.nextSet,preReal,
    univClause,existClause,Formula.realize_imp,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_iff,memReal,eqReal,fnReal,evalReal,Iterations.Construction.stageReal,
    preSpec,stepReal,Option.elim,and_imp]

def presentationF (U V a Q S T F : α) :=
  frameF LocalAtomic.codes U V a Q S T F ⊓
    (exist (Core.Truth.omegaForm v0 ⊓
      carriersF LocalAtomic.codes v0 (some Q) (some T) (some F)) ⊓
    ordersF LocalAtomic.codes Q S F)

include D l in
/-- Soundness and completeness hold for every tuple in Y. -/
lemma presentationReal [Nonempty (Elem E Y)] (wf : WellFounded E)
    (cl : ∀ P R, clauses E C P R)
    (s : α → Y₀) (U V a Q S T F : α) :
    @Formula.Realize L Y₀ (interpret EY) α (presentationF U V a Q S T F) s ↔
    presentation E C (s U).val (s V).val (s a).val (s Q).val (s S).val (s T).val (s F).val := by
  let _ := interpret EY
  have valid := validOfClauses D.z cl
  simp only [presentationF,Formula.realize_inf,existClause,frameReal,carriersReal,ordersReal,Option.elim]
  rw [split D.z D.ac valid,frameIff D l wf valid]
  refine and_congr_right fun fr => ?_
  have ca :
      (∃ o : Y₀, Formula.Realize (Core.Truth.omegaForm (none : Option α)) (fun i => i.elim o s) ∧
        innerCarriers EY LocalAtomic.codes o (s Q) (s T) (s F)) ↔
      carriers E C (s Q).val (s T).val (s F).val := by
    have om (o : Y₀) := MasterProof.omegaReal D l (fun i : Option α => i.elim o s) none
    constructor
    · rintro ⟨o,h,t⟩
      exact (carriersIff D l wf cl o _ _ _ ((om o).mp h)).mp t
    · intro h
      let o : Y₀ := ⟨w₀,omegaIn D l⟩
      exact ⟨o,(om o).mpr rfl,(carriersIff D l wf cl o _ _ _ rfl).mpr h⟩
  refine Iff.trans (and_congr ca Iff.rfl) ?_
  exact and_congr_right fun c => ordersIff D l wf valid _ _ _ _ _ _ _ fr c

end LocalStage

open Specs.JointFoundations.FND02.ProperLevelRecognition (levelCode_type)
open Specs.JointFoundations.FND02.ProperForcedTests (forcedTestCode_type recognition)

/-- The only free parameters left after binding the six witnesses are
the carrier and order of the final forcing. -/
private def combined (p : TupleForm 2) (f : TupleForm 5) : TupleForm 8 :=
  LocalStage.presentationF 0 1 2 3 4 5 6 ⊓
    (exist (p.relabel ![some 7,v0] ⊓
      (mem (some 2) v0 ⊓ (mem (some 3) v0 ⊓ (mem (some 4) v0 ⊓
        (mem (some 5) v0 ⊓ mem (some 6) v0))))) ⊓
    f.relabel ![2,3,4,6,7])

private lemma combinedReal (z : modelsZF E) (ac : satisfies E choiceAx default)
    (wf : WellFounded E) (cl : ∀ P R, Atomic.clauses E C P R)
    (r : Reg E θ) (hY : satisfies E (hLevel 0 1) ![θ,Y])
    (p : TupleForm 2) (f : TupleForm 5) (u v a q s t g k : Y₀) :
    Core.truth EY (combined p f) ![u,v,a,q,s,t,g,k] ↔
    presentation E C u.val v.val a.val q.val s.val t.val g.val ∧
    (∃ H : Y₀, Core.truth EY p ![k,H] ∧ EY a H ∧ EY q H ∧ EY s H ∧ EY t H ∧ EY g H) ∧
    Core.truth EY f ![a,q,s,g,k] := by
  obtain ⟨o,d⟩ := dataOfReg z ac r
  obtain ⟨H',l⟩ := level d
  have e : Y = H' := (levelReal d l ![θ,Y] 0 1 rfl).mp hY
  subst H'
  let : Nonempty Y₀ := ⟨k⟩
  let _ := interpret EY
  simp only [Core.truth,combined,Formula.realize_inf,LocalStage.presentationReal d l wf cl,
    existClause,Formula.realize_relabel,memReal]
  refine and_congr Iff.rfl (and_congr (exists_congr fun H => and_congr ?_ Iff.rfl) ?_)
  · apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl
  · apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl

private lemma levelMembership (z : modelsZF E) (ac : satisfies E choiceAx default)
    {θ Y : A} (r : Reg E θ) (hY : satisfies E (hLevel 0 1) ![θ,Y]) (x : A) :
    E x Y ↔ InH E θ x := by
  obtain ⟨o,d⟩ := dataOfReg z ac r
  obtain ⟨H,l⟩ := level d
  have e : Y = H := (levelReal d l ![θ,Y] 0 1 rfl).mp hY
  subst H
  exact (l x).trans (realH d ![x,θ] 0 1 rfl).symm

theorem recognitionOfTests (z : modelsZF E) (ac : satisfies E choiceAx default)
    (wf : WellFounded E) (cl : ∀ P R, Atomic.clauses E C P R)
    (levels : levelCode_type.{w}) (tests : recognition E C N K) : recognizes E K C N := by
  obtain ⟨p,hp⟩ := levels
  obtain ⟨f,sound,complete⟩ := tests
  refine ⟨combined p f,?_,?_⟩
  · intro θ Y r hy u v a q s t g k h
    obtain ⟨it,⟨H,levelH,ha,hq,hs,ht,hg⟩,test⟩ :=
      (combinedReal z ac wf cl r hy p f u v a q s t g k).mp h
    obtain ⟨l,m⟩ := hp E z ac θ Y r hy k H
    obtain ⟨reg,lev⟩ := l.mp levelH
    refine ⟨it,⟨reg,?_,sound θ Y r hy u v a q s t g k H it reg lev ha hq hs ht hg test⟩,
      H.val,lev,(levelMembership z ac r hy H.val).mp H.property⟩
    intro x hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact (m reg lev a).mp ha
    · exact (m reg lev q).mp hq
    · exact (m reg lev s).mp hs
    · exact (m reg lev t).mp ht
    · exact (m reg lev g).mp hg
  intro U V a Q S T F k it su
  obtain ⟨b,hb,cmp⟩ := complete U V a Q S T F k it su
  obtain ⟨H,c,lev,hc,smallH⟩ := enclosingBound z ac su.1
  obtain ⟨e,he,up⟩ := upper z hb hc
  refine ⟨e,he,?_⟩
  intro θ Y eθ r hy u v x q s t g j eu ev ex eq es et eg ej
  have ord := ((regularReal (E := E) ![θ] 0).mp r).1.1.1
  obtain ⟨bθ,cθ⟩ := up θ ord eθ
  let H' : Elem E Y := ⟨H,(levelMembership z ac r hy H).mpr (smallH θ cθ r)⟩
  have ok := cmp θ Y bθ r hy u v x q s t g j H' eu ev ex eq es et eg ej lev
  subst U V a Q S T F k
  obtain ⟨l,m⟩ := hp E z ac θ Y r hy j H'
  have contain := m su.1 lev
  refine (combinedReal z ac wf cl r hy p f u v x q s t g j).mpr
    ⟨it,⟨H',l.mpr ⟨su.1,lev⟩,?_,?_,?_,?_,?_⟩,ok⟩
  · exact (contain x).mpr (su.2.1 _ (.inl rfl))
  · exact (contain q).mpr (su.2.1 _ (.inr (.inl rfl)))
  · exact (contain s).mpr (su.2.1 _ (.inr (.inr (.inl rfl))))
  · exact (contain t).mpr (su.2.1 _ (.inr (.inr (.inr (.inl rfl)))))
  · exact (contain g).mpr (su.2.1 _ (.inr (.inr (.inr (.inr rfl)))))

/-- Conditional assembly, with the two remaining child propositions explicit. -/
theorem levels_conditional (tests : forcedTestCode_type.{u}) (levels : levelCode_type.{u+1}) :
    levels_type.{u} := by
  obtain ⟨C,N,r,b,defs,valid,hV,hM⟩ := commonLevels.{u}
  obtain ⟨v,m⟩ := tests C N r b defs formulas_conditional LocalAtomic.codes
  refine ⟨C,N,r.1,valid,?_,?_⟩
  · intro J
    have h := LocalAtomic.agreement ambient ambientChoice ZFSet.mem_wf r.2.1
    exact (hV J).2 (recognitionOfTests J ambient ambientChoice ZFSet.mem_wf r.2.1 levels (v h J))
  intro M _ tr z ac
  obtain ⟨law,cl,pre,h⟩ := hM M tr z ac
  have wf : WellFounded (B M) := InvImage.wf (fun x : ↥M => x.val) ZFSet.mem_wf
  have t := m M tr z ac (LocalAtomic.agreement z ac wf cl)
  exact ⟨law,pre,fun J => ⟨(h J).2.2 (recognitionOfTests J z ac wf cl levels (t J)),(h J).2.1⟩⟩

end JointFoundations.FND02.ProperLevels

universe v8_closure_088cbfe22b0706b5_u0
theorem _root_.«JointFoundations».«FND02».«ProperLevels».«formulas» : _root_.«Specs».«JointFoundations».«FND02».«ProperLevels».«formulas_type».{v8_closure_088cbfe22b0706b5_u0} :=
  @_root_.«JointFoundations».«FND02».«ProperLevels».«formulas_conditional».{v8_closure_088cbfe22b0706b5_u0}
theorem _root_.«JointFoundations».«FND02».«ProperLevels».«levels» : _root_.«Specs».«JointFoundations».«FND02».«ProperLevels».«levels_type».{v8_closure_088cbfe22b0706b5_u0} :=
  @_root_.«JointFoundations».«FND02».«ProperLevels».«levels_conditional».{v8_closure_088cbfe22b0706b5_u0} (@_root_.«JointFoundations».«FND02».«ProperForcedTests».«forcedTestCode».{v8_closure_088cbfe22b0706b5_u0}) (@_root_.«JointFoundations».«FND02».«ProperLevelRecognition».«levelCode».{(v8_closure_088cbfe22b0706b5_u0 + 1)})
