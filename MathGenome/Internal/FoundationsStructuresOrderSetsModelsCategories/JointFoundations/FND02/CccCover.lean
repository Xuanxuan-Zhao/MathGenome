import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CccCover
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import Batteries.Tactic.OpenPrivate

universe u w
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Core.ForcingSyntax
open NameProof SyntaxProof ExtensionProof TruthProof FormulaTruth Arithmetic DecisionProof
open Specs.JointFoundations.FND02.Decisions Specs.JointFoundations.FND02.Cover
open Specs.JointFoundations.FND02 (extensionFacts atomicEquivalence)
open private ambient buildExtension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open AtomicProof
open private graphIff smaller hitM hitE hitS hit facts monoM monoS supp suppReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private graphDown checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private prodReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private pairUp useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private memReal eqReal extSet unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realGraph cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private finiteBound uniform embF realEmb Emb from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private posF posReal CodesFor code atF atReal Base absName genericSupport mapSem from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions

namespace CoverProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
  {C : Atomic.Codes} {N : Names.Codes} {ψ : TupleForm 3} {l : TupleForm 6}
local notation "sat" => @Formula.Realize L _ (interpret E) _
set_option maxHeartbeats 1000000

-- An injection of omega into a finite ordinal would bound all naturals by one natural.
private theorem initialOmega (H : modelsZF E) {o : A} (h : Omega.leastInductive E o) :
    isInitial E o := by
  have d := omegaOrder E H o h
  refine ⟨ordOfTransitiveMembers H d.1 (fun x hx => (d.2 x hx).1),?_⟩
  rintro t ht ⟨f,g,r,j⟩
  have b (x : A) : ∃ y, E y o ∧ ∀ i, graphValue E f i x → E i y := by
    by_cases hx : E x t
    · obtain ⟨i,hi⟩ := (r x).mp hx
      obtain ⟨y,hy,k⟩ := h.1.2 i ((g.1.1 i).mpr ⟨x,hi⟩)
      exact ⟨y,hy,fun a ha => (k a).mpr (.inr (j a i x ha hi))⟩
    obtain ⟨y,hy,_⟩ := h.1.1
    exact ⟨y,hy,fun a ha => (hx ((r x).mpr ⟨a,ha⟩)).elim⟩
  obtain ⟨y,hy,k⟩ := finiteBound H h (fun x i => graphValue E f i x)
    (Core.eval (some (some (0 : Fin 1))) none (some none)) (fun _ => f)
    (fun _ _ => realEval _ _ _ _) b t ht
  obtain ⟨x,hx⟩ := (g.1.1 y).mp hy
  exact (d.2 y hy).2.1 (k x ((r x).mpr ⟨y,hx⟩) y hx)

private theorem sizes (H : modelsZF E) (ac : satisfies E choiceAx default)
    {a d : A} (g : graphOn E d a)
    (c : ∀ x s, graphValue E d x s → atMostCountable E s) :
    ∃ u, (∀ y, E y u ↔ ∃ x s, graphValue E d x s ∧ E y s) ∧ bound E a u := by
  obtain ⟨r,hr,_⟩ := existsRange E H d
  obtain ⟨u,hu⟩ := unionSet H r
  have spec (y) : E y u ↔ ∃ x s, graphValue E d x s ∧ E y s := by
    rw [hu]
    constructor
    · rintro ⟨s,hs,hy⟩
      obtain ⟨x,hx⟩ := (hr s).mp hs
      exact ⟨x,s,hx,hy⟩
    · rintro ⟨x,s,hx,hy⟩
      exact ⟨s,(hr s).mpr ⟨x,hx⟩,hy⟩
  have big (k w) (i : isInitial E k) (l : Omega.leastInductive E w)
      (sub : setIncl E w k) (j : injectsInto E a k) : injectsInto E u k := by
    have each (x s) (hs : graphValue E d x s) : injectsInto E s k := by
      obtain ⟨o,ho,m⟩ := c x s hs
      exact injectionTrans H m (inclusionInjection H (fun y hy => sub y (ho.2 w l.1 y hy)))
    obtain ⟨v,hv,b⟩ := boundedUnion E H ac k w i l sub a d g j each
    rwa [show u = v from extSet H (fun y => (spec y).trans (hv y).symm)]
  exact ⟨u,spec,fun ⟨w,l,j⟩ => ⟨w,l,big w w (initialOmega H l) l (fun _ h => h) j⟩,big⟩

private def potF (N : Names.Codes) (l : TupleForm 6) (P R o p f x y q : α) :=
  mem q P ⊓ Core.eval R q p ⊓ exist (exist
    (useOne N.checkF (some (some o)) (some (some x)) (some none) ⊓
     useOne N.checkF (some (some o)) (some (some y)) none ⊓
     atF l (some (some P)) (some (some R)) (some (some q)) (some (some f)) (some none) none))

private theorem potReal (h : CodesFor.{w} C ψ l) (P R o p f x y q : α) (v : α → A) :
    sat (potF N l P R o p f x y q) v ↔
    possible E C N ψ (v P) (v R) (v o) (v p) (v f) (v x) (v y) (v q) := by
  let _ := interpret E
  simp only [potF, Formula.realize_inf,memReal,realEval,existClause,oneReal,atReal h,
    Option.elim,possible,stronger,check,and_assoc]

private def apart (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (ψ : TupleForm 3) (P R o p f a b : A) :=
  ∀ x y z q r, E x a → E y b → E z b → possible E C N ψ P R o p f x y q →
    possible E C N ψ P R o p f x z r → compatible E P R q r → y = z

private def pack (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes) (ψ : TupleForm 3) :=
  ∀ P R o p f a b, withTop E P R o → ccc E P R → apart E C N ψ P R o p f a b →
    ∃ d u, family E C N ψ P R o p f a b d u

-- Form the fibers by Separation and their graph by Replacement. Uniformization
-- chooses a condition for each value inside the ground model.
private theorem collect (H : modelsZF E) (ac : satisfies E choiceAx default)
    (h : CodesFor.{w} C ψ l) : pack E C N ψ := by
  intro P R o p f a b pos cc sep
  let D := possible E C N ψ P R o p f
  let T := fun x s => ∀ y, E y s ↔ E y b ∧ ∃ q, D x y q
  let v : Fin 6 → A := ![P,R,o,p,f,b]
  let F : Form (Option (Option (Fin 6))) :=
    univ ((mem none (some none)).iff (mem none (some (some (some 5))) ⊓
      exist (potF N l (some (some (some (some 0)))) (some (some (some (some 1))))
        (some (some (some (some 2)))) (some (some (some (some 3))))
        (some (some (some (some 4)))) (some (some (some none))) (some none) none)))
  have spec (x s) : instanceRel E F v x s ↔ T x s := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,F,univClause,Formula.realize_iff,Formula.realize_inf,
      memReal,existClause,potReal h,Option.elim]
    rfl
  have total (x) (_ : E x a) : ∃! s, instanceRel E F v x s := by
    let G : Form (Option (Fin 6)) := exist (potF N l (some (some 0)) (some (some 1))
      (some (some 2)) (some (some 3)) (some (some 4)) (some (some 5)) (some none) none)
    obtain ⟨s,hs⟩ := cut H b (fun y => ∃ q, D x y q) G ![P,R,o,p,f,x] (by
      intro y
      let _ := interpret E
      simp only [Core.satisfies,G,existClause,potReal h,Option.elim]
      rfl)
    exact ⟨s,(spec x s).mpr hs,fun t ht => extSet H fun y =>
      ((spec x t).mp ht y).trans (hs y).symm⟩
  obtain ⟨d,⟨g,e⟩,_⟩ := exactGraph E H F v a total
  have count (x s) (k : graphValue E d x s) : atMostCountable E s := by
    obtain ⟨hx,ks⟩ := (e x s).mp k
    have t := (spec x s).mp ks
    let G : Form (Option (Option (Fin 6))) := potF N l (some (some 0)) (some (some 1))
      (some (some 2)) (some (some 3)) (some (some 4)) (some (some 5)) (some none) none
    obtain ⟨m,gm,hm⟩ := uniform H ac s P (D x) G ![P,R,o,p,f,x]
      (fun _ _ => potReal h _ _ _ _ _ _ _ _ _) (by
        intro y hy
        obtain ⟨q,hq⟩ := ((t y).mp hy).2
        exact ⟨q,hq.1,hq⟩)
    obtain ⟨i,hi,_⟩ := existsRange E H m
    have key {y z q r} (u : graphValue E m y q) (v : graphValue E m z r)
        (c : compatible E P R q r) : y = z :=
      sep x y z q r hx ((t y).mp ((gm.1.1 y).mpr ⟨q,u⟩)).1
        ((t z).mp ((gm.1.1 z).mpr ⟨r,v⟩)).1 (hm y q u).2 (hm z r v).2 c
    have anti : antichain E P R i := by
      constructor
      · intro q hq
        obtain ⟨y,u⟩ := (hi q).mp hq
        exact (hm y q u).1
      intro q r hq hr ne c
      obtain ⟨y,u⟩ := (hi q).mp hq
      obtain ⟨z,v⟩ := (hi r).mp hr
      obtain rfl := key u v c
      exact ne ((gm.1.2 y ((gm.1.1 y).mpr ⟨q,u⟩)).unique u v)
    obtain ⟨w,hw,j⟩ := cc i anti
    refine ⟨w,hw,injectionTrans H ⟨m,gm,fun y q u => (hi q).mpr ⟨y,u⟩,?_⟩ j⟩
    intro y z q u v
    have r := pos.1.2.2.1 q (hm y q u).1
    exact key u v ⟨q,(hm y q u).1,r,r⟩
  obtain ⟨u,hu,bnd⟩ := sizes H ac g count
  exact ⟨d,u,g,fun x s k => ⟨count x s k,(spec x s).mp ((e x s).mp k).2⟩,hu,bnd⟩

open private nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open HierarchyProof
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

omit [Nonempty A] in
private theorem omegaReal (x : α) (s : α → A) :
    sat (omegaSet x) s ↔ Omega.leastInductive E (s x) := by
  let _ := interpret E
  simp only [Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,Core.successor,Core.subset,
    univClause,existClause,Formula.realize_inf,Formula.realize_sup,Formula.realize_not,
    Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim,
    Omega.leastInductive,Omega.inductiveSet,Omega.voidSet,Omega.nextSet,Omega.incl]

private theorem initReal (x : α) (s : α → A) :
    sat (initialOrdinal x) s ↔ isInitial E (s x) := (sizeRealize E s x x).2.2.1

private def injF (a b : α) := exist (embF (some a) (some b) none)

private theorem injReal (a b : α) (s : α → A) :
    sat (injF a b) s ↔ injectsInto E (s a) (s b) := by
  let _ := interpret E
  simp only [injF,existClause,realEmb,Option.elim]
  rfl

omit [Nonempty A] in
private theorem subReal (a b : α) (s : α → A) :
    sat (subset a b) s ↔ setIncl E (s a) (s b) := by
  let _ := interpret E
  simp only [Core.subset,Core.ball,univClause,Formula.realize_imp,memReal,Option.elim,setIncl]

-- Free variables move up under each binder. Index zero is the innermost variable.
local notation "lift1_" x:max => some x
local notation "lift2_" x:max => some (some x)
local notation "lift3_" x:max => some (some (some x))
local notation "lift4_" x:max => some (some (some (some x)))
local notation "lift5_" x:max => some (some (some (some (some x))))
local notation "lift13_" x:max => some (some (some (some (some (some (some (some (some (some (some (some (some x))))))))))))
local notation "idx0_" => none
local notation "idx1_" => some (none)
local notation "idx2_" => some (some (none))
local notation "idx3_" => some (some (some (none)))
local notation "idx4_" => some (some (some (some (none))))
local notation "idx5_" => some (some (some (some (some (none)))))
local notation "idx6_" => some (some (some (some (some (some (none))))))
local notation "idx7_" => some (some (some (some (some (some (some (none)))))))
local notation "idx8_" => some (some (some (some (some (some (some (some (none))))))))
local notation "idx9_" => some (some (some (some (some (some (some (some (some (none)))))))))
local notation "idx10_" => some (some (some (some (some (some (some (some (some (some (none))))))))))
local notation "idx11_" => some (some (some (some (some (some (some (some (some (some (some (none)))))))))))
local notation "idx12_" => some (some (some (some (some (some (some (some (some (some (some (some (none))))))))))))

set_option linter.unusedSimpArgs false
local infixr:55 " ⟹ₘ " => Formula.imp
private def cntF (a : α) : Form α :=
  (exist ((omegaSet idx0_ ⊓ injF (lift1_ a) idx0_)))

private theorem cntReal (a : α) (v : α → A) :
    sat (cntF a) v ↔ atMostCountable E (v a) := by
  let _ := interpret E
  simp only [cntF,univClause,existClause,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_not,memReal,eqReal,realEval,Option.elim,and_assoc,
    omegaReal,injReal,atMostCountable]
  rfl

private def compF (P R q r : α) : Form α :=
  (exist ((mem idx0_ (lift1_ P) ⊓ Core.eval (lift1_ R) idx0_ (lift1_ q) ⊓ Core.eval (lift1_ R) idx0_ (lift1_ r))))

private theorem compReal (P R q r : α) (v : α → A) :
    sat (compF P R q r) v ↔ Forcing.compatible E (v P) (v R) (v q) (v r) := by
  let _ := interpret E
  simp only [compF,univClause,existClause,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_not,memReal,eqReal,realEval,Option.elim,and_assoc,
    Forcing.compatible,stronger]
  rfl

private def chainF (P R : α) : Form α :=
  (univ (((subset idx0_ (lift1_ P) ⊓
      (univ (univ ((mem idx1_ idx2_ ⟹ₘ
    mem idx0_ idx2_ ⟹ₘ
    (Core.eq idx1_ idx0_).not ⟹ₘ
    (compF (lift3_ P) (lift3_ R) idx1_ idx0_).not))))) ⟹ₘ
    cntF idx0_)))

private theorem chainReal (P R : α) (v : α → A) :
    sat (chainF P R) v ↔ ccc E (v P) (v R) := by
  let _ := interpret E
  simp only [chainF,univClause,existClause,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_not,memReal,eqReal,realEval,Option.elim,and_assoc,
    subReal,compReal,cntReal,ccc,antichain,incompatible,ne_eq,setIncl,Omega.incl]

private def bndF (a u : α) : Form α :=
  ((cntF a ⟹ₘ
    cntF u) ⊓
      (univ (univ ((initialOrdinal idx1_ ⟹ₘ
    omegaSet idx0_ ⟹ₘ
    subset idx0_ idx1_ ⟹ₘ
    injF (lift2_ a) idx1_ ⟹ₘ
    injF (lift2_ u) idx1_)))))

private theorem bndReal (a u : α) (v : α → A) :
    sat (bndF a u) v ↔ bound E (v a) (v u) := by
  let _ := interpret E
  simp only [bndF,univClause,existClause,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_not,memReal,eqReal,realEval,Option.elim,and_assoc,
    cntReal,initReal,omegaReal,subReal,injReal,bound]

private def sepF (N : Names.Codes) (Lx : TupleForm 6) (P R o p f a b : α) : Form α :=
  (univ (univ (univ (univ (univ ((mem idx4_ (lift5_ a) ⟹ₘ
    mem idx3_ (lift5_ b) ⟹ₘ
    mem idx2_ (lift5_ b) ⟹ₘ
    potF N Lx (lift5_ P) (lift5_ R) (lift5_ o) (lift5_ p) (lift5_ f) idx4_ idx3_ idx1_ ⟹ₘ
    potF N Lx (lift5_ P) (lift5_ R) (lift5_ o) (lift5_ p) (lift5_ f) idx4_ idx2_ idx0_ ⟹ₘ
    compF (lift5_ P) (lift5_ R) idx1_ idx0_ ⟹ₘ
    Core.eq idx3_ idx2_)))))))

private theorem sepReal (h : CodesFor.{w} C ψ l) (P R o p f a b : α) (v : α → A) :
    sat (sepF N l P R o p f a b) v ↔ apart E C N ψ (v P) (v R) (v o) (v p) (v f) (v a) (v b) := by
  let _ := interpret E
  simp only [sepF,univClause,existClause,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_not,memReal,eqReal,realEval,Option.elim,and_assoc,
    potReal h,compReal,apart]

private def famF (N : Names.Codes) (Lx : TupleForm 6) (P R o p f a b d u : α) : Form α :=
  (functionGraph d a ⊓
      (univ (univ ((Core.eval (lift2_ d) idx1_ idx0_ ⟹ₘ
    (cntF idx0_ ⊓
      (univ (((mem idx0_ idx1_).iff ((mem idx0_ (lift3_ b) ⊓ (exist (potF N Lx (lift4_ P) (lift4_ R) (lift4_ o) (lift4_ p) (lift4_ f) idx3_ idx1_ idx0_)))))))))))) ⊓
      (univ (((mem idx0_ (lift1_ u)).iff ((exist (exist ((Core.eval (lift3_ d) idx1_ idx0_ ⊓ mem idx2_ idx0_)))))))) ⊓
      bndF a u)

private theorem famReal (h : CodesFor.{w} C ψ l) (P R o p f a b d u : α) (v : α → A) :
    sat (famF N l P R o p f a b d u) v ↔ family E C N ψ (v P) (v R) (v o) (v p) (v f) (v a) (v b) (v d) (v u) := by
  let _ := interpret E
  simp only [famF,univClause,existClause,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_not,memReal,eqReal,realEval,Option.elim,and_assoc,
    realGraph,cntReal,potReal h,bndReal,family]


private def preF (P R o : α) : Form α :=
  (exist (mem none (some P)) ⊓ ball R (productEntry (some P) (some P) none) ⊓
   ball P (Core.eval (some R) none none) ⊓
   ball P (ball (some P) (ball (lift2_ P)
     (Core.eval (lift3_ R) idx2_ idx1_ ⟹ₘ Core.eval (lift3_ R) idx1_ idx0_ ⟹ₘ
       Core.eval (lift3_ R) idx2_ idx0_)))) ⊓
  (mem o P ⊓ ball P (Core.eval (some R) none (some o)))

private theorem preReal (P R o : α) (v : α → A) :
    sat (preF P R o) v ↔ withTop E (v P) (v R) (v o) := by
  let _ := interpret E
  simp only [preF,Core.ball,existClause,univClause,Formula.realize_imp,Formula.realize_inf,
    prodReal,memReal,realEval,Option.elim,withTop,isPreorder,greatest,stronger,and_assoc]
  exact and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left'
    ⟨fun h r q p hr hq hp => h r hr q hq p hp,fun h r hr q hq p hp => h r q p hr hq hp⟩)))

private def packF (N : Names.Codes) (Lx : TupleForm 6)  : L.Sentence :=
  (univ (univ (univ (univ (univ (univ (univ ((preF idx6_ idx5_ idx4_ ⟹ₘ
    chainF idx6_ idx5_ ⟹ₘ
    sepF N Lx idx6_ idx5_ idx4_ idx3_ idx2_ idx1_ idx0_ ⟹ₘ
    (exist (exist (famF N Lx idx8_ idx7_ idx6_ idx5_ idx4_ idx3_ idx2_ idx1_ idx0_))))))))))))

private theorem packReal (h : CodesFor.{w} C ψ l)  :
    Core.satisfies E (packF N l ) default ↔ pack E C N ψ  := by
  let _ := interpret E
  simp only [Core.satisfies,packF,univClause,existClause,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_not,memReal,eqReal,realEval,Option.elim,and_assoc,
    preReal,chainReal,sepReal h,famReal h,pack]

private def asserts (E : A → A → Prop) (C : Atomic.Codes) {n : ℕ} (t : Tree (Fin 3) n)
    (P R p x a b f : A) :=
  forces E C P R Set.univ ![x,a,b] t (fun _ => f) p

private def testAt (T : TupleForm 7) (P R p x a b f : α) :=
  Formula.relabel ![P,R,p,x,a,b,f] T

private def represents (C : Atomic.Codes) {n : ℕ} (t : Tree (Fin 3) n) (T : TupleForm 7) :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) {α : Type} (P R p x a b f : α)
    (v : α → A), @Formula.Realize L A (interpret E) α (testAt T P R p x a b f) v ↔
    asserts E C t (v P) (v R) (v p) (v x) (v a) (v b) (v f)

private theorem makeTest (C : Atomic.Codes) {n : ℕ} (t : Tree (Fin 3) n) :
    ∃ T, represents.{w} C t T := by
  obtain ⟨T,h⟩ := forcingFormula.{w} C t (0 : Fin 7) 1 2 ⊤ ![3,4,5] (fun _ => 6)
  refine ⟨T,?_⟩
  intro A _ E α P R p x a b f v
  let _ := interpret E
  let s := v ∘ ![P,R,p,x,a,b,f]
  have k := h E s
  have e : s ∘ (![3,4,5] : Fin 3 → Fin 7) = ![v x,v a,v b] := by
    funext i; fin_cases i <;> rfl
  have d : {z | Core.satisfies E (⊤ : Form (Option (Fin 7))) (fun i => i.elim z s)} = Set.univ := by
    ext; simp [Core.satisfies]
  rw [d,e] at k
  exact Formula.realize_relabel.trans k

private def maximum (E : A → A → Prop) (C : Atomic.Codes) :=
  ∀ P R o p x a b, withTop E P R o → E p P →
    asserts E C (.ex body) P R p x a b x →
    ∃ f, isName E P f ∧ asserts E C body P R p x a b f

variable {T U : TupleForm 7} {l₁ l₂ : TupleForm 6}

private theorem exReal (h : represents.{w} C (.ex body) T) (P R p x a b : α) (v : α → A) :
    sat (testAt T P R p x a b x) v ↔
    forces E C (v P) (v R) Set.univ ![v x,v a,v b] (.ex body) Fin.elim0 (v p) := by
  have k := h E P R p x a b x v
  unfold asserts at k
  rwa [Subsingleton.elim (Fin.elim0 : Fin 0 → A) (fun _ => v x)]

private def maxF (Tx Ux : TupleForm 7)  : L.Sentence :=
  (univ (univ (univ (univ (univ (univ (univ ((preF idx6_ idx5_ idx4_ ⟹ₘ
    mem idx3_ idx6_ ⟹ₘ
    testAt Tx idx6_ idx5_ idx3_ idx2_ idx1_ idx0_ idx2_ ⟹ₘ
    (exist ((app nameCode Fin.elim0 idx7_ idx0_ ⊓ testAt Ux idx7_ idx6_ idx4_ idx3_ idx2_ idx1_ idx0_))))))))))))

private theorem maxReal (h : represents.{w} C (.ex body) T) (k : represents.{w} C body U)  :
    Core.satisfies E (maxF T U) default ↔ maximum E C  := by
  let _ := interpret E
  simp only [Core.satisfies,maxF,univClause,existClause,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_not,memReal,eqReal,realEval,Option.elim,and_assoc,
    preReal,nameAt,h E,k E,maximum]

local notation "idx13_" => lift13_ none
local notation "idx14_" => some (lift13_ none)
private def mapsF (N : Names.Codes) (Lx Ly Lz : TupleForm 6)  : L.Sentence :=
  (univ (univ (univ (univ (univ (univ (univ (univ (univ ((posF idx8_ idx7_ idx6_ ⟹ₘ
    chainF idx8_ idx7_ ⟹ₘ
    mem idx5_ idx8_ ⟹ₘ
    app nameCode Fin.elim0 idx8_ idx4_ ⟹ₘ
    useOne N.checkF idx6_ idx3_ idx1_ ⟹ₘ
    useOne N.checkF idx6_ idx2_ idx0_ ⟹ₘ
    atF Lx idx8_ idx7_ idx5_ idx4_ idx1_ idx0_ ⟹ₘ
    (exist (exist ((famF N Ly idx10_ idx9_ idx8_ idx7_ idx6_ idx5_ idx4_ idx1_ idx0_ ⊓
      (univ (univ (univ (univ ((Core.eval idx5_ idx3_ idx2_ ⟹ₘ
    useOne N.checkF idx12_ idx3_ idx1_ ⟹ₘ
    useOne N.checkF idx12_ idx2_ idx0_ ⟹ₘ
    atF Lz idx14_ idx13_ idx11_ idx10_ idx1_ idx0_)))))))))))))))))))))

private theorem mapsReal (h : CodesFor.{w} C mapping l) (k : CodesFor.{w} C valueAt l₁) (m : CodesFor.{w} C point l₂)  :
    Core.satisfies E (mapsF N l l₁ l₂) default ↔ maps E C N  := by
  let _ := interpret E
  simp only [Core.satisfies,mapsF,univClause,existClause,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_not,memReal,eqReal,realEval,Option.elim,and_assoc,
    posReal,chainReal,nameAt,oneReal,atReal h,atReal m,famReal k,maps,check]

private def smallF (N : Names.Codes) (Tx : TupleForm 7) (Lx : TupleForm 6)  : L.Sentence :=
  (univ (univ (univ (univ (univ (univ (univ (univ (univ ((preF idx8_ idx7_ idx6_ ⟹ₘ
    chainF idx8_ idx7_ ⟹ₘ
    mem idx5_ idx8_ ⟹ₘ
    app nameCode Fin.elim0 idx8_ idx4_ ⟹ₘ
    omegaSet idx3_ ⟹ₘ
    useOne N.checkF idx6_ idx3_ idx1_ ⟹ₘ
    useOne N.checkF idx6_ idx2_ idx0_ ⟹ₘ
    testAt Tx idx8_ idx7_ idx5_ idx4_ idx1_ idx0_ idx4_ ⟹ₘ
    (exist ((cntF idx0_ ⊓
      subset idx0_ idx3_ ⊓
      (univ ((useOne N.checkF idx8_ idx1_ idx0_ ⟹ₘ
    atF Lx idx10_ idx9_ idx7_ idx6_ idx3_ idx0_)))))))))))))))))

private theorem smallReal (h : represents.{w} C (.ex body) T) (k : CodesFor.{w} C contained l)  :
    Core.satisfies E (smallF N T l) default ↔ preorderSmall E C N  := by
  let _ := interpret E
  simp only [Core.satisfies,smallF,univClause,existClause,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_not,memReal,eqReal,realEval,Option.elim,and_assoc,
    preReal,chainReal,nameAt,omegaReal,oneReal,exReal h,cntReal,subReal,atReal k,preorderSmall,check]

set_option linter.unusedSimpArgs true

private theorem bodySem (t a b f : A)
    (h : ForcingSyntax.truth E ![t,a,b] body (fun _ => f)) :
    setIncl E t b ∧ graphOn E f t ∧ (∀ x y, graphValue E f x y → E y a) ∧
      ∀ x y z, graphValue E f x z → graphValue E f y z → x = y := by
  let _ := interpret E
  unfold body at h
  have k := (parseCorrect E _ _ _).mp h
  rw [BoundedFormula.realize_relabel] at k
  have j : @Formula.Realize L A (interpret E) _ injection ![t,a,b,f] := by
    unfold Formula.Realize
    convert k using 1
    · funext i; fin_cases i <;> rfl
  simp only [injection,Formula.realize_inf,subReal,realGraph,univClause,
    Formula.realize_imp,realEval,memReal,eqReal,Option.elim,and_assoc] at j
  exact j

private theorem acReal (E : A → A → Prop) (z : L.Sentence) :
    Core.satisfies E (choiceAx.imp z) default ↔ (Core.satisfies E choiceAx default → Core.satisfies E z default) := by
  let _ := interpret E
  exact Formula.realize_imp

set_option maxHeartbeats 350000

private theorem fromChoice (z : L.Sentence)
    (h : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      Core.satisfies E choiceAx default → Core.satisfies E z default) :
    Supported.{u} fun M _ => Core.satisfies (B M) choiceAx default →
      Core.satisfies (B M) z default := by
  have aux := sentence.{u} (choiceAx.imp z) (fun E H => (acReal E z).mpr (h E H))
  exact weaken aux fun M _ _ a => (acReal (B M) z).mp a

private theorem supportedBy (z : L.Sentence)
    (Q : ∀ {A : Type (u+1)} [Nonempty A], (A → A → Prop) → Prop)
    (r : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop),
      Core.satisfies E z default ↔ Q E)
    (h : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      Core.satisfies E choiceAx default → Q E) :
    Supported.{u} fun M _ => Core.satisfies (B M) choiceAx default → Q (B M) := by
  have aux := fromChoice.{u} z (fun E H ac => (r E).mpr (h E H ac))
  exact weaken aux fun M _ _ a ac => (r (B M)).mp (a ac)

private theorem packSupport (C : Atomic.Codes) (N : Names.Codes) (ψ : TupleForm 3) :
    Supported.{u} fun M _ => Core.satisfies (B M) choiceAx default → pack (B M) C N ψ := by
  obtain ⟨l,h⟩ := code.{u+1} C ψ
  exact supportedBy (packF N l) (fun E => pack E C N ψ)
    (fun E => packReal (E := E) (N := N) h) (fun _ H ac => collect H ac h)

private theorem maxSupport (C : Atomic.Codes)
    (ok : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) :
    Supported.{u} fun M _ => Core.satisfies (B M) choiceAx default → maximum (B M) C := by
  obtain ⟨T,h⟩ := makeTest.{u+1} C (.ex body)
  obtain ⟨U,k⟩ := makeTest.{u+1} C body
  refine supportedBy (maxF T U) (fun E => maximum E C) (fun E => maxReal (E := E) h k) ?_
  intro A _ E H ac P R o p x a b pos hp hx
  exact (Mixing.ground E H ac C P R pos.1 (ok E H P R pos.1)).2.1
      ![x,a,b] (fun _ => x) body p hp hx

private theorem idSupport :
    Supported.{u} fun M _ => ∀ a, injectsInto (B M) a a := by
  let z : L.Sentence := univ (injF none none)
  have k {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) :
      Core.satisfies E z default ↔ ∀ a, injectsInto E a a := by
    let _ := interpret E
    simp only [Core.satisfies,z,univClause,injReal,Option.elim]
  have aux := sentence.{u} z (fun E H => (k E).mpr fun a => inclusionInjection H (fun _ h => h))
  exact weaken aux fun M _ _ h => (k (B M)).mp h

private def combined (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes) :=
  Core.satisfies E choiceAx default → maps E C N ∧ preorderSmall E C N

private theorem restrictOrder (h : combined E C N) : conclusions E C N :=
  fun ac => ⟨(h ac).1,fun P R o p t a b ca cb pos =>
    (h ac).2 P R o p t a b ca cb ⟨pos.1.1,pos.2⟩⟩

-- Transfer both sentences together, with Choice in the antecedent.
private theorem liftCovers (d : Supported.{u} fun M _ => Countable ↥M → combined (B M) C N) :
    combined (A := ZFSet.{u}) Vmem C N ∧ Supported.{u} fun M _ => combined (B M) C N := by
  obtain ⟨S,hS,k⟩ := d
  obtain ⟨l,h⟩ := code.{u+1} C mapping
  obtain ⟨m,j⟩ := code.{u+1} C valueAt
  obtain ⟨n,r⟩ := code.{u+1} C point
  obtain ⟨t,b⟩ := makeTest.{u+1} C (.ex body)
  obtain ⟨s,e⟩ := code.{u+1} C contained
  let Z := choiceAx.imp (mapsF N l m n ⊓ smallF N t s)
  let F : TupleForm 0 := Formula.relabel Empty.elim Z
  have test {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) (v : Fin 0 → A) :
      Core.truth E F v ↔ combined E C N := by
    let _ := interpret E
    unfold Core.truth F
    rw [Formula.realize_relabel, Unique.eq_default (v ∘ (Empty.elim : Empty → Fin 0))]
    unfold Z
    rw [Formula.realize_imp, Formula.realize_inf]
    exact imp_congr Iff.rfl (and_congr (mapsReal h j r) (smallReal b e))
  have a := LocalTest.liftTest.{u} S F (by
    intro M g v
    let _ := g.1
    exact (test (B M) v).mpr (k M g.2.1 g.2.2.2.1 g.2.2.1))
  exact ⟨(test Vmem Fin.elim0).mp (a.2 (fun σ hs => by
    have z := ambient.{u} σ (hS hs)
    unfold Core.satisfies at z
    unfold Core.truth
    convert z using 1) _),
    S,hS,fun M _ tr H => (test (B M) Fin.elim0).mp (a.1 M tr H _)⟩

open private Base.m Base.ex Base.ab Base.law Base.atom Base.cl from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions

variable {M : ZFSet.{u}} [Nonempty ↥M] {P R o p f a b : ↥M}

open Core.Atomic

-- The order and the dense sets here live in the ground. Only membership
-- in the filter is external.
omit [Nonempty ↥M] in
private theorem inside (tr : transSet Vmem M) (P R : ↥M) (G : ZFSet.{u})
    (g : isGeneric Vmem M P.val R.val G) :
    genericOver (B M) P R {x | x.val ∈ G} :=
  (ExternalGround.groundGeneric M tr P R G (fun _ h => g.1.1 _ h)).mpr g

omit [Nonempty ↥M] in
private theorem topIn (pos : withTop (B M) P R o) {G : Set ↥M}
    (f : filterOn (B M) P R G) : o ∈ G := by
  obtain ⟨p,h⟩ := f.2.1
  exact f.2.2.1 p h o pos.2.1 (pos.2.2 p (f.1 p h))

omit [Nonempty ↥M] in
private theorem through [Countable ↥M] (tr : transSet Vmem M)
    (pos : withTop (B M) P R o) (p : ↥M) (hp : (B M) p P) :
    ∃ G, isGeneric Vmem M P.val R.val G ∧ p.val ∈ G := by
  let D := {d : ↥M | dense (B M) P R d}
  let el := fun d : ↥M => {x | (B M) x d}
  obtain ⟨H,sub,pg,up,dir,meetD⟩ := Forcing.countableDenseFilter (el P)
    (stronger (B M) R) pos.1.2.2.1
    (fun x hx y hy z hz => pos.1.2.2.2 x y z hx hy hz)
    _ ((Set.to_countable D).image el) (by
      rintro _ ⟨d,hd,rfl⟩
      exact ⟨fun {_} h => hd.1 _ h,hd.2⟩) p hp
  have gen : genericOver (B M) P R H :=
    ⟨⟨fun _ h => sub h,⟨p,pg⟩,up,dir⟩,fun d hd => meetD _ ⟨d,hd,rfl⟩⟩
  have hs : Subtype.val '' H ⊆ P.val.toSet := by
    rintro _ ⟨x,h,rfl⟩
    exact sub h
  obtain ⟨G,hG,e⟩ := (ExternalGround.subsets P.val _).mp hs
  have eq : {x : ↥M | x.val ∈ G} = H := by
    ext x
    change x.val ∈ G.toSet ↔ _
    rw [e]
    exact ⟨fun ⟨y,hy,h⟩ => (Subtype.ext h : y = x) ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
  refine ⟨G,(ExternalGround.groundGeneric M tr P R G (fun _ h => hG _ h)).mp (eq.symm ▸ gen),?_⟩
  exact (show p ∈ {x : ↥M | x.val ∈ G} by rw [eq]; exact pg)

private structure Data (C : Atomic.Codes) (M : ZFSet.{u}) [Nonempty ↥M] : Prop where
  tests : ∀ P R, facts (B M) C P R
  law : ∀ P R, isPreorder (B M) P R →
    ∀ {α : Type} {n} (v : α → ↥M) (t : Tree α n) b, good (B M) P R (F C (B M) P R v t b)

private theorem dataSupport (C : Atomic.Codes)
    (cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, clauses E C P R) : Supported.{u} fun M _ => Data C M := by
  have aux := sentence.{u} (supp C) (fun E H => (suppReal C).mpr fun P R =>
    ⟨cl E H P R,conditionSet H _ P R,conditionSet H _ P R⟩)
  apply weaken (join aux (join (testSupport C.member) (testSupport C.equal)))
  rintro M _ tr ⟨s,m,e⟩
  have tests := (suppReal C).mp s
  refine ⟨tests,?_⟩
  intro P R h α n v t b
  have c := (tests P R).1
  have ord := h.2.2
  have refl := ord.1
  have trans := ord.2
  have reg (T : Test) (repr : ∀ x y, represented (B M) P (test (B M) T P R x y))
      (mono : ∀ x y p q, (B M) p P → (B M) q P → stronger (B M) R q p →
        test (B M) T P R x y p → test (B M) T P R x y q)
      (close : ∀ x y p, (B M) p P → denseAt (B M) P R (test (B M) T P R x y) p →
        test (B M) T P R x y p) : regular (B M) P R (test (B M) T P R) :=
    fun x y => ⟨repr x y,mono x y,fun p hp => ⟨close x y p hp,
      fun k q hq qp => ⟨q,hq,refl _ hq,mono x y p q hp hq qp k⟩⟩⟩
  have rm : regular (B M) P R (test (B M) C.member P R) := by
    apply reg _ (m P R) (fun _ _ _ _ => monoM c ord)
    intro x y p hp d
    apply (c.1 x y p).mpr
    intro q hq qp
    obtain ⟨r,hr,rq,k⟩ := d q hq qp
    obtain ⟨z,hz,zr,w⟩ := (c.1 x y r).mp k r hr (refl r hr)
    exact ⟨z,hz,trans _ _ _ hz hr hq zr rq,w⟩
  apply forcingLaws _ _ _ h C rm
  apply reg _ (e P R)
  · intro x y p q hp hq qp eq
    obtain ⟨l,r⟩ := (c.2.2 x y p hp).mp eq
    exact (c.2.2 x y q hq).mpr ⟨monoS c ord hp hq qp l,monoS c ord hp hq qp r⟩
  intro x y p hp d
  have sub (i j : ↥M) (proj : ∀ q, (B M) q P → test (B M) C.equal P R x y q →
      test (B M) C.inclusion P R i j q) : test (B M) C.inclusion P R i j p := by
    apply (c.2.1 i j p).mpr
    intro a u au q hq qp qu
    obtain ⟨z,hz,k⟩ := id qu
    obtain ⟨i',_,j',hj,k'⟩ := h.2.1 z hz
    have hu : (B M) u P := by
      have eq := ((pairEquality Vmem ambient _ _ _ _ _ _ (pairUp tr k') (pairUp tr k)).mp rfl).2
      exact (show u.val ∈ P.val from eq ▸ (show j'.val ∈ P.val from hj))
    apply ((rm a j).2.2 q hq).mp
    intro r hr rq
    obtain ⟨w,hw,wr,eq⟩ := d r hr (trans _ _ _ hr hq hp rq qp)
    exact ⟨w,hw,wr,(c.2.1 i j w).mp (proj w hw eq) a u au w hw (refl w hw)
      (trans w q u hw hq hu (trans w r q hw hr hq wr rq) qu)⟩
  exact (c.2.2 x y p hp).mpr ⟨sub x y fun q hq k => ((c.2.2 x y q hq).mp k).1,
    sub y x fun q hq k => ((c.2.2 x y q hq).mp k).2⟩

-- Compare values by matching each active child in both directions.
private theorem atoms (tr : transSet Vmem M) (d : Data C M)
    (l : laws (M := ZFSet.{u}) Vmem N) (h : isPreorder (B M) P R)
    (G : ZFSet.{u}) (gen : isGeneric Vmem M P.val R.val G) :
    ∀ (x y : ↥M) (a b : ZFSet.{u}), name Vmem N P.val x.val → name Vmem N P.val y.val →
      val Vmem N G x.val a → val Vmem N G y.val b →
      (a = b ↔ hit (B M) P R {i | i.val ∈ G} C.equal x y) ∧
      (a ∈ b ↔ hit (B M) P R {i | i.val ∈ G} C.member x y) := by
  let H : Set ↥M := {i | i.val ∈ G}
  let nm := fun x : ↥M => name Vmem N P.val x.val
  let live := fun x t : ↥M => ∃ s : ↥M, graphValue (B M) x t s ∧ s ∈ H
  have g := inside tr P R G gen
  have k := d.tests P R
  have child {x t s : ↥M} (n : nm x) (a : graphValue (B M) x t s) :
      nm t ∧ (B M) s P := by
    obtain ⟨z,hz,j⟩ := (graphIff tr x t s).mp a
    obtain ⟨u,nu,r,hr,b⟩ := (l.2.1 _ _).mp n z hz
    obtain ⟨rfl,rfl⟩ := (pairEquality Vmem ambient _ _ _ _ _ _ j b).mp rfl
    exact ⟨nu,hr⟩
  have nt {x t} (nx : nm x) (a : live x t) := (child nx a.choose_spec.1).1
  let V (x : ↥M) := ((l.2.2.2.2.1 G).1 x.val).exists.choose
  have v (x : ↥M) : val Vmem N G x.val (V x) := ((l.2.2.2.2.1 G).1 x.val).exists.choose_spec
  have image (x : ↥M) (a) : a ∈ V x ↔ ∃ t, live x t ∧ a = V t := by
    apply ((l.2.2.2.2.1 G).2 _ _ (v x) a).trans
    constructor
    · rintro ⟨t,⟨s,sg,j⟩,vt⟩
      obtain ⟨tm,sm,u⟩ := graphDown tr (x := x) j
      exact ⟨⟨t,tm⟩,⟨⟨s,sm⟩,u,sg⟩,((l.2.2.2.2.1 G).1 t).unique vt (v ⟨t,tm⟩)⟩
    · rintro ⟨t,⟨s,j,sg⟩,rfl⟩
      exact ⟨_,⟨_,sg,(graphIff tr x t s).mp j⟩,v t⟩
  let Q := hit (B M) P R H C.equal
  have memQ (x y : ↥M) (ny : nm y) : hit (B M) P R H C.member x y ↔
      ∃ t, live y t ∧ Q x t := by
    rw [hitM k h.2.2 g x y (fun _ _ j => (child ny j).2)]
    exact ⟨fun ⟨t,s,j,sg,e⟩ => ⟨t,⟨s,j,sg⟩,e⟩,fun ⟨t,⟨s,j,sg⟩,e⟩ => ⟨t,s,j,sg,e⟩⟩
  have inc (x y : ↥M) (nx : nm x) (ny : nm y)
      (ih : ∀ t, live x t → ∀ r, live y r → (V t = V r ↔ Q t r)) :
      V x ⊆ V y ↔ hit (B M) P R H C.inclusion x y := by
    rw [hitS k h.2.2 g x y (fun _ _ j => (child nx j).2)]
    constructor
    · intro sub t s j sg
      obtain ⟨r,lr,e⟩ := (image y _).mp (sub ((image x _).mpr ⟨t,⟨s,j,sg⟩,rfl⟩))
      exact (memQ t y ny).mpr ⟨r,lr,(ih t ⟨s,j,sg⟩ r lr).mp e⟩
    · intro sub a ha
      obtain ⟨t,⟨s,j,sg⟩,rfl⟩ := (image x a).mp ha
      obtain ⟨r,lr,e⟩ := (memQ t y ny).mp (sub t s j sg)
      exact (image y _).mpr ⟨r,lr,(ih t ⟨s,j,sg⟩ r lr).mpr e⟩
  have eqQ (x : ↥M) : nm x → ∀ y, nm y → (V x = V y ↔ Q x y) := by
    induction x using (InvImage.wf (fun i : ↥M => i.val.rank) wellFounded_lt).induction with
    | h x ih =>
      intro nx y ny
      have step (t) (a : live x t) (r) (b : live y r) :=
        ih t (smaller tr a.choose_spec.1) (nt nx a) r (nt ny b)
      have rev (r) (b : live y r) (t) (a : live x t) : V r = V t ↔ Q r t := by
        rw [eq_comm,step t a r b]
        unfold Q
        rw [hitE k.1 h.2.2 g,hitE k.1 h.2.2 g r t,and_comm]
      exact le_antisymm_iff.trans ((and_congr (inc x y nx ny step) (inc y x ny nx rev)).trans
        (hitE k.1 h.2.2 g x y).symm)
  intro x y a b nx ny va vb
  rw [((l.2.2.2.2.1 G).1 _).unique va (v x),((l.2.2.2.2.1 G).1 _).unique vb (v y)]
  refine ⟨eqQ x nx y ny,?_⟩
  rw [image,memQ x y ny]
  exact exists_congr fun t => and_congr_right fun a => eqQ x nx t (nt ny a)

private theorem preTruth {n : ℕ} (tr : transSet Vmem M) (d : Data C M)
    (l : laws (M := ZFSet.{u}) Vmem N) (P R o : ↥M) (G U : ZFSet.{u})
    (pos : withTop (B M) P R o) (gen : isGeneric Vmem M P.val R.val G)
    (ab : ∀ x : ↥M, isName (B M) P x ↔ name Vmem N P.val x.val)
    (ext : ∀ y, y ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y)
    (v : α → ↥M) (w : α → ↥U) (vw : Matches N P.val G v w)
    (t : Tree α n) (r : Ready C M t)
    (b : Fin n → ↥M) (c : Fin n → ↥U) (bc : Matches N P.val G b c) :
    ForcingSyntax.truth (B U) w t c ↔ ∃ p : ↥M, p.val ∈ G ∧ F C (B M) P R v t b p := by
  have g := inside tr P R G gen
  have memG := g.1.1
  have dir := g.1.2.2.2
  have atom {k} (a : Fin k → ↥M) (z : Fin k → ↥U) (m : Matches N P.val G a z)
      (i j : α ⊕ Fin k) := by
    have e : Matches N P.val G (Sum.elim v a) (Sum.elim w z) := Sum.rec vw m
    exact atoms tr d l pos.1 G gen _ _ _ _ (e i).1 (e j).1 (e i).2 (e j).2
  induction t with
  | bot => exact ⟨False.elim,fun ⟨_,_,h⟩ => h⟩
  | member i j => exact (atom b c bc i j).2
  | equal i j => exact Subtype.ext_iff.trans (atom b c bc i j).1
  | neg t ih =>
    apply (not_congr (ih r.1 b c bc)).trans
    constructor
    · intro no
      obtain ⟨p,hp,k⟩ := meet pos.1 g (r.2 P R v b)
      exact ⟨p,hp,k.resolve_left (fun f => no ⟨p,hp,f⟩)⟩
    · rintro ⟨p,hp,k⟩ ⟨q,hq,j⟩
      obtain ⟨z,hz,zp,zq⟩ := dir p hp q hq
      exact k z (memG z hz) zp ((d.law P R pos.1 v t b).1 q z (memG q hq) (memG z hz) zq j)
  | conj t u it iu =>
    apply (and_congr (it r.1 b c bc) (iu r.2 b c bc)).trans
    constructor
    · rintro ⟨⟨p,hp,k⟩,q,hq,j⟩
      obtain ⟨z,hz,zp,zq⟩ := dir p hp q hq
      exact ⟨z,hz,(d.law P R pos.1 v t b).1 p z (memG p hp) (memG z hz) zp k,
        (d.law P R pos.1 v u b).1 q z (memG q hq) (memG z hz) zq j⟩
    · rintro ⟨p,hp,k⟩
      exact ⟨⟨p,hp,k.1⟩,p,hp,k.2⟩
  | ex t ih =>
    have lift (x : ↥M) (y : ↥U) (nx : name Vmem N P.val x.val) (vy : val Vmem N G x.val y.val) :=
      ih r.1 (Fin.snoc b x) (Fin.snoc c y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using And.intro nx vy
        | cast i => simpa only [Fin.snoc_castSucc] using bc i)
    rw [ForcingSyntax.truth]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,xm,nx,vy⟩ := (ext _).mp y.property
      let a : ↥M := ⟨x,xm⟩
      obtain ⟨p,hp,k⟩ := (lift a y nx vy).mp hy
      exact ⟨p,hp,fun q hq qp => ⟨q,hq,pos.1.2.2.1 _ hq,a,(ab a).mpr nx,Set.mem_univ _,
        (d.law P R pos.1 v t (Fin.snoc b a)).1 p q (memG p hp) hq qp k⟩⟩
    · rintro ⟨p,hp,k⟩
      obtain ⟨q,hq,wit|no⟩ := meet pos.1 g (r.2 P R v b)
      · obtain ⟨x,nx,_,hx⟩ := wit
        obtain ⟨y,vy,_⟩ := (l.2.2.2.2.1 G).1 x.val
        have n := (ab x).mp nx
        let z : ↥U := ⟨y,(ext _).mpr ⟨_,x.property,n,vy⟩⟩
        exact ⟨z,(lift x z n vy).mpr ⟨q,hq,hx⟩⟩
      obtain ⟨z,hz,zp,zq⟩ := dir p hp q hq
      obtain ⟨i,hi,iz,j⟩ := k z (memG z hz) zp
      exact (no i hi (pos.1.2.2.2 i z q hi (memG z hz) (memG q hq) iz zq) j).elim

private structure GroundData (C : Atomic.Codes) (N : Names.Codes)
    (M : ZFSet.{u}) [Nonempty ↥M] : Prop extends Base C N M where
  tr : transSet Vmem M
  atomData : Data C M
  lawsV : laws (M := ZFSet.{u}) Vmem N
  ev : evaluations (M := ZFSet.{u}) Vmem N

-- A single generic extension with its ground and the valuation relation.
private structure Scene (C : Atomic.Codes) (N : Names.Codes)
    {M : ZFSet.{u}} [Nonempty ↥M] (P R o : ↥M) where
  d : GroundData C N M
  pos : withTop (B M) P R o
  G : ZFSet.{u}
  gen : isGeneric Vmem M P.val R.val G
  W : ZFSet.{u}
  ext : ∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y
  tw : transSet Vmem W
  sub : M ⊆ W

private theorem scene (d : GroundData C N M) (pos : withTop (B M) P R o)
    (G : ZFSet.{u}) (g : isGeneric Vmem M P.val R.val G) :
    ∃ s : Scene C N P R o, s.G = G := by
  let T := {x : ↥M // name Vmem N P.val x.val}
  have l := d.lawsV
  have vt := (l.2.2.2.2.1 G).1
  let V (x : T) := (vt x.val.val).exists.choose
  let W := ZFSet.range V
  have e (y) : y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y := by
    apply ZFSet.mem_range.trans
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,x.val.property,x.property,(vt _).exists.choose_spec⟩
    · rintro ⟨x,hx,nx,k⟩
      exact ⟨⟨⟨x,hx⟩,nx⟩,(vt x).unique (vt x).exists.choose_spec k⟩
  refine ⟨⟨d,pos,G,g,W,e,?_,?_⟩,rfl⟩
  · intro y hy z hz
    obtain ⟨x,hx,nx,vx⟩ := (e y).mp hy
    obtain ⟨u,⟨q,_,j⟩,vu⟩ := ((l.2.2.2.2.1 G).2 x y vx z).mp hz
    obtain ⟨um,_⟩ := graphDown d.tr (x := ⟨x,hx⟩) j
    obtain ⟨i,hi,k⟩ := j
    obtain ⟨t,nt,r,_,a⟩ := (l.2.1 _ _).mp nx i hi
    obtain ⟨rfl,rfl⟩ := (pairEquality Vmem ambient _ _ _ _ _ _ k a).mp rfl
    exact (e z).mpr ⟨u,um,nt,vu⟩
  · intro x hx
    let t : ↥M := ⟨x,hx⟩
    obtain ⟨cx,h,_⟩ := ((Base.m d.toBase).2.2.1 o).1 t
    have k := checkFacts ambient l P.val o.val G pos.2.1
      (topIn pos (inside d.tr P R G g).1) x cx.val (((Base.ab d.toBase).2.1 o t cx).mp h)
    exact (e x).mpr ⟨_,cx.property,k⟩

namespace Scene
variable (s : Scene C N P R o)
private def j (x : ↥M) : ↥s.W := ⟨x.val,s.sub x.property⟩

private theorem fil : filterOn (B M) P R {q : ↥M | q.val ∈ s.G} :=
  (inside s.d.tr P R s.G s.gen).1

private def Reads (f : ↥M) (v : ↥s.W) :=
  name Vmem N P.val f.val ∧ val Vmem N s.G f.val v.val

private theorem read (n : isName (B M) P f) : ∃ v, s.Reads f v := by
  have fn := (absName s.d.toBase P f).mp n
  obtain ⟨u,h,_⟩ := (s.d.lawsV.2.2.2.2.1 s.G).1 f.val
  exact ⟨⟨u,(s.ext u).mpr ⟨_,f.property,fn,h⟩⟩,fn,h⟩

private theorem chk {x cx} (h : check (B M) N o x cx) : s.Reads cx (s.j x) :=
  checkFacts ambient s.d.lawsV P.val o.val s.G s.pos.2.1
    (topIn s.pos (inside s.d.tr P R s.G s.gen).1) x.val cx.val
    (((Base.ab s.d.toBase).2.1 o x cx).mp h)

private theorem triple {x y cx cy} {v : ↥s.W} (vf : s.Reads f v)
    (hx : check (B M) N o x cx) (hy : check (B M) N o y cy)
    (r : Ready C M (parse ψ)) :
    Core.truth (B s.W) ψ ![v,s.j x,s.j y] ↔
    ∃ q : ↥M, q.val ∈ s.G ∧ forced (B M) C ψ P R f cx cy q := by
  refine (parseCorrect (B s.W) ψ _ Fin.elim0).symm.trans
    (preTruth s.d.tr s.d.atomData s.d.lawsV P R o s.G s.W s.pos s.gen
      (absName s.d.toBase P) s.ext ![f,cx,cy] ![v,s.j x,s.j y] ?_ (parse ψ) r
      Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
  intro i
  fin_cases i
  · exact vf
  · exact s.chk hx
  · exact s.chk hy

private theorem fromPot {x y q} {v : ↥s.W} (vf : s.Reads f v)
    (r : Ready C M (parse ψ)) (h : possible (B M) C N ψ P R o p f x y q)
    (g : q.val ∈ s.G) : Core.truth (B s.W) ψ ![v,s.j x,s.j y] := by
  obtain ⟨_,_,cx,cy,hx,hy,k⟩ := h
  exact (s.triple vf hx hy r).mpr ⟨q,g,k⟩

private theorem toPot {x y} {v : ↥s.W} (vf : s.Reads f v)
    (r : Ready C M (parse ψ)) (pg : p.val ∈ s.G)
    (h : Core.truth (B s.W) ψ ![v,s.j x,s.j y]) :
    ∃ q, possible (B M) C N ψ P R o p f x y q := by
  obtain ⟨cx,hx,_⟩ := ((Base.m s.d.toBase).2.2.1 o).1 x
  obtain ⟨cy,hy,_⟩ := ((Base.m s.d.toBase).2.2.1 o).1 y
  obtain ⟨q,g,k⟩ := (s.triple vf hx hy r).mp h
  obtain ⟨z,zg,zp,zq⟩ := s.fil.2.2.2 p pg q g
  exact ⟨z,s.fil.1 z zg,zp,cx,cy,hx,hy,(s.d.atomData.law P R s.pos.1 ![f,cx,cy]
    (parse ψ) Fin.elim0).1 q z (s.fil.1 q g) (s.fil.1 z zg) zq k⟩

end Scene

variable [Countable ↥M]

private theorem apartBy (d : GroundData C N M) (pos : withTop (B M) P R o)
    (hp : (B M) p P) (nf : isName (B M) P f) (r : Ready C M (parse ψ))
    (uniq : ∀ (s : Scene C N P R o), p.val ∈ s.G → ∀ v, s.Reads f v →
      ∀ x y z, (B M) x a → (B M) y b → (B M) z b →
        Core.truth (B s.W) ψ ![v,s.j x,s.j y] →
        Core.truth (B s.W) ψ ![v,s.j x,s.j z] → s.j y = s.j z) :
    apart (B M) C N ψ P R o p f a b := by
  rintro x y z q u hx hy hz dy dz ⟨t,ht,tq,tu⟩
  obtain ⟨G,g,tg⟩ := through d.tr pos t ht
  obtain ⟨s,rfl⟩ := scene d pos G g
  have up := s.fil.2.2.1
  have qg := up t tg q dy.1 tq
  obtain ⟨v,vf⟩ := s.read nf
  have eq := uniq s (up q qg p hp dy.2.1) v vf x y z hx hy hz
    (s.fromPot vf r dy qg) (s.fromPot vf r dz (up t tg u dz.1 tu))
  exact Subtype.ext (congrArg (fun i : ↥s.W => i.val) eq)

private theorem byScenes (d : GroundData C N M) (pos : withTop (B M) P R o)
    (hp : (B M) p P) {F : ↥M → Prop} (h : good (B M) P R F)
    (k : ∀ s : Scene C N P R o, p.val ∈ s.G → ∃ q : ↥M, q.val ∈ s.G ∧ F q) :
    F p := by
  apply (h.2.1 p hp).mp
  intro q hq qp
  obtain ⟨G,g,qg⟩ := through d.tr pos q hq
  obtain ⟨s,rfl⟩ := scene d pos G g
  obtain ⟨t,tg,ht⟩ := k s (s.fil.2.2.1 q qg p hp qp)
  obtain ⟨z,zg,zq,zt⟩ := s.fil.2.2.2 q qg t tg
  exact ⟨z,s.fil.1 z zg,zq,h.1 t z (s.fil.1 t tg) (s.fil.1 z zg) zt ht⟩

private theorem mapCover (d : GroundData C N M) (coll : pack (B M) C N valueAt)
    (m : Ready C M (parse mapping)) (r : Ready C M (parse valueAt))
    (k : Ready C M (parse point)) : maps (B M) C N := by
  intro P R o p f a b ca cb ord cc hp nf ha hb h
  have pos : withTop (B M) P R o := ⟨ord.1.1,ord.2⟩
  have test (s : Scene C N P R o) (pg : p.val ∈ s.G) (v) (vf : s.Reads f v)
      (x) (hx : (B M) x a) :=
    mapSem s.W s.tw v (s.j a) (s.j b) (s.j x) hx
      ((s.triple vf ha hb m).mpr ⟨p,pg,h⟩)
  have sep : apart (B M) C N valueAt P R o p f a b := by
    apply apartBy d pos hp nf r
    intro s pg v vf x y z hx _ _ u w
    obtain ⟨_,_,_,uniq⟩ := test s pg v vf x hx
    exact (uniq _ u).trans (uniq _ w).symm
  obtain ⟨D,u,fam⟩ := coll P R o p f a b pos cc sep
  refine ⟨D,u,fam,?_⟩
  intro x t cx ct xt hc ht
  have hx := (fam.1.1.1 x).mpr ⟨t,xt⟩
  apply byScenes d pos hp (d.atomData.law P R pos.1 ![f,cx,ct] (parse point) Fin.elim0)
  intro s pg
  obtain ⟨v,vf⟩ := s.read nf
  apply (s.triple vf hc ht k).mp
  obtain ⟨y,hy,ky,uniq⟩ := test s pg v vf x hx
  let z : ↥M := ⟨y.val,d.tr _ b.property _ hy⟩
  have hz : (B M) z t := ((fam.2.1 x t xt).2 z).mpr
    ⟨hy,s.toPot (x := x) (y := z) vf r pg ky⟩
  let _ : Nonempty (Elem Vmem s.W) := ⟨v⟩
  let _ := interpret (B s.W)
  unfold Core.truth point
  rw [univClause]
  intro w
  rw [Formula.realize_imp,realEval,memReal]
  intro hw
  have e := uniq w ((realEval (E := B s.W) (0 : Fin 3) 1 2 ![v,s.j x,w]).mpr hw)
  subst w
  exact hz

-- For an injection of the named set into omega, read the graph backwards.
-- Unused indices contribute empty fibers, even when the entire set is empty.
private def backwards : TupleForm 3 := Core.eval 0 2 1

private theorem smallCover (d : GroundData C N M) (coll : pack (B M) C N backwards)
    (mx : maximum (B M) C) (ident : ∀ x, injectsInto (B M) x x)
    (m : Ready C M body) (r : Ready C M (parse backwards))
    (k : Ready C M (parse contained)) : preorderSmall (B M) C N := by
  intro P R o p t a b ca cb pos cc hp nt wa ha hb h
  have h' : asserts (B M) C (.ex body) P R p t ca cb t := by
    unfold asserts
    rwa [Subsingleton.elim (fun _ : Fin 0 => t) (Fin.elim0 : Fin 0 → ↥M)]
  obtain ⟨f,nf,hf⟩ := mx P R o p t ca cb pos hp h'
  have test (s : Scene C N P R o) (pg : p.val ∈ s.G)
      (v w) (vf : s.Reads f v) (wt : s.Reads t w) :
      setIncl (B s.W) w (s.j b) ∧ graphOn (B s.W) v w ∧
      (∀ x y, graphValue (B s.W) v x y → (B s.W) y (s.j a)) ∧
      ∀ x y z, graphValue (B s.W) v x z → graphValue (B s.W) v y z → x = y := by
    let _ : Nonempty (Elem Vmem s.W) := ⟨v⟩
    apply bodySem
    refine (preTruth d.tr d.atomData d.lawsV P R o
      s.G s.W s.pos s.gen (absName d.toBase P) s.ext ![t,ca,cb] ![w,s.j a,s.j b] ?_
      body m (fun _ => f) (fun _ => v) (fun _ => vf)).mpr ⟨p,pg,hf⟩
    intro i
    fin_cases i
    · exact wt
    · exact s.chk ha
    · exact s.chk hb
  have rev (s : Scene C N P R o) (v x y : ↥s.W) :
      Core.truth (B s.W) backwards ![v,x,y] ↔ graphValue (B s.W) v y x := by
    let _ : Nonempty (Elem Vmem s.W) := ⟨v⟩
    exact realEval (E := B s.W) (0 : Fin 3) 2 1 ![v,x,y]
  have sep : apart (B M) C N backwards P R o p f a b := by
    apply apartBy d pos hp nf r
    intro s pg v vf x y z _ _ _ l j
    obtain ⟨w,wt⟩ := s.read nt
    exact (test s pg v w vf wt).2.2.2 _ _ _ ((rev s _ _ _).mp l) ((rev s _ _ _).mp j)
  obtain ⟨D,u,fam⟩ := coll P R o p f a b pos cc sep
  have cnt := fam.2.2.2.1
  have ca' : atMostCountable (B M) a := by
    -- Use the identity on omega.
    exact ⟨a,wa,ident a⟩
  refine ⟨u,cnt ca',?_,?_⟩
  · intro y hy
    obtain ⟨x,z,hz,hy⟩ := (fam.2.2.1 y).mp hy
    exact (((fam.2.1 x z hz).2 y).mp hy).1
  intro cu hu
  apply byScenes d pos hp (d.atomData.law P R pos.1 ![t,ca,cu] (parse contained) Fin.elim0)
  intro s pg
  obtain ⟨v,vf⟩ := s.read nf
  obtain ⟨w,wt⟩ := s.read nt
  apply (s.triple wt ha hu k).mp
  let _ : Nonempty (Elem Vmem s.W) := ⟨v⟩
  apply (subReal (E := B s.W) (0 : Fin 3) 2 ![w,s.j a,s.j u]).mpr
  intro y hy
  obtain ⟨sub,g,rng,_⟩ := test s pg v w vf wt
  obtain ⟨x,hx⟩ := (g.1.1 y).mp hy
  let i : ↥M := ⟨x.val,d.tr _ a.property _ (rng y x hx)⟩
  let z : ↥M := ⟨y.val,d.tr _ b.property _ (sub y hy)⟩
  obtain ⟨l,hl⟩ := (fam.1.1.1 i).mp (rng y x hx)
  exact (fam.2.2.1 z).mpr ⟨i,l,hl,((fam.2.1 i l hl).2 z).mpr
    ⟨sub y hy,s.toPot (x := i) (y := z) vf r pg ((rev s v x y).mpr hx)⟩⟩

omit [Countable ↥M] in
private theorem localSupport (l : laws (M := ZFSet.{u}) Vmem N)
    (ev : evaluations (M := ZFSet.{u}) Vmem N)
    (okClause : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E → ∀ P R, Atomic.clauses E C P R)
    (base : Supported.{u} fun M _ => Base C N M)
    (ok : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) :
    Supported.{u} fun M _ => Countable ↥M → combined (B M) C N := by
  have mapsData := join (packSupport.{u} C N valueAt)
    (join (readySupport C (parse mapping)) (join (readySupport C (parse valueAt))
      (readySupport C (parse point))))
  have smallData := join (packSupport.{u} C N backwards)
    (join (readySupport C body) (join (readySupport C (parse backwards))
      (readySupport C (parse contained))))
  apply weaken (join (join base (dataSupport C (fun E H P R => (okClause E H P R)))) (join mapsData (join smallData (join (maxSupport C ok) idSupport))))
  rintro M _ tr ⟨⟨D,data⟩,⟨c,m,r,k⟩,⟨c',m',r',k'⟩,mx,i⟩ count ac
  let d : GroundData C N M := ⟨D,tr,data,l,ev⟩
  exact ⟨mapCover d (c ac) m r k,smallCover d (c' ac) (mx ac) i m' r' k'⟩

end CoverProof
open CoverProof
open private Base.mk from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

set_option maxHeartbeats 1200000 in
private theorem bothCovers : cccCover_type.{u} ∧ preorderCover_type.{u} := by
  obtain ⟨C,_,_,atomic⟩ := atomicForcing.{u+1}
  have cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, Atomic.clauses E C P R := fun E H P R => (atomic E H P R).2.1
  have ok : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R := by
    intro A _ E H P R ord
    obtain ⟨m,_,e⟩ := (atomic E H P R).2.2 ord
    exact ⟨cl E H P R,m,e⟩
  obtain ⟨N,t,hn⟩ := names.{u+1}
  obtain ⟨l,ev,ab⟩ := (hn (fun x y : ZFSet.{u} => x ∈ y)).2 ambient
  have base : Supported.{u} fun M _ => Base C N M := by
    obtain ⟨s,z,k⟩ := atomicTruth.{u} C cl
    have atS : Supported.{u} fun M _ => atomicEquivalence C M :=
      ⟨s,z,fun M _ tr => (k M tr).2⟩
    have ns := sentence.{u} t (fun E H =>
      (hn E).1.mpr ⟨((hn E).2 H).1,fun x y => (pairExists E H x y).exists⟩)
    apply weaken (join ns (join atS (lawSupport C cl)))
    rintro M _ tr ⟨h,c,a,b⟩
    have m := ((hn _).1.mp h).1
    have d := ab M tr h
    exact Base.mk m d (buildExtension l ev M tr m d) a b c
  obtain ⟨v,s⟩ := liftCovers (localSupport l ev cl base ok)
  refine ⟨?_,?_⟩
  case refine_2 =>
    have pre : Core.satisfies (M := ZFSet.{u}) Vmem choiceAx default → preorderSmall (A := ZFSet.{u}) Vmem C N := fun ac => (v ac).2
    refine ⟨C,N,l,ev,cl Vmem ambient,pre,?_⟩
    apply weaken (join (join base s) (join (dataSupport C cl) (readySupport C (parse contained))))
    rintro M _ tr ⟨⟨D,k⟩,dt,r⟩
    refine ⟨Base.m D,Base.ab D,Base.cl D,fun ac => (k ac).2,?_⟩
    intro P R o p t a u ca cu pos nt ha hu h G y g pg vy
    let d : GroundData C N M := ⟨D,tr,dt,l,ev⟩
    obtain ⟨s,rfl⟩ := scene d pos G g
    obtain ⟨w,wt⟩ := s.read nt
    have eq := ((l.2.2.2.2.1 s.G).1 _).unique vy wt.2
    subst y
    let _ : Nonempty (Elem Vmem s.W) := ⟨w⟩
    have sub := (subReal (E := B s.W) (0 : Fin 3) 2 ![w,s.j a,s.j u]).mp
      ((s.triple wt ha hu r).mpr ⟨p,pg,h⟩)
    exact fun z hz => sub ⟨z,s.tw _ w.property _ hz⟩ hz
  refine ⟨C,N,l,ev,cl Vmem ambient,restrictOrder v,?_,?_,?_⟩
  · apply weaken (join base s)
    rintro M _ _ ⟨d,h⟩
    exact ⟨Base.m d,Base.ab d,Base.ex d,restrictOrder h⟩
  · intro α n z
    apply weaken (join base (readySupport C z))
    rintro M _ tr ⟨d,r⟩ P R o G W pos gen ext v w b c vw bc
    exact truthTree tr (Base.law d) (Base.atom d) l P R o G W pos gen
      (absName d P) ext v w vw z r b c bc
  intro α φ
  obtain ⟨f,k⟩ := genericSupport l base φ
  exact ⟨f,weaken k (fun _ _ _ h => h.2)⟩

theorem cccCover : cccCover_type.{u} := bothCovers.1

theorem preorderCover : preorderCover_type.{u} := bothCovers.2

end JointFoundations.FND02
