import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CountableClosure
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal
import Batteries.Tactic.OpenPrivate

universe u w
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Core.ForcingSyntax
open NameProof SyntaxProof ExtensionProof TruthProof FormulaTruth BasicProof Preservation DecisionProof
open Specs.JointFoundations.FND02.Decisions Specs.JointFoundations.FND02.Closure
open Specs.JointFoundations.FND02 (forcingConclusion extensionFacts Params)
open private ambient ordBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private transfer graphIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private checkFacts useOne oneReal pairReal pairUp graphDown nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private posF posReal atF atReal code CodesFor decFml from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private dcReal Path SerialOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02

namespace ClosureProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))
variable {M W : ZFSet.{u}} [Nonempty ↥M] [Nonempty ↥W]
  {C : Atomic.Codes} {N : Names.Codes} {α : Type}
  {P R o p a b f : ↥M}
set_option maxHeartbeats 1800000


open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
structure Data (C : Atomic.Codes) (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] : Prop where
  cl : Closed M
  res : result (B M) C N
  ab : absolute Vmem N M
  ex : extensionFacts N M
  fc : ∀ t ∈ [mapping,valueAt,equals], ∃ h, forcingConclusion C N t h M

variable (l : laws (M := ZFSet.{u}) Vmem N) (tr : transSet Vmem M)
  (D : Data C N M) (po : isForcing (B M) P R o)
  {G : ZFSet.{u}} {φ : TupleForm 3}

def image (sub : M ⊆ W) (i : ↥M) : ↥W := ⟨i.val,sub i.property⟩

include l D po in
theorem checked {i ci : ↥M} (hc : check (B M) N o i ci)
    (hg : o.val ∈ G) : Nm N P ci ∧ val Vmem N G ci.val i.val :=
  checkFacts ambient l _ o.val G po.2.1 hg i.val _ ((D.ab.2.1 o i ci).mp hc)

include l D po in
theorem truthAt (h : Context N M P R o.val G W)
    (ht : φ ∈ [mapping,valueAt,equals]) {w : ↥W}
    (nf : isName (B M) P f) (vf : Ev N G f w)
    {i k ci ck : ↥M} (hi : check (B M) N o i ci) (hk : check (B M) N o k ck) :
    satisfies (B W) φ ![w,image h.inc i,image h.inc k] ↔
      ∃ r : ↥M, r.val ∈ G ∧ forced (B M) C φ P R f ci ck r := by
  obtain ⟨_,fc⟩ := D.fc φ ht
  have ni := checked l D po hi h.topMem
  have nk := checked l D po hk h.topMem
  have n := (D.ab.1 P f).mp ((D.res.1.1 P f).mpr nf)
  apply h.truth fc ![f,ci,ck]
  · intro j
    fin_cases j
    · exact n
    · exact ni.1
    · exact nk.1
  intro j
  fin_cases j
  · exact vf
  · exact ni.2
  · exact nk.2

include l D tr po in
theorem monotoneAt (ht : φ ∈ [mapping,valueAt,equals])
    (nf : isName (B M) P f) {i k ci ck : ↥M}
    (hi : check (B M) N o i ci) (hk : check (B M) N o k ck) :
    good (B M) P R (forced (B M) C φ P R f ci ck) := by
  obtain ⟨_,fc⟩ := D.fc φ ht
  refine (fc P R o.val ((ExternalGround.groundPoset M tr P R o).mp po) ![f,ci,ck] ?_).2.1
  intro j
  fin_cases j
  · exact (D.ab.1 P f).mp ((D.res.1.1 P f).mpr nf)
  · exact (checked l D po hi (G := P.val) po.2.1).1
  · exact (checked l D po hk (G := P.val) po.2.1).1

omit [Nonempty ↥M] in
theorem sameGraph {a f g : ZFSet.{u}} (hf : graphOn Vmem f a) (hg : graphOn Vmem g a)
    (h : ∀ i, i ∈ a → ∃ y, graphValue Vmem f i y ∧ graphValue Vmem g i y) : f = g := by
  apply graphExt ambient hf hg
  intro i y
  constructor
  · intro k
    have hi := (hf.1.1 i).mpr ⟨_,k⟩
    obtain ⟨z,u,v⟩ := h i hi
    exact (hf.1.2 i hi).unique u k ▸ v
  intro k
  have hi := (hg.1.1 i).mpr ⟨_,k⟩
  obtain ⟨z,u,v⟩ := h i hi
  exact (hg.1.2 i hi).unique v k ▸ u

def decides {A : Type w} [Nonempty A] (E : A → A → Prop) (C : Atomic.Codes)
    (N : Names.Codes) (P R o f r i y : A) :=
  ∃ ci, check E N o i ci ∧ ∃ cy, check E N o y cy ∧ forced E C valueAt P R f ci cy r

/-- The equality test only requires pointwise agreement and a forced function type. Its first-order form allows transfer from countable grounds. -/
def equalityRule {A : Type w} [Nonempty A] (E : A → A → Prop) (C : Atomic.Codes)
    (N : Names.Codes) (P R o p f a b ca cb s cs : A) :=
  isForcing E P R o → E p P → isName E P f → check E N o a ca →
    check E N o b cb → forced E C mapping P R f ca cb p →
    graphOn E s a → check E N o s cs →
    (∀ i, E i a → ∃ y, graphValue E s i y ∧ decides E C N P R o f p i y) →
    forced E C equals P R f cs cs p

include tr l D in
theorem countableTest [Countable ↥M] (P R o p f a b ca cb s cs : ↥M) :
    equalityRule (B M) C N P R o p f a b ca cb s cs := by
  intro pos hp nf ha hb H hs hc vals
  have pos' := (ExternalGround.groundPoset M tr P R o).mp pos
  have fn := (D.ab.1 P f).mp ((D.res.1.1 P f).mpr nf)
  apply (allGenerics tr P R o.val pos' _ (monotoneAt l tr D pos (φ := equals)
    (by simp) nf hc hc) (fun G => ∀ u, val Vmem N G f.val u → u = s.val) ?_ p hp).mpr
  · intro G gen pg u vu
    obtain ⟨W,ex,tw,sub,_⟩ := D.ex _ _ o.val G P.property R.property pos' gen.1
    let h : Context N M P R o.val G W := ⟨tr,D.cl,l,pos',gen,ex,tw,sub⟩
    let w : ↥W := ⟨u,(ex u).mpr ⟨_,f.property,fn,vu⟩⟩
    let _ : Nonempty ↥W := ⟨w⟩
    have map := (truthAt l D pos h (φ := mapping) (by simp) (w := w) nf vu ha hb).mpr ⟨p,pg,H⟩
    have g := ((graphFormulas (B W) ![w,image sub a,image sub b] 1 2 0).2.2.2.2.2.2.2.2.mp map).1
    apply sameGraph ((ExternalGround.groundFunction W tw w (image sub a)).mp g)
      ((ExternalGround.groundFunction M tr s a).mp hs)
    intro x hx
    let i : ↥M := ⟨x,tr _ a.property _ hx⟩
    obtain ⟨y,hy,ci,hi,cy,ky,d⟩ := vals i hx
    have v := (truthAt l D pos h (φ := valueAt) (by simp) (w := w) nf vu hi ky).mpr ⟨p,pg,d⟩
    exact ⟨y.val,(graphIff tw w (image sub i) (image sub y)).mp
      ((graphFormulas (B W) ![w,image sub i,image sub y] 0 1 2).2.1.mp v),
      (graphIff tr s i y).mp hy⟩
  intro G gen
  obtain ⟨W,ex,tw,sub,_⟩ := D.ex _ _ o.val G P.property R.property pos' gen.1
  let h : Context N M P R o.val G W := ⟨tr,D.cl,l,pos',gen,ex,tw,sub⟩
  let _ : Nonempty ↥W := ⟨image sub f⟩
  obtain ⟨w,v⟩ := h.value (x := f) fn
  refine Iff.trans ?_ (truthAt l D pos h (φ := equals) (by simp) nf v hc hc)
  change _ ↔ w = image sub s
  exact ⟨fun k => Subtype.ext (k w.val v),fun k u vu =>
    ((l.2.2.2.2.1 G).1 f.val).unique vu v |>.trans (congrArg Subtype.val k)⟩


def decForm (N : Names.Codes) (t : TupleForm 6) (P R o f r i y : α) : Form α :=
  exist (useOne N.checkF (↑₁ o) (↑₁ i) v0 ⊓
    decFml N t (↑₁ P) (↑₁ R) (↑₁ o) (↑₁ f) v0 (↑₁ r) (↑₁ y))

variable {t : TupleForm 6} {A : Type w} [Nonempty A] {E : A → A → Prop}
local notation "sat" => @Formula.Realize L _ (interpret E) _

theorem decReal (ht : CodesFor.{w} C valueAt t) (P R o f r i y : α) (v : α → A) :
    sat (decForm N t P R o f r i y) v ↔ decides E C N (v P) (v R) (v o) (v f) (v r) (v i) (v y) := by
  let _ := interpret E
  simp only [decForm,decFml,decides,existClause,Formula.realize_inf,oneReal,atReal ht,Option.elim,check]

def testForm (N : Names.Codes) (m t e : TupleForm 6) (P R o p f a b ca cb s cs : α) :=
  (posF P R o ⊓ mem p P ⊓ app nameCode Fin.elim0 P f ⊓ useOne N.checkF o a ca ⊓
    useOne N.checkF o b cb ⊓ atF m P R p f ca cb ⊓ functionGraph s a ⊓ useOne N.checkF o s cs ⊓
    ball a (exist (Core.eval (↑₂ s) v1 v0 ⊓ decForm N t (↑₂ P) (↑₂ R) (↑₂ o) (↑₂ f)
      (↑₂ p) v1 v0))).imp (atF e P R p f cs cs)

theorem testSpec {m e : TupleForm 6} (hm : CodesFor.{w} C mapping m)
    (ht : CodesFor.{w} C valueAt t) (he : CodesFor.{w} C equals e)
    (P R o p f a b ca cb s cs : α) (v : α → A) :
    sat (testForm N m t e P R o p f a b ca cb s cs) v ↔
    equalityRule E C N (v P) (v R) (v o) (v p) (v f) (v a) (v b) (v ca) (v cb) (v s) (v cs) := by
  let _ := interpret E
  simp only [testForm,Formula.realize_imp,Formula.realize_inf,posReal,memReal,nameAt,oneReal,
    atReal hm,atReal he,realGraph,Core.ball,univClause,existClause,realEval,decReal ht,Option.elim,
    equalityRule,check,and_imp]

def AllEq (C : Atomic.Codes) (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  ∀ P R o p f a b ca cb s cs, equalityRule (B M) C N P R o p f a b ca cb s cs

include l in
theorem eqSupport (d : Supported.{u} (Data C N)) : Supported.{u} (AllEq C N) := by
  obtain ⟨S,hz,k⟩ := d
  obtain ⟨m,hm⟩ := code.{u+1} C mapping
  obtain ⟨t,ht⟩ := code.{u+1} C valueAt
  obtain ⟨e,he⟩ := code.{u+1} C equals
  let T := testForm N m t e (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10
  have j := LocalTest.liftTest.{u} S T (by
    intro M g v
    let _ := g.1
    let _ := g.2.2.1
    apply (testSpec (E := B M) (N := N) hm ht he (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10 v).mpr
    exact countableTest l g.2.1 (k M g.2.1 g.2.2.2.1) _ _ _ _ _ _ _ _ _ _ _)
  refine ⟨S,hz,?_⟩
  intro M _ tr h P R o p f a b ca cb s cs
  exact (testSpec (E := B M) (N := N) hm ht he (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10
    ![P,R,o,p,f,a,b,ca,cb,s,cs]).mp (j.1 M tr h _)

omit [Nonempty ↥M] in
theorem pairInj {i j x y z : ↥M} (tr : transSet Vmem M)
    (k : kuratowski (B M) i x z) (h : kuratowski (B M) j y z) : i = j ∧ x = y := by
  obtain ⟨a,b⟩ := (pairEquality Vmem ambient _ _ _ _ _ _ (pairUp tr k) (pairUp tr h)).mp rfl
  exact ⟨Subtype.ext a,Subtype.ext b⟩

variable {F : ↥M → ↥M → Prop}
include tr in
theorem entriesEval (cl : Closed M) (e : Entries M f F) (x y : ↥M) :
    graphValue (B M) f x y ↔ F x y := by
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨i,j,u,h⟩ := (e z).mp hz
    obtain ⟨rfl,rfl⟩ := pairInj tr k u
    exact h
  intro h
  obtain ⟨z,hz⟩ := cl.pairEx x y
  exact ⟨z,(e z).mpr ⟨x,y,hz,h⟩,hz⟩

include tr in
theorem entriesFn (cl : Closed M) (e : Entries M f F)
    (dom : ∀ i y, F i y → (B M) i a) (tot : ∀ i, (B M) i a → ∃! y, F i y) :
    graphOn (B M) f a := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    simp only [entriesEval tr cl e]
    exact ⟨fun h => (tot i h).exists,fun ⟨y,h⟩ => dom i y h⟩
  · intro i hi
    simp only [entriesEval tr cl e]
    exact tot i hi
  intro z hz
  obtain ⟨i,y,k,h⟩ := (e z).mp hz
  exact ⟨i,dom _ _ h,y,k⟩

def standard (E : A → A → Prop) (a : A) :=
  ∀ n, E n a → Omega.voidSet E n ∨ ∃ i, E i a ∧ Omega.nextSet E i n

omit [Nonempty A] in
theorem omReal (i : α) (v : α → A) :
    sat (Core.omegaSet i) v ↔ Omega.leastInductive E (v i) := by
  let _ := interpret E
  simp only [Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,Core.successor,
    Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,
    Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim,
    Omega.leastInductive,Omega.inductiveSet,Omega.voidSet,Omega.nextSet,Omega.incl]

def standardSentence : L.Sentence :=
  univ ((Core.omegaSet v0).imp (ball v0 (Core.empty v0 ⊔ bex v1 (Core.successor v0 v1))))

theorem stdReal :
    satisfies E standardSentence default ↔ ∀ a, Omega.leastInductive E a → standard E a := by
  let _ := interpret E
  simp only [Core.satisfies,standardSentence,omReal,Core.ball,Core.bex,Core.empty,Core.successor,
    univClause,existClause,Formula.realize_not,Formula.realize_sup,Formula.realize_imp,
    Formula.realize_iff,Formula.realize_inf,memReal,eqReal,Option.elim,standard,Omega.voidSet,Omega.nextSet]

theorem stdSupport : Supported.{u} fun M _ => ∀ a, Omega.leastInductive (B M) a → standard (B M) a := by
  apply weaken (sentence standardSentence (fun E H => stdReal.mpr fun a ha n hn =>
    ((omegaOrder E H a ha).2 n hn).2.2.1))
  exact fun _ _ _ h => stdReal.mp h

omit [Nonempty ↥M] in
theorem inductionStd (st : standard (B M) a) (Q : ↥M → Prop)
    (z : ∀ i, Omega.voidSet (B M) i → Q i)
    (s : ∀ i j, (B M) i a → Omega.nextSet (B M) i j → Q i → Q j)
    (i : ↥M) (hi : (B M) i a) : Q i := by
  obtain ⟨i,im⟩ := i
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    rcases st _ hi with h|⟨j,hj,k⟩
    · exact z _ h
    exact s j _ hj k (ih j.val ((k j).mpr (.inr rfl)) j.property hj)


/-- States are pairs of a stage and a condition below p. A transition advances the stage and decides the value at the old stage. -/
def stateCode : Form (Option (Option (Fin 4))) :=
  Core.mem v1 (↑₂ 0) ⊓ Core.mem v0 (↑₂ 1) ⊓ Core.eval (↑₂ 2) v0 (↑₂ 3)

def transition (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (X P R o f b x y : A) :=
  E x X ∧ E y X ∧ ∃ i q j r, kuratowski E i q x ∧ kuratowski E j r y ∧
    Omega.nextSet E i j ∧ stronger E R r q ∧ ∃ z, E z b ∧ decides E C N P R o f r i z

def stepForm (N : Names.Codes) (t : TupleForm 6) (X P R o f b x y : α) : Form α :=
  Core.mem x X ⊓ Core.mem y X ⊓ exist (exist (exist (exist
    (Core.pair v3 v2 (↑₄ x) ⊓ Core.pair v1 v0 (↑₄ y) ⊓ Core.successor v3 v1 ⊓
      Core.eval (↑₄ R) v0 v2 ⊓ bex (↑₄ b) (decForm N t (↑₅ P) (↑₅ R) (↑₅ o) (↑₅ f) v1 v4 v0)))))

def stepCode (N : Names.Codes) (t : TupleForm 6) : Form (Option (Option (Fin 6))) :=
  stepForm N t (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) (↑₂ 4) (↑₂ 5) v1 v0

def projCode : Form (Option (Option (Fin 3))) :=
  Core.mem v1 (↑₂ 0) ⊓ Core.mem v0 (↑₂ 1) ⊓
    exist (Core.eval (↑₃ 2) v2 v0 ⊓ Core.pair v2 v1 v0)

def valCode (N : Names.Codes) (t : TupleForm 6) : Form (Option (Option (Fin 7))) :=
  Core.mem v1 (↑₂ 0) ⊓ Core.mem v0 (↑₂ 1) ⊓
    decForm N t (↑₂ 2) (↑₂ 3) (↑₂ 4) (↑₂ 5) (↑₂ 6) v1 v0

structure RecData (N : Names.Codes) (t : TupleForm 6) (M : ZFSet.{u}) [Nonempty ↥M] : Prop where
  dc : satisfies (B M) Core.dependentChoiceAx default
  st : ∀ a, Omega.leastInductive (B M) a → standard (B M) a
  states : CanBuild M stateCode
  steps : CanBuild M (stepCode N t)
  proj : CanBuild M projCode
  vals : CanBuild M (valCode N t)

theorem recSupport (N : Names.Codes) (t : TupleForm 6) :
    Supported.{u} fun M _ => satisfies (B M) choiceAx default → RecData N t M := by
  have h := sentence.{u} (Core.choiceAx.imp Core.dependentChoiceAx) (by
    intro A _ E H
    let _ := interpret E
    exact Formula.realize_imp.mpr (acImpliesDC E H))
  apply weaken (FormulaTruth.join h (FormulaTruth.join stdSupport (FormulaTruth.join
    (buildSupport stateCode) (FormulaTruth.join (buildSupport (stepCode N t))
      (FormulaTruth.join (buildSupport projCode) (buildSupport (valCode N t)))))))
  rintro M _ _ ⟨k,s,a,b,c,d⟩ ac
  let _ := interpret (B M)
  exact ⟨Formula.realize_imp.mp k ac,s,a,b,c,d⟩

variable (ht : CodesFor.{u+1} C valueAt t) (rc : RecData N t M)
    (ha : Omega.leastInductive (B M) a)
    (localD : ∀ i, (B M) i a → Atomic.denseAt (B M) P R
      (fun r => ∃ y, (B M) y b ∧ decides (B M) C N P R o f r i y) p)

def states (M : ZFSet.{u}) (a P R p X : ↥M) :=
  Entries M X (fun i q => (B M) i a ∧ (B M) q P ∧ stronger (B M) R q p)

include ht rc ha localD tr D po in
theorem buildPath (hp : (B M) p P) {q : ↥M} (hq : (B M) q P) (qp : stronger (B M) R q p) :
    ∃ X T z x, states M a P R p X ∧ Entries M T (transition (B M) C N X P R o f b) ∧
      Omega.voidSet (B M) z ∧ kuratowski (B M) z q x ∧ Path (B M) a X T x := by
  let _ := interpret (B M)
  obtain ⟨X,s⟩ := rc.states ![a,P,R,p] (fun i q => (B M) i a ∧ (B M) q P ∧ stronger (B M) R q p)
    (by intro i r; simp only [Core.satisfies,stateCode,Formula.realize_inf,memReal,realEval,Option.elim,and_assoc]; rfl)
    a P (fun _ _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨T,e⟩ := rc.steps ![X,P,R,o,f,b] (transition (B M) C N X P R o f b)
    (by
      intro x y
      simp only [Core.satisfies,stepCode,stepForm,Formula.realize_inf,memReal,realEval,Option.elim,
        pairReal,Core.successor,univClause,existClause,Core.bex,Formula.realize_iff,Formula.realize_sup,
        eqReal,decReal ht,transition,Omega.nextSet,stronger,and_assoc]
      rfl) X X (fun _ _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨z,hz,vz⟩ := ha.1.1
  obtain ⟨x,kx⟩ := D.cl.pairEx z q
  have hx := (s x).mpr ⟨z,q,kx,hz,hq,qp⟩
  refine ⟨X,T,z,x,s,e,vz,kx,dcReal.mp rc.dc a ha X T ⟨⟨x,hx⟩,?_,?_⟩ x hx⟩
  · intro d hd
    obtain ⟨i,j,k,u,v,_⟩ := (e d).mp hd
    exact ⟨i,u,j,v,k⟩
  intro u hu
  obtain ⟨i,r,k,hi,hr,rp⟩ := (s u).mp hu
  obtain ⟨j,hj,n⟩ := ha.1.2 i hi
  obtain ⟨w,hw,wr,d⟩ := localD i hi r hr rp
  obtain ⟨v,kv⟩ := D.cl.pairEx j w
  have hv := (s v).mpr ⟨j,w,kv,hj,hw,po.1.1.2.2.2 w r p hw hr hp wr rp⟩
  exact ⟨v,hv,(entriesEval tr D.cl e u v).mpr ⟨hu,hv,i,r,j,w,k,kv,n,wr,d⟩⟩


include tr D rc ha po in
theorem pathBound {X T z q x : ↥M} (s : states M a P R p X)
    (e : Entries M T (transition (B M) C N X P R o f b))
    (vz : Omega.voidSet (B M) z) (kx : kuratowski (B M) z q x)
    (path : Path (B M) a X T x)
    (lb : ∀ g, descending (B M) P R a g → ∃ r, lowerBound (B M) P R g r) :
    ∃ r, (B M) r P ∧ stronger (B M) R r q ∧ ∀ i, (B M) i a →
      ∃ w, (B M) w P ∧ stronger (B M) R r w ∧ ∃ y, (B M) y b ∧ decides (B M) C N P R o f w i y := by
  obtain ⟨g,hg,⟨u,hu,vu,gu⟩,step⟩ := path
  have uz := extInner tr u z (fun t => iff_of_false (vu t) (vz t))
  subst u
  let F := fun i r => (B M) i a ∧ (B M) r P ∧ ∃ d, graphValue (B M) g i d ∧ kuratowski (B M) i r d
  have uq (i r w) (h : F i r) (k : F i w) : r = w := by
    obtain ⟨_,_,d,hd,kd⟩ := h
    obtain ⟨hi,_,c,hc,kc⟩ := k
    obtain rfl := (hg.1.2 i hi).unique hd hc
    exact (pairInj tr kd kc).2
  have inside (d i r) (hd : (B M) d X) (k : kuratowski (B M) i r d) : (B M) r P := by
    obtain ⟨j,w,l,_,hw,_⟩ := (s d).mp hd
    exact (pairInj tr l k).2 ▸ hw
  have start : F z q := by
    obtain ⟨_,_,_,d,hd,_,_,gd,_⟩ := step z hu
    obtain rfl := (hg.1.2 z hu).unique gd gu
    exact ⟨hu,inside _ _ _ hd kx,d,gu,kx⟩
  have adv (i j r) (h : F i r) (hj : (B M) j a) (n : Omega.nextSet (B M) i j) :
      ∃ w, F j w ∧ stronger (B M) R w r ∧ ∃ y, (B M) y b ∧ decides (B M) C N P R o f w i y := by
    obtain ⟨hi,_,d,gd,kd⟩ := h
    obtain ⟨m,_,nm,c,_,v,hv,gc,gv,tv⟩ := step i hi
    obtain rfl : m = j := extInner tr m j fun t => (nm t).trans (n t).symm
    obtain rfl := (hg.1.2 i hi).unique gc gd
    obtain ⟨_,_,i',r',j',w,kc,kv,n',wr,H⟩ := (entriesEval tr D.cl e _ _).mp tv
    obtain ⟨rfl,rfl⟩ := pairInj tr kc kd
    obtain rfl : j' = m := extInner tr j' m fun t => (n' t).trans (nm t).symm
    exact ⟨w,⟨hj,inside _ _ _ hv kv,v,gv,kv⟩,wr,H⟩
  have chain : ∀ j, (B M) j a → ∃ w, F j w ∧ ∀ i r, (B M) i j → F i r → stronger (B M) R w r := by
    intro j hj
    refine inductionStd (rc.st a ha) (fun j => (B M) j a → ∃ w, F j w ∧
      ∀ i r, (B M) i j → F i r → stronger (B M) R w r) ?_ ?_ j hj hj
    · intro i vi _
      obtain rfl := extInner tr i z fun t => iff_of_false (vi t) (vz t)
      exact ⟨q,start,fun t _ h => (vz t h).elim⟩
    intro i j hi n ih hj
    obtain ⟨r,hr,down⟩ := ih hi
    obtain ⟨w,hw,wr,_⟩ := adv i j r hr hj n
    refine ⟨w,hw,?_⟩
    intro k y hky hy
    rcases (n k).mp hky with k'|rfl
    · exact po.1.1.2.2.2 _ _ _ hw.2.1 hr.2.1 hy.2.1 wr (down k y k' hy)
    exact uq _ _ _ hr hy ▸ wr
  let _ := interpret (B M)
  obtain ⟨d,hd⟩ := rc.proj ![a,P,g] F (by
    intro i r
    simp only [F,Core.satisfies,projCode,Formula.realize_inf,memReal,realEval,pairReal,existClause,
      Option.elim,and_assoc]
    rfl) a P (fun _ _ h => ⟨h.1,h.2.1⟩)
  have ed := entriesEval tr D.cl hd
  have desc : descending (B M) P R a d := by
    refine ⟨entriesFn tr D.cl hd (fun _ _ h => h.1) ?_,fun i r h => ((ed i r).mp h).2.1,?_⟩
    · intro i hi
      obtain ⟨r,h,_⟩ := chain i hi
      exact ⟨r,h,fun w k => uq i w r k h⟩
    intro i j r w ij ir jw
    have hw := (ed j w).mp jw
    obtain ⟨v,hv,k⟩ := chain j hw.1
    exact uq j v w hv hw ▸ k i r ij ((ed i r).mp ir)
  obtain ⟨r,hr,h⟩ := lb d desc
  refine ⟨r,hr,h _ _ ((ed _ _).mpr start),?_⟩
  intro i hi
  obtain ⟨j,hj,n⟩ := ha.1.2 i hi
  obtain ⟨w,hw,_⟩ := chain i hi
  obtain ⟨v,hv,_,k⟩ := adv i j w hw hj n
  exact ⟨v,hv.2.1,h _ _ ((ed _ _).mpr hv),k⟩


include ht rc tr D l in
theorem denseSequence (eqs : AllEq C N M) : density (B M) C N := by
  rintro P R o p f a b ca cb pos ⟨a',ha',lb⟩ hp nf ha hca hcb H q hq qp
  obtain rfl : a' = a := extInner tr a' a fun i => ⟨ha'.2 a ha.1 i,ha.2 a' ha'.1 i⟩
  have dec := fun i hi ci hc => D.res.2.2.1 P R o p f a' b i ca cb ci pos hp nf hi hca hcb hc H
  have checks := (D.res.1.2.2.1 o).1
  have ld : ∀ i, (B M) i a' → Atomic.denseAt (B M) P R
      (fun r => ∃ y, (B M) y b ∧ decides (B M) C N P R o f r i y) p := by
    intro i hi w hw wp
    obtain ⟨ci,hci,_⟩ := checks i
    obtain ⟨v,hv,vw,y,hy,k⟩ := (dec i hi ci hci).1 w hw wp
    exact ⟨v,hv,vw,y,hy,ci,hci,k⟩
  obtain ⟨X,T,z,x,s,e,vz,kx,path⟩ := buildPath tr D pos ht rc ha ld hp hq qp
  obtain ⟨r,hr,rq,k⟩ := pathBound tr D pos rc ha s e vz kx path lb
  have rp := pos.1.1.2.2.2 r q p hr hq hp rq qp
  let U := fun i y => (B M) i a' ∧ (B M) y b ∧ decides (B M) C N P R o f r i y
  have total (i) (hi : (B M) i a') : ∃! y, U i y := by
    obtain ⟨w,hw,rw,y,hy,ci,hci,cy,hcy,v⟩ := k i hi
    have d := (monotoneAt l tr D pos (φ := valueAt) (by simp) nf hci hcy).1 w r hw hr rw v
    refine ⟨y,⟨hi,hy,ci,hci,cy,hcy,d⟩,?_⟩
    rintro y' ⟨_,_,ci',hc',cy',hy',v'⟩
    obtain rfl := (checks i).unique hci hc'
    by_contra ne
    have rr := pos.1.1.2.2.1 r hr
    exact (dec i hi ci hci).2 r hr rp r hr rp y' y ⟨cy',hy',v'⟩ ⟨cy,hcy,d⟩ ne ⟨r,hr,rr,rr⟩
  let _ := interpret (B M)
  obtain ⟨g,hg⟩ := rc.vals ![a',b,P,R,o,f,r] U (by
    intro i y
    simp only [Core.satisfies,valCode,Formula.realize_inf,memReal,decReal ht,Option.elim,and_assoc,U]
    rfl) a' b (fun _ _ h => ⟨h.1,h.2.1⟩)
  have fg := entriesFn tr D.cl hg (fun _ _ h => h.1) total
  have ev := entriesEval tr D.cl hg
  obtain ⟨cg,hcg,_⟩ := checks g
  refine ⟨r,hr,rq,g,cg,⟨fg,fun i y h => ((ev i y).mp h).2.1⟩,hcg,?_⟩
  apply eqs P R o r f a' b ca cb g cg pos hr nf hca hcb
    ((monotoneAt l tr D pos (φ := mapping) (by simp) nf hca hcb).1 p r hp hr rp H) fg hcg
  intro i hi
  obtain ⟨y,hy,_⟩ := total i hi
  exact ⟨y,(ev i y).mpr hy,hy.2.2⟩


/-- For genericity it suffices to meet the decision set for equality with some check name. Density below p excludes the negative alternative. -/
def hitCode (N : Names.Codes) (e : TupleForm 6) : Form (Option (Fin 4)) :=
  exist (exist (useOne N.checkF (↑₃ 2) v1 v0 ⊓ atF e (↑₃ 0) (↑₃ 1) v2 (↑₃ 3) v0 v0))

def HitSet (C : Atomic.Codes) (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  ∀ P R o f, Decided (B M) P R (fun r => ∃ s cs, check (B M) N o s cs ∧
    forced (B M) C equals P R f cs cs r)

theorem hitSupport (C : Atomic.Codes) (N : Names.Codes) : Supported.{u} (HitSet C N) := by
  obtain ⟨e,he⟩ := code.{u+1} C equals
  apply weaken (decisionSupport (hitCode N e) 0 1)
  intro M _ _ h P R o f
  let _ := interpret (B M)
  apply h ![P,R,o,f]
  intro r
  simp only [Core.satisfies,hitCode,existClause,Formula.realize_inf,oneReal,atReal he,Option.elim,check]
  rfl

def oldSeq (M W : ZFSet.{u}) (a : ↥M) :=
  ∀ (w : ↥W) (b : ↥M), intoSet Vmem w.val a.val b.val → w.val ∈ M

include tr l po D ha in
theorem genericSeq (cl : countablyClosed (B M) P R)
    (hit : HitSet C N M) (den : density (B M) C N)
    (h : Context N M P R o.val G W) : oldSeq M W a := by
  rintro w b ⟨funW,ran⟩
  obtain ⟨f,n,v⟩ := h.liftName w
  have nf := (D.res.1.1 P f).mp ((D.ab.1 P f).mpr n)
  obtain ⟨ca,ha',_⟩ := (D.res.1.2.2.1 o).1 a
  obtain ⟨cb,hb',_⟩ := (D.res.1.2.2.1 o).1 b
  have g := (ExternalGround.groundFunction W h.tw w (image h.inc a)).mpr funW
  have m : satisfies (B W) mapping ![w,image h.inc a,image h.inc b] := by
    refine (graphFormulas (B W) ![w,image h.inc a,image h.inc b] 1 2 0).2.2.2.2.2.2.2.2.mpr ⟨g,?_⟩
    intro z hz
    obtain ⟨i,hi,y,ky⟩ := g.2 z hz
    exact ⟨i,hi,y,ran _ _ ((graphIff h.tw w i y).mp ⟨z,hz,ky⟩),ky⟩
  obtain ⟨p,pg,hp⟩ := (truthAt l D po h (φ := mapping) (by simp) nf v ha' hb').mp m
  have gen := (transfer tr P R o.val G h.pos h.gen).2
  have denseP := den P R o p f a b ca cb po cl (gen.1.1 p pg) nf ha ha' hb' hp
  obtain ⟨q,qg,k⟩ := meet po.1.1 gen (hit P R o f)
  rcases k with ⟨s,cs,hcs,eq⟩|neg
  · have ew : w = image h.inc s :=
      (truthAt l D po h (φ := equals) (by simp) nf v hcs hcs).mpr ⟨q,qg,eq⟩
    rw [ew]
    exact s.property
  obtain ⟨u,ug,up,uq⟩ := gen.1.2.2.2 p pg q qg
  obtain ⟨r,hr,ru,s,cs,_,hc,eq⟩ := denseP u (gen.1.1 u ug) up
  exact (neg r hr (po.1.1.2.2.2 r u q hr (gen.1.1 u ug) (gen.1.1 q qg) ru uq) ⟨s,cs,hc,eq⟩).elim

omit [Nonempty ↥M] in
theorem ordUp (tr : transSet Vmem M) {x : ↥M} (h : isOrdSet (B M) x) : isOrdSet Vmem x.val := by
  have trans (y : ↥M) (k : transSet (B M) y) : transSet Vmem y.val := by
    intro i hi j hj
    let u : ↥M := ⟨i,tr _ y.property _ hi⟩
    exact k u hi ⟨j,tr _ u.property _ hj⟩ hj
  apply ordOfTransitiveMembers ambient (trans x h.1)
  intro i hi
  let u : ↥M := ⟨i,tr _ x.property _ hi⟩
  exact trans u (ordMember h (show (B M) u x from hi)).1

include l in
theorem rankChild {x y r z : ZFSet.{u}} (v : val Vmem N G x y)
    (k : nameRank Vmem N x r) (h : z ∈ y) :
    ∃ t b, val Vmem N G t z ∧ nameRank Vmem N t b ∧ b ∈ r := by
  obtain ⟨t,⟨p,_,e⟩,vt⟩ := ((l.2.2.2.2.1 G).2 x y v z).mp h
  obtain ⟨b,hb,_⟩ := l.2.2.2.2.2.1 t
  exact ⟨t,b,vt,hb,((l.2.2.2.2.2.2 x r k).2 b).mpr ⟨t,⟨p,e⟩,b,hb,.inr rfl⟩⟩

omit [Nonempty ↥W] in
include l D in
theorem bounded (h : Context N M P R o.val G W)
    {w : ↥W} (ord : ∀ i y, graphValue (B W) w i y → isOrdSet (B W) y) :
    ∃ b : ↥M, isOrdSet Vmem b.val ∧ ∀ i y, graphValue Vmem w.val i y → y ∈ b.val := by
  obtain ⟨x,_,vx⟩ := h.liftName w
  obtain ⟨r,hr,_⟩ := D.res.1.2.2.2.2.2.1 x
  have k := (D.ab.2.2.2.2 x r).mp hr
  have orr := (l.2.2.2.2.2.2 _ _ k).1
  refine ⟨r,orr,?_⟩
  intro i y e
  obtain ⟨_,_,g⟩ := graphDown h.tw (x := w) e
  have oy := ordUp h.tw (ord _ _ g)
  obtain ⟨z,hz,s,_,t,ht,j⟩ := e
  obtain ⟨u,b,vu,ku,br⟩ := rankChild l vx k hz
  obtain ⟨d,c,vd,kd,cb⟩ := rankChild l vu ku ((j t).mpr (.inr rfl))
  obtain ⟨m,n,vm,km,nc⟩ := rankChild l vd kd ((ht y).mpr (.inr rfl))
  have nr := orr.1 b br n ((ordMember orr br).1 c cb n nc)
  rcases ordBound l G y oy m n vm km with yn|rfl
  · exact orr.1 n nr y yn
  exact nr


omit [Nonempty ↥W] [Nonempty ↥M] in
theorem oldOfValues (tw : transSet Vmem W) (old : oldSeq M W a)
    {d w : ↥W} (ad : d.val = a.val) (g : graphOn (B W) w d) (b : ↥M)
    (k : ∀ i y, graphValue (B W) w i y → y.val ∈ b.val) : w.val ∈ M := by
  apply old w b
  refine ⟨ad ▸ (ExternalGround.groundFunction W tw w d).mp g,?_⟩
  intro i y e
  obtain ⟨_,_,v⟩ := graphDown tw (x := w) e
  exact k _ _ v

def charCode : Form (Option (Option (Fin 3))) :=
  Core.mem v1 (↑₂ 0) ⊓ ((Core.mem v1 (↑₂ 1) ⊓ Core.eq v0 (↑₂ 0)) ⊔
    ((Core.mem v1 (↑₂ 1)).not ⊓ Core.eq v0 (↑₂ 2)))

def readCode : Form (Option (Fin 2)) := Core.eval (↑₁ 0) v0 (↑₁ 1)

def Readable (M : ZFSet.{u}) :=
  ∀ f a : ↥M, ∃ x, ∀ i, (B M) i x ↔ (B M) i a ∧ graphValue (B M) f i a

theorem readSupport : Supported.{u} fun M _ => Readable M := by
  apply weaken (cutSupport readCode)
  intro M _ _ h f a
  let _ := interpret (B M)
  apply h a ![f,a]
  intro i
  simp only [Core.satisfies,readCode,realEval,Option.elim]
  rfl

variable (tw : transSet Vmem W) (cl : Closed M) (cw : Closed W)
  (inc : M ⊆ W) (old : oldSeq M W a)
include tr tw cl cw inc old ha in
theorem noReals (rd : Readable M) (build : CanBuild W charCode)
    (x : ↥W) (sub : setIncl (B W) x (image inc a)) : x.val ∈ M := by
  obtain ⟨z,hz,_⟩ := ha.1.1
  let d := image inc a
  let u := image inc z
  have ne : u ≠ d := by
    intro e
    have h : u.val ∈ d.val := hz
    rw [e] at h
    exact ZFSet.mem_irrefl _ h
  let F := fun i y => (B W) i d ∧ (((B W) i x ∧ y = d) ∨ (¬ (B W) i x ∧ y = u))
  let _ := interpret (B W)
  obtain ⟨A,hA⟩ := cl.two a z
  obtain ⟨f,hf⟩ := build ![d,x,u] F (by
    intro i y
    simp only [F,Core.satisfies,charCode,Formula.realize_inf,Formula.realize_sup,Formula.realize_not,
      memReal,eqReal,Option.elim]
    rfl) d (image inc A) (by
      rintro i y ⟨hi,⟨_,rfl⟩|⟨_,rfl⟩⟩
      · exact ⟨hi,(hA a).mpr (.inl rfl)⟩
      · exact ⟨hi,(hA z).mpr (.inr rfl)⟩)
  have gf : graphOn (B W) f d := entriesFn tw cw hf (fun _ _ h => h.1) (by
    intro i hi
    by_cases h : (B W) i x <;> simp [F,h,hi])
  have fm := oldOfValues tw old (d := d) rfl gf A (by
    intro i y h
    rcases ((entriesEval tw cw hf _ _).mp h).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (hA a).mpr (.inl rfl)
    · exact (hA z).mpr (.inr rfl))
  let g : ↥M := ⟨f.val,fm⟩
  obtain ⟨y,hy⟩ := rd g a
  suffices x = image inc y by rw [this]; exact y.property
  apply extInner tw
  intro i
  constructor
  · intro hi
    let j : ↥M := ⟨i.val,tr _ a.property _ (sub _ hi)⟩
    exact (hy j).mpr ⟨sub _ hi,(graphIff tr g j a).mpr ((graphIff tw f i d).mp
      ((entriesEval tw cw hf i d).mpr ⟨sub _ hi,.inl ⟨hi,rfl⟩⟩))⟩
  intro hi
  let j : ↥M := ⟨i.val,tr _ y.property _ hi⟩
  have v := (graphIff tw f i d).mpr ((graphIff tr g j a).mp ((hy j).mp hi).2)
  exact (((entriesEval tw cw hf _ _).mp v).2.resolve_right fun h => ne h.2.symm).1

omit [Nonempty ↥W] in
include tw cl inc old in
theorem realSeq (nr : ∀ x, setIncl (B W) x (image inc a) → x.val ∈ M)
    (w : ↥W) (g : graphOn (B W) w (image inc a))
    (k : ∀ i y, graphValue (B W) w i y → setIncl (B W) y (image inc a)) : w.val ∈ M := by
  obtain ⟨b,hb⟩ := cl.power a
  apply oldOfValues tw old rfl g b
  intro i y v
  exact (hb ⟨y.val,nr y (k i y v)⟩).mpr fun j h => k i y v (image inc j) h


/-- An injection into omega is recovered from the sequence of its inverse fibers. Each fiber is empty or a singleton, hence belongs to the ground. -/
def fiberCode : Form (Option (Option (Fin 2))) :=
  Core.mem v1 (↑₂ 0) ⊓ univ ((Core.mem v0 v1).iff (Core.eval (↑₃ 1) v0 v2))

def recoverCode : Form (Option (Option (Fin 3))) :=
  Core.mem v1 (↑₂ 0) ⊓ Core.mem v0 (↑₂ 1) ⊓
    exist (Core.eval (↑₃ 2) v1 v0 ⊓ Core.mem v2 v0)

omit [Nonempty ↥M] [Nonempty ↥W] in
include tr tw inc in
theorem injUp (h : injectsInto (B M) b a) :
    injectsInto (B W) (image inc b) (image inc a) := by
  obtain ⟨f,g,r,k⟩ := h
  have down (x y : ↥W) (v : graphValue (B W) (image inc f) x y) :=
    graphDown tr (x := f) ((graphIff tw _ x y).mp v)
  refine ⟨image inc f,(ExternalGround.groundFunction W tw _ _).mpr
    ((ExternalGround.groundFunction M tr _ _).mp g),?_,?_⟩
  · intro i y v
    obtain ⟨_,_,d⟩ := down i y v
    exact r _ _ d
  intro i j y v w
  obtain ⟨_,_,d⟩ := down i y v
  obtain ⟨_,_,e⟩ := down j y w
  exact Subtype.ext (congrArg (fun t : ↥M => t.val) (k _ _ _ d e))

include tr tw cl cw inc old ha in
theorem injDown (fib : CanBuild W fiberCode) (recov : CanBuild M recoverCode)
    (h : injectsInto (B W) (image inc b) (image inc a)) : injectsInto (B M) b a := by
  obtain ⟨f,g,r,k⟩ := h
  let d := image inc a
  let F := fun i y => (B W) i d ∧ ∀ x, (B W) x y ↔ graphValue (B W) f x i
  obtain ⟨z,_,vz⟩ := ha.1.1
  have fibers (i) (hi : (B W) i d) : ∃ y : ↥M, F i (image inc y) ∧ setIncl (B M) y b := by
    by_cases hx : ∃ x, graphValue (B W) f x i
    · obtain ⟨x,v⟩ := hx
      let u : ↥M := ⟨x.val,tr _ b.property _ ((g.1.1 x).mpr ⟨i,v⟩)⟩
      obtain ⟨y,hy⟩ := cl.two u u
      refine ⟨y,⟨hi,?_⟩,?_⟩
      · intro w
        constructor
        · intro hw
          let j : ↥M := ⟨w.val,tr _ y.property _ hw⟩
          have eq : w = x := Subtype.ext (congrArg (fun t : ↥M => t.val) (or_self_iff.mp ((hy j).mp hw)))
          exact eq.symm ▸ v
        intro vw
        rw [k w x i vw v]
        exact (hy u).mpr (.inl rfl)
      intro j hj
      rw [or_self_iff.mp ((hy j).mp hj)]
      exact (g.1.1 x).mpr ⟨_,v⟩
    refine ⟨z,⟨hi,fun w => iff_of_false ?_ (fun v => hx ⟨w,v⟩)⟩,fun j hj => (vz j hj).elim⟩
    exact fun hw => vz ⟨w.val,tr _ z.property _ hw⟩ hw
  obtain ⟨A,hA⟩ := cl.power b
  have bound (i y) (h : F i y) : y.val ∈ A.val := by
    obtain ⟨v,hv,sv⟩ := fibers i h.1
    have eq := extInner tw y (image inc v) fun j => (h.2 j).trans (hv.2 j).symm
    rw [eq]
    exact (hA v).mpr sv
  let _ := interpret (B W)
  obtain ⟨u,hu⟩ := fib ![d,f] F (by
    intro i y
    simp only [Core.satisfies,fiberCode,Formula.realize_inf,univClause,Formula.realize_iff,
      memReal,realEval,Option.elim,F]
    rfl) d (image inc A) (fun i y h => ⟨h.1,bound i y h⟩)
  have gu : graphOn (B W) u d := entriesFn tw cw hu (fun _ _ h => h.1) (by
    intro i hi
    obtain ⟨y,v,_⟩ := fibers i hi
    exact ⟨_,v,fun w h => extInner tw w _ fun j => (h.2 j).trans (v.2 j).symm⟩)
  have ev := entriesEval tw cw hu
  have um := oldOfValues tw old rfl gu A (fun i y v => bound i y ((ev i y).mp v))
  let m : ↥M := ⟨u.val,um⟩
  let H := fun x i => (B M) x b ∧ (B M) i a ∧
    ∃ y, graphValue (B M) m i y ∧ (B M) x y
  have spec (x i : ↥M) : H x i ↔ graphValue (B W) f (image inc x) (image inc i) := by
    constructor
    · rintro ⟨_,_,y,v,w⟩
      have e := (graphIff tw u (image inc i) (image inc y)).mpr ((graphIff tr m i y).mp v)
      exact (((ev _ _).mp e).2 (image inc x)).mp w
    intro v
    obtain ⟨y,hy,_⟩ := fibers (image inc i) (r _ _ v)
    exact ⟨(g.1.1 _).mpr ⟨_,v⟩,r _ _ v,y,(graphIff tr m i y).mpr
      ((graphIff tw _ _ _).mp ((ev _ _).mpr hy)),(hy.2 _).mpr v⟩
  let _ := interpret (B M)
  obtain ⟨w,hw⟩ := recov ![b,a,m] H (by
    intro x i
    simp only [Core.satisfies,recoverCode,Formula.realize_inf,existClause,memReal,realEval,
      Option.elim,H,and_assoc]
    rfl) b a (fun _ _ h => ⟨h.1,h.2.1⟩)
  have ew := entriesEval tr cl hw
  refine ⟨w,entriesFn tr cl hw (fun _ _ h => h.1) ?_,fun x i v => ((ew x i).mp v).2.1,?_⟩
  · intro x hx
    obtain ⟨i,v,uniq⟩ := g.1.2 (image inc x) hx
    let j : ↥M := ⟨i.val,tr _ a.property _ (r _ _ v)⟩
    exact ⟨j,(spec x j).mpr v,fun t ht => Subtype.ext (congrArg (fun t : ↥W => t.val)
      (uniq (image inc t) ((spec x t).mp ht)))⟩
  intro x y i vx vy
  exact Subtype.ext (congrArg (fun t : ↥W => t.val) (k _ _ _ ((spec x i).mp ((ew x i).mp vx))
    ((spec y i).mp ((ew y i).mp vy))))


def injForm (b a : α) :=
  exist (functionGraph v0 (↑₁ b) ⊓
    univ (univ ((Core.eval v2 v1 v0).imp (Core.mem v0 (↑₃ a)))) ⊓
    univ (univ (univ ((Core.eval v3 v2 v0).imp ((Core.eval v3 v1 v0).imp (Core.eq v2 v1))))))

theorem injReal (b a : α) (v : α → A) :
    sat (injForm b a) v ↔ injectsInto E (v b) (v a) := by
  let _ := interpret E
  simp only [injForm,injectsInto,existClause,univClause,Formula.realize_inf,Formula.realize_imp,
    realGraph,realEval,memReal,eqReal,Option.elim,and_assoc]

theorem succReal (a b : α) (v : α → A) :
    sat (Core.successorCardinal a b) v ↔ isSuccessorCardinal E (v a) (v b) :=
  (successorRealize E v a b).1

def firstSentence : L.Sentence := Core.choiceAx.imp (exist (exist
  (Core.omegaSet v1 ⊓ Core.successorCardinal v1 v0 ⊓ (injForm v0 v1).not ⊓
    ball v0 (injForm v0 v2))))

def First (E : A → A → Prop) (a b : A) :=
  Omega.leastInductive E a ∧ isSuccessorCardinal E a b ∧ ¬ injectsInto E b a ∧
    ∀ i, E i b → injectsInto E i a

theorem firstReal : satisfies E firstSentence default ↔
    (satisfies E choiceAx default → ∃ a b, First E a b) := by
  let _ := interpret E
  simp only [Core.satisfies,firstSentence,First,Formula.realize_imp,existClause,univClause,
    Core.ball,memReal,omReal,succReal,injReal,Formula.realize_not,Formula.realize_inf,Option.elim,and_assoc]

theorem firstSupport : Supported.{u} fun M _ =>
    satisfies (B M) choiceAx default → ∃ a b, First (B M) a b := by
  apply weaken (sentence firstSentence ?_)
  · exact fun _ _ _ h => firstReal.mp h
  intro A _ E H
  apply firstReal.mpr
  intro ac
  obtain ⟨a,⟨ha,_⟩,_⟩ := omegaExists E H
  obtain ⟨_,b,_,hb,_⟩ := firstUncountables E H ac a ha
  have k := successorBounds E H a b hb
  exact ⟨a,b,ha,hb,k.1,fun i hi => ((k.2.2 i).mp hi).2⟩

omit [Nonempty ↥M] in
theorem standardLeast (tr : transSet Vmem M) (ha : Omega.leastInductive (B M) a)
    (st : standard (B M) a) : Omega.leastInductive Vmem a.val := by
  have empty (z : ↥M) (h : Omega.voidSet (B M) z) : Omega.voidSet Vmem z.val :=
    fun i hi => h ⟨i,tr _ z.property _ hi⟩ hi
  have nxt (i j : ↥M) (n : Omega.nextSet (B M) i j) : Omega.nextSet Vmem i.val j.val := by
    intro t
    constructor
    · intro h
      let v : ↥M := ⟨t,tr _ j.property _ h⟩
      exact ((n v).mp h).imp id (congrArg Subtype.val)
    rintro (h|rfl)
    · exact (n ⟨t,tr _ i.property _ h⟩).mpr (.inl h)
    exact (n i).mpr (.inr rfl)
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨z,hz,v⟩ := ha.1.1
    exact ⟨z.val,hz,empty z v⟩
  · intro t ht
    let i : ↥M := ⟨t,tr _ a.property _ ht⟩
    obtain ⟨j,hj,n⟩ := ha.1.2 i ht
    exact ⟨j.val,hj,nxt i j n⟩
  intro b hb t ht
  refine inductionStd st (fun i => i.val ∈ b) ?_ ?_ ⟨t,tr _ a.property _ ht⟩ ht
  · intro i vi
    obtain ⟨z,hz,vz⟩ := hb.1
    rw [show i.val = z from ZFSet.ext fun s => iff_of_false (empty i vi s) (vz s)]
    exact hz
  intro i j _ n ih
  obtain ⟨s,hs,ns⟩ := hb.2 _ ih
  rw [show j.val = s from ZFSet.ext fun t => (nxt i j n t).trans (ns t).symm]
  exact hs

include tr tw inc cl cw old in
theorem sameFirst (st : standard (B M) a) (ab : First (B M) a b)
    {d k : ↥W} (sd : standard (B W) d) (dk : First (B W) d k)
    (fib : CanBuild W fiberCode) (recov : CanBuild M recoverCode) :
    Omega.leastInductive (B W) (image inc a) ∧
    isSuccessorCardinal (B W) (image inc a) (image inc b) := by
  have va := standardLeast tr ab.1 st
  have vd := standardLeast tw dk.1 sd
  have e : d = image inc a := Subtype.ext (ZFSet.ext fun i => ⟨vd.2 _ va.1 i,va.2 _ vd.1 i⟩)
  subst d
  refine ⟨dk.1,?_⟩
  rcases (ordinalComparison Vmem ambient b.val k.val (ordUp tr ab.2.1.2.1.1)
    (ordUp tw dk.2.1.2.1.1)).1 with h|h|h
  · exact (ab.2.2.1 (injDown tr ab.1 tw cl cw inc old fib recov (dk.2.2.2 (image inc b) h))).elim
  · rw [show image inc b = k from Subtype.ext h]
    exact dk.2.1
  let j : ↥M := ⟨k.val,tr _ b.property _ h⟩
  exact (dk.2.2.1 (injUp tr tw inc (ab.2.2.2 j h))).elim


def Needed (W : ZFSet.{u}) [Nonempty ↥W] :=
  Closed W ∧ (∀ a, Omega.leastInductive (B W) a → standard (B W) a) ∧
    (satisfies (B W) choiceAx default → ∃ a b, First (B W) a b) ∧
    CanBuild W charCode ∧ CanBuild W fiberCode

theorem needSupport : Supported.{u} Needed :=
  FormulaTruth.join closedSupport (FormulaTruth.join stdSupport (FormulaTruth.join firstSupport
    (FormulaTruth.join (buildSupport charCode) (buildSupport fiberCode))))

omit [Nonempty ↥W] in
include l tr D in
theorem preservation (den : density (B M) C N) (hit : HitSet C N M)
    (rd : Readable M) (recov : CanBuild M recoverCode)
    (pres : Specs.JointFoundations.FND02.preserves N (↑(∅ : Finset L.Sentence)) M)
    (ext : overExt N Needed M) (ac : satisfies (B M) choiceAx default)
    (ab : First (B M) a b) (st : standard (B M) a)
    (pos : isForcing (B M) P R o) (closed : countablyClosed (B M) P R)
    (gen : isGeneric Vmem M P.val R.val G) (ex : Ext N M P.val G W) :
    unchanged M W a b := by
  have po' := (ExternalGround.groundPoset M tr P R o).mp pos
  obtain ⟨U,eu,tu,sub,_⟩ := D.ex _ _ o.val G P.property R.property po' gen.1
  have uw : U = W := ZFSet.ext fun y => (eu y).trans (ex y).symm
  subst U
  let _ : Nonempty ↥W := ⟨image sub a⟩
  let h : Context N M P R o.val G W := ⟨tr,D.cl,l,po',gen,ex,tu,sub⟩
  have seq := genericSeq l tr D pos ab.1 closed hit den h
  obtain ⟨cw,sw,fw,ch,fb⟩ := ext P R o.val G po' gen W ex
  obtain ⟨d,k,dk⟩ := fw ((pres.2 P R o.val G po' gen W ex).2 ac)
  obtain ⟨ad,bk⟩ := sameFirst tr tu D.cl cw sub seq st ab (sw d dk.1) dk fb recov
  have nr := noReals tr ab.1 tu D.cl cw sub seq rd ch
  refine ⟨image sub a,image sub b,rfl,rfl,ad,bk,?_,nr,realSeq tu D.cl sub seq nr⟩
  intro w gw ord
  obtain ⟨c,oc,hc⟩ := bounded l D h ord
  have rng : intoSet Vmem w.val a.val c.val :=
    ⟨(ExternalGround.groundFunction W tu w (image sub a)).mp gw,hc⟩
  exact ⟨⟨c,oc,rng⟩,seq w c rng⟩

include l in
theorem groundSupport (base : Supported.{u} (Data C N)) :
    Supported.{u} (ground C N) := by
  obtain ⟨t,h⟩ := code.{u+1} C valueAt
  have ex : Supported.{u} fun M _ => extensionFacts N M := weaken base (fun _ _ _ d => d.ex)
  have pr := finitePreserves l ex ∅ (by simp)
  apply weaken (FormulaTruth.join base (FormulaTruth.join (eqSupport l base)
    (FormulaTruth.join (recSupport N t) (FormulaTruth.join (hitSupport C N)
      (FormulaTruth.join firstSupport (FormulaTruth.join readSupport
        (FormulaTruth.join (buildSupport recoverCode) (FormulaTruth.join pr (liftSupport l needSupport)))))))))
  rintro M _ tr ⟨d,eqs,rc,hit,first,rd,recov,pres,ext⟩
  refine ⟨d.res,d.ab,d.ex,?_⟩
  intro ac
  have den := denseSequence l tr d h (rc ac) eqs
  obtain ⟨a,b,ab⟩ := first ac
  refine ⟨den,a,b,ab.1,ab.2.1,?_⟩
  intro P R o G pos closed gen W e
  exact preservation l tr d den hit rd recov pres ext ac ab ((rc ac).st a ab.1) pos closed gen e

end ClosureProof
open ClosureProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

/-- Countably closed forcing adds no ordinal sequences of length omega, reals or sequences of reals of length omega and preserves the first uncountable ordinal. -/
theorem countableClosure : countableClosure_type.{u} := by
  obtain ⟨C,N,res,d,f⟩ := ordinalDecisions.{u}
  refine ⟨C,N,res,groundSupport res.1 ?_,f⟩
  obtain ⟨m,hm⟩ := f mapping
  obtain ⟨v,hv⟩ := f valueAt
  obtain ⟨e,he⟩ := f equals
  apply weaken (FormulaTruth.join closedSupport (FormulaTruth.join d
    (FormulaTruth.join hm (FormulaTruth.join hv he))))
  rintro M _ _ ⟨cl,⟨r,ab⟩,⟨ex,k⟩,⟨_,j⟩,_,q⟩
  refine ⟨cl,r,ab,ex,?_⟩
  intro φ h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨m,k⟩
  · exact ⟨v,j⟩
  · exact ⟨e,q⟩

end JointFoundations.FND02
