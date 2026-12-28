import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HereditarySize
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Core.ForcingSyntax
open Specs.JointFoundations.FND02.SmallNames
open Specs.JointFoundations.FND02 (forcingConclusion)
open ExtensionProof NameProof
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private graphDown graphUp evaluate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

namespace SmallNamesProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
variable {C : Atomic.Codes} {N : Names.Codes}

/- Truth of the fixed test in a generic extension -/
lemma assertionReal (s : Fin 2 → A) :
    satisfies E assertion s ↔
      satisfies E (regularUncountable 0) ![s 0] ∧
      ∀ y, E y (s 1) ↔ satisfies E (Core.memHLevel 0 1) ![y,s 0] := by
  let _ := interpret E
  simp only [Core.satisfies,assertion,Formula.realize_inf,Formula.realize_relabel,
    univClause,Formula.realize_iff,memReal]
  have a : s ∘ (![0] : Fin 1 → Fin 2) = ![s 0] := by funext i; fin_cases i; rfl
  have b (y : A) : (fun i : Option (Fin 2) => i.elim y s) ∘
      (![none,some 0] : Fin 2 → Option (Fin 2)) = ![y,s 0] := by
    funext i; fin_cases i <;> rfl
  simp only [a,b]
  rfl

variable {M : ZFSet.{u}} [Nonempty ↥M]
lemma levelValue (tr : transSet Vmem M) (z : modelsZF (B M))
    (l : laws (M := ZFSet.{u}) Vmem N) {P o k d : ↥M} {G h : ZFSet.{u}}
    (og : o.val ∈ G) (hd : levelName (B M) P o k d) (v : val Vmem N G d.val h) (y : ZFSet.{u}) :
    y ∈ h ↔ ∃ x : ↥M, smallName (B M) P k x ∧ val Vmem N G x.val y := by
  refine ((l.2.2.2.2.1 G).2 _ _ v y).trans ?_
  constructor
  · rintro ⟨s,⟨p,_,e⟩,vy⟩
    obtain ⟨hs,hp,t,ht,pt⟩ := graphDown tr (x := d) e
    obtain ⟨x,hx,xt⟩ := (hd t).mp ht
    have eq := ((pairEquality _ z _ _ _ _ _ _ pt xt).mp rfl).1
    exact ⟨x,hx,eq ▸ (show val Vmem N G (⟨s,hs⟩ : ↥M).val y from vy)⟩
  · rintro ⟨x,hx,vy⟩
    obtain ⟨t,ht,_⟩ := pairExists _ z x o
    exact ⟨x.val,⟨o.val,og,graphUp tr (x := d) (s := x) (p := o)
      ⟨t,(hd t).mpr ⟨x,hx,ht⟩,ht⟩⟩,vy⟩

theorem actualOfGround (tr : transSet Vmem M) (z : modelsZF (B M))
    (l : laws (M := ZFSet.{u}) Vmem N) (m : laws (B M) N) (ab : absolute Vmem N M)
    {f} (ft : forcingConclusion C N assertion f M) (gr : ground (B M) C N) :
    actual N M := by
  intro P R o k pos reg sm G gen
  obtain ⟨c,d,hc,hd,nd,F⟩ := gr P R o k pos reg sm
  have po := (ExternalGround.groundPoset M tr P R o).mp pos
  have ev := evaluate ambient l
  have chk := (ab.2.1 o k c).mp hc
  have nc := ev.1 _ _ po.2.1 _ _ chk
  have vd := (ab.1 P d).mp ((m.1 P d).mpr nd)
  obtain ⟨p,hp⟩ := gen.1.2.1
  have og : o.val ∈ G := gen.1.2.2.1 p hp _ po.2.1 (po.2.2 _ (gen.1.1 _ hp))
  have nv : ∀ i, name Vmem N P.val ((![c,d] : Fin 2 → ↥M) i).val := by
    intro i
    fin_cases i
    · exact nc
    · exact vd
  obtain ⟨W,ext,s,vs,hs⟩ := (ft P R o.val po ![c,d] nv).2.2.1 G gen |>.mpr
    ⟨o,og,F o pos.2.1⟩
  let : Nonempty ↥W := ⟨s 0⟩
  have e : (s 0).val = k.val := ((l.2.2.2.2.1 G).1 c.val).unique (vs 0)
    ((ev.2.2.1 _ _ _ _ po gen.1).1 _ _ chk)
  have hk : k.val ∈ W := e ▸ (s 0).property
  have es : s 0 = ⟨k.val,hk⟩ := Subtype.ext e
  have t := (assertionReal (E := B W) s).mp hs
  rw [es] at t
  exact ⟨W,ext,hk,t.1,fun y => (t.2 y).symm.trans
    (levelValue tr z l og hd (h := (s 1).val) (vs 1) y.val)⟩

open HProof HierarchyProof SyntaxProof
open private two eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax

/- Constructing the ground name for the level -/
lemma regularReal {α : Type} (s : α → A) (i : α) :
    satisfies E (regularUncountable i) s ↔
    (isInitial E (s i) ∧ ∃ o, Omega.leastInductive E o ∧ setIncl E o (s i)) ∧
    isCofinality E (s i) (s i) ∧ ∃ o, Omega.leastInductive E o ∧ E o (s i) := by
  let _ := interpret E
  have r := (cofinalRealize E s i i).2.2
  have t := (sizeRealize E s i i).2.2.2
  unfold Core.satisfies at r t
  simp only [Core.satisfies,regularUncountable,Formula.realize_inf,r,t,and_assoc]
  simp only [Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,Core.successor,
    Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,Formula.realize_sup,
    Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim,Omega.leastInductive,
    Omega.inductiveSet,Omega.voidSet,Omega.nextSet,Omega.incl,and_assoc]

lemma smallNameSet {k w : A} (D : Data E k w) (P : A) :
    ∃ b, ∀ x, E x b ↔ smallName E P k x := by
  obtain ⟨h,Lh⟩ := level D
  obtain ⟨b,hb⟩ := cut D.z h (isName E P)
    (app nameCode Fin.elim0 (some 0) none) ![P] (fun _ => nameAt _ _ _)
  refine ⟨b,fun x => (hb x).trans ?_⟩
  exact (and_congr_left' ((Lh x).trans (realH D ![x,k] 0 1 rfl).symm)).trans and_comm

lemma levelNameExists {k w P o : A} (D : Data E k w) (m : laws E N) (op : E o P) :
    ∃ d, levelName E P o k d ∧ isName E P d := by
  obtain ⟨b,hb⟩ := smallNameSet D P
  obtain ⟨a,ha⟩ := two D.z o o
  obtain ⟨d,hd,_⟩ := existsProduct E D.z b a
  have lev : levelName E P o k d := by
    intro z
    rw [hd]
    simp only [hb,ha _,or_self,exists_eq_left]
  refine ⟨d,lev,(m.1 P d).mp ((m.2.1 P d).mpr ?_)⟩
  intro z hz
  obtain ⟨x,hx,p⟩ := (lev z).mp hz
  exact ⟨x,(m.1 P x).mpr hx.1,o,op,p⟩

lemma groundOfForces (z : modelsZF E) (ac : satisfies E choiceAx default) (m : laws E N)
    (test : ∀ P R o k c d p, isForcing E P R o →
      satisfies E (regularUncountable 0) ![k] → satisfies E (Core.memHLevel 0 1) ![P,k] →
      check E N o k c → levelName E P o k d → isName E P d → E p P →
      forces E C P R Set.univ ![c,d] (parse assertion) Fin.elim0 p) : ground E C N := by
  intro P R o k po reg sm
  obtain ⟨⟨ik,_⟩,cf,w,hw,lt⟩ := (regularReal (E := E) ![k] 0).mp reg
  have D : Data E k w := ⟨z,ac,ik,hw,lt,cf⟩
  obtain ⟨d,hd,nd⟩ := levelNameExists D m po.2.1
  obtain ⟨c,hc,_⟩ := (m.2.2.1 o).1 k
  exact ⟨c,d,hc,hd,nd,fun p => test P R o k c d p po reg sm hc hd nd⟩

open DecisionProof FormulaTruth
open private posF posReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private useOne oneReal pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private ambientChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets
open Specs.JointFoundations.FND02.Decisions (result supported)

/- Reduction to countable transitive grounds for one standard formula -/
def Test (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes) (P R o k c d p : A) :=
  isForcing E P R o →
  satisfies E (regularUncountable 0) ![k] → satisfies E (Core.memHLevel 0 1) ![P,k] →
  check E N o k c → levelName E P o k d → isName E P d → E p P →
  forces E C P R Set.univ ![c,d] (parse assertion) Fin.elim0 p

def memAt {α : Type} (x k : α) : Form α := (Core.memHLevel (0 : Fin 2) 1).relabel ![x,k]

lemma memAtReal {α : Type} (x k : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (memAt x k) s ↔
      satisfies E (Core.memHLevel 0 1) ![s x,s k] := by
  let _ := interpret E
  rw [memAt,Formula.realize_relabel]
  have e : s ∘ ![x,k] = ![s x,s k] := by funext i; fin_cases i <;> rfl
  rw [e]
  rfl

def levelF {α : Type} (P o k d : α) : Form α :=
  univ ((mem none (some d)).iff (exist
    ((app nameCode Fin.elim0 (some (some P)) none ⊓ memAt none (some (some k))) ⊓
      Core.pair none (some (some o)) (some none))))

lemma levelFReal {α : Type} (P o k d : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (levelF P o k d) s ↔
      levelName E (s P) (s o) (s k) (s d) := by
  let _ := interpret E
  simp only [levelF,univClause,Formula.realize_iff,memReal,existClause,Formula.realize_inf,
    nameAt,memAtReal,pairReal,Option.elim,levelName,smallName]

lemma testCode (C : Atomic.Codes) (N : Names.Codes) :
    ∃ t : TupleForm 7, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) (v : Fin 7 → A),
      Core.truth E t v ↔ Test E C N (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  obtain ⟨f,hf⟩ := forcingFormula.{w} C (parse assertion) (0 : Fin 7) 1 6 ⊤ ![4,5] Fin.elim0
  refine ⟨(posF 0 1 2 ⊓ (regularUncountable (0 : Fin 1)).relabel ![3] ⊓ memAt 0 3 ⊓
    useOne N.checkF 2 3 4 ⊓ levelF 0 2 3 5 ⊓ app nameCode Fin.elim0 0 5 ⊓ mem 6 0).imp f,?_⟩
  intro A _ E v
  let _ := interpret E
  have e : v ∘ ![4,5] = ![v 4,v 5] := by funext i; fin_cases i <;> rfl
  have a : v ∘ ![3] = ![v 3] := by funext i; fin_cases i; rfl
  have d : {x | satisfies E (⊤ : Form (Option (Fin 7))) (fun i => i.elim x v)} = Set.univ := by
    ext; simp [Core.satisfies]
  have h := hf E v
  rw [d,e,Subsingleton.elim (v ∘ (Fin.elim0 : Fin 0 → Fin 7)) (Fin.elim0 : Fin 0 → A)] at h
  unfold Core.satisfies at h
  simp only [Core.truth,Formula.realize_imp,Formula.realize_inf,posReal,Formula.realize_relabel,
    a,memAtReal,oneReal,levelFReal,nameAt,memReal,h,Test,check,and_imp]
  rfl

def localTests (C : Atomic.Codes) (N : Names.Codes) :=
  Supported.{u} fun M _ => Countable ↥M → satisfies (B M) choiceAx default →
    ∀ P R o k c d p, Test (B M) C N P R o k c d p

lemma transferTests (localH : localTests.{u} C N) (l : laws (M := ZFSet.{u}) Vmem N) :
    ground (A := ZFSet.{u}) Vmem C N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
      satisfies (B M) choiceAx default → laws (B M) N → ground (B M) C N := by
  classical
  obtain ⟨S,hS,h⟩ := localH
  obtain ⟨t,ht⟩ := testCode.{u+1} C N
  have g := LocalTest.liftTest.{u} (insert choiceAx S) t (by
    intro M a v
    let _ := a.1
    have H := a.2.2.2.1
    exact (ht (B M) v).mpr (h M a.2.1 (fun σ hs => H σ (Finset.mem_insert_of_mem hs))
      a.2.2.1 (H _ (Finset.mem_insert_self _ _)) _ _ _ _ _ _ _))
  have build {A : Type (u+1)} [Nonempty A] {E : A → A → Prop} (z : modelsZF E)
      (ac : satisfies E choiceAx default) (m : laws E N) (r : ∀ v, Core.truth E t v) :
      ground E C N := groundOfForces z ac m fun P R o k c d p =>
        (ht E ![P,R,o,k,c,d,p]).mp (r _)
  have supp {A : Type (u+1)} [Nonempty A] {E : A → A → Prop} (z : modelsZF E)
      (ac : satisfies E choiceAx default) : ∀ σ ∈ insert choiceAx S, Core.truth E σ default := by
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl|hs
    · exact ac
    · exact z σ (hS hs)
  exact ⟨build ambient ambientChoice l (g.2 (fun σ hs => by
    convert supp ambient ambientChoice σ hs using 1)),
    fun M _ tr z ac m => build z ac m (g.1 M tr (supp z ac))⟩

open BasicProof
open Specs.JointFoundations.FND02 (extensionFacts Params)
def semantics (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  ∀ (P R o k : ↥M) (G W : ZFSet.{u}) [Nonempty ↥W],
    Context N M P R o.val G W →
    satisfies (B M) (regularUncountable 0) ![k] →
    satisfies (B M) (Core.memHLevel 0 1) ![P,k] →
    ∀ l : ↥W, l.val = k.val →
    satisfies (B W) (regularUncountable 0) ![l] ∧
      ∀ y : ↥W, satisfies (B W) (Core.memHLevel 0 1) ![y,l] ↔
        ∃ x : ↥M, smallName (B M) P k x ∧ Ev N G x y

lemma testsFromSemantics (tr : transSet Vmem M) (cnt : Countable ↥M)
    (cl : Closed M) (l : laws (M := ZFSet.{u}) Vmem N) (m : laws (B M) N)
    (ab : absolute Vmem N M) (ex : extensionFacts N M)
    {f} (fc : forcingConclusion C N assertion f M) (sem : semantics N M) :
    ∀ P R o k c d p, Test (B M) C N P R o k c d p := by
  intro P R o k c d p pos reg sm hc hd nd hp
  have po := (ExternalGround.groundPoset M tr P R o).mp pos
  have ev := evaluate ambient l
  have chk := (ab.2.1 o k c).mp hc
  have nc := ev.1 _ _ po.2.1 _ _ chk
  have vd := (ab.1 P d).mp ((m.1 P d).mpr nd)
  have nv : ∀ i, Nm N P ((![c,d] : Fin 2 → ↥M) i) := by
    intro i
    fin_cases i
    · exact nc
    · exact vd
  apply ((fc P R o.val po ![c,d] nv).2.2.2 cnt p hp).mpr
  intro G gen _
  obtain ⟨W,ext,tw,inc,_⟩ := ex _ _ o.val G P.property R.property po gen.1
  have H : Context N M P R o.val G W := ⟨tr,cl,l,po,gen,ext,tw,inc⟩
  let a : ↥W := ⟨k.val, inc k.property⟩
  let _ : Nonempty ↥W := ⟨a⟩
  have enc : Entries M d (fun x q => smallName (B M) P k x ∧ q = o) := by
    intro z
    rw [hd]
    constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨x,o,e,hx,rfl⟩
    · rintro ⟨x,_,e,hx,rfl⟩
      exact ⟨x,hx,e⟩
  obtain ⟨_,b,vb,eb⟩ := H.readEntries enc (by
    rintro x _ ⟨hx,rfl⟩
    exact ⟨(ab.1 P x).mp ((m.1 P x).mpr hx.1),pos.2.1⟩)
  obtain ⟨r,t⟩ := sem P R o k G W H reg sm a rfl
  refine ⟨W,ext,![a,b],?_,(assertionReal (E := B W) ![a,b]).mpr ⟨r,?_⟩⟩
  · intro i
    fin_cases i
    · exact (ev.2.2.1 _ _ _ _ po gen.1).1 _ _ chk
    · exact vb
  intro y
  refine (eb y).trans (Iff.trans ?_ (t y).symm)
  constructor
  · rintro ⟨x,q,hx,_,v⟩
    exact ⟨x,hx.1,v⟩
  · rintro ⟨x,hx,v⟩
    exact ⟨x,o,⟨hx,rfl⟩,H.topMem,v⟩

def Definitions (C : Atomic.Codes) (N : Names.Codes) :=
  ∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
    supported.{u} (fun M _ => extensionFacts N M ∧ forcingConclusion C N φ f M)

def BaseLaws (C : Atomic.Codes) (N : Names.Codes) :=
  supported.{u} (fun M _ => result (B M) C N ∧ absolute Vmem N M)

def localSemantics (N : Names.Codes) :=
  Supported.{u} fun M _ => Countable ↥M → satisfies (B M) choiceAx default → semantics N M

theorem assemble (step : ∀ (C : Atomic.Codes) (N : Names.Codes),
    result (A := ZFSet.{u}) Vmem C N → BaseLaws.{u} C N → Definitions.{u} C N →
    localSemantics.{u} N) : smallNames_type.{u} := by
  obtain ⟨C,N,r,b,d⟩ := ordinalDecisions.{u}
  obtain ⟨f,fc⟩ := d assertion
  have a : localTests.{u} C N := by
    apply weaken (FormulaTruth.join closedSupport
      (FormulaTruth.join b (FormulaTruth.join fc (step C N r b d))))
    rintro M _ tr ⟨cl,⟨m,ab⟩,⟨ex,t⟩,s⟩ cnt ac
    exact testsFromSemantics tr cnt cl r.1 m.1 ab ex t (s cnt ac)
  obtain ⟨g,h⟩ := transferTests a r.1
  refine ⟨C,N,r,g,d,?_⟩
  intro M _ tr _ z ac
  obtain ⟨S,hS,s⟩ := b
  obtain ⟨T,hT,t⟩ := fc
  obtain ⟨m,ab⟩ := s M tr (fun σ hs => z σ (hS hs))
  have gr := h M tr z ac m.1
  exact ⟨m,ab,gr,actualOfGround tr z r.1 m.1 ab (t M tr (fun σ ht => z σ (hT ht))).2 gr⟩

open Core.Hereditary
open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

/- Cardinality estimates and their finite supports -/
lemma productSmall {k w a b : A} (D : Data E k w)
    (ha : small E k a) (hb : small E k b) : ∃ d, isProduct E a b d ∧ small E k d := by
  let p : ClassRec.Rel 1 := Core.eq none (some (some 0))
  have spec (x y) : instanceRel E p ![b] x y ↔ y = b := by rfl
  obtain ⟨f,⟨hf,v⟩,_⟩ := exactGraph E D.z p ![b] a
    (fun x _ => ⟨b,(spec x b).mpr rfl,fun y => (spec x y).mp⟩)
  simp only [spec] at v
  obtain ⟨d,hd,s⟩ := (smallUnions E D.z D.ac k w D.hk D.ho
    (D.hk.1.1 w D.lt) D.reg a f hf ha (by
      intro j t h
      exact ((v j t).mp h).2.symm ▸ hb)).1
  refine ⟨d,fun z => (hd z).trans ?_,s⟩
  simp only [v]
  constructor
  · rintro ⟨x,_,y,⟨hx,rfl⟩,hy,e⟩
    exact ⟨x,hx,y,hy,e⟩
  · rintro ⟨x,hx,y,hy,e⟩
    exact ⟨x,b,y,⟨hx,rfl⟩,hy,e⟩

lemma smallPartialRange {k w a f : A} (D : Data E k w) (ha : small E k a)
    (dom : ∀ x y, graphValue E f x y → E x a)
    (unq : ∀ x y z, graphValue E f x y → graphValue E f x z → y = z) :
    ∃ b, isRange E f b ∧ small E k b := by
  obtain ⟨d,hd,_⟩ := existsDomain E D.z f
  obtain ⟨b,hb,_⟩ := existsRange E D.z f
  let p : ClassRec.Rel 1 := Core.eval (some (some 0)) (some none) none
  have spec (x y) : instanceRel E p ![f] x y ↔ graphValue E f x y := realEval _ _ _ _
  obtain ⟨g,⟨hg,v⟩,_⟩ := exactGraph E D.z p ![f] d (by
    intro x hx
    simp only [spec]
    obtain ⟨y,hy⟩ := (hd x).mp hx
    exact ⟨y,hy,fun z hz => unq x z y hz hy⟩)
  simp only [spec] at v
  refine ⟨b,hb,rangeSmall D hg (sub D ?_ ha) ?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := (hd x).mp hx
    exact dom x y hy
  · intro y
    exact (hb y).trans (exists_congr fun x => Iff.trans
      ⟨fun h => ⟨(hd x).mpr ⟨y,h⟩,h⟩,And.right⟩ (v x y).symm)

variable {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

def smF (k a : α) : Form α := exist (Core.cardinalOf (some a) none ⊓ mem none (some k))
lemma smReal (k a : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (smF k a) v ↔ small E (v k) (v a) := by
  let _ := interpret E
  simp only [smF,existClause,Formula.realize_inf,realCard,memReal,Option.elim,small]

def regAt (k : α) := (regularUncountable (0 : Fin 1)).relabel ![k]
abbrev Reg (E : A → A → Prop) (k : A) := satisfies E (regularUncountable 0) ![k]
abbrev InH (E : A → A → Prop) (k a : A) := satisfies E (Core.memHLevel 0 1) ![a,k]

lemma regAtReal (k : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (regAt k) s ↔ Reg E (s k) := by
  let _ := interpret E
  rw [regAt,Formula.realize_relabel]
  have e : s ∘ ![k] = ![s k] := by funext i; fin_cases i; rfl
  rw [e]
  rfl

lemma dataOfReg (z : modelsZF E) (ac : satisfies E choiceAx default) {k : A}
    (r : Reg E k) : ∃ w, Data E k w := by
  obtain ⟨⟨ik,_⟩,cf,w,hw,lt⟩ := (regularReal (E := E) ![k] 0).mp r
  exact ⟨w,z,ac,ik,hw,lt,cf⟩

lemma supportAll {n} (f : TupleForm n)
    (h : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      satisfies E choiceAx default → ∀ v, satisfies E f v) :
    Supported.{u} fun M _ => satisfies (B M) choiceAx default → ∀ v, satisfies (B M) f v := by
  let t : L.Sentence := choiceAx.imp (Formula.iAlls (Fin n) (f.relabel Sum.inr))
  have rt {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) :
      satisfies E t default ↔ (satisfies E choiceAx default → ∀ v, satisfies E f v) := by
    let _ := interpret E
    simp only [Core.satisfies,t,Formula.realize_imp,Formula.realize_iAlls,Formula.realize_relabel]
    rfl
  exact weaken (sentence t (fun E z => (rt E).mpr (h E z))) (fun _ _ _ => (rt _).mp)

def countF (k a b f : α) : Form α :=
  (regAt k).imp
   (((smF k a ⊓ smF k b).imp
     (exist (univ ((mem none v1).iff (productEntry (↑₂ a) (↑₂ b) none)) ⊓
       smF (some k) none))) ⊓
    ((smF k a ⊓
      univ (univ ((Core.eval (↑₂ f) v1 v0).imp (mem v1 (↑₂ a)))) ⊓
      univ (univ (univ ((Core.eval (↑₃ f) v2 v1).imp
        ((Core.eval (↑₃ f) v2 v0).imp (Core.eq v1 v0)))))).imp
      (exist (univ ((mem none v1).iff (exist (Core.eval (↑₃ f) v0 v1))) ⊓
        smF (some k) none))))

def CountRule (E : A → A → Prop) (k a b f : A) :=
  Reg E k →
  (small E k a → small E k b → ∃ d, isProduct E a b d ∧ small E k d) ∧
  (small E k a → (∀ x y, graphValue E f x y → E x a) →
    (∀ x y z, graphValue E f x y → graphValue E f x z → y = z) →
    ∃ d, isRange E f d ∧ small E k d)

open private prodReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
lemma countReal (k a b f : α) (v : α → A) :
    satisfies E (countF k a b f) v ↔ CountRule E (v k) (v a) (v b) (v f) := by
  let _ := interpret E
  simp only [Core.satisfies,countF,Formula.realize_imp,Formula.realize_inf,regAtReal,
    smReal,univClause,existClause,Formula.realize_iff,memReal,prodReal,realEval,eqReal,
    Option.elim,CountRule,isProduct,isRange,and_imp]

lemma countSupport : Supported.{u} fun M _ => satisfies (B M) choiceAx default →
    ∀ k a b f, CountRule (B M) k a b f := by
  apply weaken (supportAll (countF (0 : Fin 4) 1 2 3) ?_)
  · intro M _ _ h ac k a b f
    exact (countReal (E := B M) 0 1 2 3 ![k,a,b,f]).mp (h ac _)
  · intro A _ E z ac v
    apply (countReal _ _ _ _ _).mpr
    intro r
    obtain ⟨w,D⟩ := dataOfReg z ac r
    exact ⟨productSmall D,smallPartialRange D⟩

open Specs.JointFoundations.FND02.Decisions (forced valueAt mapping)
open private atF CodesFor code atReal mapSem from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open TruthProof
open private transfer from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth

/- All possible decisions form a partial function on the index set times P. -/
def selection (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (P R o p f a b z y : A) :=
  E y b ∧ ∃ i, E i a ∧ ∃ q, E q P ∧ kuratowski E i q z ∧ stronger E R q p ∧
    ∃ ci cy, check E N o i ci ∧ check E N o y cy ∧ forced E C valueAt P R f ci cy q

local notation "↑₄" x:max => some (↑₃ x)
def chooseF (N : Names.Codes) (t : TupleForm 6) (P R o p f a b z y : α) :=
  mem y b ⊓ bex a (bex (some P)
    (Core.pair v1 v0 (↑₂ z) ⊓ Core.eval (↑₂ R) v0 (↑₂ p) ⊓
    exist (exist (useOne N.checkF (↑₄ o) (↑₃ none) v1 ⊓ useOne N.checkF (↑₄ o) (↑₄ y) v0 ⊓
      atF t (↑₄ P) (↑₄ R) v2 (↑₄ f) v1 v0))))

def CanSelect (C : Atomic.Codes) (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  ∀ P R o p f a b, ∃ d, Entries M d (selection (B M) C N P R o p f a b)

lemma selectSupport (C : Atomic.Codes) (N : Names.Codes) :
    Supported.{u} fun M _ => CanSelect C N M := by
  obtain ⟨t,ht⟩ := code.{u+1} C valueAt
  let g : ClassRec.Rel 7 := chooseF N t (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) (↑₂ 4) (↑₂ 5) (↑₂ 6) v1 v0
  apply weaken (FormulaTruth.join closedSupport (buildSupport g))
  rintro M _ _ ⟨cl,build⟩ P R o p f a b
  obtain ⟨D,hD⟩ := cl.bound a P
  refine build ![P,R,o,p,f,a,b] _ ?_ D b ?_
  · intro z y
    let _ := interpret (B M)
    simp only [g,chooseF,Core.satisfies,Formula.realize_inf,memReal,Core.bex,existClause,
      pairReal,realEval,oneReal,atReal ht,Option.elim,selection,stronger,check,and_assoc]
    rfl
  · rintro z y ⟨hy,i,hi,q,hq,hz,_⟩
    exact ⟨hD i q z hi hq hz,hy⟩

omit [Nonempty ↥M] in
lemma pairUnique (tr : transSet Vmem M) {i q z j r : ↥M}
    (a : kuratowski (B M) i q z) (b : kuratowski (B M) j r z) : i = j ∧ q = r := by
  have e := ((ExternalGround.groundPair M tr _ _ _).mp a).symm.trans
    ((ExternalGround.groundPair M tr _ _ _).mp b)
  exact ⟨Subtype.ext (ZFSet.pair_injective e).1,Subtype.ext (ZFSet.pair_injective e).2⟩

lemma countSelected (tr : transSet Vmem M) (cl : Closed M)
    (count : ∀ k a b f, CountRule (B M) k a b f)
    (m : result (B M) C N) (sel : CanSelect C N M)
    {k P R o p f a b ca cb : ↥M} (reg : Reg (B M) k)
    (sa : small (B M) k a) (sp : small (B M) k P) (po : isForcing (B M) P R o)
    (hp : (B M) p P) (nf : isName (B M) P f)
    (ha : check (B M) N o a ca) (hb : check (B M) N o b cb)
    (F : forced (B M) C mapping P R f ca cb p) :
    ∃ d, small (B M) k d ∧ setIncl (B M) d b ∧
      ∀ i q ci y cy, (B M) i a → (B M) q P → stronger (B M) R q p →
        (B M) y b → check (B M) N o i ci → check (B M) N o y cy →
        forced (B M) C valueAt P R f ci cy q → (B M) y d := by
  obtain ⟨g,hg⟩ := sel P R o p f a b
  have eq (z y) : graphValue (B M) g z y ↔ selection (B M) C N P R o p f a b z y := by
    constructor
    · rintro ⟨t,ht,kt⟩
      obtain ⟨w,x,l,h⟩ := (hg t).mp ht
      obtain ⟨rfl,rfl⟩ := pairUnique tr kt l
      exact h
    · intro h
      obtain ⟨t,kt⟩ := cl.pairEx z y
      exact ⟨t,(hg t).mpr ⟨z,y,kt,h⟩,kt⟩
  obtain ⟨u,hu,su⟩ := (count k a P g reg).1 sa sp
  have dom (z y) (h : graphValue (B M) g z y) : (B M) z u := by
    obtain ⟨_,i,hi,q,hq,e,_⟩ := (eq z y).mp h
    exact (hu z).mpr ⟨i,hi,q,hq,e⟩
  have unique (z x y) (h : graphValue (B M) g z x) (l : graphValue (B M) g z y) : x = y := by
    obtain ⟨_,i,hi,q,hq,e,qp,ci,cx,ic,xc,dx⟩ := (eq z x).mp h
    obtain ⟨_,j,_,r,_,e',_,cj,cy,jc,yc,dy⟩ := (eq z y).mp l
    obtain ⟨rfl,rfl⟩ := pairUnique tr e e'
    obtain rfl := ((m.1.2.2.1 o).1 i).unique ic jc
    have dec := m.2.2.1 P R o p f a b i ca cb ci po hp nf hi ha hb ic F
    by_contra ne
    have refl := po.1.1.2.2.1 q hq
    exact dec.2 q hq qp q hq qp x y ⟨cx,xc,dx⟩ ⟨cy,yc,dy⟩ ne ⟨q,hq,refl,refl⟩
  obtain ⟨d,hd,sd⟩ := (count k u u g reg).2 su dom unique
  refine ⟨d,sd,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz⟩ := (hd y).mp hy
    exact ((eq z y).mp hz).1
  · intro i q ci y cy hi hq qp hy ic yc dy
    obtain ⟨z,e⟩ := cl.pairEx i q
    exact (hd y).mpr ⟨z,(eq z y).mpr ⟨hy,i,hi,q,hq,e,qp,ci,cy,ic,yc,dy⟩⟩

variable {P R o : ↥M} {W G : ZFSet.{u}} [Nonempty ↥W]
def lift (h : Context N M P R o.val G W) (x : ↥M) : ↥W := ⟨x.val,h.inc x.property⟩

/- Covering the range of an extension function by a small ground set -/
def Cover (h : Context N M P R o.val G W) (k : ↥M) :=
  ∀ a b : ↥M, small (B M) k a → ∀ f : ↥W,
    satisfies (B W) mapping ![f,lift h a,lift h b] →
    ∃ d, small (B M) k d ∧ setIncl (B M) d b ∧
      ∀ i y, graphValue (B W) f i y → (B W) y (lift h d)

lemma cover (h : Context N M P R o.val G W)
    (count : ∀ k a b f, CountRule (B M) k a b f)
    (m : result (B M) C N) (ab : absolute Vmem N M) (sel : CanSelect C N M)
    {t l} (fc : forcingConclusion C N mapping t M) (vc : forcingConclusion C N valueAt l M)
    {k} (reg : Reg (B M) k) (sp : small (B M) k P) : Cover h k := by
  intro a b sa f map
  obtain ⟨u,nu,vu⟩ := h.liftName f
  have ev := evaluate ambient h.law
  have chk (x cx) (c : check (B M) N o x cx) : Nm N P cx ∧ Ev N G cx (lift h x) :=
    ⟨ev.1 _ _ h.pos.2.1 _ _ ((ab.2.1 o x cx).mp c),
      (ev.2.2.1 _ _ _ G h.pos h.gen.1).1 _ _ ((ab.2.1 o x cx).mp c)⟩
  have test {φ : TupleForm 3} {s} (cf : forcingConclusion C N φ s M)
      (i y ci cy) (ic : check (B M) N o i ci) (yc : check (B M) N o y cy) :
      satisfies (B W) φ ![f,lift h i,lift h y] ↔
        ∃ p : ↥M, p.val ∈ G ∧ forced (B M) C φ P R u ci cy p := by
    have a' : ∀ j, Nm N P ((![u,ci,cy] : Fin 3 → ↥M) j) ∧
        Ev N G ((![u,ci,cy] : Fin 3 → ↥M) j) ((![f,lift h i,lift h y] : Fin 3 → ↥W) j) := by
      intro j
      fin_cases j
      · exact ⟨nu,vu⟩
      · exact chk i ci ic
      · exact chk y cy yc
    exact h.truth cf _ _ (fun j => (a' j).1) (fun j => (a' j).2)
  obtain ⟨ca,ha,_⟩ := (m.1.2.2.1 o).1 a
  obtain ⟨cb,hb,_⟩ := (m.1.2.2.1 o).1 b
  obtain ⟨p,pg,F⟩ := (test fc a b ca cb ha hb).mp map
  have po := (ExternalGround.groundPoset M h.tr P R o).mpr h.pos
  have fil := (transfer h.tr P R o.val G h.pos h.gen).2.1
  obtain ⟨d,sd,db,inc⟩ := countSelected h.tr h.cl count m sel reg sa sp po (fil.1 p pg)
    ((m.1.1 P u).mp ((ab.1 P u).mpr nu)) ha hb F
  refine ⟨d,sd,db,?_⟩
  intro i y g
  have hi := ((graphFormulas (B W) ![f,lift h a,lift h b] 1 2 0).2.2.2.2.2.2.2.2.mp map).1.1.1 i
  have ia : i.val ∈ a.val := hi.mpr ⟨y,g⟩
  obtain ⟨z,hz,_,uniq⟩ := mapSem W h.tw f (lift h a) (lift h b) i ia map
  have gy := (graphFormulas (B W) ![f,i,y] 0 1 2).2.1.mpr g
  obtain rfl := uniq y gy
  let j : ↥M := ⟨i.val,h.tr _ a.property _ ia⟩
  let x : ↥M := ⟨y.val,h.tr _ b.property _ hz⟩
  obtain ⟨cj,hj,_⟩ := (m.1.2.2.1 o).1 j
  obtain ⟨cx,hx,_⟩ := (m.1.2.2.1 o).1 x
  obtain ⟨q,qg,V⟩ := (test vc j x cj cx hj hx).mp gy
  obtain ⟨r,rg,rp,rq⟩ := fil.2.2.2 p pg q qg
  exact inc j r cj x cx ia (fil.1 r rg) rp hz hj hx
    ((vc P R o.val h.pos ![u,cj,cx] (by
      intro n
      fin_cases n
      · exact nu
      · exact (chk j cj hj).1
      · exact (chk x cx hx).1)).2.1.1 q r (fil.1 q qg) (fil.1 r rg) rq V)

open private Hartogs.inverse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private selfCard selfCof from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private subsetBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallUnions
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

/- Preservation of regularity via boundedness of all short maps -/
def ShortBound (E : A → A → Prop) (k : A) :=
  ∀ i, E i k → ∀ f, satisfies E mapping ![f,i,k] →
    ∃ b, E b k ∧ ∀ x y, graphValue E f x y → E y b

def PreOrd (E : A → A → Prop) (k : A) := transSet E k ∧ ∀ x, E x k → transSet E x

lemma regularCriterion (z : modelsZF E) {k : A} (pk : PreOrd E k)
    (iw : ∃ w, E w k ∧ Omega.inductiveSet E w) (bd : ShortBound E k) : Reg E k := by
  have ok := ordOfTransitiveMembers z pk.1 pk.2
  have no {s i : A} (co : isCofinalIn E k s) (ik : E i k) (ss : sameSize E s i) : False := by
    obtain ⟨f,hf,r,inj⟩ := ss
    obtain ⟨g,hg,inv⟩ := Hartogs.inverse z r inj
    have mg : satisfies E mapping ![g,i,k] := by
      apply (graphFormulas E ![g,i,k] 1 2 0).2.2.2.2.2.2.2.2.mpr
      refine ⟨hg,?_⟩
      intro t ht
      obtain ⟨x,hx,y,h⟩ := hg.2 t ht
      exact ⟨x,hx,y,co.2.1 _ ((hf.1.1 _).mpr ⟨x,(inv x y).mp ⟨t,ht,h⟩⟩),h⟩
    obtain ⟨b,hb,h⟩ := bd i ik g mg
    obtain ⟨y,hy,by'⟩ := co.2.2 b hb
    obtain ⟨x,hx⟩ := (hf.1.1 y).mp hy
    have yb := h x y ((inv x y).mpr hx)
    apply noSelf z b
    rcases by' with e|rfl
    · exact (ordMember ok hb).1 y yb b e
    · exact yb
  have ik : isInitial E k := ⟨ok,fun i hi => no (selfCof ok) hi⟩
  have cf : isCofinality E k k :=
    ⟨⟨k,selfCof ok,selfCard z ik⟩,fun i hi ⟨_,co,h⟩ => no co hi h.2.1⟩
  obtain ⟨w,hw,ind⟩ := iw
  obtain ⟨a,⟨ha,_⟩,_⟩ := omegaExists E z
  have t := omegaOrder E z a ha
  have oa := ordOfTransitiveMembers z t.1 (fun n hn => (t.2 n hn).1)
  have ak : E a k := by
    rcases (ordinalComparison E z a w oa (ordMember ok hw)).2.2.2.1.mp (ha.2 w ind) with h|rfl
    · exact ok.1 _ hw _ h
    · exact hw
  exact (regularReal (E := E) ![k] 0).mpr ⟨⟨ik,a,ha,ok.1 _ ak⟩,cf,a,ha,ak⟩

def mapF (f a b : α) : Form α := mapping.relabel ![f,a,b]
lemma mapReal (f a b : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (mapF f a b) s ↔
    satisfies E mapping ![s f,s a,s b] := by
  let _ := interpret E
  rw [mapF,Formula.realize_relabel]
  have e : s ∘ ![f,a,b] = ![s f,s a,s b] := by funext i; fin_cases i <;> rfl
  rw [e]
  rfl

def criterionF (k : α) : Form α :=
  (boundedOrdinal k ⊓ bex k (Core.inductiveSet v0) ⊓
    ball k (univ ((mapF v0 v1 (↑₂ k)).imp
      (bex (↑₂ k) (univ (univ ((Core.eval (↑₃ none) v1 v0).imp (mem v0 v2)))))))).imp (regAt k)

lemma criterionReal (k : α) (s : α → A) :
    satisfies E (criterionF k) s ↔ (PreOrd E (s k) →
      (∃ w, E w (s k) ∧ Omega.inductiveSet E w) → ShortBound E (s k) → Reg E (s k)) := by
  have r := (ordinalRealize E s k).2.2
  change @Formula.Realize L A (interpret E) α (boundedOrdinal k) s ↔ _ at r
  let _ := interpret E
  simp only [Core.satisfies,criterionF,Formula.realize_imp,Formula.realize_inf,r,Core.bex,
    Core.ball,existClause,univClause,memReal,realEval,mapReal,regAtReal,Option.elim,
    Core.inductiveSet,Core.empty,Core.successor,Formula.realize_not,Formula.realize_iff,
    Formula.realize_sup,eqReal,Omega.inductiveSet,Omega.voidSet,Omega.nextSet,
    PreOrd,ShortBound,and_imp]

def Criterion (E : A → A → Prop) :=
  ∀ k, PreOrd E k → (∃ w, E w k ∧ Omega.inductiveSet E w) → ShortBound E k → Reg E k

lemma criterionSupport : Supported.{u} fun M _ => Criterion (B M) := by
  let f : TupleForm 1 := criterionF 0
  let t : L.Sentence := Formula.iAlls (Fin 1) (f.relabel Sum.inr)
  have rt {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) :
      satisfies E t default ↔ ∀ v, satisfies E f v := by
    let _ := interpret E
    simp only [Core.satisfies,t,Formula.realize_iAlls,Formula.realize_relabel]
    rfl
  apply weaken (sentence t ?_)
  · intro M _ _ h k
    exact (criterionReal (E := B M) 0 ![k]).mp ((rt _).mp h _)
  · intro A _ E z
    exact (rt _).mpr fun v => (criterionReal _ _).mpr (regularCriterion z)

/- Closure properties of the hereditary level in finite fragments -/
def levelRules (E : A → A → Prop) (k a b : A) :=
  Reg E k →
  (InH E k a ↔ small E k a ∧ ∀ x, E x a → InH E k x) ∧
  (small E k a → setIncl E b a → small E k b) ∧
  (E a k → small E k a) ∧
  (small E k a → setIncl E a k → ∃ t, E t k ∧ setIncl E a t)

def inclF (a b : α) := ball a (mem v0 (some b))
omit [Nonempty A] in
lemma inclReal (a b : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (inclF a b) v ↔ setIncl E (v a) (v b) := by
  let _ := interpret E
  simp only [inclF,Core.ball,univClause,Formula.realize_imp,memReal,Option.elim,setIncl]

def rulesF (k a b : α) :=
  (regAt k).imp
    (((memAt a k).iff (smF k a ⊓ ball a (memAt none (some k)))) ⊓
     ((smF k a).imp ((inclF b a).imp (smF k b))) ⊓
     ((mem a k).imp (smF k a)) ⊓
     ((smF k a).imp ((inclF a k).imp (bex k (inclF (some a) none)))))

lemma rulesReal (k a b : α) (s : α → A) :
    satisfies E (rulesF k a b) s ↔ levelRules E (s k) (s a) (s b) := by
  let _ := interpret E
  simp only [Core.satisfies,rulesF,Formula.realize_imp,Formula.realize_inf,Formula.realize_iff,
    regAtReal,memAtReal,smReal,inclReal,Core.ball,Core.bex,univClause,existClause,
    memReal,Option.elim,and_assoc,levelRules,InH]

def Levels (E : A → A → Prop) (k : A) :=
  (∀ a, InH E k a ↔ small E k a ∧ ∀ x, E x a → InH E k x) ∧
  (∀ a b, small E k a → setIncl E b a → small E k b) ∧
  (∀ a, E a k → small E k a) ∧
  (∀ a, small E k a → setIncl E a k → ∃ t, E t k ∧ setIncl E a t)

lemma levelsSupport : Supported.{u} fun M _ => satisfies (B M) choiceAx default →
    ∀ k, Reg (B M) k → Levels (B M) k := by
  apply weaken (supportAll (rulesF (0 : Fin 3) 1 2) ?_)
  · intro M _ _ h ac k r
    have l (a b) := (rulesReal (E := B M) 0 1 2 ![k,a,b]).mp (h ac _) r
    exact ⟨fun a => (l a a).1,fun a b => (l a b).2.1,fun a => (l a a).2.2.1,
      fun a => (l a a).2.2.2⟩
  · intro A _ E z ac v
    apply (rulesReal _ _ _ _).mpr
    intro r
    obtain ⟨w,D⟩ := dataOfReg z ac r
    have real (x) : InH E (v 0) x ↔ HProof.good E (v 0) x := realH D ![x,v 0] 0 1 rfl
    refine ⟨?_,fun sa i => sub D i sa,?_,?_⟩
    · simp only [real]
      exact ⟨fun g => ⟨sizeOfGood D g,fun _ => hereditary D g⟩,fun h => gather D h.1 h.2⟩
    · intro e
      obtain ⟨l,⟨h,_⟩,_⟩ := cardinalExists E z ac (v 1)
      refine ⟨l,h,?_⟩
      rcases (ordinalComparison E z l (v 1) h.1 (ordMember D.hk.1 e)).1 with t|t|t
      · exact D.hk.1.1 _ e _ t
      · exact t.symm ▸ e
      · have i : injectsInto E (v 1) (v 1) := inclusionInjection z fun _ u => u
        exact (h.2.2 _ t (cantorBernstein E z _ _ i i)).elim
    · rintro ⟨i,hi,ik⟩ inc
      exact subsetBound z ac D.hk.1 D.reg inc ik (sizeInjections z hi.2.1).1

omit [Nonempty ↥W] in
lemma downLift (h : Context N M P R o.val G W) {a : ↥M} {x : ↥W}
    (e : (B W) x (lift h a)) : ∃ y, (B M) y a ∧ x = lift h y :=
  ⟨⟨x.val,h.tr _ a.property _ e⟩,e,rfl⟩

lemma regularExtension (h : Context N M P R o.val G W) {k : ↥M}
    (reg : Reg (B M) k) (lv : Levels (B M) k) (cv : Cover h k) (cr : Criterion (B W)) :
    Reg (B W) (lift h k) := by
  obtain ⟨⟨ik,_⟩,_,w,hw,wk⟩ := (regularReal (E := B M) ![k] 0).mp reg
  have up {a : ↥M} (t : transSet (B M) a) : transSet (B W) (lift h a) := by
    intro x hx y hy
    obtain ⟨b,hb,rfl⟩ := downLift h hx
    obtain ⟨c,hc,rfl⟩ := downLift h hy
    exact t b hb c hc
  apply cr
  · refine ⟨up ik.1.1,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := downLift h hx
    exact up (ordMember ik.1 ha).1
  · refine ⟨lift h w,wk,?_,?_⟩
    · obtain ⟨x,hx,e⟩ := hw.1.1
      refine ⟨lift h x,hx,fun y hy => ?_⟩
      obtain ⟨b,hb,_⟩ := downLift h hy
      exact e b hb
    · intro y hy
      obtain ⟨a,ha,rfl⟩ := downLift h hy
      obtain ⟨b,hb,r⟩ := hw.1.2 a ha
      refine ⟨lift h b,hb,fun t => ?_⟩
      constructor
      · intro ht
        obtain ⟨c,hc,rfl⟩ := downLift h ht
        exact ((r c).mp hc).imp (fun u => u) (congrArg (lift h))
      · rintro (ht|rfl)
        · obtain ⟨c,hc,rfl⟩ := downLift h ht
          exact (r c).mpr (.inl hc)
        · exact (r a).mpr (.inr rfl)
  · intro i hi f hf
    obtain ⟨a,ha,rfl⟩ := downLift h hi
    obtain ⟨d,sd,dk,t⟩ := cv a k (lv.2.2.1 _ ha) f hf
    obtain ⟨b,hb,s⟩ := lv.2.2.2 d sd dk
    refine ⟨lift h b,hb,fun x y g => ?_⟩
    obtain ⟨c,hc,rfl⟩ := downLift h (t x y g)
    exact s c hc

open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

def Enumerate (E : A → A → Prop) (k : A) :=
  ∀ a, small E k a → ∃ i, E i k ∧ ∃ f, graphOn E f i ∧ isRange E f a

def listF (k a : α) := (regAt k).imp ((smF k a).imp (bex k
  (exist (Core.functionGraph v0 v1 ⊓ univ
    ((mem v0 (↑₃ a)).iff (exist (Core.eval v2 v0 v1)))))))

lemma listReal (k a : α) (s : α → A) :
    satisfies E (listF k a) s ↔ (Reg E (s k) → small E (s k) (s a) →
      ∃ i, E i (s k) ∧ ∃ f, graphOn E f i ∧ isRange E f (s a)) := by
  let _ := interpret E
  simp only [Core.satisfies,listF,Formula.realize_imp,Formula.realize_inf,Formula.realize_iff,
    regAtReal,smReal,Core.bex,univClause,existClause,memReal,realGraph,realEval,Option.elim,isRange]

lemma enumSupport : Supported.{u} fun M _ => satisfies (B M) choiceAx default →
    ∀ k, Reg (B M) k → Enumerate (B M) k := by
  apply weaken (supportAll (listF (0 : Fin 2) 1) ?_)
  · intro M _ _ h ac k r a
    exact (listReal (E := B M) 0 1 ![k,a]).mp (h ac _) r
  · intro A _ E z _ v
    apply (listReal _ _ _).mpr
    rintro _ ⟨i,⟨_,⟨f,hf,r,j⟩,_⟩,ik⟩
    obtain ⟨g,hg,e⟩ := Hartogs.inverse z r j
    exact ⟨i,ik,g,hg,fun x => (hf.1.1 x).trans (exists_congr fun y => (e y x).symm)⟩

def auxiliaryF (k a b z : α) :=
  (regAt k).imp
    (((memAt a k ⊓ memAt b k ⊓ Core.pair a b z).imp (memAt z k)) ⊓
     exist (univ ((mem v0 v1).iff
       (app nameCode Fin.elim0 (↑₂ a) v0 ⊓ memAt v0 (↑₂ k)))))

def PairClosed (E : A → A → Prop) (k : A) :=
  ∀ a b z, InH E k a → InH E k b → kuratowski E a b z → InH E k z

lemma auxReal (k a b z : α) (s : α → A) :
    satisfies E (auxiliaryF k a b z) s ↔ (Reg E (s k) →
      (InH E (s k) (s a) → InH E (s k) (s b) → kuratowski E (s a) (s b) (s z) →
        InH E (s k) (s z)) ∧ ∃ d, ∀ x, E x d ↔ smallName E (s a) (s k) x) := by
  let _ := interpret E
  simp only [Core.satisfies,auxiliaryF,Formula.realize_imp,Formula.realize_inf,Formula.realize_iff,
    regAtReal,memAtReal,pairReal,univClause,existClause,memReal,nameAt,Option.elim,smallName,and_imp]

lemma auxSupport : Supported.{u} fun M _ => satisfies (B M) choiceAx default →
    ∀ k, Reg (B M) k → PairClosed (B M) k ∧
      ∀ P, ∃ b, ∀ x, (B M) x b ↔ smallName (B M) P k x := by
  apply weaken (supportAll (auxiliaryF (0 : Fin 4) 1 2 3) ?_)
  · intro M _ _ h ac k r
    have t (a b z) := (auxReal (E := B M) 0 1 2 3 ![k,a,b,z]).mp (h ac _) r
    exact ⟨fun a b z => (t a b z).1,fun a => (t a a a).2⟩
  · intro A _ E z ac v
    apply (auxReal _ _ _ _ _).mpr
    intro r
    obtain ⟨w,D⟩ := dataOfReg z ac r
    refine ⟨?_,smallNameSet D _⟩
    obtain ⟨h,Lh⟩ := level D
    have e (x) : InH E (v 0) x ↔ E x h := (realH D ![x,v 0] 0 1 rfl).trans (Lh x).symm
    simp only [e]
    rintro ha hb ⟨s,hs,t,ht,u⟩
    exact pairIn D Lh (pairIn D Lh ha ha hs) (pairIn D Lh ha hb ht) u

abbrev Count (E : A → A → Prop) := ∀ k a b f, CountRule E k a b f
omit [Nonempty ↥W] in
lemma liftGraph (h : Context N M P R o.val G W) {a i f : ↥M}
    (hf : graphOn (B M) f i) (ra : isRange (B M) f a) :
    graphOn (B W) (lift h f) (lift h i) ∧ isRange (B W) (lift h f) (lift h a) := by
  refine ⟨(ExternalGround.groundFunction W h.tw _ _).mpr
    ((ExternalGround.groundFunction M h.tr _ _).mp hf),fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := downLift h hx
    obtain ⟨j,hj⟩ := (ra y).mp hy
    exact ⟨lift h j,(ExternalGround.groundValue W h.tw _ _ _).mpr
      ((ExternalGround.groundValue M h.tr _ _ _).mp hj)⟩
  · rintro ⟨j,hj⟩
    obtain ⟨_,_,v⟩ := graphDown h.tr (x := f) (s := j.val) (p := x.val)
      (graphUp h.tw (x := lift h f) (s := j) (p := x) hj)
    exact (ra _).mpr ⟨_,v⟩

lemma liftSmall (h : Context N M P R o.val G W) {k a : ↥M}
    (en : Enumerate (B M) k) (r : Reg (B W) (lift h k)) (lv : Levels (B W) (lift h k))
    (ct : Count (B W)) (sa : small (B M) k a) : small (B W) (lift h k) (lift h a) := by
  obtain ⟨i,ik,f,hf,ra⟩ := en a sa
  obtain ⟨g,t⟩ := liftGraph h hf ra
  have dom x y (e : graphValue (B W) (lift h f) x y) := (g.1.1 x).mpr ⟨y,e⟩
  obtain ⟨b,hb,sb⟩ := (ct _ (lift h i) (lift h i) (lift h f) r).2
    (lv.2.2.1 _ ik) dom (fun x y z u v => (g.1.2 _ (dom x y u)).unique u v)
  rwa [extInner h.tw _ _ (fun y => (t y).trans (hb y).symm)]

lemma coverSmall (h : Context N M P R o.val G W) {k a : ↥M}
    (en : Enumerate (B W) (lift h k)) (lv : Levels (B M) k) (cv : Cover h k)
    {b : ↥W} (sb : small (B W) (lift h k) b) (ba : setIncl (B W) b (lift h a)) :
    ∃ d, small (B M) k d ∧ setIncl (B M) d a ∧ setIncl (B W) b (lift h d) := by
  obtain ⟨i,ik,f,hf,ra⟩ := en b sb
  obtain ⟨j,hj,rfl⟩ := downLift h ik
  have map : satisfies (B W) mapping ![f,lift h j,lift h a] := by
    apply (graphFormulas (B W) ![f,lift h j,lift h a] 1 2 0).2.2.2.2.2.2.2.2.mpr
    refine ⟨hf,?_⟩
    intro z hz
    obtain ⟨x,hx,y,e⟩ := hf.2 z hz
    exact ⟨x,hx,y,ba _ ((ra y).mpr ⟨x,z,hz,e⟩),e⟩
  obtain ⟨d,sd,da,t⟩ := cv j a (lv.2.2.1 _ hj) f map
  refine ⟨d,sd,da,fun y hy => ?_⟩
  obtain ⟨x,e⟩ := (ra y).mp hy
  exact t x y e

open Preservation

/- Bounding the evaluation of a small name by its constituent pairs -/
lemma partialImage {f a : ↥W} {F : ↥W → ↥W → Prop} (tw : transSet Vmem W)
    (cl : Closed W) (e : Entries W f F) {k : ↥W} (r : Reg (B W) k) (ct : Count (B W))
    (sa : small (B W) k a) (dom : ∀ i y, F i y → (B W) i a)
    (uniq : ∀ i x y, F i x → F i y → x = y) :
    ∃ d, small (B W) k d ∧ ∀ y, (B W) y d ↔ ∃ i, F i y := by
  have eq (i y) : graphValue (B W) f i y ↔ F i y := by
    constructor
    · rintro ⟨z,hz,p⟩
      obtain ⟨j,x,q,l⟩ := (e z).mp hz
      obtain ⟨rfl,rfl⟩ := pairUnique tw p q
      exact l
    · intro l
      obtain ⟨z,hz⟩ := cl.pairEx i y
      exact ⟨z,(e z).mpr ⟨i,y,hz,l⟩,hz⟩
  obtain ⟨d,hd,s⟩ := (ct k a a f r).2 sa (fun i y h => dom i y ((eq i y).mp h))
    (fun i x y u v => uniq i x y ((eq i x).mp u) ((eq i y).mp v))
  exact ⟨d,s,fun y => (hd y).trans (exists_congr fun i => eq i y)⟩

def subEvalF (D : Names.Codes) (a y g z t : α) : Form α :=
  mem z a ⊓ mem t y ⊓ exist (exist (Core.pair v1 v0 (↑₂ z) ⊓ useOne D.valF (↑₂ g) v1 (↑₂ t)))

def subEvalCode (D : Names.Codes) : ClassRec.Rel 3 :=
  subEvalF D (↑₂ 0) (↑₂ 1) (↑₂ 2) v1 v0

variable {D : Names.Codes} {k : ↥M}
def Evaluates (N D : Names.Codes) (G W : ZFSet.{u}) [Nonempty ↥W] :=
  ∃ g : ↥W, ∀ x y : ↥W, val (B W) D g x y ↔ val Vmem N G x.val y.val

lemma evalSmall (h : Context N M P R o.val G W)
    (cl : Closed W) (ct : Count (B W)) (lv : Levels (B W) (lift h k))
    (reg : Reg (B W) (lift h k)) (ev : Evaluates N D G W) (build : CanBuild W (subEvalCode D))
    {x : ↥M} {y : ↥W} (sx : small (B W) (lift h k) (lift h x)) (v : Ev N G x y) :
    small (B W) (lift h k) y := by
  obtain ⟨g,vg⟩ := ev
  let F (z t : ↥W) := (B W) z (lift h x) ∧ (B W) t y ∧
    ∃ s p, kuratowski (B W) s p z ∧ val (B W) D g s t
  obtain ⟨f,hf⟩ := build ![lift h x,y,g] F (by
    intro z t
    let _ := interpret (B W)
    simp only [subEvalCode,subEvalF,Core.satisfies,Formula.realize_inf,memReal,existClause,
      pairReal,oneReal,Option.elim,val,F,and_assoc]
    rfl) (lift h x) y (fun _ _ l => ⟨l.1,l.2.1⟩)
  have uniq : ∀ i a b, F i a → F i b → a = b := by
    rintro i a b ⟨_,_,s,p,kp,va⟩ ⟨_,_,t,q,kq,vb⟩
    obtain ⟨rfl,rfl⟩ := pairUnique h.tw kp kq
    exact Subtype.ext (((h.law.2.2.2.2.1 G).1 s.val).unique ((vg _ _).mp va) ((vg _ _).mp vb))
  obtain ⟨d,sd,hd⟩ := partialImage h.tw cl hf reg ct sx (fun _ _ l => l.1) uniq
  refine lv.2.1 d y sd (fun t ht => (hd t).mpr ?_)
  obtain ⟨s,p,⟨z,hz,kp⟩,_,vt⟩ := (h.members v t).mp ht
  exact ⟨lift h z,hz,ht,lift h s,lift h p,(ExternalGround.groundPair W h.tw _ _ _).mpr
    ((ExternalGround.groundPair M h.tr _ _ _).mp kp),(vg _ _).mpr vt⟩

def NameAgreement (N : Names.Codes) (M : ZFSet.{u}) :=
  ∀ P x : ↥M, isName (B M) P x ↔ Nm N P x

lemma forward (h : Context N M P R o.val G W)
    (cl : Closed W) (ct : Count (B W)) (lv : Levels (B W) (lift h k))
    (reg : Reg (B W) (lift h k)) (ev : Evaluates N D G W) (build : CanBuild W (subEvalCode D))
    (lm : Levels (B M) k) (en : Enumerate (B M) k) (na : NameAgreement N M) (y : ↥W) :
    ∀ x, smallName (B M) P k x → Ev N G x y → InH (B W) (lift h k) y := by
  have wf : WellFounded (B W) := InvImage.wf (fun z : ↥W => z.val) ZFSet.mem_wf
  induction y using wf.induction with
  | h y ih =>
    intro x nx v
    have sx := liftSmall h en reg lv ct (((lm.1 x).mp nx.2).1)
    refine (lv.1 y).mpr ⟨evalSmall h cl ct lv reg ev build sx v,?_⟩
    intro t ht
    obtain ⟨s,p,e,_,vt⟩ := (h.members v t).mp ht
    have ns := (h.child ((na _ _).mp nx.1) e).1
    refine ih t ht s ⟨(na _ _).mpr ns,?_⟩ vt
    obtain ⟨z,hz,i,hi,j,_,l⟩ := e
    have az := ((lm.1 x).mp nx.2).2 z hz
    have ai := ((lm.1 z).mp az).2 i ((l i).mpr (.inl rfl))
    exact ((lm.1 i).mp ai).2 s ((hi s).mpr (.inl rfl))

/- Selecting ground names using the least index in a ground enumeration -/
def candidateF (D : Names.Codes) (b f g t j s : α) : Form α :=
  Core.eval f j s ⊓ mem s b ⊓ useOne D.valF g s t

def leastF (D : Names.Codes) (b f g y t s : α) : Form α :=
  mem t y ⊓ exist (candidateF D (some b) (some f) (some g) (some t) v0 (some s) ⊓
    ball v0 (exist (candidateF D (↑₃ b) (↑₃ f) (↑₃ g) (↑₃ t) v1 v0)).not)

def leastCode (D : Names.Codes) : ClassRec.Rel 4 :=
  leastF D (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) v1 v0

lemma selectSmall (h : Context N M P R o.val G W) (cl : Closed W) (ct : Count (B W))
    (reg : Reg (B W) (lift h k)) (ev : Evaluates N D G W) (build : CanBuild W (leastCode D))
    (ls : Lists (B M)) (ac : satisfies (B M) choiceAx default)
    {y : ↥W} (sy : small (B W) (lift h k) y) {b : ↥M}
    (all : ∀ t, (B W) t y → ∃ x, (B M) x b ∧ Ev N G x t) :
    ∃ d, small (B W) (lift h k) d ∧ setIncl (B W) d (lift h b) ∧
      ∀ t, (B W) t y → ∃ x, (B W) (lift h x) d ∧ Ev N G x t := by
  obtain ⟨g,vg⟩ := ev
  obtain ⟨a,f,oa,hf,sur⟩ := ls ac b
  let F (t j s : ↥W) := graphValue (B W) (lift h f) j s ∧ (B W) s (lift h b) ∧ val (B W) D g s t
  let L (t s : ↥W) := (B W) t y ∧ ∃ j, F t j s ∧ ∀ i, (B W) i j → ¬ ∃ x, F t i x
  obtain ⟨l,hl⟩ := build ![lift h b,lift h f,g,y] L (by
    intro t s
    let _ := interpret (B W)
    simp only [leastCode,leastF,candidateF,Core.satisfies,Formula.realize_inf,memReal,
      Core.ball,existClause,univClause,Formula.realize_imp,Formula.realize_not,realEval,
      oneReal,Option.elim,val,L,F,and_assoc]
    rfl) y (lift h b) (by rintro t s ⟨ht,j,hs,_⟩; exact ⟨ht,hs.2.1⟩)
  have uniq : ∀ t s x, L t s → L t x → s = x := by
    rintro t s x ⟨_,i,hi,mi⟩ ⟨_,j,hj,mj⟩
    rcases compareIndices h.tr h.tw (f := lift h f) rfl oa hf hi.1 hj.1 with e|e|e
    · exact e.2
    · exact (mj i e ⟨s,hi⟩).elim
    · exact (mi j e ⟨x,hj⟩).elim
  obtain ⟨d,sd,hd⟩ := partialImage h.tw cl hl reg ct sy (fun _ _ l => l.1) uniq
  refine ⟨d,sd,?_,?_⟩
  · intro s hs
    obtain ⟨t,_,j,l,_⟩ := (hd s).mp hs
    exact l.2.1
  intro t ht
  let S : Set ↥W := {j | ∃ x, F t j x}
  have ne : S.Nonempty := by
    obtain ⟨x,hx,vx⟩ := all t ht
    obtain ⟨i,hi⟩ := sur x hx
    exact ⟨lift h i,lift h x,(ExternalGround.groundValue W h.tw _ _ _).mpr
      ((ExternalGround.groundValue M h.tr _ _ _).mp hi),hx,(vg _ _).mpr vx⟩
  have wf : WellFounded (B W) := InvImage.wf (fun z : ↥W => z.val) ZFSet.mem_wf
  obtain ⟨j,⟨s,l⟩,m⟩ := wf.has_min S ne
  obtain ⟨x,_,rfl⟩ := downLift h l.2.1
  exact ⟨x,(hd _).mpr ⟨t,ht,j,l,fun i ij hi => m i hi ij⟩,(vg _ _).mp l.2.2⟩

/- Restrict the pairs to those conditions forcing membership. -/
def restrictCode (f : Form (Params (Option (Fin 1)))) : ClassRec.Rel 4 :=
  mem v1 (↑₂ 0) ⊓ mem v0 (↑₂ 1) ⊓
    f.relabel (fun i => i.elim v0 fun j => j.elim (↑₂ 1) fun k =>
      k.elim (↑₂ 2) fun r => r.elim v1 fun _ => ↑₂ 3)

lemma restrictName (h : Context N M P R o.val G W) (ct : Count (B M))
    (reg : Reg (B M) k) (lm : Levels (B M) k) (pc : PairClosed (B M) k)
    (sp : InH (B M) k P) (na : NameAgreement N M)
    {f} (fc : forcingConclusion C N memberTest f M) (build : CanBuild M (restrictCode f))
    {d : ↥M} (sd : small (B M) k d) (valid : ∀ x, (B M) x d → smallName (B M) P k x)
    {y : ↥W} (all : ∀ t, (B W) t y → ∃ x, (B M) x d ∧ Ev N G x t) :
    ∃ x, smallName (B M) P k x ∧ Ev N G x y := by
  obtain ⟨u,nu,vu⟩ := h.liftName y
  let v (s : ↥M) := fun i : Option (Fin 1) => i.elim s (fun _ => u)
  let F (s q : ↥M) := (B M) s d ∧ (B M) q P ∧
    forces (B M) C P R Set.univ (v s) (parse memberTest) Fin.elim0 q
  have nv (s) (hs : (B M) s d) : ∀ i, Nm N P (v s i) := by
    rintro (_|i)
    · exact (na _ _).mp (valid s hs).1
    · exact nu
  obtain ⟨b,hb⟩ := build ![d,P,R,u] F (by
    intro s q
    let _ := interpret (B M)
    simp only [restrictCode,Core.satisfies,Formula.realize_inf,memReal,Formula.realize_relabel,
      Option.elim,F,and_assoc]
    refine and_congr_right fun hs => and_congr_right fun _ => ?_
    refine Iff.trans ?_ ((fc P R o.val h.pos (v s) (nv s hs)).1 q)
    unfold Core.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|(_|(_|i))) <;> rfl) d P (fun _ _ l => ⟨l.1,l.2.1⟩)
  obtain ⟨nb,w,vw,hw⟩ := h.readEntries hb (fun s q l => ⟨(na _ _).mp (valid s l.1).1,l.2.1⟩)
  have test (s : ↥M) (hs : (B M) s d) (t : ↥W) (vt : Ev N G s t) :
      (B W) t y ↔ ∃ q : ↥M, q.val ∈ G ∧
        forces (B M) C P R Set.univ (v s) (parse memberTest) Fin.elim0 q :=
    h.truth fc (v s) (fun i => i.elim t (fun _ => y)) (nv s hs) (by
      rintro (_|i)
      · exact vt
      · exact vu)
  have e : w = y := by
    apply extInner h.tw
    intro t
    refine (hw t).trans ⟨?_,?_⟩
    · rintro ⟨s,q,⟨hs,_,fq⟩,qg,vt⟩
      exact (test s hs t vt).mpr ⟨q,qg,fq⟩
    · intro ht
      obtain ⟨s,hs,vt⟩ := all t ht
      obtain ⟨q,qg,fq⟩ := (test s hs t vt).mp ht
      exact ⟨s,q,⟨hs,h.gen.1.1 _ qg,fq⟩,qg,vt⟩
  subst w
  refine ⟨b,⟨(na _ _).mpr nb,(lm.1 b).mpr ⟨?_,?_⟩⟩,vw⟩
  · obtain ⟨a,ha,sa⟩ := (ct k d P b reg).1 sd (((lm.1 P).mp sp).1)
    apply lm.2.1 a b sa
    intro z hz
    obtain ⟨s,q,kp,hs,hq,_⟩ := (hb z).mp hz
    exact (ha z).mpr ⟨s,hs,q,hq,kp⟩
  · intro z hz
    obtain ⟨s,q,kp,hs,hq,_⟩ := (hb z).mp hz
    exact pc s q z (valid s hs).2 (((lm.1 P).mp sp).2 _ hq) kp

lemma backward (h : Context N M P R o.val G W) (cl : Closed W) (ct : Count (B W))
    (reg : Reg (B W) (lift h k)) (ev : Evaluates N D G W) (build : CanBuild W (leastCode D))
    (ls : Lists (B M)) (ac : satisfies (B M) choiceAx default)
    (cm : Count (B M)) (rm : Reg (B M) k) (lm : Levels (B M) k) (pc : PairClosed (B M) k)
    (sp : InH (B M) k P) (na : NameAgreement N M)
    {f} (fc : forcingConclusion C N memberTest f M) (cut : CanBuild M (restrictCode f))
    (lv : Levels (B W) (lift h k)) (en : Enumerate (B W) (lift h k)) (cv : Cover h k)
    {b : ↥M} (hb : ∀ x, (B M) x b ↔ smallName (B M) P k x)
    (y : ↥W) : InH (B W) (lift h k) y → ∃ x, smallName (B M) P k x ∧ Ev N G x y := by
  have wf : WellFounded (B W) := InvImage.wf (fun z : ↥W => z.val) ZFSet.mem_wf
  induction y using wf.induction with
  | h y ih =>
    intro hy
    obtain ⟨sy,my⟩ := (lv.1 y).mp hy
    obtain ⟨a,sa,ab,coverY⟩ := selectSmall h cl ct reg ev build ls ac sy (b := b) (by
      intro t ht
      obtain ⟨x,hx,v⟩ := ih t ht (my t ht)
      exact ⟨x,(hb x).mpr hx,v⟩)
    obtain ⟨d,sd,db,ad⟩ := coverSmall h en lm cv sa ab
    apply restrictName h cm rm lm pc sp na fc cut sd (fun x hx => (hb x).mp (db x hx))
    intro t ht
    obtain ⟨x,hx,v⟩ := coverY t ht
    exact ⟨x,ad _ hx,v⟩

/- Combining the ground and extension fragments -/
structure ExtensionData (N D : Names.Codes) (G W : ZFSet.{u}) [Nonempty ↥W] : Prop where
  closed : Closed W
  criterion : Criterion (B W)
  count : Count (B W)
  levels : ∀ k, Reg (B W) k → Levels (B W) k
  enum : ∀ k, Reg (B W) k → Enumerate (B W) k
  evals : Evaluates N D G W
  forwardBuild : CanBuild W (subEvalCode D)
  reverseBuild : CanBuild W (leastCode D)

lemma extensionDataSupport (law : laws (M := ZFSet.{u}) Vmem N)
    (ex : Supported.{u} fun M _ => extensionFacts N M) :
    ∃ D, Supported.{u} fun M _ => satisfies (B M) choiceAx default →
      ∀ (P R o : ↥M) (G W : ZFSet.{u}) [Nonempty ↥W],
        Context N M P R o.val G W → ExtensionData N D G W := by
  obtain ⟨D,s,k⟩ := names.{u+1}
  have sup : Supported.{u} (ax s) := by
    apply sentence
    intro A _ E z
    exact (k E).1.mpr ⟨((k E).2 z).1,fun x y => (pairExists E z x y).exists⟩
  have pres := finitePreserves law ex ∅ (by simp)
  have ext := liftSupport law (FormulaTruth.join sup (FormulaTruth.join closedSupport
    (FormulaTruth.join criterionSupport (FormulaTruth.join countSupport
      (FormulaTruth.join levelsSupport (FormulaTruth.join enumSupport
        (FormulaTruth.join (buildSupport (subEvalCode D)) (buildSupport (leastCode D)))))))))
  refine ⟨D,weaken (FormulaTruth.join pres ext) ?_⟩
  rintro M _ _ ⟨p,e⟩ ac P R o G W _ h
  have aw := (p.2 P R o.val G h.pos h.gen W h.ext).2 ac
  obtain ⟨U,hu,_,_,gu,_⟩ := p.1 _ _ o.val G P.property R.property h.pos h.gen.1
  obtain rfl : U = W := ZFSet.ext fun y => (hu y).trans (h.ext y).symm
  obtain ⟨hs,cl,cr,ct,lv,en,b1,b2⟩ := e P R o.val G h.pos h.gen U h.ext
  refine ⟨cl,cr,ct aw,lv aw,en aw,⟨⟨G,gu⟩,?_⟩,b1,b2⟩
  obtain ⟨l,_,ab⟩ := (k Vmem).2 ambient.{u}
  intro x y
  exact ((ab U h.tw hs).2.2.2.1 ⟨G,gu⟩ x y).trans
    ⟨changeVal l law G _ _,changeVal law l G _ _⟩

theorem localResult (r : result (A := ZFSet.{u}) Vmem C N)
    (b : BaseLaws.{u} C N) (d : Definitions.{u} C N) : localSemantics.{u} N := by
  obtain ⟨f,fc⟩ := d memberTest
  obtain ⟨t,tc⟩ := d mapping
  obtain ⟨v,vc⟩ := d valueAt
  obtain ⟨D,ext⟩ := extensionDataSupport r.1 (weaken fc (fun _ _ _ h => h.1))
  have base := FormulaTruth.join b (FormulaTruth.join countSupport (FormulaTruth.join
    levelsSupport (FormulaTruth.join auxSupport (FormulaTruth.join enumSupport listsSupport))))
  have tests := FormulaTruth.join fc (FormulaTruth.join tc (FormulaTruth.join vc
    (FormulaTruth.join (selectSupport C N) (buildSupport (restrictCode f)))))
  apply weaken (FormulaTruth.join base (FormulaTruth.join tests ext))
  rintro M _ _ ⟨⟨⟨m,ab⟩,cm,lm,aux,en,ls⟩,⟨⟨_,fm⟩,⟨_,ft⟩,⟨_,fv⟩,sel,cut⟩,ex⟩ _ ac
  intro P R o k G W _ h reg sp l el
  obtain rfl : l = lift h k := Subtype.ext el
  have Lm := lm ac k reg
  obtain ⟨pc,sets⟩ := aux ac k reg
  obtain ⟨a,ha⟩ := sets P
  have na : NameAgreement N M := fun P x => (m.1.1 P x).symm.trans (ab.1 P x)
  have X := ex ac P R o G W h
  have cv := cover h (cm ac) m ab sel ft fv reg (((Lm.1 P).mp sp).1)
  have rwk := regularExtension h reg Lm cv X.criterion
  have Lw := X.levels _ rwk
  refine ⟨rwk,fun y => ⟨?_,?_⟩⟩
  · exact backward h X.closed X.count rwk X.evals X.reverseBuild ls ac (cm ac) reg Lm pc
      sp na fm cut Lw (X.enum _ rwk) cv ha y
  · rintro ⟨x,hx,vx⟩
    exact forward h X.closed X.count Lw rwk X.evals X.forwardBuild Lm (en ac _ reg) na y x hx vx

end SmallNamesProof

theorem smallNames : smallNames_type.{u} :=
  SmallNamesProof.assemble fun _ _ => SmallNamesProof.localResult

end JointFoundations.FND02

namespace JointFoundations.FND02.SmallNamesProof
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private eqReal memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₃" x:max => some (some (some x))
open Core Core.Forcing Core.ForcingSyntax Core.Names
open private Enumeration.wellIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
open private AtomicProof.regularity from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {P R S o : A}

/-- Break ties inside each equivalence class by a ground linear order with o last.
A stronger condition for R can always be adjusted within its class for S. -/
structure Refinement (E : A → A → Prop) (P R S : A) : Prop where
  pre : isPreorder E P R
  ord : isPreorder E P S
  sub : ∀ {x y}, stronger E S x y → stronger E R x y
  adjust : ∀ {x y}, E x P → E y P → stronger E R x y →
    ∃ t, E t P ∧ stronger E R x t ∧ stronger E S t x ∧ stronger E S t y

def tie (E : A → A → Prop) (R L o x y : A) :=
  stronger E R x y ∧ (¬ stronger E R y x ∨ x = y ∨ y = o ∨ (x ≠ o ∧ graphValue E L x y))

lemma refineOrder (z : modelsZF E) (ac : satisfies E choiceAx default)
    (h : isPreorder E P R) (top : greatest E P R o) :
    ∃ S, isForcing E P S o ∧ Refinement E P R S := by
  classical
  obtain ⟨L,_,_,irr,tot,tran⟩ := Enumeration.wellIff.mp (choiceWellOrdering E z ac) P
  obtain ⟨D,prod,_⟩ := existsProduct E z P P
  let F := fun a => ∃ x y, kuratowski E x y a ∧ tie E R L o x y
  let f : Form (Option (Fin 3)) := exist (exist (Core.pair v1 v0 v2 ⊓
    (Core.eval (↑₃ 0) v1 v0 ⊓ ((Core.eval (↑₃ 0) v0 v1).not ⊔ Core.eq v1 v0 ⊔
      Core.eq v0 (↑₃ 2) ⊔ ((Core.eq v1 (↑₃ 2)).not ⊓ Core.eval (↑₃ 1) v1 v0)))))
  obtain ⟨S,hs⟩ := cut z D F f ![R,L,o] (by
    intro a
    let _ := interpret E
    simp only [Core.satisfies,f,existClause,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_not,pairReal,realEval,eqReal,Option.elim,F,tie,stronger,or_assoc]
    rfl)
  have iff (x y : A) : stronger E S x y ↔ tie E R L o x y := by
    constructor
    · rintro ⟨a,ha,pa⟩
      obtain ⟨_,b,c,pb,t⟩ := (hs a).mp ha
      obtain ⟨rfl,rfl⟩ := (pairEquality E z _ _ _ _ _ _ pa pb).mp rfl
      exact t
    · intro t
      obtain ⟨a,ha,pa⟩ := t.1
      exact ⟨a,(hs a).mpr ⟨(prod a).mpr (h.2.1 a ha),x,y,pa,t⟩,pa⟩
  have refl (x) (hx : E x P) := (iff x x).mpr ⟨h.2.2.1 x hx,.inr (.inl rfl)⟩
  have tr := h.2.2.2
  have ord : isPreorder E P S := by
    refine ⟨h.1,fun a ha => (prod a).mp ((hs a).mp ha).1,refl,?_⟩
    intro x y w hx hy hw a b
    obtain ⟨u,i⟩ := (iff x y).mp a
    obtain ⟨v,j⟩ := (iff y w).mp b
    apply (iff x w).mpr
    refine ⟨tr _ _ _ hx hy hw u v,?_⟩
    by_cases c : stronger E R w x
    · have d := i.resolve_left (not_not.mpr (tr _ _ _ hy hw hx v c))
      have e := j.resolve_left (not_not.mpr (tr _ _ _ hw hx hy c u))
      right
      have t := tran _ hx _ hy _ hw
      grind
    exact .inl c
  have anti : isPoset E P S := by
    refine ⟨ord,?_⟩
    intro x y hx hy a b
    obtain ⟨u,i⟩ := (iff x y).mp a
    obtain ⟨v,j⟩ := (iff y x).mp b
    have t := tran _ hx _ hy _ hx
    have n := irr _ hx
    grind
  refine ⟨S,⟨anti,top.1,fun x hx => (iff x o).mpr
    ⟨top.2 x hx,.inr (.inr (.inl rfl))⟩⟩,h,ord,fun {x y} a => ((iff x y).mp a).1,?_⟩
  intro x y hx hy a
  by_cases b : stronger E S x y
  · exact ⟨x,hx,h.2.2.1 _ hx,refl _ hx,b⟩
  rw [iff] at b
  refine ⟨y,hy,a,(iff y x).mpr ?_,refl _ hy⟩
  have t := tot _ hx _ hy
  unfold tie at *
  grind

namespace Refinement
variable (d : Refinement E P R S)
include d

omit [Nonempty A] in
lemma joint {x y b : A} (hx : E x P) (hy : E y P) (hb : E b P)
    (a : stronger E R x y) (c : stronger E R x b) :
    ∃ t, E t P ∧ stronger E R x t ∧ stronger E S t x ∧ stronger E S t y ∧ stronger E S t b := by
  obtain ⟨u,hu,xu,ux,uy⟩ := d.adjust hx hy a
  obtain ⟨t,ht,ut,tu,tb⟩ := d.adjust hu hb (d.pre.2.2.2 _ _ _ hu hx hb (d.sub ux) c)
  exact ⟨t,ht,d.pre.2.2.2 _ _ _ hx hu ht xu ut,
    d.ord.2.2.2 _ _ _ ht hu hx tu ux,d.ord.2.2.2 _ _ _ ht hu hy tu uy,tb⟩

lemma generic {G : Set A} (g : genericOver E P R G) : genericOver E P S G := by
  obtain ⟨⟨sub,ne,up,dir⟩,meet⟩ := g
  refine ⟨⟨sub,ne,fun x hx y hy a => up x hx y hy (d.sub a),?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨b,hb,a,c⟩ := dir x hx y hy
    obtain ⟨t,ht,u,_,v,w⟩ := d.joint (sub b hb) (sub x hx) (sub y hy) a c
    exact ⟨t,up b hb t ht u,v,w⟩
  · rintro D ⟨s,h⟩
    apply meet D
    refine ⟨s,fun q hq => ?_⟩
    obtain ⟨r,hr,a⟩ := h q hq
    exact ⟨r,hr,d.sub a⟩

open Atomic
variable {C : Atomic.Codes}

lemma rightMem (z : modelsZF E) {x y : A} (a : stronger E R x y) : E y P := by
  obtain ⟨i,hi,p⟩ := a
  obtain ⟨_,_,b,hb,q⟩ := d.pre.2.1 i hi
  exact ((pairEquality E z _ _ _ _ _ _ q p).mp rfl).2 ▸ hb

lemma memTransfer (z : modelsZF E) (c : clauses E C P R) (s : clauses E C P S)
    {x y p : A} (hp : E p P)
    (ih : ∀ t, subname E t y → ∀ q, E q P →
      (test E C.equal P R x t q ↔ test E C.equal P S x t q)) :
    test E C.member P R x y p ↔ test E C.member P S x y p := by
  have mono := (AtomicProof.regularity z d.pre C c).2.2
  rw [c.1,s.1]
  constructor
  · intro h q hq a
    obtain ⟨r,hr,b,t,u,g,l,e⟩ := h q hq (d.sub a)
    obtain ⟨v,hv,_,vr,vq,vu⟩ := d.joint hr hq (d.rightMem z l) b l
    exact ⟨v,hv,vq,t,u,g,vu,(ih t ⟨u,g⟩ v hv).mp
      ((mono x t).2.1 _ _ hr hv (d.sub vr) e)⟩
  · intro h q hq a
    obtain ⟨v,hv,_,vq,vp⟩ := d.adjust hq hp a
    obtain ⟨r,hr,b,t,u,g,l,e⟩ := h v hv vp
    exact ⟨r,hr,d.sub (d.ord.2.2.2 _ _ _ hr hv hq b vq),t,u,g,d.sub l,
      (ih t ⟨u,g⟩ r hr).mpr e⟩

lemma incTransfer (z : modelsZF E) (c : clauses E C P R) (s : clauses E C P S)
    {x y p : A} (hp : E p P)
    (ih : ∀ t, subname E t x → ∀ b, subname E b y → ∀ q, E q P →
      (test E C.equal P R t b q ↔ test E C.equal P S t b q)) :
    test E C.inclusion P R x y p ↔ test E C.inclusion P S x y p := by
  rw [c.2.1,s.2.1]
  constructor
  · intro h t u g q hq a b
    exact (d.memTransfer z c s hq (ih t ⟨u,g⟩)).mp (h t u g q hq (d.sub a) (d.sub b))
  · intro h t u g q hq a b
    apply (((AtomicProof.regularity z d.pre C c).1 t y).2.2 q hq).mp
    intro r hr l
    have hu := d.rightMem z b
    obtain ⟨v,hv,_,vr,vp,vu⟩ := d.joint hr hp hu (d.pre.2.2.2 _ _ _ hr hq hp l a)
      (d.pre.2.2.2 _ _ _ hr hq hu l b)
    exact ⟨v,hv,d.sub vr,(d.memTransfer z c s hv (ih t ⟨u,g⟩)).mpr (h t u g v hv vp vu)⟩

lemma eqTransfer (z : modelsZF E) (wf : WellFounded E)
    (c : clauses E C P R) (s : clauses E C P S) (x : A) :
    ∀ y p, E p P → (test E C.equal P R x y p ↔ test E C.equal P S x y p) := by
  induction x using wf.transGen.induction with
  | h x ih =>
    intro y p hp
    have step (t : A) (a : subname E t x) : ∀ y p, E p P → (test E C.equal P R t y p ↔ test E C.equal P S t y p) := by
      obtain ⟨u,i,hi,j,hj,b,_,hb⟩ := a
      exact ih t (.tail (.tail (.single ((hj t).mpr (.inl rfl))) ((hb j).mpr (.inl rfl))) hi)
    rw [c.2.2 _ _ _ hp,s.2.2 _ _ _ hp]
    refine and_congr (d.incTransfer z c s hp (fun t a b _ => step t a b))
      (d.incTransfer z c s hp ?_)
    intro b _ t a q hq
    have e := step t a b q hq
    rw [c.2.2 _ _ _ hq,s.2.2 _ _ _ hq] at e ⊢
    exact and_comm.trans (e.trans and_comm)

lemma transfer (z : modelsZF E) (wf : WellFounded E)
    (c : clauses E C P R) (s : clauses E C P S)
    {α : Type} {n : ℕ} (v : α → A) (t : Tree α n) :
    ∀ b p, E p P → (forces E C P R Set.univ v t b p ↔ forces E C P S Set.univ v t b p) := by
  obtain ⟨m,_,e⟩ := AtomicProof.regularity z d.pre C c
  have laws := @forcingLaws _ _ E P R d.pre C m e Set.univ
  induction t with
  | bot => exact fun _ _ _ => Iff.rfl
  | equal i j =>
    intro b p hp
    exact d.eqTransfer z wf c s _ _ p hp
  | member i j =>
    intro b p hp
    rw [forces,forces]
    exact d.memTransfer z c s hp (fun t _ => d.eqTransfer z wf c s _ t)
  | conj t u i j =>
    intro b p hp
    exact and_congr (i b p hp) (j b p hp)
  | neg t ih =>
    intro b p hp
    constructor
    · intro h q hq a g
      exact h q hq (d.sub a) ((ih b q hq).mpr g)
    · intro h q hq a g
      obtain ⟨r,hr,_,rq,rp⟩ := d.adjust hq hp a
      exact h r hr rp ((ih b r hr).mp ((laws v t b).1 _ _ hq hr (d.sub rq) g))
  | ex t ih =>
    intro b p hp
    constructor
    · intro h q hq a
      obtain ⟨r,hr,l,x,hx,ux,g⟩ := h q hq (d.sub a)
      obtain ⟨u,hu,_,ur,uq⟩ := d.adjust hr hq l
      exact ⟨u,hu,uq,x,hx,ux,(ih (Fin.snoc b x) u hu).mp
        ((laws v t (Fin.snoc b x)).1 _ _ hr hu (d.sub ur) g)⟩
    · intro h q hq a
      obtain ⟨u,hu,_,uq,up⟩ := d.adjust hq hp a
      obtain ⟨r,hr,l,x,hx,ux,g⟩ := h u hu up
      exact ⟨r,hr,d.sub (d.ord.2.2.2 _ _ _ hr hu hq l uq),x,hx,ux,
        (ih (Fin.snoc b x) r hr).mpr g⟩

end Refinement

open Specs.JointFoundations.FND02.SmallNames
open Specs.JointFoundations.FND02.Decisions (result)
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private ambientChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
variable {C : Atomic.Codes} {N : Names.Codes}

lemma preorderGround (z : modelsZF E) (ac : satisfies E choiceAx default)
    (wf : WellFounded E) (r : result E C N) (g : ground E C N) :
    groundPre E C N := by
  intro P R o k pos reg sm
  obtain ⟨S,ord,d⟩ := refineOrder z ac pos.1 pos.2
  obtain ⟨c,b,hc,hb,nb,f⟩ := g P S o k ord reg sm
  exact ⟨c,b,hc,hb,nb,fun p hp => (d.transfer z wf (r.2.1 P R) (r.2.1 P S)
    ![c,b] (parse assertion) Fin.elim0 p hp).mpr (f p hp)⟩

lemma preorderActual {M : ZFSet.{u}} [Nonempty ↥M] (tr : transSet Vmem M)
    (z : modelsZF (inner Vmem M)) (ac : satisfies (inner Vmem M) choiceAx default)
    (a : actual N M) : actualPre N M := by
  intro P R o k pos reg sm G gen
  obtain ⟨S,ord,d⟩ := refineOrder z ac pos.1 pos.2
  have sub : G ⊆ P.val := fun {_} h => gen.1.1 _ h
  exact a P S o k ord reg sm G ((ExternalGround.groundGeneric M tr P S G sub).mp
    (d.generic ((ExternalGround.groundGeneric M tr P R G sub).mpr gen)))

end JointFoundations.FND02.SmallNamesProof

namespace JointFoundations.FND02
open SmallNamesProof Specs.JointFoundations.FND02.SmallNames
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private ambientChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets

theorem smallNamesPreorder : smallNamesPreorder_type.{u} := by
  obtain ⟨C,N,r,g,d,h⟩ := smallNames.{u}
  refine ⟨C,N,r,preorderGround ambient ambientChoice ZFSet.mem_wf r g,d,?_⟩
  intro M _ tr _ z ac
  obtain ⟨m,ab,gr,a⟩ := h M tr z ac
  exact ⟨m,ab,preorderGround z ac (InvImage.wf (fun x : ↥M => x.val) ZFSet.mem_wf) m gr,
    preorderActual tr z ac a⟩

end JointFoundations.FND02
