import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperForcedTests
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperCheckNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperLevelRecognition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Proper
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorRegularity
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ProperCheckNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ProperLevelRecognition
open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02.ProperForcedTests
open Core Core.Names Core.Forcing Core.ForcingSyntax Core.Iterations
open Specs.JointFoundations.FND02.ProperLevels
open Specs.JointFoundations.FND02.ProperForcedTests
open HProof SmallNamesProof
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Iterations.Construction.stageF Iterations.Construction.stageReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {C D : Atomic.Codes} {N : Names.Codes} {J : SyntaxPrograms.{w}} {α : Type}

private lemma evalReal (s : α → A) (f x y : α) :
    @Formula.Realize L A (interpret E) α (Core.eval f x y) s ↔ graphValue E (s f) (s x) (s y) :=
  (graphFormulas E s f x y).2.1

local notation "u5" x:max => some (some (some (some (some (x)))))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))

def allTests (f : TupleForm 5) : TupleForm 5 :=
  ball 0 (univ (univ (univ (univ (univ
    ((Iterations.Construction.stageF (u5 (some 3)) (u5 v0) v4 v3 v2).imp
      ((Core.eval (u5 (some 1)) (u5 v0) v1).imp
        ((Core.eval (u5 (some 2)) (u5 v0) v0).imp
          (f.relabel ![v4,v3,v1,v0,u5 (some 4)])))))))))

lemma allTests_real (f : TupleForm 5) (a Q S F k : A) :
    Core.truth E (allTests f) ![a,Q,S,F,k] ↔
      eachFactor E a Q S F (fun P R q s => Core.truth E f ![P,R,q,s,k]) := by
  let _ := interpret E
  unfold Core.truth
  simp only [allTests,Core.ball,univClause,Formula.realize_imp,memReal,
    Iterations.Construction.stageReal,evalReal,Option.elim,Formula.realize_relabel,eachFactor]
  refine forall_congr' fun i => imp_congr_right fun _ => forall_congr' fun P =>
    forall_congr' fun R => forall_congr' fun B => forall_congr' fun q =>
    forall_congr' fun s => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  apply iff_of_eq
  congr 1
  funext j
  fin_cases j <;> rfl

lemma level_spec (z : modelsZF E) (ac : satisfies E choiceAx default)
    {k H : A} (r : Reg E k) (h : satisfies E (hLevel 0 1) ![k,H]) :
    ∃ w, Data E k w ∧ ∀ x, E x H ↔ HProof.good E k x := by
  obtain ⟨w,d⟩ := dataOfReg z ac r
  obtain ⟨Y,l⟩ := level d
  have eq : H = Y := (levelReal d l ![k,H] 0 1 rfl).mp h
  exact ⟨w,d,eq.symm ▸ l⟩

section
variable {θ w₀ Y : A} (d : Data E θ w₀) (l : ∀ x, E x Y ↔ HProof.good E θ x)
include d l

lemma stage_iff (F i P R B : Elem E Y) :
    stage (inner E Y) F i P R B ↔ stage E F.val i.val P.val R.val B.val := by
  constructor
  · rintro ⟨x,y,h,p,q⟩
    exact ⟨_,_,(valueIff d l _ _ _).mp h,(pairIff d l _ _ _).mp p,(pairIff d l _ _ _).mp q⟩
  rintro ⟨x,y,h,p,q⟩
  have hx := (values d l F.property h).2
  have hy := (components d l hx q).1
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,(valueIff d l _ _ _).mpr h,(pairIff d l _ _ _).mpr p,
    (pairIff d l _ _ _).mpr q⟩

lemma factor_iff (a Q S F : Elem E Y) (T : Elem E Y → Elem E Y → Elem E Y → Elem E Y → Prop) :
    eachFactor (inner E Y) a Q S F T ↔
      eachFactor E a.val Q.val S.val F.val (fun P R q s =>
        ∀ hp hr hq hs, T ⟨P,hp⟩ ⟨R,hr⟩ ⟨q,hq⟩ ⟨s,hs⟩) := by
  constructor
  · intro h i hi P R B q s st g e hp hr hq hs
    have hb : E B Y := by
      obtain ⟨x,y,v,_,t⟩ := st
      exact (components d l (values d l F.property v).2 t).2
    exact h ⟨i,HProof.tr d l _ a.property _ hi⟩ hi _ _ ⟨B,hb⟩ _ _
      ((stage_iff d l _ _ _ _ _).mpr st) ((valueIff d l _ _ _).mpr g) ((valueIff d l _ _ _).mpr e)
  intro h i hi P R B q s st g e
  exact h _ hi _ _ _ _ _ ((stage_iff d l _ _ _ _ _).mp st)
    ((valueIff d l _ _ _).mp g) ((valueIff d l _ _ _).mp e) _ _ _ _
end

/-- The auxiliary level can depend on the test cardinal but is common to
all stages whose data are hereditarily small there. -/
def singleStage (E : A → A → Prop) (J : SyntaxPrograms.{w}) (C : Atomic.Codes)
    (N : Names.Codes) (f : TupleForm 5) :=
  ∀ k H, Reg E k → satisfies E (hLevel 0 1) ![k,H] →
    ∃ b, isOrdSet E b ∧ ∀ θ Y, Reg E θ → satisfies E (hLevel 0 1) ![θ,Y] →
      E H Y → ∀ P R q s c : Elem E Y, c.val = k →
        E P.val H → E R.val H → E q.val H → E s.val H →
        isPreorder E P.val R.val → isName E P.val q.val → isName E P.val s.val →
        let T := stageTest E J C N k P.val R.val q.val s.val
        let I := Core.truth (inner E Y) f ![P,R,q,s,c]
        (I → T) ∧ (E b θ → T → I)

open private AtomicProof.regularity from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing

lemma stage_data (z : modelsZF E) (ac : satisfies E choiceAx default)
    (cl : ∀ P R, Atomic.clauses E C P R)
    {U V a Q S T F : A} (it : presentation E C U V a Q S T F)
    {i P R B q s : A} (hi : E i a) (st : stage E F i P R B)
    (g : graphValue E Q i q) (e : graphValue E S i s) :
    isPreorder E P R ∧ isName E P q ∧ isName E P s := by
  obtain ⟨ord,inp,sys,fac,_⟩ := it
  have valid : ∀ X Y, isPreorder E X Y → Core.Mixing.valid E C X Y := by
    intro X Y pre
    obtain ⟨m,_,eq⟩ := AtomicProof.regularity z pre C (cl X Y)
    exact ⟨cl X Y,m,eq⟩
  have res := Iterations.verification _ z ac C valid true a Q S T F ord inp sys fac
  obtain ⟨pre,o,top,_⟩ := res.pre i P R B st
  obtain ⟨t,gt,_⟩ := inp.2.2.1.2 i hi
  have h := fac i P R B q s t st g e gt pre ⟨o,top⟩
  exact ⟨pre,h.carrier,h.order⟩

lemma stage_small {i F P R B k w₀ H : A} (d : Data E k w₀)
    (l : ∀ x, E x H ↔ HProof.good E k x) (hf : E F H) (st : stage E F i P R B) :
    E P H ∧ E R H := by
  obtain ⟨x,y,h,p,q⟩ := st
  exact components d l (components d l (values d l hf h).2 q).1 p

set_option maxHeartbeats 500000 in
private theorem assemble_aux (z : modelsZF E) (ac : satisfies E choiceAx default)
    (cl : ∀ P R, Atomic.clauses E C P R)
    {f : TupleForm 5} (h : singleStage E J C N f) (g₀ : TupleForm 5)
    (real : ∀ {M : Type w} [Nonempty M] (e : M → M → Prop) (a Q S F k : M),
      Core.truth e g₀ ![a,Q,S,F,k] ↔ eachFactor e a Q S F (fun P R q s => Core.truth e f ![P,R,q,s,k])) : recognition E C N J := by
  refine ⟨g₀,?_,?_⟩
  · intro θ Y r hy U V a Q S T F k H it reg lev _ hq hs _ hf sat
    let : Nonempty (Elem E Y) := ⟨k⟩
    obtain ⟨w₁,d,l⟩ := level_spec z ac r hy
    obtain ⟨w₂,u,m⟩ := level_spec z ac reg lev
    obtain ⟨_,_,test⟩ := h _ _ reg lev
    have facts := real (inner E Y) a Q S F k
    rw [facts] at sat
    have fact := (factor_iff d l a Q S F (fun P R q s => Core.truth (inner E Y) f ![P,R,q,s,k])).mp sat
    intro i hi P R B q s st g e
    obtain ⟨pr,nq,ns⟩ := stage_data z ac cl it hi st g e
    obtain ⟨pH,rH⟩ := stage_small u m hf st
    obtain ⟨pY,rY⟩ := stage_small d l F.property st
    have qY := (values d l Q.property g).2
    have sY := (values d l S.property e).2
    exact (test _ _ r hy H.property ⟨P,pY⟩ ⟨R,rY⟩ ⟨q,qY⟩ ⟨s,sY⟩ k rfl
      pH rH (values u m hq g).2 (values u m hs e).2 pr nq ns).1
        (fact _ hi _ _ _ _ _ st g e pY rY qY sY)
  intro U V a Q S T F k it su
  obtain ⟨w₂,u⟩ := dataOfReg z ac su.1
  obtain ⟨H,m⟩ := level u
  obtain ⟨b,ob,test⟩ := h k H su.1 ((levelReal u m ![k,H] 0 1 rfl).mpr rfl)
  refine ⟨b,ob,?_⟩
  intro θ Y lt r hy v₁ v₂ x q s t g c L _ _ ex eq es _ eg ec el
  let : Nonempty (Elem E Y) := ⟨c⟩
  have lh : L.val = H := (levelReal u m ![k,L.val] 0 1 rfl).mp el
  have memH : E H Y := lh ▸ L.property
  obtain ⟨w₁,d,l⟩ := level_spec z ac r hy
  have small (y : A) (hy' : y = a ∨ y = Q ∨ y = S ∨ y = T ∨ y = F) : E y H :=
    (m _).mpr ((realH u ![y,k] 0 1 rfl).mp (su.2.1 y hy'))
  apply (real (inner E Y) x q s g c).mpr
  refine (factor_iff d l x q s g (fun P R j n => Core.truth (inner E Y) f ![P,R,j,n,c])).mpr ?_
  rw [ex,eq,es,eg]
  intro i hi P R B j n st v e hp hr hj hn
  obtain ⟨pr,nq,ns⟩ := stage_data z ac cl it hi st v e
  obtain ⟨pH,rH⟩ := stage_small u m (small F (by simp)) st
  exact (test θ Y r hy memH ⟨P,hp⟩ ⟨R,hr⟩ ⟨j,hj⟩ ⟨n,hn⟩ c ec pH rH
    (values u m (small Q (by simp)) v).2 (values u m (small S (by simp)) e).2 pr nq ns).2 lt
      (su.2.2 i hi P R B j n st v e)

open NameProof SyntaxProof
open private nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))

def bounded (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (φ : TupleForm 3) (P R q s k L₀ : A) :=
  ∀ o, greatest E P R o → ∃ c, check E N o k c ∧ isName E P c ∧
    ∀ p, E p P → forces E C P R {x | E x L₀} ![q,s,c] (parse φ) Fin.elim0 p

def coded (E : A → A → Prop) (D : Atomic.Codes) (g φ : TupleForm 3)
    (P R q s k L₀ : A) :=
  ∀ o, greatest E P R o → ∃ c, satisfies E g ![o,k,c] ∧ isName E P c ∧
    ∀ p, E p P → forces E D P R {x | E x L₀} ![q,s,c] (parse φ) Fin.elim0 p

private def at3 (g : TupleForm 3) (x y z : α) := g.relabel ![x,y,z]

private lemma real3 (g : TupleForm 3) (x y z : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (at3 g x y z) v ↔ satisfies E g ![v x,v y,v z] := by
  let _ := interpret E
  rw [at3,Formula.realize_relabel]
  have e : v ∘ ![x,y,z] = ![v x,v y,v z] := by funext i; fin_cases i <;> rfl
  rw [e]
  rfl

theorem coded_formula (D : Atomic.Codes) (g φ : TupleForm 3)
    (P R q s k L₀ : α) :
    ∃ f : Form α, ∀ {M : Type w} [Nonempty M] (e : M → M → Prop) (v : α → M),
      @Formula.Realize L M (interpret e) α f v ↔
        coded e D g φ (v P) (v R) (v q) (v s) (v k) (v L₀) := by
  obtain ⟨t,h⟩ := forcingFormula.{w} D (parse φ) (u3 P) (u3 R) v0
    (mem v0 (some (u3 L₀))) ![u3 q,u3 s,v1] Fin.elim0
  refine ⟨univ ((mem v0 (some P) ⊓ ball (some P) (Core.eval (u2 R) v0 v1)).imp
    (exist (at3 g v1 (u2 k) v0 ⊓ (app nameCode Fin.elim0 (u2 P) v0 ⊓
      ball (u2 P) t)))),?_⟩
  intro M _ e v
  let _ := interpret e
  simp only [univClause,existClause,Formula.realize_imp,Formula.realize_inf,Core.ball,memReal,
    evalReal,real3,nameAt,Option.elim,coded,greatest,stronger]
  refine forall_congr' fun o => imp_congr_right fun _ => exists_congr fun c =>
    and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun p =>
    imp_congr_right fun _ => ?_
  let a : Option (Option (Option α)) → M :=
    fun i => i.elim p (fun j => j.elim c (fun r => r.elim o v))
  have av : a ∘ ![u3 q,u3 s,v1] = ![v q,v s,c] := by funext i; fin_cases i <;> rfl
  have ht := h e a
  rw [av,Subsingleton.elim (a ∘ (Fin.elim0 : Fin 0 → _)) (Fin.elim0 : Fin 0 → M)] at ht
  exact ht

theorem coded_iff (z : modelsZF E) (ac : satisfies E choiceAx default)
    (m : laws E N) (ag : agreement E C D)
    {θ Y : A} (r : Reg E θ) (hy : satisfies E (hLevel 0 1) ![θ,Y])
    [Nonempty (Elem E Y)] {g : TupleForm 3}
    (cg : ∀ o x : Elem E Y, (∃! c, check E N o.val x.val c ∧ E c Y) ∧
      ∀ c : Elem E Y, satisfies (inner E Y) g ![o,x,c] ↔ check E N o.val x.val c.val)
    (φ : TupleForm 3) (P R q s k L₀ : Elem E Y) (pre : isPreorder E P.val R.val) :
    coded (inner E Y) D g φ P R q s k L₀ ↔
      bounded E C N φ P.val R.val q.val s.val k.val L₀.val := by
  obtain ⟨w₀,d,l⟩ := level_spec z ac r hy
  have tr := HProof.tr d l
  obtain ⟨nm,fa⟩ := ag θ Y r hy
  let liftP (p : A) (hp : E p P.val) : Elem E Y := ⟨p,tr _ P.property _ hp⟩
  have top (o : Elem E Y) : greatest (inner E Y) P R o ↔ greatest E P.val R.val o.val :=
    ⟨fun h => ⟨h.1,fun p hp => (valueIff d l R (liftP p hp) o).mp (h.2 _ hp)⟩,
      fun h => ⟨h.1,fun p hp => (valueIff d l R p o).mpr (h.2 _ hp)⟩⟩
  have test (c p : Elem E Y) (hp : inner E Y p P) :
      forces (inner E Y) D P R {x | inner E Y x L₀} ![q,s,c] (parse φ) Fin.elim0 p ↔
        forces E C P.val R.val {x | E x L₀.val} ![q.val,s.val,c.val] (parse φ) Fin.elim0 p.val := by
    have h := fa P R pre {x | E x L₀.val} (tr _ L₀.property)
      ![q,s,c] (parse φ) Fin.elim0 p hp
    have av : Subtype.val ∘ ![q,s,c] = ![q.val,s.val,c.val] := by funext i; fin_cases i <;> rfl
    rw [av,Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → Elem E Y))
      (Fin.elim0 : Fin 0 → A)] at h
    exact h
  constructor
  · intro h o t
    let a := liftP o t.1
    obtain ⟨c,hc,nc,f⟩ := h a ((top a).mpr t)
    exact ⟨c.val,((cg a k).2 c).mp hc,(nm P c).mp nc,
      fun p hp => (test c (liftP p hp) hp).mp (f _ hp)⟩
  intro h o t
  obtain ⟨c,hc,nc,f⟩ := h _ ((top o).mp t)
  obtain ⟨b,⟨hb,by'⟩,_⟩ := (cg o k).1
  obtain rfl := ((m.2.2.1 o.val).1 k.val).unique hc hb
  let a : Elem E Y := ⟨c,by'⟩
  exact ⟨a,((cg o k).2 a).mpr hc,(nm P a).mpr nc,fun p hp => (test a p hp).mpr (f _ hp)⟩

def localTest (E : A → A → Prop) (D : Atomic.Codes) (levelF : TupleForm 2)
    (g φ : TupleForm 3) (P R q s k : A) :=
  ∃ H r L₀, satisfies E levelF ![k,H] ∧ satisfies E levelF ![r,L₀] ∧
    E H L₀ ∧ E k L₀ ∧ coded E D g φ P R q s k L₀

theorem local_formula (D : Atomic.Codes) (p : TupleForm 2) (g φ : TupleForm 3) :
    ∃ f : TupleForm 5, ∀ {M : Type w} [Nonempty M] (e : M → M → Prop) (P R q s k : M),
      Core.truth e f ![P,R,q,s,k] ↔ localTest e D p g φ P R q s k := by
  obtain ⟨t,h⟩ := coded_formula.{w} D g φ (u3 (0 : Fin 5)) (u3 1) (u3 2) (u3 3) (u3 4) v0
  refine ⟨exist (exist (exist (p.relabel ![u3 4,v2] ⊓
    (p.relabel ![v1,v0] ⊓ (mem v2 v0 ⊓ (mem (u3 4) v0 ⊓ t)))))),?_⟩
  intro M _ e P R q s k
  let _ := interpret e
  unfold Core.truth
  simp only [existClause,Formula.realize_inf,Formula.realize_relabel,memReal,h e,
    Option.elim,localTest]
  refine exists_congr fun H => exists_congr fun r => exists_congr fun L₀ =>
    and_congr ?_ (and_congr ?_ Iff.rfl)
  all_goals
    change _ ↔ @Formula.Realize L M (interpret e) _ p _
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i <;> rfl

/-- Only the two implications on the fixed extension formula remain here.
Completeness requires one auxiliary regular level for all the small parameters. -/
def reduction (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (J : SyntaxPrograms.{w}) (φ : TupleForm 3) :=
  ∀ k H, Reg E k → satisfies E (hLevel 0 1) ![k,H] →
    let params := fun P R q s => E P H ∧ E R H ∧ E q H ∧ E s H ∧
      isPreorder E P R ∧ isName E P q ∧ isName E P s
    (∀ r L₀, Reg E r → satisfies E (hLevel 0 1) ![r,L₀] → E H L₀ → E k L₀ →
      ∀ P R q s, params P R q s → bounded E C N φ P R q s k L₀ → stageTest E J C N k P R q s) ∧
    ∃ r L₀, Reg E r ∧ satisfies E (hLevel 0 1) ![r,L₀] ∧ E H L₀ ∧ E k L₀ ∧
      ∀ P R q s, params P R q s → stageTest E J C N k P R q s → bounded E C N φ P R q s k L₀

open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

lemma above_pair (z : modelsZF E) (ac : satisfies E choiceAx default) (x y : A) :
    ∃ b, isOrdSet E b ∧ ∀ θ Y, E b θ → Reg E θ → satisfies E (hLevel 0 1) ![θ,Y] →
      E x Y ∧ E y Y := by
  obtain ⟨p,hp⟩ := two z x y
  obtain ⟨t,ht,_⟩ := closureExists E z p
  obtain ⟨b,⟨cb,_⟩,_⟩ := cardinalExists E z ac t
  refine ⟨b,cb.1,?_⟩
  intro θ Y lt r hy
  obtain ⟨w₀,d,l⟩ := level_spec z ac r hy
  have inY := (l p).mpr (show HProof.good E θ p from ⟨t,ht,b,cb,lt⟩)
  exact ⟨HProof.tr d l _ inY _ ((hp _).mpr (.inl rfl)),
    HProof.tr d l _ inY _ ((hp _).mpr (.inr rfl))⟩

open Specs.JointFoundations.FND02.ProperCheckNames
open Specs.JointFoundations.FND02.ProperLevelRecognition

theorem of_reduction (checks : checkCode_type.{w}) (levels : levelCode_type.{w})
    (z : modelsZF E) (ac : satisfies E choiceAx default)
    (m : laws E N) (cl : ∀ P R, Atomic.clauses E C P R)
    (ag : agreement E C D) {φ : TupleForm 3} (red : reduction E C N J φ) :
    recognition E C N J := by
  obtain ⟨g,cg⟩ := checks
  obtain ⟨p,lp⟩ := levels
  obtain ⟨f,hf⟩ := local_formula.{w} D p g φ
  refine assemble_aux z ac cl (f := f) ?_ (allTests f) (fun e => allTests_real (E := e) f)
  intro k H reg lev
  obtain ⟨sound,r,L₀,rr,hr,hl,kl,complete⟩ := red k H reg lev
  obtain ⟨b,ob,hb⟩ := above_pair z ac r L₀
  refine ⟨b,ob,?_⟩
  intro θ Y rt hy hY P R q s c ec ph rh qh sh pre nq ns
  let : Nonempty (Elem E Y) := ⟨c⟩
  have code := coded_iff z ac m ag rt hy (cg E z ac N m θ Y rt hy) φ P R q s c
  have lc := lp E z ac θ Y rt hy
  have args := And.intro ph (And.intro rh (And.intro qh (And.intro sh
    (And.intro pre (And.intro nq ns)))))
  constructor
  · intro h
    obtain ⟨H',a,X,hh,ha,hx,cx,hf'⟩ := (hf _ P R q s c).mp h
    obtain ⟨ra,xa⟩ := (lc a X).1.mp ha
    obtain ⟨w₀,d,l⟩ := level_spec z ac reg lev
    have h' := ((lc c H').1.mp hh).2
    rw [ec] at h'
    have eq : H'.val = H := (levelReal d l ![k,H'.val] 0 1 rfl).mp h'
    have bd := (code X pre).mp hf'
    change E H'.val X.val at hx
    change E c.val X.val at cx
    rw [eq] at hx
    rw [ec] at bd cx
    exact sound _ _ ra xa hx cx _ _ _ _ args bd
  intro lt st
  obtain ⟨ry,ly⟩ := hb θ Y lt rt hy
  apply (hf _ P R q s c).mpr
  refine ⟨⟨H,hY⟩,⟨r,ry⟩,⟨L₀,ly⟩,(lc _ _).1.mpr ?_,(lc _ _).1.mpr ⟨rr,hr⟩,
    hl,show E c.val L₀ from ec.symm ▸ kl,(code _ pre).mpr ?_⟩
  · rw [ec]
    exact ⟨reg,lev⟩
  · rw [ec]
    exact complete _ _ _ _ args st

section Preorder
variable {P R S : A}

omit [Nonempty A] in
private lemma negative_iff (d : Refinement E P R S) {F G : A → Prop}
    (mono : ∀ x y, E x P → E y P → stronger E R y x → F x → F y)
    (eqv : ∀ x, E x P → (F x ↔ G x)) (p : A) (hp : E p P) :
    negative E P R F p ↔ negative E P S G p := by
  constructor
  · exact fun n q hq qp f => n q hq (d.sub qp) ((eqv q hq).mpr f)
  intro n q hq qp f
  obtain ⟨t,ht,_,tq,tp⟩ := d.adjust hq hp qp
  exact n t ht tp ((eqv t ht).mp (mono q t hq ht (d.sub tq) f))

omit [Nonempty A] in
private lemma dense_iff (d : Refinement E P R S) {F G : A → Prop}
    (mono : ∀ x y, E x P → E y P → stronger E R y x → F x → F y)
    (eqv : ∀ x, E x P → (F x ↔ G x)) (p : A) (hp : E p P) :
    Atomic.denseAt E P R F p ↔ Atomic.denseAt E P S G p := by
  have dbl (T : A) (H : A → Prop) :
      Atomic.denseAt E P T H p ↔ negative E P T (negative E P T H) p := by
    simp only [Atomic.denseAt,negative]
    classical
    simp only [not_forall,exists_prop,not_not]
  rw [dbl,dbl]
  apply negative_iff d _ (negative_iff d mono eqv) p hp
  exact fun x y hx hy yx n q hq qy => n q hq (d.pre.2.2.2 _ _ _ hq hy hx qy yx)

lemma domain_transfer (z : modelsZF E) (wf : WellFounded E)
    (cl : ∀ X Y, Atomic.clauses E C X Y) (d : Refinement E P R S)
    (X : Set A) (v : α → A) {n} (t : Tree α n) (b : Fin n → A) (p : A) (hp : E p P) :
    forces E C P R X v t b p ↔ forces E C P S X v t b p := by
  obtain ⟨m,_,e⟩ := AtomicProof.regularity z d.pre C (cl P R)
  have law := @forcingLaws _ _ E P R d.pre C m e X
  induction t generalizing p with
  | bot => rfl
  | equal i j => exact d.eqTransfer z wf (cl P R) (cl P S) _ _ _ hp
  | member i j =>
    rw [forces,forces]
    exact d.memTransfer z (cl P R) (cl P S) hp
      (fun x _ => d.eqTransfer z wf (cl P R) (cl P S) _ x)
  | conj t u ih jh =>
    rw [forces,forces]
    exact and_congr (ih b _ hp) (jh b _ hp)
  | neg t ih =>
    rw [forces,forces]
    exact negative_iff d (law v t b).1 (ih b) p hp
  | ex t ih =>
    rw [forces,forces]
    refine dense_iff d ?_ ?_ p hp
    · rintro x y hx hy yx ⟨a,na,xa,f⟩
      exact ⟨a,na,xa,(law v t (Fin.snoc b a)).1 _ _ hx hy yx f⟩
    intro x hx
    exact exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ =>
      ih (Fin.snoc b a) _ hx
end Preorder

section Rows
open Core.Hereditary
variable {k o H r Y : A} (d : Data E k o) (l : ∀ x, E x H ↔ HProof.good E k x)
include d l

/-- The range of the assignment need only be included in H. In particular
the structure being assigned to can be the entire level H. -/
lemma assignment_in {X n s : A} (subX : setIncl E X H) (nh : E n H)
    (hs : Omega.finiteSeq E X n s) : E s H := by
  apply close d l (graphSmall d hs.1 (sm d l nh))
  intro z hz
  obtain ⟨i,hi,x,p⟩ := hs.1.2 z hz
  exact kp d l (HProof.tr d l _ nh _ hi) (subX x (hs.2 i x ⟨z,hz,p⟩)) p

lemma keys_bounded {X : A} (subX : setIncl E X H) (smallH : Core.Hereditary.small E r H) :
    rowBound E r o X := by
  refine ⟨H,smallH,?_⟩
  rintro n c s u z hs hu ⟨p,pair₁,pair₂⟩
  have oh := omegaIn d l
  have onum (i : Codes.Num E o) := HProof.tr d l _ oh _ i.property
  exact kp d l (onum c) (kp d l (assignment_in d l subX oh hs)
    (assignment_in d l subX (onum n) hu) pair₁) pair₂

/-- Both recursion graphs, including the one for H, can be tested in Y
using the transport of the ground arithmetic on omega. -/
theorem tables (a : Data E r o) (b : ∀ x, E x Y ↔ HProof.good E r x)
    (h : Elem E Y) (hh : h.val = H) (J : SyntaxPrograms.{w}) :
    ∃ (M : Codes.Machine E o), M.Laws ∧ M.represents J.val ∧
      ∀ x f g : Elem E Y, Core.Truth.Sub E false x.val f.val x.val H g.val H →
        (tableAgreement (localMachine (HProof.tr a b) (omegaIn a b) M) false x f x h g h ↔
          Core.satisfies E (Core.Truth.elementary J.val 0 1 2 3) ![x.val,f.val,H,g.val]) := by
  subst H
  obtain ⟨M,laws,rep,_⟩ := J.property E d.z o d.ho
  have lev : levelAt E r Y := fun x t ht => (b x).trans (goodIff a ht)
  obtain ⟨_,_,abs⟩ := codedAbsolute E d.z d.ac r o a.hk d.ho a.lt a.reg Y lev M J.val laws rep
  refine ⟨M,laws,rep,?_⟩
  intro x f g sub
  have bound := sm a b h.property
  have smx := keys_bounded d l sub.2.2.1 bound
  have smh := keys_bounded d l (fun _ e => e) bound
  refine ((abs false x f x sub.1 smx).2.2.2 h g h sub smh).trans ?_
  have ctx : Core.Truth.Context M J.val := ⟨d.z,d.ho,laws,rep⟩
  unfold Core.Truth.elementary Core.Truth.inclusion
  rw [Codes.sat_inf,Core.Truth.subSpec,Core.Truth.withOmega ctx,
    Codes.sat_inf,Core.Truth.subSpec,Core.Truth.withOmega ctx]
  apply and_congr Iff.rfl
  rw [Core.Truth.agreementSpec ctx false _ _ _ _ _ _ _ _ _ (by rfl) (by rfl) sub,
    Core.Truth.agreementSpec ctx false _ _ _ _ _ _ _ _ _ (by rfl) (by rfl) sub]
  rfl
end Rows

/-- Pointwise comparison needed only on partial orders. The auxiliary
level has to contain both the test cardinal and its hereditary level. -/
def posetComparison (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (J : SyntaxPrograms.{w}) (φ : TupleForm 3) :=
  ∀ k H r Y P R o q s c p, Reg E k → satisfies E (hLevel 0 1) ![k,H] →
    Reg E r → satisfies E (hLevel 0 1) ![r,Y] → E H Y → E k Y →
    E P H → E q H → E s H → isForcing E P R o →
    isName E P q → isName E P s → check E N o k c → isName E P c → E p P →
    (forces E C P R {x | E x Y} ![q,s,c] (parse φ) Fin.elim0 p ↔
      forces E C P R Set.univ ![q,s,c] (parse (testF J.val)) Fin.elim0 p)

theorem compare_preorders (z : modelsZF E) (ac : satisfies E choiceAx default)
    (wf : WellFounded E) (cl : ∀ X Y, Atomic.clauses E C X Y)
    {φ : TupleForm 3} (h : posetComparison E C N J φ)
    {k H r Y P R q s : A} (rk : Reg E k) (hk : satisfies E (hLevel 0 1) ![k,H])
    (rr : Reg E r) (hy : satisfies E (hLevel 0 1) ![r,Y]) (hy' : E H Y) (ky : E k Y)
    (ph : E P H) (qh : E q H) (sh : E s H) (pre : isPreorder E P R)
    (nq : isName E P q) (ns : isName E P s) :
    bounded E C N φ P R q s k Y ↔ stageTest E J C N k P R q s := by
  unfold bounded stageTest
  refine forall_congr' fun o => imp_congr_right fun top => ?_
  obtain ⟨S,ord,d⟩ := refineOrder z ac pre top
  refine exists_congr fun c => and_congr_right fun hc => and_congr_right fun nc =>
    forall_congr' fun p => imp_congr_right fun hp => ?_
  exact (domain_transfer z wf cl d _ _ _ _ p hp).trans
    ((h k H r Y P S o q s c p rk hk rr hy hy' ky ph qh sh ord nq ns hc nc hp).trans
      (d.transfer z wf (cl P R) (cl P S) _ _ _ p hp).symm)

theorem reduction_of_comparison (z : modelsZF E) (ac : satisfies E choiceAx default)
    (wf : WellFounded E) (cl : ∀ X Y, Atomic.clauses E C X Y)
    {φ : TupleForm 3} (h : posetComparison E C N J φ) : reduction E C N J φ := by
  intro k H rk hk
  have step := @compare_preorders _ _ E C N J z ac wf cl φ h
  constructor
  · rintro r Y rr hy hy' ky P R q s ⟨ph,_,qh,sh,pre,nq,ns⟩
    exact (step rk hk rr hy hy' ky ph qh sh pre nq ns).mp
  obtain ⟨b,ob,cov⟩ := above_pair z ac H k
  obtain ⟨o,d⟩ := dataOfReg z ac rk
  obtain ⟨t,ot,bt,kt⟩ : ∃ t, isOrdSet E t ∧ setIncl E b t ∧ setIncl E k t := by
    rcases (ordinalComparison E z b k ob d.hk.1).1 with lt|eq|lt
    · exact ⟨k,d.hk.1,d.hk.1.1 b lt,fun _ h' => h'⟩
    · subst b; exact ⟨k,d.hk.1,fun _ h' => h',fun _ h' => h'⟩
    exact ⟨b,ob,fun _ h' => h',ob.1 k lt⟩
  obtain ⟨r,tr,ir,inf,reg⟩ := regularAbove E z ac t ot
  have or' := ir.1.1 t tr o (kt o d.lt)
  have rr : Reg E r := (regularReal ![r] 0).mpr ⟨⟨ir,inf⟩,reg,o,d.ho,or'⟩
  have dr : Data E r o := ⟨z,ac,ir,d.ho,or',reg⟩
  obtain ⟨Y,l⟩ := level dr
  have hy : satisfies E (hLevel 0 1) ![r,Y] := (levelReal dr l ![r,Y] 0 1 rfl).mpr rfl
  have br : E b r := by
    rcases (ordinalComparison E z b t ob ot).2.2.2.1.mp bt with lt|eq
    · exact ir.1.1 t tr b lt
    · exact eq.symm ▸ tr
  obtain ⟨hy',ky⟩ := cov r Y br rr hy
  refine ⟨r,Y,rr,hy,hy',ky,?_⟩
  rintro P R q s ⟨ph,_,qh,sh,pre,nq,ns⟩
  exact (step rk hk rr hy hy' ky ph qh sh pre nq ns).mpr

open DecisionProof
open private posF posReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private ambientChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets

def point (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (ψ φ : TupleForm 3) (k H r Y P R o q s c p : A) :=
  Reg E k → satisfies E (hLevel 0 1) ![k,H] →
    Reg E r → satisfies E (hLevel 0 1) ![r,Y] → E H Y → E k Y →
    E P H → E q H → E s H → isForcing E P R o →
    isName E P q → isName E P s → check E N o k c → isName E P c → E p P →
    (forces E C P R {x | E x Y} ![q,s,c] (parse φ) Fin.elim0 p ↔
      forces E C P R Set.univ ![q,s,c] (parse ψ) Fin.elim0 p)

private def levelAtF (k H : α) := (hLevel (0 : Fin 2) 1).relabel ![k,H]

private lemma levelAt_real (k H : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (levelAtF k H) v ↔
      satisfies E (hLevel 0 1) ![v k,v H] := by
  let _ := interpret E
  rw [levelAtF,Formula.realize_relabel]
  have e : v ∘ ![k,H] = ![v k,v H] := by funext i; fin_cases i <;> rfl
  rw [e]
  rfl

set_option maxHeartbeats 500000 in
lemma point_code (C : Atomic.Codes) (N : Names.Codes) (ψ φ : TupleForm 3) :
    ∃ f : TupleForm 11, ∀ {M : Type w} [Nonempty M] (e : M → M → Prop) (v : Fin 11 → M),
      Core.truth e f v ↔ point e C N ψ φ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
        (v 6) (v 7) (v 8) (v 9) (v 10) := by
  obtain ⟨f,hf⟩ := forcingFormula.{w} C (parse φ) (4 : Fin 11) 5 10
    (mem v0 (some 3)) ![7,8,9] Fin.elim0
  obtain ⟨g,hg⟩ := forcingFormula.{w} C (parse ψ) (4 : Fin 11) 5 10 ⊤ ![7,8,9] Fin.elim0
  refine ⟨(regAt 0 ⊓ levelAtF 0 1 ⊓ regAt 2 ⊓ levelAtF 2 3 ⊓ mem 1 3 ⊓ mem 0 3 ⊓
    mem 4 1 ⊓ mem 7 1 ⊓ mem 8 1 ⊓ posF 4 5 6 ⊓ app nameCode Fin.elim0 4 7 ⊓
    app nameCode Fin.elim0 4 8 ⊓ useOne N.checkF 6 0 9 ⊓ app nameCode Fin.elim0 4 9 ⊓
    mem 10 4).imp (f.iff g),?_⟩
  intro M _ e v
  let _ := interpret e
  have av : v ∘ ![7,8,9] = ![v 7,v 8,v 9] := by funext i; fin_cases i <;> rfl
  have ab := Subsingleton.elim (v ∘ (Fin.elim0 : Fin 0 → Fin 11)) (Fin.elim0 : Fin 0 → M)
  have un : {x | Core.satisfies e (⊤ : Form (Option (Fin 11))) (fun i => i.elim x v)}
      = Set.univ := by ext; simp [Core.satisfies]
  have u := hf e v
  have t := hg e v
  rw [av,ab] at u t
  rw [un] at t
  unfold Core.satisfies at u t
  unfold Core.truth
  simp only [Formula.realize_imp,Formula.realize_inf,Formula.realize_iff,regAtReal,
    levelAt_real,memReal,posReal,nameAt,oneReal,u,t,and_imp,point,check]
  rfl

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

def localComparison (C : Atomic.Codes) (N : Names.Codes) (J : SyntaxPrograms.{u+1})
    (φ : TupleForm 3) :=
  FormulaTruth.Supported.{u} fun M _ => Countable ↥M → satisfies (B M) choiceAx default →
    posetComparison (B M) C N J φ

lemma lift_comparison {J : SyntaxPrograms.{u+1}} {φ : TupleForm 3}
    (h : localComparison.{u} C N J φ) :
    posetComparison (A := ZFSet.{u}) Vmem C N J φ ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
      satisfies (B M) choiceAx default → posetComparison (B M) C N J φ := by
  classical
  obtain ⟨S,hS,run⟩ := h
  obtain ⟨f,hf⟩ := point_code.{u+1} C N (testF J.val) φ
  have t := LocalTest.liftTest.{u} (insert choiceAx S) f (by
    intro M a v
    let _ := a.1
    have ax := a.2.2.2.1
    have p := run M a.2.1 (fun σ hs => ax σ (Finset.mem_insert_of_mem hs))
      a.2.2.1 (ax _ (Finset.mem_insert_self _ _))
    exact (hf (B M) v).mpr (p _ _ _ _ _ _ _ _ _ _ _))
  have supp {X : Type (u+1)} [Nonempty X] {e : X → X → Prop}
      (z : modelsZF e) (ac : satisfies e choiceAx default) :
      ∀ σ ∈ insert choiceAx S, Core.truth e σ default := by
    intro σ hs
    rcases Finset.mem_insert.mp hs with rfl|hs
    · exact ac
    exact z σ (hS hs)
  have build {X : Type (u+1)} [Nonempty X] {e : X → X → Prop}
      (v : ∀ a, Core.truth e f a) : posetComparison e C N J φ := by
    intro k H r Y P R o q s c p
    exact (hf e ![k,H,r,Y,P,R,o,q,s,c,p]).mp (v _)
  exact ⟨build (e := Vmem) (t.2 (by intro σ hs; convert supp ambient ambientChoice σ hs using 1)),
    fun M _ tr z ac => build (e := B M) (t.1 M tr (supp z ac))⟩

namespace Restricted
open BasicProof FormulaTruth
open private defines witnesses from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private TruthProof.transfer from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private mkGood from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open Specs.JointFoundations.FND02 (forcingConclusion Params)

variable {n : ℕ}

def wit (E : A → A → Prop) (C : Atomic.Codes) (P R Y : A) (v : α → A)
    (t : Tree α (n+1)) (b : Fin n → A) (p : A) :=
  ∃ x, isName E P x ∧ E x Y ∧ forces E C P R {z | E z Y} v t (Fin.snoc b x) p

/-- Only finitely many separation instances are needed for a fixed tree.
The name domain is an additional set parameter in each instance. -/
def prepared (C : Atomic.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :
    ∀ {n : ℕ}, Tree α n → Prop
  | _, .neg t => prepared C M t ∧ ∀ P R Y v b,
      Decided (B M) P R (forces (B M) C P R {x | (B M) x Y} v t b)
  | _, .conj t r => prepared C M t ∧ prepared C M r
  | _, .ex t => prepared C M t ∧ ∀ P R Y v b, Decided (B M) P R (wit (B M) C P R Y v t b)
  | _, _ => True

lemma prep (C : Atomic.Codes) (t : Tree α n) :
    Supported.{u} fun M _ => prepared C M t := by
  induction t with
  | @neg n t ih =>
    obtain ⟨f,h⟩ := defines.{u+1} C t (β := Option (Option (Args α n)))
      v2 v3 v0 (mem v0 v2) (fun i => some (u3 (.inl i))) (fun i => some (u3 (.inr i)))
    apply FormulaTruth.join ih
    apply weaken (decisionSupport f v1 v2)
    intro M _ _ a P R Y v b
    apply a (fun i => i.elim Y (env P R v b))
    exact fun p => h (B M) (fun i => i.elim p (fun j => j.elim Y (env P R v b)))
  | @ex n t ih =>
    obtain ⟨f,h⟩ := witnesses (defines.{u+1} C t) (β := Option (Option (Args α n)))
      v2 v3 v0 (mem v0 v2) (fun i => some (u3 (.inl i))) (fun i => some (u3 (.inr i)))
    apply FormulaTruth.join ih
    apply weaken (decisionSupport f v1 v2)
    intro M _ _ a P R Y v b
    apply a (fun i => i.elim Y (env P R v b))
    exact fun p => h (B M) (fun i => i.elim p (fun j => j.elim Y (env P R v b)))
  | conj _ _ ih jh => exact FormulaTruth.join ih jh
  | _ => exact ⟨∅,by simp,fun _ _ _ _ => trivial⟩

section Filter
variable {P R : A} {G : Set A} (pre : isPreorder E P R) (gen : genericOver E P R G)

def hit (G : Set A) (F : A → Prop) := ∃ p ∈ G, F p

omit [Nonempty A] in
lemma hit_negative {F : A → Prop} (g : good E P R F) (d : Decided E P R F)
    (h : isPreorder E P R) (a : genericOver E P R G) :
    (¬ hit G F) ↔ hit G (negative E P R F) := by
  constructor
  · intro n
    obtain ⟨p,hp,e⟩ := meet h a d
    exact ⟨p,hp,e.resolve_left fun f => n ⟨p,hp,f⟩⟩
  rintro ⟨x,hx,n⟩ ⟨y,hy,f⟩
  obtain ⟨t,ht,tx,ty⟩ := a.1.2.2.2 x hx y hy
  exact n _ (a.1.1 _ ht) tx (g.1 _ _ (a.1.1 _ hy) (a.1.1 _ ht) ty f)

omit [Nonempty A] in
lemma neg_good (h : isPreorder E P R) {F : A → Prop}
    (m : ∀ x y, E x P → E y P → stronger E R y x → F x → F y) :
    good E P R (negative E P R F) := by
  refine mkGood h _ (fun x y hx hy yx n q hq qy =>
    n q hq (h.2.2.2 _ _ _ hq hy hx qy yx)) ?_
  intro p hp d q hq qp f
  obtain ⟨x,hx,xq,n⟩ := d q hq qp
  exact n x hx (h.2.2.1 _ hx) (m q x hq hx xq f)

omit [Nonempty A] in
lemma dense_good (h : isPreorder E P R) {F : A → Prop} :
    good E P R (Atomic.denseAt E P R F) := by
  have eq : Atomic.denseAt E P R F = negative E P R (negative E P R F) := by
    funext p
    simp only [Atomic.denseAt,negative,not_forall,exists_prop,not_not]
  rw [eq]
  exact neg_good h (fun x y hx hy yx n q hq qy => n q hq (h.2.2.2 _ _ _ hq hy hx qy yx))

omit [Nonempty A] in
lemma hit_dense (h : isPreorder E P R) (a : genericOver E P R G)
    {F : A → Prop} (d : Decided E P R F)
    (m : ∀ x y, E x P → E y P → stronger E R y x → F x → F y) :
    hit G F ↔ hit G (Atomic.denseAt E P R F) := by
  constructor
  · rintro ⟨p,hp,f⟩
    exact ⟨p,hp,fun q hq qp => ⟨q,hq,h.2.2.1 _ hq,m p q (a.1.1 _ hp) hq qp f⟩⟩
  rintro ⟨x,hx,b⟩
  obtain ⟨y,hy,t⟩ := meet h a d
  obtain ⟨p,hp,px,py⟩ := a.1.2.2.2 x hx y hy
  obtain ⟨q,hq,qp,f⟩ := b p (a.1.1 _ hp) px
  exact ⟨y,hy,t.resolve_right fun n => n q hq (h.2.2.2 _ _ _ hq (a.1.1 _ hp)
    (a.1.1 _ hy) qp py) f⟩
end Filter

section Semantics
variable {M : ZFSet.{u}} [Nonempty ↥M] {P R Y : ↥M} {G : ZFSet.{u}}
  {X : Type (u+1)} {e : X → X → Prop}

def conditions (M G : ZFSet.{u}) : Set ↥M := {p | p.val ∈ G}

/-- A structure presented by names in a specified ground set. Free
parameters may use names outside that set if they evaluate into X. -/
structure Presentation (C : Atomic.Codes) (P R Y : ↥M) (G : ZFSet.{u})
    (e : X → X → Prop) (V : ↥M → X → Prop) : Prop where
  pre : isPreorder (B M) P R
  gen : genericOver (B M) P R (conditions M G)
  onto : ∀ y, ∃ x, isName (B M) P x ∧ (B M) x Y ∧ V x y
  total : ∀ x, isName (B M) P x → (B M) x Y → ∃ y, V x y
  equal : ∀ x y a b, V x a → V y b →
    good (B M) P R (Atomic.test (B M) C.equal P R x y) ∧
    (a = b ↔ hit (conditions M G) (Atomic.test (B M) C.equal P R x y))
  member : ∀ x y a b, V x a → V y b →
    good (B M) P R (Atomic.test (B M) C.member P R x y) ∧
    (e a b ↔ hit (conditions M G) (Atomic.test (B M) C.member P R x y))

omit [Nonempty A] in
private lemma good_conj {p r : A} (h : isPreorder E p r) {F T : A → Prop}
    (f : good E p r F) (t : good E p r T) : good E p r (fun x => F x ∧ T x) := by
  refine mkGood h _ (fun x y hx hy yx g =>
    ⟨f.1 x y hx hy yx g.1,t.1 x y hx hy yx g.2⟩) ?_
  intro x hx d
  have proj (U : A → Prop) (hu : good E p r U) (imp : ∀ z, F z ∧ T z → U z) : U x := by
    apply (hu.2.1 x hx).mp
    intro y hy yx
    obtain ⟨z,hz,zy,g⟩ := d y hy yx
    exact ⟨z,hz,zy,imp z g⟩
  exact ⟨proj F f (fun _ => And.left),proj T t (fun _ => And.right)⟩

lemma truth_tree {V : ↥M → X → Prop} (a : Presentation C P R Y G e V)
    (v : α → ↥M) (w : α → X) (vw : ∀ i, V (v i) (w i))
    (t : Tree α n) (d : prepared C M t)
    (b : Fin n → ↥M) (c : Fin n → X) (bc : ∀ i, V (b i) (c i)) :
    let F := forces (B M) C P R {x | (B M) x Y} v t b
    good (B M) P R F ∧ (ForcingSyntax.truth e w t c ↔ hit (conditions M G) F) := by
  have atom {k} {x : Fin k → ↥M} {y : Fin k → X}
      (xy : ∀ i, V (x i) (y i)) (i : α ⊕ Fin k) : V (Sum.elim v x i) (Sum.elim w y i) :=
    Sum.rec vw xy i
  have h := a.pre
  have g := a.gen
  induction t with
  | bot =>
    refine ⟨mkGood h _ (fun _ _ _ _ _ f => f) ?_,⟨False.elim,?_⟩⟩
    · intro x hx dx
      obtain ⟨_,_,_,f⟩ := dx x hx (h.2.2.1 x hx)
      exact f
    · rintro ⟨_,_,f⟩
      exact f
  | equal i j => exact a.equal _ _ _ _ (atom bc i) (atom bc j)
  | member i j => exact a.member _ _ _ _ (atom bc i) (atom bc j)
  | neg t ih =>
    obtain ⟨f,r⟩ := ih d.1 b c bc
    exact ⟨neg_good h f.1,(not_congr r).trans (hit_negative f (d.2 P R Y v b) h g)⟩
  | conj t u ih jh =>
    obtain ⟨f,r⟩ := ih d.1 b c bc
    obtain ⟨k,s⟩ := jh d.2 b c bc
    refine ⟨good_conj h f k,(and_congr r s).trans ?_⟩
    constructor
    · rintro ⟨⟨x,hx,fx⟩,y,hy,fy⟩
      obtain ⟨z,hz,zx,zy⟩ := g.1.2.2.2 x hx y hy
      exact ⟨z,hz,f.1 _ _ (g.1.1 _ hx) (g.1.1 _ hz) zx fx,
        k.1 _ _ (g.1.1 _ hy) (g.1.1 _ hz) zy fy⟩
    rintro ⟨x,hx,fx,fy⟩
    exact ⟨⟨x,hx,fx⟩,x,hx,fy⟩
  | @ex n t ih =>
    have step (x : ↥M) (y : X) (xy : V x y) :=
      ih d.1 (Fin.snoc b x) (Fin.snoc c y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using xy
        | cast j => simpa only [Fin.snoc_castSucc] using bc j)
    have mono : ∀ x y, (B M) x P → (B M) y P → stronger (B M) R y x →
        wit (B M) C P R Y v t b x → wit (B M) C P R Y v t b y := by
      rintro x y hx hy yx ⟨z,nz,zy,f⟩
      obtain ⟨u,zu⟩ := a.total z nz zy
      exact ⟨z,nz,zy,(step z u zu).1.1 x y hx hy yx f⟩
    refine ⟨dense_good h,Iff.trans ?_ (hit_dense h g (d.2 P R Y v b) mono)⟩
    rw [ForcingSyntax.truth]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,nx,xY,xy⟩ := a.onto y
      obtain ⟨p,hp,f⟩ := (step x y xy).2.mp hy
      exact ⟨p,hp,x,nx,xY,f⟩
    rintro ⟨p,hp,x,nx,xY,f⟩
    obtain ⟨y,xy⟩ := a.total x nx xY
    exact ⟨y,(step x y xy).2.mpr ⟨p,hp,f⟩⟩
end Semantics

section Application
variable {M W₀ G o : ZFSet.{u}} [Nonempty ↥M] [Nonempty ↥W₀] {P R : ↥M}

def mem2 : TupleForm 2 := Core.mem 0 1
def eq2 : TupleForm 2 := Core.eq 0 1

/-- The small-name semantics supplies the two directions of coverage.
Atomic comparisons come from the two fixed forcing theorems. -/
theorem present {f g} (ctx : Context N M P R o G W₀)
    (fm : forcingConclusion C N mem2 f M) (fe : forcingConclusion C N eq2 g M)
    (Y : ↥M) (S : Set ↥W₀)
    (cover : ∀ y : ↥W₀, y ∈ S ↔
      ∃ x : ↥M, isName (B M) P x ∧ (B M) x Y ∧ Ev N G x y)
    (nm : ∀ x, isName (B M) P x ↔ Nm N P x) :
    Presentation C P R Y G (fun a b : S => (B W₀) a.val b.val)
      (fun x y => Nm N P x ∧ Ev N G x y.val) := by
  refine ⟨preorder ctx.tr P R o ctx.pos,(TruthProof.transfer ctx.tr P R o G ctx.pos ctx.gen).2,
    ?_,?_,?_,?_⟩
  · intro y
    obtain ⟨x,nx,xy,ev⟩ := (cover _).mp y.property
    exact ⟨x,nx,xy,(nm x).mp nx,ev⟩
  · intro x nx xy
    obtain ⟨y,v⟩ := ctx.value ((nm x).mp nx)
    exact ⟨⟨y,(cover y).mpr ⟨x,nx,xy,v⟩⟩,(nm x).mp nx,v⟩
  · rintro x y a b ⟨nx,xa⟩ ⟨ny,yb⟩
    have names : ∀ i, Nm N P ((![x,y] : Fin 2 → ↥M) i) := by
      intro i; fin_cases i
      · exact nx
      · exact ny
    refine ⟨(fe P R o ctx.pos ![x,y] names).2.1,Subtype.ext_iff.trans ?_⟩
    exact ctx.truth fe ![x,y] ![a.val,b.val] names (by
      intro i; fin_cases i
      · exact xa
      · exact yb)
  · rintro x y a b ⟨nx,xa⟩ ⟨ny,yb⟩
    have names : ∀ i, Nm N P ((![x,y] : Fin 2 → ↥M) i) := by
      intro i; fin_cases i
      · exact nx
      · exact ny
    refine ⟨(fm P R o ctx.pos ![x,y] names).2.1,?_⟩
    exact ctx.truth fm ![x,y] ![a.val,b.val] names (by
      intro i; fin_cases i
      · exact xa
      · exact yb)

omit [Nonempty ↥M] in
lemma same_forcing [Countable ↥M] (tr : transSet Vmem M)
    (pos : isForcing Vmem P.val R.val o) (F T : ↥M → Prop) (t : good (B M) P R T)
    (step : ∀ G, isGeneric Vmem M P.val R.val G →
      good (B M) P R F ∧ (hit (conditions M G) F ↔ hit (conditions M G) T))
    (p : ↥M) (hp : (B M) p P) : F p ↔ T p := by
  obtain ⟨G₀,g₀,_⟩ := genericThrough M _ _ o p.val P.property pos hp
  have cmp := allGenerics tr P R o pos F (step G₀ g₀).1
    (fun G => hit (conditions M G) T) (fun G g => (step G g).2.symm) p hp
  exact cmp.trans (allGenerics tr P R o pos T t _ (fun _ _ => Iff.rfl) p hp).symm

end Application

open Specs.JointFoundations.FND02.SmallNames (levelName smallName)

open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

lemma level_iff {k H : A} :
    satisfies E (hLevel 0 1) ![k,H] ↔ ∀ x, E x H ↔ InH E k x := by
  let _ := interpret E
  simp only [Core.satisfies,Core.hLevel,univClause,Formula.realize_iff,memReal,Option.elim]
  refine forall_congr' fun x => iff_congr Iff.rfl ?_
  simp only [Core.memHLevel,existClause,Formula.realize_inf,Core.unordered,
    univClause,Formula.realize_iff,memReal,Formula.realize_sup,eqReal,Core.bex,
    tcReal,realCard,Option.elim]
  rfl

lemma level_mem {k H : A} (l : satisfies E (hLevel 0 1) ![k,H]) (x : A) :
    E x H ↔ InH E k x := level_iff.mp l x

def inventory (E : A → A → Prop) (k H r Y P o : A) :=
  Reg E k → satisfies E (hLevel 0 1) ![k,H] →
    Reg E r → satisfies E (hLevel 0 1) ![r,Y] → E H Y → E k Y → E P H → E o P →
    E k r ∧ ∃ d, E d Y ∧ levelName E P o k d ∧ isName E P d

lemma inventory_proof (z : modelsZF E) (ac : satisfies E choiceAx default)
    (k H r Y P o : A) : inventory E k H r Y P o := by
  intro rk hk rr hy hY kY pH op
  obtain ⟨a,d,l⟩ := level_spec z ac rk hk
  obtain ⟨b,u,m⟩ := level_spec z ac rr hy
  constructor
  · obtain ⟨t,ct,tr⟩ := sm u m kY
    rcases (ordinalComparison E z t k ct.1 d.hk.1).1 with lt|eq|lt
    · exact (d.hk.2 _ lt ct.2.1).elim
    · exact eq ▸ tr
    exact u.hk.1.1 t tr k lt
  obtain ⟨N₀,_,law⟩ := names.{w}
  obtain ⟨x,hx,nx⟩ := levelNameExists d ((law E).2 z).1 op
  have py := HProof.tr u m _ hY _ pH
  obtain ⟨T,prod,smT⟩ := productSmall u (sm u m hY) (sm u m py)
  have inc : setIncl E x T := by
    intro j hj
    obtain ⟨v,hv,p⟩ := (hx j).mp hj
    exact (prod j).mpr ⟨v,(level_mem hk v).mpr hv.2,o,op,p⟩
  refine ⟨x,close u m (sub u inc smT) ?_,hx,nx⟩
  intro j hj
  obtain ⟨v,hv,p⟩ := (hx j).mp hj
  exact kp u m (HProof.tr u m _ hY _ ((level_mem hk v).mpr hv.2)) (HProof.tr u m _ py _ op) p

def inventoryF : TupleForm 6 :=
  (regAt 0 ⊓ levelAtF 0 1 ⊓ regAt 2 ⊓ levelAtF 2 3 ⊓ mem 1 3 ⊓ mem 0 3 ⊓
    mem 4 1 ⊓ mem 5 4).imp (mem 0 2 ⊓ bex 3 (SmallNamesProof.levelF (some 4) (some 5) (some 0) v0 ⊓
    app nameCode Fin.elim0 (some 4) v0))

lemma inventory_real (v : Fin 6 → A) :
    Core.satisfies E inventoryF v ↔ inventory E (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  let _ := interpret E
  simp only [Core.satisfies,inventoryF,Formula.realize_imp,Formula.realize_inf,regAtReal,
    levelAt_real,memReal,Core.bex,existClause,levelFReal,nameAt,Option.elim,and_imp,inventory]

lemma inventory_support : Supported.{u} fun M _ => satisfies (B M) choiceAx default →
    ∀ k H r Y P o, inventory (B M) k H r Y P o := by
  apply weaken (supportAll inventoryF ?_)
  · intro M _ _ h ac k H r Y P o
    exact (inventory_real (E := B M) ![k,H,r,Y,P,o]).mp (h ac _)
  intro A _ E z ac v
  exact (inventory_real v).mpr (inventory_proof z ac _ _ _ _ _ _)

def relative (φ : TupleForm 3) : TupleForm 5 :=
  Core.translate (memAt none (some 3)) ![0,1,2] φ

def extensionTest (E : A → A → Prop) (ψ φ : TupleForm 3) :=
  ∀ x y k r H, Reg E k → Reg E r → E k r →
    satisfies E (hLevel 0 1) ![k,H] → InH E r H → InH E r x → InH E r y →
    InH E r k ∧ (Core.truth E (relative φ) ![x,y,k,r,H] ↔ Core.truth E ψ ![x,y,k])

def extF (ψ φ : TupleForm 3) : TupleForm 5 :=
  (regAt 2 ⊓ regAt 3 ⊓ mem 2 3 ⊓ levelAtF 2 4 ⊓ memAt 4 3 ⊓ memAt 0 3 ⊓
    memAt 1 3).imp (memAt 2 3 ⊓ (relative φ).iff (at3 ψ 0 1 2))

lemma ext_real (ψ φ : TupleForm 3) : extensionTest E ψ φ ↔
    ∀ v, Core.satisfies E (extF ψ φ) v := by
  let _ := interpret E
  simp only [extF,Core.satisfies,Formula.realize_imp,Formula.realize_inf,Formula.realize_iff,
    regAtReal,levelAt_real,memReal,memAtReal,real3,and_imp]
  constructor
  · intro t v
    have e : ![v 0,v 1,v 2,v 3,v 4] = v := by funext i; fin_cases i <;> rfl
    have h := t (v 0) (v 1) (v 2) (v 3) (v 4)
    rw [e] at h
    exact h
  intro h x y k r H
  exact h ![x,y,k,r,H]

section Generic
variable {M W₀ G : ZFSet.{u}} [Nonempty ↥M] [Nonempty ↥W₀] {P R o : ↥M}
open private checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

lemma read_level (ctx : Context N M P R o.val G W₀) (sem : semantics N M)
    (nm : ∀ x, isName (B M) P x ↔ Nm N P x)
    {k d : ↥M} (rk : Reg (B M) k) (pk : InH (B M) k P) (op : (B M) o P)
    (ld : levelName (B M) P o k d) :
    ∃ H : ↥W₀, Ev N G d H ∧ satisfies (B W₀) (hLevel 0 1) ![lift ctx k,H] := by
  have enc : Entries M d (fun x q => smallName (B M) P k x ∧ q = o) := by
    intro z
    rw [ld]
    constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨x,o,e,hx,rfl⟩
    rintro ⟨x,_,e,hx,rfl⟩
    exact ⟨x,hx,e⟩
  obtain ⟨_,H,ev,read⟩ := ctx.readEntries enc (by
    rintro x _ ⟨hx,rfl⟩
    exact ⟨(nm x).mp hx.1,op⟩)
  have test := (sem P R o k G W₀ ctx rk pk (lift ctx k) rfl).2
  refine ⟨H,ev,level_iff.mpr fun x => (read x).trans (Iff.trans ?_ (test x).symm)⟩
  constructor
  · rintro ⟨y,p,⟨ny,_⟩,_,e⟩
    exact ⟨y,ny,e⟩
  rintro ⟨y,ny,e⟩
  exact ⟨y,o,⟨ny,rfl⟩,ctx.topMem,e⟩

set_option maxHeartbeats 600000 in
lemma generic_test (ctx : Context N M P R o.val G W₀) (sem : semantics N M)
    (nm : ∀ x, isName (B M) P x ↔ Nm N P x)
    {k r Y q s c d : ↥M} (rk : Reg (B M) k) (rr : Reg (B M) r) (kr : (B M) k r)
    (pk : InH (B M) k P) (py : InH (B M) r P) (op : (B M) o P)
    (ld : levelName (B M) P o k d) (sd : smallName (B M) P r d)
    (sq : smallName (B M) P r q) (ss : smallName (B M) P r s)
    (hy : satisfies (B M) (hLevel 0 1) ![r,Y])
    (chk : check Vmem N o.val k.val c.val)
    {f g t} (fm : forcingConclusion C N mem2 f M) (fe : forcingConclusion C N eq2 g M)
    {ψ φ : TupleForm 3} (ft : forcingConclusion C N ψ t M)
    (pd : prepared C M (parse φ)) (et : extensionTest (B W₀) ψ φ) :
    let F := forces (B M) C P R {x | (B M) x Y} ![q,s,c] (parse φ) Fin.elim0
    good (B M) P R F ∧ (hit (conditions M G) F ↔ hit (conditions M G)
      (forces (B M) C P R Set.univ ![q,s,c] (parse ψ) Fin.elim0)) := by
  have nq := (nm q).mp sq.1
  have ns := (nm s).mp ss.1
  obtain ⟨nc,vc⟩ := checkFacts ambient ctx.law P.val o.val G op ctx.topMem _ _ chk
  obtain ⟨x,vx⟩ := ctx.value nq
  obtain ⟨y,vy⟩ := ctx.value ns
  obtain ⟨H,vH,lev⟩ := read_level ctx sem nm rk pk op ld
  obtain ⟨reg,cover⟩ := sem P R o r G W₀ ctx rr py (lift ctx r) rfl
  have regK := (sem P R o k G W₀ ctx rk pk (lift ctx k) rfl).1
  have hx := (cover x).mpr ⟨q,sq,vx⟩
  have hy' := (cover y).mpr ⟨s,ss,vy⟩
  obtain ⟨hk,cmp⟩ := et x y (lift ctx k) (lift ctx r) H regK reg kr lev
    ((cover H).mpr ⟨d,sd,vH⟩) hx hy'
  let S : Set ↥W₀ := {z | InH (B W₀) (lift ctx r) z}
  let w : Fin 3 → S := ![⟨x,hx⟩,⟨y,hy'⟩,⟨lift ctx k,hk⟩]
  have pr := present ctx fm fe Y S (by
    intro z
    refine (cover z).trans (exists_congr fun a => ?_)
    rw [level_mem hy a]
    exact and_assoc) nm
  have names : ∀ i, Nm N P ((![q,s,c] : Fin 3 → ↥M) i) := by
    intro i; fin_cases i
    · exact nq
    · exact ns
    · exact nc
  have ev : ∀ i, Ev N G ((![q,s,c] : Fin 3 → ↥M) i)
      ((![x,y,lift ctx k] : Fin 3 → ↥W₀) i) := by
    intro i; fin_cases i
    · exact vx
    · exact vy
    · exact vc
  have ww : Subtype.val ∘ w = ![x,y,lift ctx k] := by funext i; fin_cases i <;> rfl
  have step := truth_tree pr ![q,s,c] w (fun i => ⟨names i,by
    change Ev N G _ ((Subtype.val ∘ w) i)
    rw [ww]
    exact ev i⟩) (parse φ) pd Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  refine ⟨step.1,step.2.symm.trans ?_⟩
  have bridge := interpretation (B W₀) S (memAt none (some (3 : Fin 5)))
    ![0,1,2] φ w ![x,y,lift ctx k,lift ctx r,H] (by intro i; fin_cases i <;> rfl)
    (fun a => memAtReal _ _ _)
  exact (parseCorrect _ φ w Fin.elim0).trans
    (bridge.trans (cmp.trans (ctx.truth ft _ _ names ev)))
end Generic

open Preservation
open Specs.JointFoundations.FND02.Decisions (result)
open Specs.JointFoundations.FND02 (extensionFacts)

def absoluteTest (ψ φ : TupleForm 3) :=
  ∀ {X : Type w} [Nonempty X] (e : X → X → Prop),
    modelsZF e → satisfies e choiceAx default → extensionTest e ψ φ

lemma extension_support {ψ φ : TupleForm 3} (a : absoluteTest.{u+1} ψ φ)
    (l : laws (M := ZFSet.{u}) Vmem N)
    (ex : Supported.{u} fun M _ => extensionFacts N M) :
    Supported.{u} fun M _ => satisfies (B M) choiceAx default →
      overExt N (fun W _ => extensionTest (B W) ψ φ) M := by
  have pres := finitePreserves l ex ∅ (by simp)
  have test := liftSupport l (supportAll (extF ψ φ) (fun e z ac => (ext_real ψ φ).mp (a e z ac)))
  apply weaken (FormulaTruth.join pres test)
  rintro M _ _ ⟨p,h⟩ ac P R o G pos gen W _ ext
  exact (ext_real ψ φ).mpr (h P R o G pos gen W ext ((p.2 P R o G pos gen W ext).2 ac))

section
variable {M : ZFSet.{u}} [Nonempty ↥M] [Countable ↥M]

set_option maxHeartbeats 600000 in
lemma point_in_ground (tr : transSet Vmem M) (cl : Closed M)
    (l : laws (M := ZFSet.{u}) Vmem N) (m : laws (B M) N) (ab : absolute Vmem N M)
    (ex : extensionFacts N M) (sem : semantics N M)
    (inv : ∀ k H r Y P o, inventory (B M) k H r Y P o)
    (lv : ∀ r, Reg (B M) r → Levels (B M) r)
    {f g t} (fm : forcingConclusion C N mem2 f M) (fe : forcingConclusion C N eq2 g M)
    {ψ φ : TupleForm 3} (ft : forcingConclusion C N ψ t M)
    (pd : prepared C M (parse φ))
    (et : overExt N (fun W _ => extensionTest (B W) ψ φ) M)
    (k H r Y P R o q s c p : ↥M) : point (B M) C N ψ φ k H r Y P R o q s c p := by
  intro rk hk rr hy hY kY ph qh sh pos nq ns ck nc hp
  have po := (ExternalGround.groundPoset M tr P R o).mp pos
  have nm (x : ↥M) : isName (B M) P x ↔ Nm N P x := (m.1 P x).symm.trans (ab.1 P x)
  have nv : ∀ i, Nm N P ((![q,s,c] : Fin 3 → ↥M) i) := by
    intro i; fin_cases i
    · exact (nm q).mp nq
    · exact (nm s).mp ns
    · exact (nm c).mp nc
  obtain ⟨kr,d,dy,ld,nd⟩ := inv k H r Y P o rk hk rr hy hY kY ph pos.2.1
  have cover := ((lv r rr).1 H).mp ((level_mem hy H).mp hY)
  apply same_forcing tr po _ _ (ft P R o.val po ![q,s,c] nv).2.1 _ p hp
  intro G gen
  obtain ⟨W,ext,tw,inc,_⟩ := ex _ _ o.val G P.property R.property po gen.1
  let ctx : Context N M P R o.val G W := ⟨tr,cl,l,po,gen,ext,tw,inc⟩
  let : Nonempty ↥W := ⟨⟨k.val,inc k.property⟩⟩
  exact generic_test ctx sem nm rk rr kr ((level_mem hk P).mp ph) (cover.2 P ph)
    pos.2.1 ld ⟨nd,(level_mem hy _).mp dy⟩ ⟨nq,cover.2 q qh⟩ ⟨ns,cover.2 s sh⟩
    hy ((ab.2.1 o k c).mp ck) fm fe ft pd (et P R o.val G po gen W ext)
end

set_option maxHeartbeats 500000 in
lemma local_of_absolute (r : result (A := ZFSet.{u}) Vmem C N)
    (b : BaseLaws.{u} C N) (d : Definitions.{u} C N)
    {J : SyntaxPrograms.{u+1}} {φ : TupleForm 3}
    (a : absoluteTest.{u+1} (testF J.val) φ) : localComparison.{u} C N J φ := by
  obtain ⟨f,fm⟩ := d mem2
  obtain ⟨g,fe⟩ := d eq2
  obtain ⟨t,ft⟩ := d (testF J.val)
  have ex : Supported.{u} fun M _ => extensionFacts N M := weaken fm (fun _ _ _ h => h.1)
  have et := extension_support a r.1 ex
  apply weaken (FormulaTruth.join closedSupport (FormulaTruth.join b
    (FormulaTruth.join (localResult r b d) (FormulaTruth.join inventory_support
    (FormulaTruth.join levelsSupport (FormulaTruth.join fm (FormulaTruth.join fe
    (FormulaTruth.join ft (FormulaTruth.join (prep C (parse φ)) et)))))))))
  rintro M _ tr ⟨cl,⟨m,ab⟩,sem,inv,lv,⟨ext,hf⟩,⟨_,hg⟩,⟨_,ht⟩,pd,h⟩ cnt ac
  let _ := cnt
  exact point_in_ground tr cl r.1 m.1 ab ext (sem cnt ac) (inv ac) (lv ac)
    hf hg ht pd (h ac)

end Restricted

namespace Local
open Restricted (level_mem)
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

section
variable {r o Y : A} (d : Data E r o) (l : ∀ x, E x Y ↔ HProof.good E r x)
local notation "U" => Elem E Y
local notation "eY" => inner E Y
include d l

lemma bounded_all {a : U} {F : U → Prop} {T : A → Prop}
    (step : ∀ x : U, eY x a → (F x ↔ T x.val)) :
    (∀ x, eY x a → F x) ↔ ∀ x, E x a.val → T x := by
  constructor
  · intro h x hx
    let t : U := ⟨x,HProof.tr d l _ a.property _ hx⟩
    exact (step t hx).mp (h t hx)
  exact fun h x hx => (step x hx).mpr (h x.val hx)

lemma bounded_ex {a : U} {F : U → Prop} {T : A → Prop}
    (step : ∀ x : U, eY x a → (F x ↔ T x.val)) :
    (∃ x, eY x a ∧ F x) ↔ ∃ x, E x a.val ∧ T x := by
  constructor
  · rintro ⟨x,hx,f⟩
    exact ⟨x.val,hx,(step x hx).mp f⟩
  rintro ⟨x,hx,t⟩
  let u : U := ⟨x,HProof.tr d l _ a.property _ hx⟩
  exact ⟨u,hx,(step u hx).mpr t⟩

lemma inductive_iff (a : U) : Omega.inductiveSet eY a ↔ Omega.inductiveSet E a.val := by
  unfold Omega.inductiveSet
  refine and_congr (bounded_ex d l ?_) (bounded_all d l fun x _ => bounded_ex d l ?_)
  · intro z _
    exact ⟨fun h t ht => h ⟨t,HProof.tr d l _ z.property _ ht⟩ ht,fun h t => h t.val⟩
  intro y _
  constructor
  · intro h t
    constructor
    · intro ht
      exact ((h ⟨t,HProof.tr d l _ y.property _ ht⟩).mp ht).imp id (congrArg Subtype.val)
    rintro (ht|rfl)
    · exact (h ⟨t,HProof.tr d l _ x.property _ ht⟩).mpr (.inl ht)
    exact (h x).mpr (.inr rfl)
  exact fun h t => (h t.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)

lemma least (a : U) : Omega.leastInductive eY a ↔ a.val = o := by
  let w : U := ⟨o,omegaIn d l⟩
  have ow := (inductive_iff d l w).mpr d.ho.1
  constructor
  · intro h
    exact extSet d.z fun x => ⟨fun hx => h.2 w ow ⟨x,HProof.tr d l _ a.property _ hx⟩ hx,
      d.ho.2 _ ((inductive_iff d l _).mp h.1) x⟩
  intro eq
  have e : a = w := Subtype.ext eq
  rw [e]
  exact ⟨ow,fun b hb t => d.ho.2 _ ((inductive_iff d l _).mp hb) t.val⟩

lemma count_iff (X : U) : atMostCountable eY X ↔ atMostCountable E X.val := by
  constructor
  · rintro ⟨w,ow,f,g,m,i⟩
    have seq := (seqAbs d l w X f).mp ⟨g,m⟩
    refine ⟨w.val,?_,f.val,seq.1,seq.2,?_⟩
    · rw [(least d l w).mp ow]
      exact d.ho
    intro x y n u v
    obtain ⟨xh,nh⟩ := values d l f.property u
    have yh := (values d l f.property v).1
    exact congrArg Subtype.val (i ⟨x,xh⟩ ⟨y,yh⟩ ⟨n,nh⟩
      ((valueIff d l _ _ _).mpr u) ((valueIff d l _ _ _).mpr v))
  rintro ⟨w,ow,f,g,m,i⟩
  have eq : w = o := extSet d.z fun t => ⟨ow.2 o d.ho.1 t,d.ho.2 w ow.1 t⟩
  subst w
  let a : U := ⟨o,omegaIn d l⟩
  let b : U := ⟨f,seqIn d l (m := o) (n := X.val) a.property X.property ⟨g,m⟩⟩
  have seq := (seqAbs d l a X b).mpr ⟨g,m⟩
  exact ⟨a,(least d l a).mpr rfl,b,seq.1,seq.2,fun x y n u v => Subtype.ext
    (i _ _ _ ((valueIff d l b x n).mp u) ((valueIff d l b y n).mp v))⟩

lemma master_iff (P R X q : U) : master eY P R X q ↔ master E P.val R.val X.val q.val := by
  have sub (D : U) : Omega.incl eY D P ↔ Omega.incl E D.val P.val :=
    bounded_all d l fun _ _ => Iff.rfl
  have de (D : U) : dense eY P R D ↔ dense E P.val R.val D.val := by
    unfold dense stronger
    exact and_congr (sub D) (bounded_all d l fun y _ =>
      bounded_ex d l fun x _ => valueIff d l R x y)
  have op (D : U) : isOpen eY P R D ↔ isOpen E P.val R.val D.val := by
    refine and_congr (sub D) ?_
    constructor
    · intro f x y hx hy e
      let a : U := ⟨x,HProof.tr d l _ D.property _ hx⟩
      let b : U := ⟨y,HProof.tr d l _ P.property _ hy⟩
      exact f a b hx hy ((valueIff d l R b a).mpr e)
    exact fun f x y hx hy e => f _ _ hx hy ((valueIff d l R y x).mp e)
  have pd (I : U) : predenseBelow eY P R I q ↔ predenseBelow E P.val R.val I.val q.val := by
    unfold predenseBelow compatible stronger
    exact and_congr (sub I) (and_congr Iff.rfl (bounded_all d l fun x _ =>
      imp_congr (valueIff d l R x q) (bounded_ex d l fun y _ =>
        bounded_ex d l fun z _ => and_congr (valueIff d l R z x) (valueIff d l R z y))))
  unfold master
  refine and_congr Iff.rfl (bounded_all d l fun D _ =>
    imp_congr (de D) (imp_congr (op D) ?_))
  constructor
  · rintro ⟨I,e,p⟩
    refine ⟨I.val,fun x => ⟨fun hx => (e ⟨x,HProof.tr d l _ I.property _ hx⟩).mp hx,
      fun hx => (e ⟨x,HProof.tr d l _ D.property _ hx.1⟩).mpr hx⟩,(pd I).mp p⟩
  rintro ⟨I,e,p⟩
  have inc : setIncl E I D.val := fun x hx => ((e x).mp hx).1
  have ih := close d l (HProof.sub d inc (sm d l D.property))
    (fun x hx => HProof.tr d l _ D.property _ (inc x hx))
  exact ⟨⟨I,ih⟩,fun x => e x.val,(pd _).mpr p⟩
end

def elementary (E : A → A → Prop) (J : SyntaxPrograms.{w}) (X H : A) :=
  ∃ f g, Core.Forcing.membershipGraph E X f ∧ Core.Forcing.membershipGraph E H g ∧
    Core.satisfies E (Core.Truth.elementary J.val 0 1 2 3) ![X,f,H,g]

lemma subset_of_elementary {X H : A} (el : elementary E J X H) : setIncl E X H := by
  obtain ⟨f,g,_,_,t⟩ := el
  unfold Core.Truth.elementary Core.Truth.inclusion at t
  rw [Codes.sat_inf,Core.Truth.subSpec] at t
  exact t.1.2.2.1

def correct (J : SyntaxPrograms.{w}) (p : TupleForm 2) :=
  ∀ {M : Type w} [Nonempty M] (e : M → M → Prop), modelsZF e → satisfies e choiceAx default →
    ∀ r Y, Reg e r → satisfies e (hLevel 0 1) ![r,Y] →
    ∀ k H, Reg e k → satisfies e (hLevel 0 1) ![k,H] →
    ∀ (h : Elem e Y), h.val = H → ∀ x : Elem e Y,
      (Core.truth (inner e Y) p ![x,h] ↔ elementary e J x.val H)

def requirement (E : A → A → Prop) (p : TupleForm 2) (P R H : A) :=
  ∀ X, E P X → E R X → atMostCountable E X → Core.truth E p ![X,H] →
    ∀ a, E a P → E a X → ∃ q, master E P R X q ∧ stronger E R q a

lemma requirement_iff {k H r Y : A} (z : modelsZF E) (ac : satisfies E choiceAx default)
    (rk : Reg E k) (hk : satisfies E (hLevel 0 1) ![k,H])
    (rr : Reg E r) (hy : satisfies E (hLevel 0 1) ![r,Y])
    (h : Elem E Y) (hh : h.val = H)
    {p : TupleForm 2} (cp : correct J p) (P R : Elem E Y) :
    requirement (inner E Y) p P R h ↔ atLevel E J P.val R.val k := by
  obtain ⟨o,d,l⟩ := level_spec z ac rr hy
  obtain ⟨a,u,m⟩ := level_spec z ac rk hk
  have el := cp E z ac r Y rr hy k H rk hk h hh
  have tr := HProof.tr d l
  have hy' : E H Y := hh ▸ h.property
  constructor
  · intro b X model i ip ix
    obtain ⟨px,rx,cnt,H',f,g,lev,mf,mg,t⟩ := model
    have eq : H' = H := (levelReal u m ![k,H'] 0 1 rfl).mp lev
    subst H'
    have ex : elementary E J X H := ⟨f,g,mf,mg,t⟩
    have xh := subset_of_elementary ex
    have xy := close d l (HProof.sub d xh (sm d l hy')) (fun j hj => tr _ hy' _ (xh j hj))
    let x : Elem E Y := ⟨X,xy⟩
    let v : Elem E Y := ⟨i,tr _ P.property _ ip⟩
    obtain ⟨q,mq,le⟩ := b x px rx ((count_iff d l x).mpr cnt) ((el x).mpr ex) v ip ix
    exact ⟨q.val,(master_iff d l P R x q).mp mq,(valueIff d l R q v).mp le⟩
  intro b x px rx cnt t i ip ix
  obtain ⟨f,g,mf,mg,j⟩ := (el x).mp t
  obtain ⟨q,mq,le⟩ := b x.val ⟨px,rx,(count_iff d l x).mp cnt,H,f,g,hk,mf,mg,j⟩ i.val ip ix
  let v : Elem E Y := ⟨q,tr _ P.property _ mq.1⟩
  exact ⟨v,(master_iff d l P R x v).mpr mq,(valueIff d l R v i).mpr le⟩

open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

lemma count_real (v : α → A) (X : α) :
    @Formula.Realize L A (interpret E) α (countF X) v ↔ atMostCountable E (v X) := by
  let _ := interpret E
  simp only [Specs.JointFoundations.FND02.ProperLevels.countF,Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,
    Core.successor,Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_imp,
    Formula.realize_iff,Formula.realize_sup,Formula.realize_not,memReal,eqReal,realGraph,
    evalReal,Option.elim,atMostCountable,Omega.leastInductive,Omega.inductiveSet,Omega.incl,
    Omega.voidSet,Omega.nextSet]

lemma master_real (v : α → A) (P R X q : α) :
    @Formula.Realize L A (interpret E) α (masterF P R X q) v ↔
      master E (v P) (v R) (v X) (v q) := by
  let _ := interpret E
  simp only [masterF,denseF,openF,predenseF,compatibleF,Core.subset,Core.ball,Core.bex,
    univClause,existClause,Formula.realize_inf,Formula.realize_imp,Formula.realize_iff,
    memReal,evalReal,Option.elim,master,dense,isOpen,predenseBelow,compatible,stronger,Omega.incl]

def at2 (p : TupleForm 2) (x y : α) := p.relabel ![x,y]
omit [Nonempty A] in
lemma at2_real (v : α → A) (p : TupleForm 2) (x y : α) :
    @Formula.Realize L A (interpret E) α (at2 p x y) v ↔ Core.truth E p ![v x,v y] := by
  let _ := interpret E
  rw [at2,Formula.realize_relabel]
  have eq : v ∘ ![x,y] = ![v x,v y] := by funext i; fin_cases i <;> rfl
  rw [eq]
  rfl

def reqF (p : TupleForm 2) (P R H : α) : Form α :=
  univ ((mem (some P) v0 ⊓ mem (some R) v0 ⊓ countF v0 ⊓ at2 p v0 (some H)).imp
    (ball (some P) ((mem v0 v1).imp
      (exist (masterF (u3 P) (u3 R) v2 v0 ⊓ Core.eval (u3 R) v0 v1)))))

lemma req_real (v : α → A) (p : TupleForm 2) (P R H : α) :
    @Formula.Realize L A (interpret E) α (reqF p P R H) v ↔
      requirement E p (v P) (v R) (v H) := by
  let _ := interpret E
  simp only [reqF,univClause,Formula.realize_imp,Formula.realize_inf,memReal,count_real,at2_real,
    Core.ball,existClause,master_real,evalReal,Option.elim,requirement,stronger,and_imp]

def formula (b p : TupleForm 2) : TupleForm 3 :=
  exist (at2 b (some 2) v0 ⊓ (mem (some 0) v0 ⊓ (mem (some 1) v0 ⊓ reqF p (some 0) (some 1) v0)))

lemma formula_real (P R k : A) (b p : TupleForm 2) :
    Core.truth E (formula b p) ![P,R,k] ↔
    ∃ H, Core.truth E b ![k,H] ∧ E P H ∧ E R H ∧ requirement E p P R H := by
  let _ := interpret E
  unfold Core.truth
  simp only [formula,existClause,Formula.realize_inf,at2_real,memReal,req_real,Option.elim]
  rfl

open private selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

def identifies (b : TupleForm 2) :=
  ∀ {M : Type w} [Nonempty M] (e : M → M → Prop), modelsZF e → satisfies e choiceAx default →
    ∀ r Y, Reg e r → satisfies e (hLevel 0 1) ![r,Y] →
    ∀ k H : Elem e Y, Core.truth (inner e Y) b ![k,H] ↔
      Reg e k.val ∧ satisfies e (hLevel 0 1) ![k.val,H.val]

lemma inner_test (z : modelsZF E) (ac : satisfies E choiceAx default) {b p : TupleForm 2}
    (hb : identifies.{w} b) (cp : correct J p)
    {k H r Y : A} (rk : Reg E k) (hk : satisfies E (hLevel 0 1) ![k,H])
    (rr : Reg E r) (hy : satisfies E (hLevel 0 1) ![r,Y])
    (a : Elem E Y) (eq : a.val = k) (hy' : E H Y) (x y : Elem E Y) :
    Core.truth (inner E Y) (formula b p) ![x,y,a] ↔
      E x.val H ∧ E y.val H ∧ atLevel E J x.val y.val k := by
  subst k
  let : Nonempty (Elem E Y) := ⟨a⟩
  obtain ⟨o,d,l⟩ := level_spec z ac rk hk
  have recg := hb E z ac r Y rr hy a
  let h : Elem E Y := ⟨H,hy'⟩
  have req := requirement_iff z ac rk hk rr hy h rfl cp x y
  rw [formula_real]
  constructor
  · rintro ⟨L₀,c,u,v,t⟩
    have eqh : L₀ = h := Subtype.ext ((levelReal d l ![a.val,L₀.val] 0 1 rfl).mp
      ((recg L₀).mp c).2)
    subst L₀
    exact ⟨u,v,req.mp t⟩
  rintro ⟨u,v,t⟩
  exact ⟨h,(recg h).mpr ⟨rk,hk⟩,u,v,req.mpr t⟩

lemma absolute_test (forms : formulas_type.{w}) {b p : TupleForm 2}
    (hb : identifies.{w} b) (cp : correct J p) :
    Restricted.absoluteTest.{w} (testF J.val) (formula b p) := by
  intro M _ e z ac x y k r H rk rr kr hk hr xr yr
  obtain ⟨o,d⟩ := dataOfReg z ac rr
  obtain ⟨o',u,l⟩ := level_spec z ac rk hk
  obtain ⟨Y,m⟩ := level d
  have hy : satisfies e (hLevel 0 1) ![r,Y] := (levelReal d m ![r,Y] 0 1 rfl).mpr rfl
  have ky : e k Y := (m k).mpr (covered d u.hk.1.1 (fun _ h => h) ⟨k,selfCard z u.hk,kr⟩)
  let X : Elem e Y := ⟨x,(level_mem hy _).mpr xr⟩
  let Z : Elem e Y := ⟨y,(level_mem hy _).mpr yr⟩
  let a : Elem e Y := ⟨k,ky⟩
  have bridge := interpretation e {v | e v Y} (memAt none (some (3 : Fin 5))) ![0,1,2]
    (formula b p) ![X,Z,a] ![x,y,k,r,H] (by intro i; fin_cases i <;> rfl)
    (fun v => (memAtReal _ _ _).trans (level_mem hy v).symm)
  have ix : e x H ↔ satisfies e (memHLevel 0 2) ![x,y,k] :=
    (l _).trans (realH u ![x,y,k] 0 2 rfl).symm
  have iy : e y H ↔ satisfies e (memHLevel 1 2) ![x,y,k] :=
    (l _).trans (realH u ![x,y,k] 1 2 rfl).symm
  refine ⟨(level_mem hy _).mp ky,bridge.symm.trans ?_⟩
  refine (inner_test z ac hb cp rk hk rr hy a rfl ((level_mem hy H).mpr hr) X Z).trans ?_
  exact (and_congr ix (and_congr iy Iff.rfl)).trans
    ((and_iff_right rk).symm.trans ((forms e J).2 ![x,y,k]).symm)

end Local

/-- Reduction of the original goal to uniform recognition of elementary
inclusion between membership structures in a larger hereditary level. -/
theorem of_elementary
    (checks : checkCode_type.{u+1}) (levels : levelCode_type.{u+1})
    (recognizer : ∀ J : SyntaxPrograms.{u+1}, ∃ p, Local.correct J p) :
    forcedTestCode_type.{u} := by
  intro C N result base defs forms D
  obtain ⟨b,lb⟩ := levels
  have idb : Local.identifies.{u+1} b := fun e z ac r Y rr hy k H => (lb e z ac r Y rr hy k H).1
  have localCmp (J : SyntaxPrograms.{u+1}) :
      ∃ φ, localComparison.{u} C N J φ := by
    obtain ⟨p,hp⟩ := recognizer J
    exact ⟨_,Restricted.local_of_absolute result base defs (Local.absolute_test forms idb hp)⟩
  have build {M : Type (u+1)} [Nonempty M] {e : M → M → Prop}
      (z : modelsZF e) (ac : satisfies e choiceAx default) (wf : WellFounded e)
      (res : Specs.JointFoundations.FND02.Decisions.result e C N) (a : agreement e C D)
      {J : SyntaxPrograms.{u+1}} {φ : TupleForm 3} (h : posetComparison e C N J φ) :
      recognition e C N J :=
    of_reduction checks ⟨b,lb⟩ z ac res.1 res.2.1 a (reduction_of_comparison z ac wf res.2.1 h)
  constructor
  · intro a J
    obtain ⟨φ,h⟩ := localCmp J
    exact build ambient ambientChoice ZFSet.mem_wf result a (lift_comparison h).1
  intro M _ tr z ac a J
  obtain ⟨φ,h⟩ := localCmp J
  obtain ⟨S,hS,run⟩ := base
  have res := (run M tr (fun σ hs => z σ (hS hs))).1
  exact build z ac (InvImage.wf (fun x : ↥M => x.val) ZFSet.mem_wf)
    res a ((lift_comparison h).2 M tr z ac)

namespace Columns
open Core.Truth Core.Omega Codes Codes.Grid
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

inductive Op (A : Type w) where
  | bot
  | atom (membership : Bool) (a i b j : A)
  | imp (x y : A)
  | all (x : A)

def admissible (E : A → A → Prop) (z n a i : A) := (a = z ∨ i = z) ∧ ¬ E n a

def read (E : A → A → Prop) (o z a i s h v : A) :=
  (a = z ∧ graphValue E s i v) ∨
  (i = z ∧ ∃ j, E j o ∧ nextSet E j a ∧ graphValue E h j v)

def runOp (E : A → A → Prop) (o z n m r s h : A) : Op A → Prop
  | .bot => False
  | .atom b a i a' j => ∃ v w, read E o z a i s h v ∧ read E o z a' j s h w ∧
      (if b then E v w else v = w)
  | .imp x y => Holds E r x s h → Holds E r y s h
  | .all x => ∀ v, E v m → ∃ g, appended E h n v g ∧ Holds E r x s g

def describes (E : A → A → Prop) (o z n m r c : A) (op : Op A) :=
  ∀ s h, finiteSeq E m o s → finiteSeq E m n h →
    (Holds E r c s h ↔ runOp E o z n m r s h op)

def hasColumn (E : A → A → Prop) (o z n X H r t : A) (op : Op A) :=
  ∃ c, E c o ∧ describes E o z n X r c op ∧ describes E o z n H t c op

def closed (E : A → A → Prop) (o z X H r t : A) :=
  ∀ n, E n o →
    hasColumn E o z n X H r t .bot ∧
    (∀ a, E a o → ∀ i, E i o → admissible E z n a i →
      ∀ b, E b o → ∀ j, E j o → admissible E z n b j →
        ∀ m, hasColumn E o z n X H r t (.atom m a i b j)) ∧
    (∀ x, E x o → ∀ y, E y o → hasColumn E o z n X H r t (.imp x y)) ∧
    ∀ x, E x o → hasColumn E o z n X H r t (.all x)

def agrees (E : A → A → Prop) (o z X r t : A) :=
  ∀ c, E c o → ∀ s, finiteSeq E X o s → (Holds E r c s z ↔ Holds E t c s z)

def certificate (E : A → A → Prop) (o z X H : A) :=
  (∃ v, E v X) ∧ setIncl E X H ∧ ∃ r t, closed E o z X H r t ∧ agrees E o z X r t

section Arithmetic
variable {o : A} {mach : Machine E o} {K : Programs} (ctx : Core.Truth.Context mach K)
local notation "Z" => mach.ops.zero
local notation "S" => mach.ops.succ
local notation "NumE" => Num E o
local notation "node" t:max x:max y:max => mach.ops.mkNode (mach.ops.num t) x y
local notation:50 a:51 " ≺ " b:51 => E (Subtype.val a) (Subtype.val b)
include ctx

lemma max_zero_iff (x y : NumE) : mach.ops.max x y = Z ↔ x = Z ∧ y = Z := by
  refine ⟨maxZero ctx,?_⟩
  rintro ⟨rfl,rfl⟩
  exact (ctx.Lw.maximum _ _).2 (ctx.Lw.empty _)

lemma max_le (x y n : NumE) : ¬ n ≺ (mach.ops.max x y) ↔ ¬ n ≺ x ∧ ¬ n ≺ y := by
  refine ⟨fun h => ⟨mt ((maxMono ctx x y).1 n) h,mt ((maxMono ctx x y).2 n) h⟩,?_⟩
  intro h
  by_cases q : x ≺ y
  · rw [(ctx.Lw.maximum _ _).1 q]; exact h.2
  rw [(ctx.Lw.maximum _ _).2 q]; exact h.1

lemma ac_imp (n x y : NumE) :
    mach.accepts false n (node 3 x y) ↔ mach.accepts false n x ∧ mach.accepts false n y := by
  simp only [Machine.accepts,computeNode ctx,Ops.branch]
  simp only [Machine.Laws.zero_num mach.ops,Machine.Laws.succ_num,
    show natOps.succ 0 = 1 from rfl,selTag ctx]
  simp [← Machine.Laws.zero_num mach.ops,max_zero_iff ctx,max_le ctx,and_assoc,and_left_comm]

lemma ac_all (n x : NumE) :
    mach.accepts false n (node 4 x Z) ↔ mach.accepts false (S n) x := by
  have pred (a : NumE) : n ≺ mach.ops.pred a ↔ (S n) ≺ a := by
    rcases (base ctx).casesN a with e|⟨b,rfl⟩
    · rw [show a = Z from e,ctx.Lw.predZero]
      exact iff_of_false (ctx.Lw.empty _) (ctx.Lw.empty _)
    change n ≺ mach.ops.pred (S b) ↔ (S n) ≺ (S b)
    rw [ctx.Lw.predSucc]
    exact ((base ctx).sLt _ _).symm
  simp only [Machine.accepts,computeNode ctx,Ops.branch]
  simp only [Machine.Laws.zero_num mach.ops,Machine.Laws.succ_num,
    show natOps.succ 0 = 1 from rfl,selTag ctx]
  simp [pred]

lemma ac_zero (n : NumE) : mach.accepts false n Z := by
  have eq (m : Test) : mach.compute m Z Z Z = Z := by
    rw [ctx.Lw.recursion,Ops.step,(ctx.Lw.select _ _ _ _).1 rfl]
  exact ⟨eq _,by rw [eq]; exact ctx.Lw.empty _,.inr (eq _)⟩

lemma var_ok (x n : NumE) :
    mach.ops.variableStep .malformed Z Z x = Z ∧ ¬ n ≺ mach.ops.variableStep .levels Z Z x ↔
      admissible E (Z).val n.val (mach.ops.left x).val (mach.ops.right x).val := by
  unfold admissible Ops.variableStep
  simp only [Subtype.val_inj]
  by_cases a : mach.ops.left x = Z
  · simp [a,(ctx.Lw.select Z Z _ _).1 rfl]
  rw [(ctx.Lw.select _ _ _ _).2 a]
  by_cases b : mach.ops.right x = Z
  · simp [b,a,(ctx.Lw.select Z Z _ _).1 rfl]
  rw [(ctx.Lw.select _ _ _ _).2 b]
  simp [a,b,show S Z ≠ Z from (base ctx).nz _]

def tag (b : Bool) : ℕ := if b then 1 else 0

lemma ac_atom (m : Bool) (n x y : NumE) :
    mach.accepts false n (node (tag m) x y) ↔
      admissible E (Z).val n.val (mach.ops.left x).val (mach.ops.right x).val ∧
      admissible E (Z).val n.val (mach.ops.left y).val (mach.ops.right y).val := by
  rw [← var_ok ctx,← var_ok ctx]
  cases m <;> simp only [tag,Bool.false_eq_true,ite_false,ite_true,Machine.accepts,computeNode ctx,Ops.branch]
  all_goals
    simp only [Machine.Laws.zero_num mach.ops,Machine.Laws.succ_num,
      show natOps.succ 0 = 1 from rfl,selTag ctx]
    simp [← Machine.Laws.zero_num mach.ops,max_zero_iff ctx,max_le ctx,and_assoc,and_left_comm,and_comm]

lemma read_iff (x : NumE) (s h v : A) :
    readVar mach s h x v ↔ read E o (Z).val (mach.ops.left x).val (mach.ops.right x).val s h v := by
  constructor
  · rintro ⟨i,⟨rfl,g⟩|⟨rfl,g⟩⟩
    · rw [ctx.Lw.fst,ctx.Lw.snd]; exact .inl ⟨rfl,g⟩
    · rw [ctx.Lw.fst,ctx.Lw.snd]; exact .inr ⟨rfl,i.val,i.property,ctx.Lw.next i,g⟩
  unfold read
  simp only [Subtype.val_inj]
  rintro (⟨a,g⟩|⟨b,j,hj,t,g⟩)
  · exact ⟨mach.ops.right x,.inl ⟨by rw [← a,ctx.Lw.rebuild],g⟩⟩
  have eq := (nextSpec ctx ⟨j,hj⟩ (mach.ops.left x)).mp t
  exact ⟨⟨j,hj⟩,.inr ⟨by rw [← eq,← b,ctx.Lw.rebuild],g⟩⟩

variable {m e r : A}

lemma holds_at (gr : Graph mach false m e m r)
    {n : NumE} (c : NumE) {s h : A} (hs : finiteSeq E m o s) (hh : finiteSeq E m n.val h) :
    Holds E r c.val s h ↔ mach.accepts false n c ∧ Step mach m e m r n c s h := by
  refine ⟨fun q => ?_,fun q => (holdsStep ctx gr q.1 hs hh).mpr q.2⟩
  obtain ⟨_,_,k,hk,u,g⟩ := (readRows ctx (F := fun _ => True) gr c s h).mp q
  have eq : k = n := Subtype.ext ((((finiteSequences E ctx.H o ctx.ho m).2 _ n.property).2 h hh).1 _ u.1)
  subst k
  exact ⟨hk,g⟩

lemma edge_iff (eg : Core.Forcing.membershipGraph E m e) {x y : A}
    (hx : E x m) (hy : E y m) : graphValue E e x y ↔ E x y := by
  constructor
  · rintro ⟨z,hz,p⟩
    obtain ⟨a,b,_,_,v,q⟩ := (eg z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E ctx.H _ _ _ _ _ _ p q).mp rfl
    exact v
  intro xy
  obtain ⟨z,p,_⟩ := pairExists E ctx.H x y
  exact ⟨z,(eg z).mpr ⟨x,y,hx,hy,xy,p⟩,p⟩

def atomicOp (mach : Machine E o) (b : Bool) (x y : NumE) : Op A :=
  .atom b (mach.ops.left x).val (mach.ops.right x).val (mach.ops.left y).val (mach.ops.right y).val

lemma atom_branch (eg : Core.Forcing.membershipGraph E m e) (n x y : NumE)
    (b : Bool) {s h : A} (hs : finiteSeq E m o s) (hh : finiteSeq E m n.val h) :
    Branch mach m e m r n s h (mach.ops.num (tag b)) x y ↔
      runOp E o (Z).val n.val m r s h (atomicOp mach b x y) := by
  have into {i : NumE} {v : A} (a : readVar mach s h i v) : E v m := by
    obtain ⟨j,⟨_,g⟩|⟨_,g⟩⟩ := a
    · exact hs.2 _ _ g
    · exact hh.2 _ _ g
  cases b <;> simp [Branch,ctx.Lw.inject.eq_iff,tag,atomicOp,runOp,← read_iff ctx]
  refine exists_congr fun v => and_congr_right fun hv => exists_congr fun w =>
    and_congr_right fun hw => edge_iff ctx eg (into hv) (into hw)

lemma imp_branch (n x y : NumE) (s h : A) :
    Branch mach m e m r n s h (mach.ops.num 3) x y ↔
      runOp E o (Z).val n.val m r s h (.imp x.val y.val) := by
  simp [Branch,ctx.Lw.inject.eq_iff,runOp]

lemma all_branch (n x y : NumE) (s h : A) :
    Branch mach m e m r n s h (mach.ops.num 4) x y ↔
      runOp E o (Z).val n.val m r s h (.all x.val) := by
  simp [Branch,ctx.Lw.inject.eq_iff,runOp]

lemma appended_seq {n : NumE} {h v g : A}
    (hh : finiteSeq E m n.val h) (vm : E v m) (p : appended E h n.val v g) :
    finiteSeq E m (S n).val g := by
  obtain ⟨a,⟨t,u⟩,_⟩ := (((finiteSequences E ctx.H o ctx.ho m).2 _ n.property).2 h hh).2.2
    v vm _ (ctx.Lw.next n)
  have eq : a = g := extSet ctx.H fun j => (t j).trans (p j).symm
  exact eq ▸ u

def matchesAt (E : A → A → Prop) (o n m r t c d : A) :=
  ∀ s h, finiteSeq E m o s → finiteSeq E m n h →
    (Holds E r c s h ↔ Holds E t d s h)

lemma false_column (gr : Graph mach false m e m r) (n c : NumE)
    (bad : ¬ mach.accepts false n c) :
    describes E o (Z).val n.val m r c.val .bot := by
  intro s h hs hh
  exact iff_of_false (fun q => bad ((holds_at ctx gr c hs hh).mp q).1) id

lemma bottom (gr : Graph mach false m e m r) (n : NumE) :
    describes E o (Z).val n.val m r (Z).val .bot :=
  fun s h _ _ => iff_of_false (botFalse ctx gr s h) id

omit [Nonempty A] ctx in
lemma match_imp {t a b i j : A} {n : NumE}
    (x : matchesAt E o n.val m r t a i) (y : matchesAt E o n.val m r t b j)
    (s h : A) (hs : finiteSeq E m o s) (hh : finiteSeq E m n.val h) :
    runOp E o (Z).val n.val m r s h (.imp a b) ↔
    runOp E o (Z).val n.val m t s h (.imp i j) :=
  imp_congr (x s h hs hh) (y s h hs hh)

lemma match_all {t a i : A} (n : NumE)
    (x : matchesAt E o (S n).val m r t a i)
    (s h : A) (hs : finiteSeq E m o s) (hh : finiteSeq E m n.val h) :
    runOp E o (Z).val n.val m r s h (.all a) ↔ runOp E o (Z).val n.val m t s h (.all i) :=
  forall_congr' fun _ => imp_congr_right fun vm => exists_congr fun g =>
    and_congr_right fun p => x s g hs (appended_seq ctx hh vm p)

variable {X H f g t : A}
lemma normalize (gx : Graph mach false X f X r) (gh : Graph mach false H g H t)
    (n c : NumE) :
    ∃ d : NumE, mach.accepts false n d ∧ matchesAt E o n.val X r r c.val d.val ∧
      matchesAt E o n.val H t t c.val d.val := by
  by_cases a : mach.accepts false n c
  · exact ⟨c,a,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  refine ⟨Z,ac_zero ctx n,?_,?_⟩
  · exact fun s h hs hh => (false_column ctx gx n c a s h hs hh).trans
      (bottom ctx gx n s h hs hh).symm
  exact fun s h hs hh => (false_column ctx gh n c a s h hs hh).trans
    (bottom ctx gh n s h hs hh).symm

lemma actual_closed (gx : Graph mach false X f X r) (gh : Graph mach false H g H t)
    (ex : Core.Forcing.membershipGraph E X f) (eh : Core.Forcing.membershipGraph E H g) :
    closed E o (Z).val X H r t := by
  intro k hk
  let n : NumE := ⟨k,hk⟩
  refine ⟨⟨_,(Z).property,bottom ctx gx n,bottom ctx gh n⟩,?_,?_,?_⟩
  · intro a ha i hi ai b hb j hj bj m'
    let x := mach.ops.pair ⟨a,ha⟩ ⟨i,hi⟩
    let y := mach.ops.pair ⟨b,hb⟩ ⟨j,hj⟩
    have ac := (ac_atom ctx m' n x y).mpr (by
      simp only [x,y,ctx.Lw.fst,ctx.Lw.snd]; exact ⟨ai,bj⟩)
    have step {m e u : A} (gr : Graph mach false m e m u) (eg : Core.Forcing.membershipGraph E m e) :
        describes E o (Z).val k m u (node (tag m') x y).val (.atom m' a i b j) := by
      intro s h hs hh
      have r₀ := atom_branch ctx (r := u) eg n x y m' hs hh
      unfold atomicOp at r₀
      simp only [x,y,ctx.Lw.fst,ctx.Lw.snd] at r₀
      exact (holdsStep ctx gr ac hs hh).trans ((nodeBranch ctx _ _ _).trans r₀)
    exact ⟨_,(node (tag m') x y).property,step gx ex,step gh eh⟩
  · intro a ha b hb
    obtain ⟨x,hx,xr,xt⟩ := normalize ctx gx gh n ⟨a,ha⟩
    obtain ⟨y,hy,yr,yt⟩ := normalize ctx gx gh n ⟨b,hb⟩
    have ac := (ac_imp ctx n x y).mpr ⟨hx,hy⟩
    have step {m e u : A} (gr : Graph mach false m e m u)
        (i : matchesAt E o k m u u a x.val) (j : matchesAt E o k m u u b y.val) :
        describes E o (Z).val k m u (node 3 x y).val (.imp a b) := by
      intro s h hs hh
      exact (holdsStep ctx gr ac hs hh).trans ((nodeBranch ctx _ _ _).trans
        ((imp_branch ctx n x y s h).trans (match_imp (mach := mach) (n := n) i j s h hs hh).symm))
    exact ⟨_,(node 3 x y).property,step gx xr yr,step gh xt yt⟩
  intro a ha
  obtain ⟨x,hx,xr,xt⟩ := normalize ctx gx gh (S n) ⟨a,ha⟩
  have ac := (ac_all ctx n x).mpr hx
  have step {m e u : A} (gr : Graph mach false m e m u)
      (i : matchesAt E o (S n).val m u u a x.val) :
      describes E o (Z).val k m u (node 4 x Z).val (.all a) := by
    intro s h hs hh
    exact (holdsStep ctx gr ac hs hh).trans ((nodeBranch ctx _ _ _).trans
      ((all_branch ctx n x Z s h).trans (match_all ctx n i s h hs hh).symm))
  exact ⟨_,(node 4 x Z).property,step gx xr,step gh xt⟩

def copied (E : A → A → Prop) (o X H r t u v n c : A) :=
  ∃ i, E i o ∧ matchesAt E o n X r u c i ∧ matchesAt E o n H t v c i

variable {u v : A}
omit [Nonempty A] ctx in
lemma copy_bot (cl : closed E o (Z).val X H u v) (n c : NumE)
    (x : describes E o (Z).val n.val X r c.val .bot)
    (y : describes E o (Z).val n.val H t c.val .bot) :
    copied E o X H r t u v n.val c.val := by
  obtain ⟨a,ha,ax,ay⟩ := (cl _ n.property).1
  exact ⟨a,ha,fun s h hs hh => (x s h hs hh).trans (ax s h hs hh).symm,
    fun s h hs hh => (y s h hs hh).trans (ay s h hs hh).symm⟩

lemma no_unary (n x y : NumE) : ¬ mach.accepts false n (node 2 x y) := by
  have q : mach.compute .usesUnary Z Z (node 2 x y) = S Z := by
    rw [computeNode ctx,Ops.branch]
    simp only [Machine.Laws.zero_num mach.ops,Machine.Laws.succ_num,
      show natOps.succ 0 = 1 from rfl,selTag ctx]
    simp
  intro a
  have b := a.2.2.resolve_left (by decide)
  exact (base ctx).nz _ (q.symm.trans b)

lemma depth_lt (x y : NumE) : depth mach x ≺ depth mach (node 3 x y) ∧
    depth mach y ≺ depth mach (node 3 x y) := by
  rw [(node3 ctx _ _).1]
  by_cases h : depth mach x ≺ depth mach y
  · rw [(ctx.Lw.maximum _ _).1 h]
    exact ⟨((base ctx).ltS _ _).mpr (.inl h),(base ctx).self _⟩
  rw [(ctx.Lw.maximum _ _).2 h]
  exact ⟨(base ctx).self _,((base ctx).ltS _ _).mpr (leCases ctx h)⟩

set_option maxHeartbeats 800000 in
lemma copy_step (gx : Graph mach false X f X r) (gh : Graph mach false H g H t)
    (ex : Core.Forcing.membershipGraph E X f) (eh : Core.Forcing.membershipGraph E H g)
    (cl : closed E o (Z).val X H u v) (c n : NumE)
    (ih : ∀ a : NumE, depth mach a ≺ depth mach c → ∀ b : NumE,
      copied E o X H r t u v b.val a.val) :
    copied E o X H r t u v n.val c.val := by
  by_cases ac : mach.accepts false n c
  case neg => exact copy_bot (mach := mach) cl n c (false_column ctx gx n c ac) (false_column ctx gh n c ac)
  rcases (base ctx).casesN c with eq|⟨p,eq⟩
  · subst c
    exact copy_bot (mach := mach) cl n Z (bottom ctx gx n) (bottom ctx gh n)
  let a := mach.ops.left p
  let x := mach.ops.left (mach.ops.right p)
  let y := mach.ops.right (mach.ops.right p)
  have e : c = mach.ops.mkNode a x y := by
    unfold a x y Ops.mkNode
    rw [ctx.Lw.rebuild,ctx.Lw.rebuild]
    exact eq
  rw [e] at ac ih ⊢
  have atom (b : Bool) (tagEq : a = mach.ops.num (tag b)) :
      copied E o X H r t u v n.val (mach.ops.mkNode a x y).val := by
    rw [tagEq] at ac ⊢
    obtain ⟨h₁,h₂⟩ := (ac_atom ctx b n x y).mp ac
    obtain ⟨i,hi,j,k⟩ := (cl _ n.property).2.1 _ (mach.ops.left x).property
      _ (mach.ops.right x).property h₁ _ (mach.ops.left y).property _ (mach.ops.right y).property h₂ b
    refine ⟨i,hi,?_,?_⟩
    · intro s h hs hh
      exact (holdsStep ctx gx ac hs hh).trans ((nodeBranch ctx _ _ _).trans
        ((atom_branch ctx ex n x y b hs hh).trans (j s h hs hh).symm))
    intro s h hs hh
    exact (holdsStep ctx gh ac hs hh).trans ((nodeBranch ctx _ _ _).trans
      ((atom_branch ctx eh n x y b hs hh).trans (k s h hs hh).symm))
  by_cases e₀ : a = mach.ops.num 0
  · exact atom false e₀
  by_cases e₁ : a = mach.ops.num 1
  · exact atom true e₁
  by_cases e₂ : a = mach.ops.num 2
  · rw [e₂] at ac
    exact (no_unary ctx n x y ac).elim
  by_cases e₃ : a = mach.ops.num 3
  · rw [e₃] at ac ih ⊢
    obtain ⟨i,hi,ix,it⟩ := ih x (depth_lt ctx x y).1 n
    obtain ⟨j,hj,jx,jt⟩ := ih y (depth_lt ctx x y).2 n
    obtain ⟨d,hd,dx,dt⟩ := (cl _ n.property).2.2.1 i hi j hj
    refine ⟨d,hd,?_,?_⟩
    · intro s h hs hh
      exact (holdsStep ctx gx ac hs hh).trans ((nodeBranch ctx _ _ _).trans
        ((imp_branch ctx n x y s h).trans ((match_imp (mach := mach) (n := n) ix jx s h hs hh).trans
          (dx s h hs hh).symm)))
    intro s h hs hh
    exact (holdsStep ctx gh ac hs hh).trans ((nodeBranch ctx _ _ _).trans
      ((imp_branch ctx n x y s h).trans ((match_imp (mach := mach) (n := n) it jt s h hs hh).trans
        (dt s h hs hh).symm)))
  by_cases e₄ : a = mach.ops.num 4
  · rw [e₄] at ac ih ⊢
    have lt : depth mach x ≺ depth mach (node 4 x y) := by
      rw [(node4 ctx _ _).1]; exact (base ctx).self _
    obtain ⟨i,hi,ix,it⟩ := ih x lt (S n)
    obtain ⟨d,hd,dx,dt⟩ := (cl _ n.property).2.2.2 i hi
    refine ⟨d,hd,?_,?_⟩
    · intro s h hs hh
      exact (holdsStep ctx gx ac hs hh).trans ((nodeBranch ctx _ _ _).trans
        ((all_branch ctx n x y s h).trans ((match_all ctx n ix s h hs hh).trans
          (dx s h hs hh).symm)))
    intro s h hs hh
    exact (holdsStep ctx gh ac hs hh).trans ((nodeBranch ctx _ _ _).trans
      ((all_branch ctx n x y s h).trans ((match_all ctx n it s h hs hh).trans
        (dt s h hs hh).symm)))
  have bad {m e r : A} (gr : Graph mach false m e m r) :
      describes E o (Z).val n.val m r (mach.ops.mkNode a x y).val .bot := by
    intro s h hs hh
    rw [holdsStep ctx gr ac hs hh,nodeBranch ctx]
    simp [Branch,e₀,e₁,e₂,e₃,e₄,runOp]
  exact copy_bot (mach := mach) cl n _ (bad gx) (bad gh)

def matchesF (o n m r t c d : α) :=
  univ (univ ((mapEntry (u2 o) (u2 m) v1).imp ((mapEntry (u2 n) (u2 m) v0).imp
    ((holds (u2 r) (u2 c) v1 v0).iff (holds (u2 t) (u2 d) v1 v0)))))

def copiedF (o X H r t u v n c : α) :=
  bex o (matchesF (some o) (some n) (some X) (some r) (some u) (some c) v0 ⊓
    matchesF (some o) (some n) (some H) (some t) (some v) (some c) v0)

def belowF (K : Programs) (o z X H r t u v i : α) :=
  ball o ((exist (Core.Truth.test K .depth (u2 o) (u2 z) v1 v0 ⊓ mem v0 (u2 i))).imp
    (ball (some o) (copiedF (u2 o) (u2 X) (u2 H) (u2 r) (u2 t) (u2 u) (u2 v) v0 v1)))

def copiesBelow (mach : Machine E o) (X H r t u v : A) (i : NumE) :=
  ∀ c : NumE, depth mach c ≺ i → ∀ n : NumE, copied E o X H r t u v n.val c.val

open Codes.Compiler
lemma copy_all (gx : Graph mach false X f X r) (gh : Graph mach false H g H t)
    (ex : Core.Forcing.membershipGraph E X f) (eh : Core.Forcing.membershipGraph E H g)
    (cl : closed E o (Z).val X H u v) (c n : NumE) :
    copied E o X H r t u v n.val c.val := by
  suffices h : ∀ i, copiesBelow mach X H r t u v i from
    h (S (depth mach c)) c ((base ctx).self _) n
  refine indN (base ctx) (copiesBelow mach X H r t u v)
    (belowF K (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7) v0)
    ![o,(Z).val,X,H,r,t,u,v] ?_ ?_ ?_
  · intro i
    have rep := ctx.R
    unfold Machine.represents at rep
    have spec {α : Type} (s : α → A) (a z X H r t u v d : α) (ha : s a = o) (hz : s z = (Z).val)
        (hd : s d = i.val) :
        Core.satisfies E (belowF K a z X H r t u v d) s ↔
          copiesBelow mach (s X) (s H) (s r) (s t) (s u) (s v) i := by
      simp only [belowF,Core.ball,sat_all,sat_imp,sat_ex,sat_inf,Core.Truth.test,
        show @operation = @call from rfl,call_clause,memClause,Option.elim,ha,hz,hd,
        subAll (E := E) (o := o),rep,Machine.exec,exists_eq_left,copiesBelow,depth,
        copiedF,Core.bex,matchesF,satMap ctx,sat_iff,satHolds,copied,matchesAt]
    exact spec _ _ _ _ _ _ _ _ _ _ rfl rfl rfl
  · exact fun _ lt => (ctx.Lw.empty _ lt).elim
  intro i ih a lt b
  apply copy_step ctx gx gh ex eh cl a b
  intro x hx
  exact ih x (small ctx hx (downward ctx lt))

lemma edge_exists (m : A) (ne : ¬ voidSet E m) :
    ∃ e, Core.Forcing.membershipGraph E m e ∧ StructureOK E false m e m := by
  obtain ⟨e,ok,edge,_⟩ := setSatGuard E ctx.H o ctx.ho mach K ctx.Lw ctx.R m ne
  refine ⟨e,?_,ok⟩
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,p⟩ := ok.2.1 z hz
    exact ⟨x,y,hx,hy,(edge x y hx hy).mp ⟨z,hz,p⟩,p⟩
  rintro ⟨x,y,hx,hy,xy,p⟩
  obtain ⟨a,ha,q⟩ := (edge x y hx hy).mpr xy
  exact ((pairEquality E ctx.H _ _ _ _ _ _ q p).mpr ⟨rfl,rfl⟩) ▸ ha

lemma empty_seq (m : A) : finiteSeq E m (Z).val (Z).val := by
  have none : ∀ x y, ¬ graphValue E (Z).val x y :=
    fun _ _ ⟨a,h,_⟩ => ctx.Lw.empty a h
  exact ⟨⟨⟨fun x => iff_of_false (ctx.Lw.empty x) (fun ⟨y,h⟩ => none x y h),
    fun x hx => (ctx.Lw.empty x hx).elim⟩,fun x hx => (ctx.Lw.empty x hx).elim⟩,
    fun x y h => (none x y h).elim⟩

lemma elem_iff (sub : Core.Truth.Sub E false X f X H g H) :
    Core.satisfies E (Core.Truth.elementary K 0 1 2 3) ![X,f,H,g] ↔
      TotalAgreement mach K false X f X H g H := by
  unfold Core.Truth.elementary inclusion
  rw [Codes.sat_inf,subSpec,withOmega ctx]
  refine (and_iff_right sub).trans ?_
  exact agreementSpec ctx false (fun i : Option (Option (Fin 4)) => i.elim (Z).val (fun j => j.elim o ![X,f,H,g])) v1 v0 (u2 0) (u2 1) (u2 0) (u2 2) (u2 3) (u2 2) rfl rfl sub

lemma forward (gx : Graph mach false X f X r) (gh : Graph mach false H g H t)
    (sub : Core.Truth.Sub E false X f X H g H)
    (ag : TotalAgreement mach K false X f X H g H) :
    agrees E o (Z).val X r t := by
  intro a ha s hs
  let c : NumE := ⟨a,ha⟩
  by_cases ac : mach.accepts false Z c
  · exact (trueSpec ctx sub.1 gx _ _).symm.trans
      ((ag c ac s hs).trans (trueSpec ctx sub.2.1 gh _ _))
  have sh : finiteSeq E H o s := ⟨hs.1,fun i y h => sub.2.2.1 y (hs.2 i y h)⟩
  exact (false_column ctx gx Z c ac s _ hs (empty_seq ctx X)).trans
    (false_column ctx gh Z c ac s _ sh (empty_seq ctx H)).symm

lemma reverse (cert : certificate E o (Z).val X H) :
    ∃ f g, Core.Forcing.membershipGraph E X f ∧ Core.Forcing.membershipGraph E H g ∧
      Core.satisfies E (Core.Truth.elementary K 0 1 2 3) ![X,f,H,g] := by
  obtain ⟨⟨a,ax⟩,inc,u,v,cl,ag⟩ := cert
  obtain ⟨f,ex,sx⟩ := edge_exists ctx X (fun z => z _ ax)
  obtain ⟨g,eh,sh⟩ := edge_exists ctx H (fun z => z _ (inc a ax))
  have sub : Core.Truth.Sub E false X f X H g H := by
    refine ⟨sx,sh,inc,fun x hx => ⟨fun h => by contradiction,fun y hy => ?_⟩⟩
    exact (edge_iff ctx ex hx hy).trans (edge_iff ctx eh (inc _ hx) (inc _ hy)).symm
  refine ⟨f,g,ex,eh,(elem_iff ctx sub).mpr ?_⟩
  obtain ⟨r,gx,_⟩ := graphExists ctx false X f X
  obtain ⟨t,gh,_⟩ := graphExists ctx false H g H
  intro c _ s hs
  obtain ⟨i,hi,j,k⟩ := copy_all ctx gx gh ex eh cl c Z
  have hH : finiteSeq E H o s := ⟨hs.1,fun i y h => inc y (hs.2 i y h)⟩
  exact (trueSpec ctx sx gx _ _).trans ((j s _ hs (empty_seq ctx X)).trans
    ((ag i hi s hs).trans ((k s _ hH (empty_seq ctx H)).symm.trans
      (trueSpec ctx sh gh _ _).symm)))

end Arithmetic

def Op.map {U : Type u} {V : Type w} (f : U → V) : Op U → Op V
  | .bot => .bot
  | .atom m a i b j => .atom m (f a) (f i) (f b) (f j)
  | .imp x y => .imp (f x) (f y)
  | .all x => .all (f x)

section Transport
open Local
variable {k w₀ Y : A} (d : Data E k w₀) (l : ∀ x, E x Y ↔ HProof.good E k x)
local notation "U" => Elem E Y
local notation "eY" => inner E Y
include d l

lemma next_iff (x y : U) : nextSet eY x y ↔ nextSet E x.val y.val := by
  constructor
  · intro h t
    constructor
    · intro ht
      exact ((h ⟨t,HProof.tr d l _ y.property _ ht⟩).mp ht).imp id (congrArg Subtype.val)
    rintro (ht|rfl)
    · exact (h ⟨t,HProof.tr d l _ x.property _ ht⟩).mpr (.inl ht)
    exact (h x).mpr (.inr rfl)
  exact fun h t => (h t.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)

lemma read_iff_inner (o z a i s h v : U) :
    read eY o z a i s h v ↔ read E o.val z.val a.val i.val s.val h.val v.val := by
  unfold read
  exact or_congr (and_congr Subtype.ext_iff (valueIff d l _ _ _))
    (and_congr Subtype.ext_iff (bounded_ex d l fun j _ =>
      and_congr (next_iff d l j a) (valueIff d l h j v)))

lemma read_in {o z a i v : A} {s h : U}
    (q : read E o z a i s.val h.val v) : E v Y := by
  rcases q with ⟨_,f⟩|⟨_,_,_,_,g⟩
  · exact (values d l s.property f).2
  exact (values d l h.property g).2

lemma op_iff (o z n m r s h : U) (p : Op U) :
    runOp eY o z n m r s h p ↔
      runOp E o.val z.val n.val m.val r.val s.val h.val (p.map Subtype.val) := by
  cases p with
  | bot => rfl
  | imp x y => exact imp_congr (holdsAbs d l r x s h) (holdsAbs d l r y s h)
  | all x =>
    simp only [Op.map,runOp]
    refine bounded_all d l fun v _ => ?_
    constructor
    · rintro ⟨g,p,t⟩
      exact ⟨g.val,(appendAbs d l _ _ _ _).mp p,(holdsAbs d l _ _ _ _).mp t⟩
    rintro ⟨g,p,t⟩
    let b : U := ⟨g,lastIn d l r.property t⟩
    exact ⟨b,(appendAbs d l _ _ _ _).mpr p,(holdsAbs d l _ _ _ _).mpr t⟩
  | atom b a i c j =>
    have rel (x y : U) :
        (if b then eY x y else x = y) ↔ (if b then E x.val y.val else x.val = y.val) := by
      cases b
      · exact Subtype.ext_iff
      · rfl
    constructor
    · rintro ⟨x,y,q,t,f⟩
      exact ⟨x.val,y.val,(read_iff_inner d l _ _ _ _ _ _ _).mp q,
        (read_iff_inner d l _ _ _ _ _ _ _).mp t,(rel x y).mp f⟩
    rintro ⟨x,y,q,t,f⟩
    let u : U := ⟨x,read_in d l (s := s) (h := h) q⟩
    let v : U := ⟨y,read_in d l (s := s) (h := h) t⟩
    exact ⟨u,v,(read_iff_inner d l _ _ _ _ _ _ _).mpr q,
      (read_iff_inner d l _ _ _ _ _ _ _).mpr t,(rel u v).mpr f⟩

lemma desc_iff (o z n m r c : U) (p : Op U) :
    describes eY o z n m r c p ↔
      describes E o.val z.val n.val m.val r.val c.val (p.map Subtype.val) := by
  have eq (s h : U) := iff_congr (holdsAbs d l r c s h) (op_iff d l o z n m r s h p)
  constructor
  · intro f s h hs hh
    let a : U := ⟨s,seqIn d l m.property o.property hs⟩
    let b : U := ⟨h,seqIn d l m.property n.property hh⟩
    exact (eq a b).mp (f a b ((seqAbs d l m o a).mpr hs) ((seqAbs d l m n b).mpr hh))
  exact fun f s h hs hh => (eq s h).mpr (f _ _ ((seqAbs d l m o s).mp hs) ((seqAbs d l m n h).mp hh))

lemma has_iff (o z n X H r t : U) (p : Op U) :
    hasColumn eY o z n X H r t p ↔
      hasColumn E o.val z.val n.val X.val H.val r.val t.val (p.map Subtype.val) :=
  bounded_ex d l fun c _ => and_congr (desc_iff d l o z n X r c p) (desc_iff d l o z n H t c p)

lemma closed_iff (o z X H r t : U) :
    closed eY o z X H r t ↔ closed E o.val z.val X.val H.val r.val t.val := by
  have adm (n a i : U) : admissible eY z n a i ↔ admissible E z.val n.val a.val i.val :=
    and_congr (or_congr Subtype.ext_iff Subtype.ext_iff) Iff.rfl
  unfold closed
  refine bounded_all d l fun n _ => and_congr (has_iff d l o z n X H r t .bot)
    (and_congr ?_ (and_congr ?_ ?_))
  · exact bounded_all d l fun a _ => bounded_all d l fun i _ => imp_congr (adm n a i)
      (bounded_all d l fun b _ => bounded_all d l fun j _ => imp_congr (adm n b j)
        (forall_congr' fun m => has_iff d l o z n X H r t (.atom m a i b j)))
  · exact bounded_all d l fun x _ => bounded_all d l fun y _ => has_iff d l o z n X H r t (.imp x y)
  exact bounded_all d l fun x _ => has_iff d l o z n X H r t (.all x)

lemma agrees_iff (o z X r t : U) :
    agrees eY o z X r t ↔ agrees E o.val z.val X.val r.val t.val := by
  unfold agrees
  refine bounded_all d l fun c _ => ?_
  have eq (s : U) := iff_congr (holdsAbs d l r c s z) (holdsAbs d l t c s z)
  constructor
  · intro f s hs
    let a : U := ⟨s,seqIn d l X.property o.property hs⟩
    exact (eq a).mp (f a ((seqAbs d l X o a).mpr hs))
  exact fun f s hs => (eq s).mpr (f _ ((seqAbs d l X o s).mp hs))
end Transport

section InLevel
variable {k r o Y H : A} (d : Data E k o) (l : ∀ x, E x H ↔ HProof.good E k x)
  (a : Data E r o) (b : ∀ x, E x Y ↔ HProof.good E r x)
include d l a b

lemma graph_in {mach : Machine E o} {X f t : A} (hy : E H Y) (inc : setIncl E X H)
    (gr : Graph mach false X f X t) : E t Y := by
  obtain ⟨W,sw,cover⟩ := keys_bounded d l inc (sm a b hy)
  have tw : setIncl E t W := by
    intro i hi
    obtain ⟨n,c,_,_,s,h,key,hs,hh,_⟩ := (gr i).mp hi
    exact cover n c s h i hs hh key
  apply close a b (HProof.sub a tw sw)
  intro i hi
  obtain ⟨n,c,_,_,s,h,⟨j,p,q⟩,hs,hh,_⟩ := (gr i).mp hi
  have xy := close a b (HProof.sub a inc (sm a b hy)) (fun x hx => HProof.tr a b _ hy _ (inc x hx))
  have oh := omegaIn a b
  exact kp a b (HProof.tr a b _ oh _ c.property)
    (kp a b (seqIn a b xy oh hs) (seqIn a b xy (HProof.tr a b _ oh _ n.property) hh) p) q

lemma in_level (J : SyntaxPrograms.{w}) (x h : Elem E Y) (hh : h.val = H)
    {mach : Machine E o} (ctx : Core.Truth.Context mach J.val)
    (w z : Elem E Y) (wo : w.val = o) (zz : z.val = mach.ops.zero.val) :
    certificate (inner E Y) w z x h ↔ Local.elementary E J x.val H := by
  subst H
  have tr := HProof.tr a b
  constructor
  · rintro ⟨⟨p,px⟩,inc,u,v,cl,ag⟩
    have c := (closed_iff a b _ _ _ _ _ _).mp cl
    have g := (agrees_iff a b _ _ _ _ _).mp ag
    rw [wo,zz] at c g
    exact reverse ctx (X := x.val) (H := h.val) ⟨⟨p.val,px⟩,
      fun j hj => inc ⟨j,tr _ x.property _ hj⟩ hj,u.val,v.val,c,g⟩
  rintro ⟨f,g,ef,eg,el⟩
  have sub : Core.Truth.Sub E false x.val f x.val h.val g h.val := by
    unfold Core.Truth.elementary inclusion at el
    rw [Codes.sat_inf,subSpec] at el
    exact el.1
  obtain ⟨j,hj⟩ := not_forall.mp sub.1.1
  have jx := not_not.mp hj
  obtain ⟨s,gs,_⟩ := graphExists ctx false x.val f x.val
  obtain ⟨t,gt,_⟩ := graphExists ctx false h.val g h.val
  have sy := graph_in d l a b h.property sub.2.2.1 gs
  have ty := graph_in d l a b h.property (fun _ i => i) gt
  refine ⟨⟨⟨j,tr _ x.property _ jx⟩,jx⟩,fun i hi => sub.2.2.1 _ hi,⟨s,sy⟩,⟨t,ty⟩,
    (closed_iff a b _ _ _ _ _ _).mpr ?_,(agrees_iff a b _ _ _ _ _).mpr ?_⟩
  · rw [wo,zz]
    exact actual_closed ctx gs gt ef eg
  rw [wo,zz]
  exact forward ctx gs gt sub ((elem_iff ctx sub).mp el)
end InLevel

section Syntax
open Codes.Compiler
open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

def seqF (m n s : α) :=
  functionGraph s n ⊓ univ (univ ((Core.eval (u2 s) v1 v0).imp (mem v0 (u2 m))))

lemma seq_real (v : α → A) (m n s : α) :
    Core.satisfies E (seqF m n s) v ↔ finiteSeq E (v m) (v n) (v s) := by
  rw [seqF,sat_inf,sat_all]
  have fn : Core.satisfies E (functionGraph s n) v ↔ graphOn E (v s) (v n) := realGraph _ _ _
  simp only [fn,sat_all,sat_imp,sat_eval,memClause,Option.elim,finiteSeq]

def readF (o z a i s h v : α) :=
  (Core.eq a z ⊓ Core.eval s i v) ⊔
    (Core.eq i z ⊓ bex o (Core.successor v0 (some a) ⊓ Core.eval (some h) v0 (some v)))

lemma read_real (v : α → A) (o z a i s h x : α) :
    Core.satisfies E (readF o z a i s h x) v ↔
      read E (v o) (v z) (v a) (v i) (v s) (v h) (v x) := by
  simp only [readF,sat_or,sat_inf,sat_eq,sat_eval,Core.bex,sat_ex,memClause,sat_succ,
    Option.elim,read]

def opF (o z n m r s h : α) : Op α → Form α
  | .bot => ⊥
  | .atom b a i a' j => exist (exist (
      readF (u2 o) (u2 z) (u2 a) (u2 i) (u2 s) (u2 h) v1 ⊓
      (readF (u2 o) (u2 z) (u2 a') (u2 j) (u2 s) (u2 h) v0 ⊓
        (if b then mem v1 v0 else Core.eq v1 v0))))
  | .imp x y => (holds r x s h).imp (holds r y s h)
  | .all x => universalRow m r n s h x

lemma op_real (v : α → A) (o z n m r s h : α) (p : Op α) :
    Core.satisfies E (opF o z n m r s h p) v ↔
      runOp E (v o) (v z) (v n) (v m) (v r) (v s) (v h) (p.map v) := by
  cases p with
  | bot => rfl
  | imp x y => rw [opF,sat_imp,satHolds,satHolds]; rfl
  | atom b a i c j =>
    cases b <;> simp only [opF,Op.map,runOp,sat_ex,sat_inf,read_real,Option.elim,
      Bool.false_eq_true,ite_false,ite_true,memClause,sat_eq]
  | all x =>
    simp only [opF,Op.map,runOp,universalRow,Core.ball,appendForm,sat_all,sat_imp,sat_ex,
      sat_inf,sat_iff,sat_or,memClause,sat_pair,satHolds,Option.elim,appended]

def descF (o z n m r c : α) (p : Op α) :=
  univ (univ ((seqF (u2 m) (u2 o) v1).imp ((seqF (u2 m) (u2 n) v0).imp
    ((holds (u2 r) (u2 c) v1 v0).iff
      (opF (u2 o) (u2 z) (u2 n) (u2 m) (u2 r) v1 v0 (p.map (some ∘ some)))))))

lemma desc_real (v : α → A) (o z n m r c : α) (p : Op α) :
    Core.satisfies E (descF o z n m r c p) v ↔
      describes E (v o) (v z) (v n) (v m) (v r) (v c) (p.map v) := by
  simp only [descF,sat_all,sat_imp,seq_real,sat_iff,satHolds,op_real,Option.elim,describes]
  cases p <;> rfl

def hasF (o z n X H r t : α) (p : Op α) :=
  bex o (descF (some o) (some z) (some n) (some X) (some r) v0 (p.map some) ⊓
    descF (some o) (some z) (some n) (some H) (some t) v0 (p.map some))

lemma has_real (v : α → A) (o z n X H r t : α) (p : Op α) :
    Core.satisfies E (hasF o z n X H r t p) v ↔
      hasColumn E (v o) (v z) (v n) (v X) (v H) (v r) (v t) (p.map v) := by
  simp only [hasF,Core.bex,sat_ex,sat_inf,memClause,desc_real,Option.elim,hasColumn]
  cases p <;> rfl

def admF (z n a i : α) := (Core.eq a z ⊔ Core.eq i z) ⊓ (mem n a).not

lemma adm_real (v : α → A) (z n a i : α) :
    Core.satisfies E (admF z n a i) v ↔ admissible E (v z) (v n) (v a) (v i) := by
  simp only [admF,sat_inf,sat_or,sat_eq,sat_not,memClause,admissible]

local notation "u4" x:max => some (some (some (some (x))))

def atomsF (o z n X H r t : α) : Form α :=
  ball o (ball (some o) ((admF (u2 z) (u2 n) v1 v0).imp
    (ball (u2 o) (ball (u3 o) ((admF (u4 z) (u4 n) v1 v0).imp
      (hasF (u4 o) (u4 z) (u4 n) (u4 X) (u4 H) (u4 r) (u4 t) (.atom false v3 v2 v1 v0) ⊓
       hasF (u4 o) (u4 z) (u4 n) (u4 X) (u4 H) (u4 r) (u4 t) (.atom true v3 v2 v1 v0)))))))

def closedAtF (o z n X H r t : α) : Form α :=
  hasF o z n X H r t .bot ⊓ (atomsF o z n X H r t ⊓
    (ball o (ball (some o) (hasF (u2 o) (u2 z) (u2 n) (u2 X) (u2 H) (u2 r) (u2 t) (.imp v1 v0))) ⊓
     ball o (hasF (some o) (some z) (some n) (some X) (some H) (some r) (some t) (.all v0))))

def closedF (o z X H r t : α) :=
  ball o (closedAtF (some o) (some z) v0 (some X) (some H) (some r) (some t))

set_option maxHeartbeats 500000 in
lemma closed_real (v : α → A) (o z X H r t : α) :
    Core.satisfies E (closedF o z X H r t) v ↔ closed E (v o) (v z) (v X) (v H) (v r) (v t) := by
  have boolAll (p : Bool → Prop) : (∀ b, p b) ↔ p false ∧ p true :=
    ⟨fun h => ⟨h false,h true⟩,fun h b => by cases b; exact h.1; exact h.2⟩
  simp only [closedF,closedAtF,atomsF,Core.ball,sat_all,sat_imp,memClause,sat_inf,has_real,
    adm_real,Option.elim,Op.map,closed,boolAll]

def agreesF (o z X r t : α) :=
  ball o (univ ((seqF (u2 X) (u2 o) v0).imp
    ((holds (u2 r) v1 v0 (u2 z)).iff (holds (u2 t) v1 v0 (u2 z)))))

lemma agrees_real (v : α → A) (o z X r t : α) :
    Core.satisfies E (agreesF o z X r t) v ↔ agrees E (v o) (v z) (v X) (v r) (v t) := by
  simp only [agreesF,Core.ball,sat_all,sat_imp,sat_iff,memClause,seq_real,satHolds,Option.elim,agrees]

def certF (o z X H : α) :=
  bex X (Core.eq v0 v0) ⊓ (Core.subset X H ⊓ exist (exist
    (closedF (u2 o) (u2 z) (u2 X) (u2 H) v1 v0 ⊓ agreesF (u2 o) (u2 z) (u2 X) v1 v0)))

lemma cert_real (v : α → A) (o z X H : α) :
    Core.satisfies E (certF o z X H) v ↔ certificate E (v o) (v z) (v X) (v H) := by
  simp only [certF,Core.bex,Core.subset,Core.ball,sat_all,sat_imp,sat_ex,sat_inf,memClause,
    sat_eq,eq_self,and_true,closed_real,agrees_real,Option.elim,certificate,setIncl]

def code : TupleForm 2 := exist (omegaSet v0 ⊓ exist (Core.empty v0 ⊓ certF v1 v0 (u2 0) (u2 1)))

open private eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

lemma omega_real (v : α → A) (i : α) :
    Core.satisfies E (omegaSet i) v ↔ Omega.leastInductive E (v i) := by
  let _ := interpret E
  simp only [Core.satisfies,Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,
    Core.successor,Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_imp,
    Formula.realize_iff,Formula.realize_sup,Formula.realize_not,memReal,eqReal,Option.elim,
    Omega.leastInductive,Omega.inductiveSet,Omega.incl,Omega.voidSet,Omega.nextSet]

lemma code_real (x h : A) : Core.truth E code ![x,h] ↔
    ∃ w, leastInductive E w ∧ ∃ z, voidSet E z ∧ certificate E w z x h := by
  change Core.satisfies E code ![x,h] ↔ _
  simp only [code,sat_ex,sat_inf,omega_real,sat_empty,cert_real,Option.elim]
  rfl
end Syntax

theorem recognizesElementary (J : SyntaxPrograms.{w}) : Local.correct J code := by
  intro M _ e z ac r Y rr hy k H rk hk h hh x
  let : Nonempty (Elem e Y) := ⟨x⟩
  obtain ⟨o,d,l⟩ := level_spec z ac rk hk
  obtain ⟨o',a,b⟩ := level_spec z ac rr hy
  have eo : o' = o := extSet z fun t => ⟨a.ho.2 _ d.ho.1 t,d.ho.2 _ a.ho.1 t⟩
  subst o'
  obtain ⟨mach,law,rep,_⟩ := J.property e z o d.ho
  have ctx : Core.Truth.Context mach J.val := ⟨z,d.ho,law,rep⟩
  let w : Elem e Y := ⟨o,omegaIn a b⟩
  let v : Elem e Y := ⟨mach.ops.zero.val,HProof.tr a b _ w.property _ mach.ops.zero.property⟩
  rw [code_real]
  constructor
  · rintro ⟨w',ow,z',hz,t⟩
    have zz : z'.val = mach.ops.zero.val := extSet z fun j =>
      iff_of_false (fun h' => hz ⟨j,HProof.tr a b _ z'.property _ h'⟩ h') (law.empty j)
    exact (in_level d l a b J x h hh ctx w' z' ((Local.least a b w').mp ow) zz).mp t
  intro el
  exact ⟨w,(Local.least a b w).mpr rfl,v,fun j => law.empty j.val,
    (in_level d l a b J x h hh ctx w v rfl rfl).mpr el⟩

end Columns

theorem forcedTestCode_conditional (checks : checkCode_type.{u+1}) (levels : levelCode_type.{u+1}) :
    forcedTestCode_type.{u} :=
  of_elementary checks levels (fun J => ⟨Columns.code,Columns.recognizesElementary J⟩)

end JointFoundations.FND02.ProperForcedTests

universe v8_closure_6fa7c7d26bd8020f_u0
theorem _root_.«JointFoundations».«FND02».«ProperForcedTests».«forcedTestCode» : _root_.«Specs».«JointFoundations».«FND02».«ProperForcedTests».«forcedTestCode_type».{v8_closure_6fa7c7d26bd8020f_u0} :=
  @_root_.«JointFoundations».«FND02».«ProperForcedTests».«forcedTestCode_conditional».{v8_closure_6fa7c7d26bd8020f_u0} (@_root_.«JointFoundations».«FND02».«ProperCheckNames».«checkCode».{(v8_closure_6fa7c7d26bd8020f_u0 + 1)}) (@_root_.«JointFoundations».«FND02».«ProperLevelRecognition».«levelCode».{(v8_closure_6fa7c7d26bd8020f_u0 + 1)})
