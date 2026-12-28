import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperPreservation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MasterCriteria
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SkolemHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorRegularity
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Core.ForcingSyntax Core.Omega Core.Truth
open NameProof SyntaxProof ExtensionProof TruthProof FormulaTruth DecisionProof
open Specs.JointFoundations.FND02.Decisions Specs.JointFoundations.FND02.Preservation
open Specs.JointFoundations.FND02 (forcingConclusion extensionFacts)
open private ambient buildExtension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private ambientChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets
open private useOne oneReal nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private memReal eqReal two extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private Base absName genericSupport bothRules mapSem memSem atF atReal
  CodesFor code from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private DecisionProof.Base.law DecisionProof.Base.atom DecisionProof.Base.ab DecisionProof.Base.m DecisionProof.Base.ex DecisionProof.Base.cl DecisionProof.Base.mk from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
namespace PreservationProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))
local notation "s4" x:max => some (some (some (some x)))
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
  {C : Atomic.Codes} {L : Names.Codes}
local notation "sat" => @Formula.Realize JointFoundations.FND02.L _ (interpret E) _

open HProof MasterProof
open JointFoundations.FND02.Codes hiding code
open private selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

variable {o b P R p N H k : A}

lemma hullMaster (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (K : SyntaxPrograms.{w}) (pr : proper E K P R) (hp : E p P)
    (ho : leastInductive E o) (sb : isSuccessorCardinal E o b) (T U : A) :
    ∃ k H N q, ∃ _D : Data E k o, ∃ _l : ∀ x, E x H ↔ HProof.good E k x,
      ∃ _ : Nonempty (Part E H), incl E N H ∧ Reflects E N H ∧
        E T N ∧ E U N ∧ E R N ∧ incl E o N ∧ injectsInto E N o ∧
        master E P R N q ∧ stronger E R q p := by
  obtain ⟨bound,ob,pr⟩ := pr
  have bo : isOrdSet E bound := by
    exact (ordinalRealize E ![bound] 0).2.1.mp ob
  have d : Data E b o := ⟨Z,ac,sb.2.1,ho,sb.2.2.1,
    (successorRegularity E Z ac o b o sb ho (fun _ h => h)).2⟩
  obtain ⟨a,ha⟩ := two Z P R
  obtain ⟨c,hc⟩ := two Z T U
  obtain ⟨e,he⟩ := two Z p p
  obtain ⟨i,hi,si⟩ := joinSmall d (pairSmall d ha) (pairSmall d hc)
  obtain ⟨j,hj,m,hjm,mb⟩ := joinSmall d si (pairSmall d he)
  have jo := injectionTrans Z (sizeInjections Z hjm.2.1).1
    (((successorBounds E Z o b sb).2.2 m).mp mb).2
  obtain ⟨z,hz,_⟩ := closureExists E Z j
  obtain ⟨t,⟨ct,_⟩,_⟩ := cardinalExists E Z ac z
  have upper {x y : A} (ox : isOrdSet E x) (oy : isOrdSet E y) :
      ∃ a, isOrdSet E a ∧ setIncl E x a ∧ setIncl E y a := by
    rcases (ordinalComparison E Z x y ox oy).1 with h|rfl|h
    · exact ⟨y,oy,oy.1 _ h,fun _ h => h⟩
    · exact ⟨x,ox,fun _ h => h,fun _ h => h⟩
    · exact ⟨x,ox,fun _ h => h,ox.1 _ h⟩
  obtain ⟨v,ov,iv,tv⟩ := upper bo ct.1
  obtain ⟨w,ow,vw,ow'⟩ := upper ov sb.1.1
  obtain ⟨k,wk,ik,inf,reg⟩ := regularAbove E Z ac w ow
  have lt {x} (ox : isOrdSet E x) (xw : setIncl E x w) : E x k := by
    rcases (ordinalComparison E Z x w ox ow).1 with h|rfl|h
    · exact ik.1.1 _ wk _ h
    · exact wk
    · exact (ik.1.2.2.1 _ wk (xw _ h)).elim
  have D : Data E k o := ⟨Z,ac,ik,ho,lt sb.1.1 ow',reg⟩
  obtain ⟨H,l⟩ := level D
  have jH : E j H := (l _).mpr ((goodIff D hz).mpr
    ⟨t,ct,lt ct.1 (fun x h => vw _ (tv x h))⟩)
  have oh := omegaH D l
  let inst : Nonempty (Part E H) := ⟨⟨o,oh⟩⟩
  obtain ⟨M,law,rep,_⟩ := K.property E Z o ho
  have ctx : Context M K.val := ⟨Z,ho,law,rep⟩
  obtain ⟨G,ok,rel,_⟩ := codedSchemes E Z ac k o ik ho D.lt reg H
    (fun x a h => (l x).trans (goodIff D h)) M K.val law rep
  obtain ⟨N,jn,no,F,sub,tu,_⟩ := skolemHull E Z ac o ho M K.val law rep H G ok o sb.1
    (fun _ h => h) j (tr D l _ jH) jo
  have pn := jn P ((hj _).mpr (.inl ((hi _).mpr (.inl ((ha _).mpr (.inl rfl))))))
  have rn := jn R ((hj _).mpr (.inl ((hi _).mpr (.inl ((ha _).mpr (.inr rfl))))))
  have tn := jn T ((hj _).mpr (.inl ((hi _).mpr (.inr ((hc _).mpr (.inl rfl))))))
  have un := jn U ((hj _).mpr (.inl ((hi _).mpr (.inr ((hc _).mpr (.inr rfl))))))
  have np := jn p ((hj _).mpr (.inr ((he _).mpr (.inl rfl))))
  have mg {a g} (s : StructureOK E false a g a)
      (r : ∀ x y, E x a → E y a → (graphValue E g x y ↔ E x y)) :
      Core.Forcing.membershipGraph E a g := by
    intro z
    constructor
    · intro h
      obtain ⟨x,hx,y,hy,pair⟩ := s.2.1 z h
      exact ⟨x,y,hx,hy,(r _ _ hx hy).mp ⟨z,h,pair⟩,pair⟩
    rintro ⟨x,y,hx,hy,xy,pair⟩
    obtain ⟨u,hu,pair'⟩ := (r _ _ hx hy).mpr xy
    exact ((pairExists E Z x y).unique pair' pair) ▸ hu
  have nf := mg sub.1 (fun x y hx hy => ((sub.2.2.2 x hx).2 y hy).trans
    (rel _ _ (sub.2.2.1 x hx) (sub.2.2.1 y hy)))
  have hg := mg ok rel
  have el : Core.satisfies E (Core.Truth.elementary K.val (0 : Fin 4) 1 2 3) ![N,F,H,G] := by
    unfold Core.Truth.elementary Core.Truth.inclusion
    rw [sat_inf,subSpec,withOmega ctx]
    exact ⟨sub,(agreementSpec ctx false _ _ _ _ _ _ _ _ _ rfl rfl sub).mpr
      ((finiteAgreement ctx sub).mpr tu)⟩
  obtain ⟨up,rf⟩ := reflectModel Z ho K F G nf hg el
  have regular := (cofinalRealize E ![k] 0 0).2.2.mpr
    ⟨(sizeRealize E ![k] 0 0).2.2.2.mpr ⟨ik,inf⟩,reg⟩
  obtain ⟨q,mq,qp⟩ := pr k (lt bo (fun x h => vw _ (iv x h))) regular N
    ⟨pn,rn,⟨o,ho,no⟩,H,F,G,(levelReal D l ![k,H] 0 1 rfl).mpr rfl,nf,hg,el⟩ p hp np
  exact ⟨k,H,N,q,D,l,inst,up,rf,tn,un,rn,(omegaIn D l up rf).2,no,mq,qp⟩


open Codes.Grid
/-- Uniform Separation followed by Replacement. -/
lemma rows (Z : modelsZF E) (o a : A) (Q : A → A → Prop)
    {n} (φ : Form (Option (Option (Fin n)))) (v : Fin n → A)
    (h : ∀ x z, instanceRel E φ v x z ↔ Q x z) :
    ∃ T, graphOn E T o ∧ ∀ x, E x o → ∃ g, graphValue E T x g ∧ ∀ z, E z g ↔ E z a ∧ Q x z := by
  let ψ := Core.univ ((mem v0 v1).iff (mem v0 (s3 (0 : Fin (n+1))) ⊓
    Formula.relabel (fun i => i.elim v0 (fun j => j.elim v2 (fun k => s3 k.succ))) φ))
  let w : Fin (n+1) → A := Fin.cons a v
  have hs (x g) : instanceRel E ψ w x g ↔ ∀ z, E z g ↔ E z a ∧ Q x z := by
    simp only [instanceRel,ψ,sat_all,sat_iff,sat_inf,memClause,Option.elim]
    refine forall_congr' fun z => iff_congr Iff.rfl (and_congr Iff.rfl ?_)
    let _ := interpret E
    unfold Core.satisfies
    rw [Formula.realize_relabel,← h]
    unfold instanceRel Core.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|i) <;> simp [w]
  have ex (x) : ∃! g, instanceRel E ψ w x g := by
    let θ := Formula.relabel (fun i => i.elim none (fun j => some (j.elim 0 Fin.succ))) φ
    obtain ⟨g,hg,_⟩ := exactSubset E Z θ (Fin.cons x v) a
    have k : instanceRel E ψ w x g := by
      apply (hs x g).mpr
      intro z
      rw [hg,← h]
      apply and_congr_right'
      let _ := interpret E
      unfold θ instanceRel
      rw [(graphLogic E _ _ φ ⊤ ⊤ none ⊤ ⊤).1]
      apply iff_of_eq
      congr 1
      funext i
      rcases i with _|(_|i) <;> simp
    exact ⟨g,k,fun y hy => extSet Z fun z => ((hs _ _).mp hy z).trans ((hs _ _).mp k z).symm⟩
  obtain ⟨T,⟨gt,ht⟩,_⟩ := exactGraph E Z ψ w o (fun x _ => ex x)
  refine ⟨T,gt,fun x hx => ?_⟩
  obtain ⟨g,hg,_⟩ := ex x
  exact ⟨g,(ht _ _).mpr ⟨hx,hg⟩,(hs _ _).mp hg⟩

def coverF (P R g r : α) :=
  bex P (domainEntry (some g) v0 ⊓ Core.eval (some R) (some r) v0) ⊔
  (bex P (domainEntry (some g) v0 ⊓ compF (some P) (some R) (some r) v0)).not

def Cover (E : A → A → Prop) (P R g r : A) :=
  (∃ u, E u P ∧ (∃ y, graphValue E g u y) ∧ stronger E R r u) ∨
  ¬ ∃ u, E u P ∧ (∃ y, graphValue E g u y) ∧ compatible E P R r u

lemma coverSpec (P R g r : α) (s : α → A) :
    Core.satisfies E (coverF P R g r) s ↔ Cover E (s P) (s R) (s g) (s r) := by
  simp only [coverF,sat_or,sat_not,sat_bex,sat_inf,domainEntry,sat_ex,sat_eval,
    compF,Option.elim,Cover,stronger,compatible]

lemma readN (D : Data E k o) (l : ∀ x, E x H ↔ HProof.good E k x)
    [Nonempty (Part E H)] (up : incl E N H) (rf : Reflects E N H)
    {g x y} (gn : E g N) (xn : E x N) (v : graphValue E g x y) :
    ∃ z, E z N ∧ graphValue E g x z := by
  refine witness up rf ![g,x] ?_ (Core.eval (some 0) (some 1) v0)
    (graphValue E g x) (fun z => (sat_eval ..).trans (valueIff D l _ _ _))
    (HProof.values D l (up _ gn) v).2 v
  exact Fin.cases gn (Fin.cases xn (fun i => i.elim0))


omit [Nonempty A] in
lemma coverOpen (po : isPreorder E P R) {g d}
    (h : ∀ r, E r d ↔ E r P ∧ Cover E P R g r) :
    dense E P R d ∧ isOpen E P R d := by
  have sub : incl E d P := fun x hx => ((h x).mp hx).1
  have refl := po.2.2.1
  have trans := po.2.2.2
  refine ⟨⟨sub,?_⟩,sub,?_⟩
  · intro x hx
    by_cases a : ∃ u, E u P ∧ (∃ y, graphValue E g u y) ∧ compatible E P R x u
    · obtain ⟨u,hu,v,z,hz,zx,zu⟩ := a
      exact ⟨z,(h z).mpr ⟨hz,.inl ⟨u,hu,v,zu⟩⟩,zx⟩
    exact ⟨x,(h x).mpr ⟨hx,.inr a⟩,refl x hx⟩
  intro x y xd hy yx
  obtain ⟨hx,a⟩ := (h x).mp xd
  apply (h y).mpr
  refine ⟨hy,?_⟩
  rcases a with ⟨u,hu,v,xu⟩|a
  · exact .inl ⟨u,hu,v,trans _ _ _ hy hx hu yx xu⟩
  right
  rintro ⟨u,hu,v,z,hz,zy,zu⟩
  exact a ⟨u,hu,v,z,hz,trans _ _ _ hz hy hx zy yx,zu⟩

lemma capture (D : Data E k o) (l : ∀ x, E x H ↔ HProof.good E k x)
    [Nonempty (Part E H)] (up : incl E N H) (rf : Reflects E N H)
    (rn : E R N) (po : isPreorder E P R) {q g d r y}
    (mq : master E P R N q) (gn : E g N) (dn : E d N)
    (h : ∀ r, E r d ↔ E r P ∧ Cover E P R g r)
    (hr : E r P) (rq : stronger E R r q) (v : graphValue E g r y) :
    ∃ u z, E z N ∧ graphValue E g u z ∧ compatible E P R r u := by
  obtain ⟨de,op⟩ := coverOpen po h
  obtain ⟨i,hi,_,_,pr⟩ := mq.2 d dn de op
  obtain ⟨s,hs,t,ht,tr',ts⟩ := pr r hr rq
  obtain ⟨sd,sn⟩ := (hi s).mp hs
  obtain ⟨sp,c⟩ := (h s).mp sd
  rcases c with ⟨u,hu,⟨z,vz⟩,su⟩|a
  · obtain ⟨w,wn,sw,y',vy⟩ := witness up rf ![R,s,g]
      (Fin.cases rn (Fin.cases sn (Fin.cases gn (fun i => i.elim0))))
      (Core.eval (some 0) (some 1) v0 ⊓ domainEntry (some 2) v0)
      (fun w => stronger E R s w ∧ ∃ y, graphValue E g w y) (by
        intro a
        simp only [sat_inf,sat_eval,domainEntry,sat_ex,Option.elim,valueIff D l]
        apply and_congr_right'
        exact ⟨fun ⟨b,hb⟩ => ⟨b.val,hb⟩,fun ⟨b,hb⟩ =>
          ⟨⟨b,(HProof.values D l (up _ gn) hb).2⟩,hb⟩⟩)
      (HProof.values D l (up _ gn) vz).1 ⟨su,z,vz⟩
    obtain ⟨b,bn,vb⟩ := readN D l up rf gn wn vy
    obtain ⟨e,he,ep⟩ := sw
    obtain ⟨_,_,_,hw,pair⟩ := po.2.1 e he
    have wp := ((pairEquality E D.z _ _ _ _ _ _ ep pair).mp rfl).2.symm ▸ hw
    exact ⟨w,b,bn,vb,t,ht,tr',po.2.2.2 _ _ _ ht sp wp ts ⟨e,he,ep⟩⟩
  exact (a ⟨r,hr,⟨y,v⟩,t,ht,ts,tr'⟩).elim


def Conflict (E : A → A → Prop) (P R p o b : A) (d : A → A → A → Prop) :=
  (∀ q, E q P → stronger E R q p → ∀ i, E i b →
    ∃ x, E x o ∧ ∃ y, E y b ∧ ∃ r, E r P ∧ stronger E R r q ∧ d x r y ∧ (E i y ∨ i = y)) ∧
  ∀ x, E x o → ∀ r, E r P → ∀ y, E y b → d x r y →
    ∀ s, E s P → ∀ z, E z b → d x s z → compatible E P R r s → y = z

lemma impossible (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (K : SyntaxPrograms.{w}) (pr : proper E K P R) (po : isPreorder E P R) (hp : E p P)
    (ho : leastInductive E o) (sb : isSuccessorCardinal E o b)
    (d : A → A → A → Prop)
    (T : A) (gt : graphOn E T o)
    (ht : ∀ x, E x o → ∃ g, graphValue E T x g ∧
      ∀ r y, graphValue E g r y ↔ E r P ∧ E y b ∧ d x r y)
    (bad : Conflict E P R p o b d) : False := by
  obtain ⟨U,gu,hu⟩ := rows Z o P (fun x r => ∃ g, graphValue E T x g ∧ Cover E P R g r)
    (exist (Core.eval (s3 0) v2 v0 ⊓ coverF (s3 1) (s3 2) v0 v1))
    ![T,P,R] (by
      intro x z
      simp only [instanceRel,sat_ex,sat_inf,sat_eval,coverSpec,Option.elim]
      rfl)
  obtain ⟨k,H,N,q,D,l,inst,up,rf,tn,un,rn,on',no,mq,qp⟩ := hullMaster Z ac K pr hp ho sb T U
  obtain ⟨a,ha⟩ := inter Z b N
  have an : setIncl E a N := fun x hx => ((ha x).mp hx).2
  obtain ⟨m,⟨cm,_⟩,_⟩ := cardinalExists E Z ac a
  have mb := ((successorBounds E Z o b sb).2.2 m).mpr
    ⟨cm.1,injectionTrans Z (sizeInjections Z cm.2.1).2
      (injectionTrans Z (inclusionInjection Z an) no)⟩
  apply (successorRegularity E Z ac o b o sb ho (fun _ h => h)).2.2 m mb
  refine ⟨a,⟨sb.2.1.1,fun x hx => ((ha x).mp hx).1,?_⟩,cm⟩
  intro i hi
  obtain ⟨x,hx,y,hy,r,hr,rq,dy,iy⟩ := bad.1 q mq.1 qp i hi
  obtain ⟨g,tg,hg⟩ := ht x hx
  obtain ⟨j,uj,hj⟩ := hu x hx
  have get {T g} (tn : E T N) (gt : graphOn E T o) (v : graphValue E T x g) : E g N := by
    obtain ⟨z,zn,vz⟩ := readN D l up rf tn (on' x hx) v
    exact (gt.1.2 x hx).unique vz v ▸ zn
  have hd (s) : E s j ↔ E s P ∧ Cover E P R g s := by
    rw [hj]
    exact and_congr_right' ⟨fun ⟨w,tw,c⟩ => (gt.1.2 x hx).unique tw tg ▸ c,fun c => ⟨g,tg,c⟩⟩
  obtain ⟨s,z,zn,v,rs⟩ := capture D l up rf rn po mq (get tn gt tg) (get un gu uj)
    hd hr rq ((hg r y).mpr ⟨hr,hy,dy⟩)
  obtain ⟨hs,hz,dz⟩ := (hg s z).mp v
  have eq := bad.2 x hx r hr y hy dy s hs z hz dz rs
  exact ⟨y,(ha y).mpr ⟨hy,eq.symm ▸ zn⟩,iy⟩


def arc (rev : Bool) : TupleForm 3 := edge rev 0 1 2

def Dec (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes) (rev : Bool)
    (P R t p f x r y : A) :=
  stronger E R r p ∧ ∃ cx, check E L t x cx ∧ ∃ cy, check E L t y cy ∧
    forced E C (arc rev) P R f cx cy r

def decForm (L : Names.Codes) (a : TupleForm 6) (P R t p f x r y : α) :=
  Core.eval R r p ⊓ exist (useOne L.checkF (some t) (some x) v0 ⊓
    exist (useOne L.checkF (s2 t) (s2 y) v0 ⊓ atF a (s2 P) (s2 R) (s2 r) (s2 f) v1 v0))

variable {rev : Bool} {a c : TupleForm 6}
lemma decSpec (h : CodesFor.{w} C (arc rev) a) (P R t p f x r y : α) (s : α → A) :
    sat (decForm L a P R t p f x r y) s ↔
      Dec E C L rev (s P) (s R) (s t) (s p) (s f) (s x) (s r) (s y) := by
  let _ := interpret E
  simp only [decForm,Formula.realize_inf,existClause,oneReal,realEval,atReal h,Option.elim,
    Dec,stronger,check]

lemma decTable (Z : modelsZF E) (C : Atomic.Codes) (L : Names.Codes)
    (rev : Bool) (P R t p f o b : A) :
    ∃ T, graphOn E T o ∧ ∀ x, E x o → ∃ g, graphValue E T x g ∧
      ∀ r y, graphValue E g r y ↔ E r P ∧ E y b ∧ Dec E C L rev P R t p f x r y := by
  obtain ⟨a,h⟩ := code.{w} C (arc rev)
  obtain ⟨u,hu,_⟩ := existsProduct E Z P b
  let Q := fun x z => ∃ r y, kuratowski E r y z ∧ Dec E C L rev P R t p f x r y
  obtain ⟨T,gt,ht⟩ := rows Z o u Q
    (exist (exist (Core.pair v1 v0 v2 ⊓ decForm L a (s4 0) (s4 1) (s4 2) (s4 3) (s4 4) v3 v1 v0)))
    ![P,R,t,p,f] (by
      intro x z
      simp only [instanceRel,sat_ex,sat_inf,sat_pair,Option.elim]
      exact exists_congr fun r => exists_congr fun y => and_congr Iff.rfl
        (decSpec (E := E) (L := L) h _ _ _ _ _ _ _ _ _))
  refine ⟨T,gt,fun x hx => ?_⟩
  obtain ⟨g,tg,hg⟩ := ht x hx
  refine ⟨g,tg,fun r y => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,k⟩
    obtain ⟨zu,i,j,k',d⟩ := (hg z).mp hz
    obtain ⟨s,hs,v,hv,l⟩ := (hu z).mp zu
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ k k').mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ k l).mp rfl
    exact ⟨hs,hv,d⟩
  rintro ⟨hr,hy,d⟩
  obtain ⟨z,k,_⟩ := pairExists E Z r y
  exact ⟨z,(hg z).mpr ⟨(hu z).mpr ⟨r,hr,y,hy,k⟩,r,y,k,d⟩,k⟩

local notation "s5" x:max => some (s4 x)
local notation "v4" => some v3

def conflictF (L : Names.Codes) (a : TupleForm 6) (P R t p f o b : α) :=
  ball P ((Core.eval (some R) v0 (some p)).imp (ball (some b)
    (bex (s2 o) (bex (s3 b) (bex (s4 P) (Core.eval (s5 R) v0 v4 ⊓
      decForm L a (s5 P) (s5 R) (s5 t) (s5 p) (s5 f) v2 v0 v1 ⊓
      (mem v3 v1 ⊔ Core.eq v3 v1))))))) ⊓
  ball o (ball (some P) (ball (s2 b)
    ((decForm L a (s3 P) (s3 R) (s3 t) (s3 p) (s3 f) v2 v1 v0).imp
      (ball (s3 P) (ball (s4 b)
        ((decForm L a (s5 P) (s5 R) (s5 t) (s5 p) (s5 f) v4 v1 v0).imp
          ((compF (s5 P) (s5 R) v3 v1).imp (Core.eq v2 v0))))))))

lemma conflictSpec (h : CodesFor.{w} C (arc rev) a) (P R t p f o b : α) (s : α → A) :
    sat (conflictF L a P R t p f o b) s ↔ Conflict E (s P) (s R) (s p) (s o) (s b)
      (Dec E C L rev (s P) (s R) (s t) (s p) (s f)) := by
  let _ := interpret E
  simp only [conflictF,Core.ball,Core.bex,compF,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_imp,existClause,univClause,memReal,eqReal,realEval,decSpec h,
    Option.elim,Conflict,stronger,compatible,and_assoc]


open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private coords from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ExternalGround

def Inj (E : A → A → Prop) (f x y : A) :=
  graphOn E f x ∧ (∀ i j, graphValue E f i j → E j y) ∧
    ∀ i j z, graphValue E f i z → graphValue E f j z → i = j

lemma injSpec (f x y : A) : Core.truth E injection ![f,x,y] ↔ Inj E f x y := by
  let _ := interpret E
  unfold Core.truth
  simp only [injection,Formula.realize_inf,realGraph,realEval,univClause,Formula.realize_imp,
    memReal,eqReal,Option.elim,Inj,and_imp,and_assoc]
  rfl

lemma edgeSpec (r : Bool) (f x y : α) (s : α → A) :
    sat (edge r f x y) s ↔ Core.truth E (arc r) ![s f,s x,s y] := by
  let _ := interpret E
  cases r <;> simp only [Core.truth,arc,edge,ite_true,ite_false,Bool.false_eq_true,realEval] <;> rfl

lemma ubSpec (f o b : A) (r : Bool) : Core.truth E (unbounded r) ![f,o,b] ↔
    (∀ x, E x o → ∀ y, E y b → ∀ z, E z b →
      Core.truth E (arc r) ![f,x,y] → Core.truth E (arc r) ![f,x,z] → y = z) ∧
    ∀ i, E i b → ∃ x, E x o ∧ ∃ y, E y b ∧ Core.truth E (arc r) ![f,x,y] ∧
      (E i y ∨ i = y) := by
  let _ := interpret E
  unfold Core.truth
  simp only [unbounded,edgeSpec,Core.ball,Core.bex,Formula.realize_inf,
    Formula.realize_sup,univClause,existClause,Formula.realize_imp,
    memReal,eqReal,Option.elim,and_imp]
  rfl

open private facts graphIff supp suppReal hit hitE hitS hitM smaller monoS monoM from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private graphDown checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open AtomicProof
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing

def orderF (P R t : α) : Form α :=
  Formula.relabel (![P,R,t,t,t,t,t] : Fin 7 → α) (PredenseProof.posF 0 1 2)

lemma orderReal (P R t : α) (v : α → A) :
    sat (orderF P R t) v ↔ isPreorder E (v P) (v R) ∧ greatest E (v P) (v R) (v t) := by
  let _ := interpret E
  unfold orderF
  rw [Formula.realize_relabel]
  exact PredenseProof.posReal 0 1 2 (v ∘ (![P,R,t,t,t,t,t] : Fin 7 → α))

section
variable {M : ZFSet.{u}} [Nonempty ↥M] {P R t : ↥M} {G : ZFSet.{u}}
local notation "J" => inner Vmem M

def Tools (C : Atomic.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  (∀ P R, facts (B M) C P R) ∧
  (∀ P R x y, represented (B M) P (Atomic.test (B M) C.member P R x y)) ∧
  (∀ P R x y, represented (B M) P (Atomic.test (B M) C.equal P R x y))

lemma toolsSupport (cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
    ∀ P R, Atomic.clauses E C P R) : Supported.{u} fun M _ => Tools C M := by
  refine join ?_ (join (testSupport _) (testSupport _))
  apply weaken (FormulaTruth.sentence.{u} (supp C) (fun E H =>
    (suppReal C).mpr fun P R => ⟨cl E H P R,conditionSet H _ P R,conditionSet H _ P R⟩))
  exact fun _ _ _ h => (suppReal C).mp h

lemma lawsFor (tr : Core.transSet Vmem M) (d : Tools C M) (ord : isPreorder J P R)
    {n : ℕ} (v : α → ↥M) (t : Tree α n) (b : Fin n → ↥M) :
    ForcingSyntax.good J P R (F C J P R v t b) := by
  have c := (d.1 P R).1
  have re := ord.2.2.1
  have le := ord.2.2.2
  have reg : Atomic.regular J P R (Atomic.test J C.member P R) := by
    intro x y
    refine ⟨d.2.1 P R x y,fun _ _ => monoM c ord.2.2,fun p hp => ?_⟩
    rw [c.1 x y p]
    constructor
    · intro h q hq qp
      obtain ⟨r,hr,rq,k⟩ := h q hq qp
      obtain ⟨z,hz,zr,w⟩ := (c.1 x y r).mp k r hr (re _ hr)
      exact ⟨z,hz,le _ _ _ hz hr hq zr rq,w⟩
    intro h q hq qp
    exact ⟨q,hq,re q hq,(c.1 x y q).mpr fun s hs sq => h s hs (le _ _ _ hs hq hp sq qp)⟩
  apply forcingLaws J P R ord C reg
  intro x y
  have mon {p q} (hp : J p P) (hq : J q P) (qp : stronger J R q p)
      (e : Atomic.test J C.equal P R x y p) := by
    obtain ⟨i,j⟩ := (c.2.2 x y p hp).mp e
    exact (c.2.2 x y q hq).mpr ⟨monoS c ord.2.2 hp hq qp i,monoS c ord.2.2 hp hq qp j⟩
  refine ⟨d.2.2 P R x y,fun _ _ => mon,fun p hp =>
    ⟨?_,fun e q hq qp => ⟨q,hq,re _ hq,mon hp hq qp e⟩⟩⟩
  intro dense
  have side (a b : ↥M) (pick : ∀ r, J r P → Atomic.test J C.equal P R x y r →
      Atomic.test J C.inclusion P R a b r) : Atomic.test J C.inclusion P R a b p := by
    apply (c.2.1 a b p).mpr
    intro u s k q hq qp qs
    have hs : J s P := by
      obtain ⟨z,hz,i⟩ := qs
      obtain ⟨m,_,n,hn,j⟩ := ord.2.1 _ hz
      have e := ZFSet.pair_inj.mp (((ExternalGround.groundPair M tr q s z).mp i).symm.trans
        ((ExternalGround.groundPair M tr m n z).mp j))
      exact (show n = s from Subtype.ext e.2.symm) ▸ hn
    apply ((reg u b).2.2 q hq).mp
    intro r hr rq
    obtain ⟨z,hz,zr,f⟩ := dense r hr (le _ _ _ hr hq hp rq qp)
    exact ⟨z,hz,zr,(c.2.1 a b z).mp (pick z hz f) u s k z hz (re _ hz)
      (le _ _ _ hz hq hs (le _ _ _ hz hr hq zr rq) qs)⟩
  exact (c.2.2 x y p hp).mpr ⟨side x y fun r hr e => ((c.2.2 x y r hr).mp e).1,
    side y x fun r hr e => ((c.2.2 x y r hr).mp e).2⟩

omit [Nonempty ↥M] in
lemma through [Countable ↥M] (tr : Core.transSet Vmem M) (ord : isPreorder J P R)
    {p : ↥M} (hp : J p P) : ∃ G : ZFSet.{u}, isGeneric Vmem M P.val R.val G ∧ p.val ∈ G := by
  let S := {D : ↥M | dense J P R D}
  obtain ⟨H,sub,pg,up,dir,meet⟩ := Forcing.countableDenseFilter {x | J x P} (stronger J R)
    ord.2.2.1 (fun x hx y hy z hz => ord.2.2.2 x y z hx hy hz)
    _ ((Set.to_countable S).image fun D => {x | J x D}) (by
      rintro _ ⟨D,d,rfl⟩
      exact ⟨fun _ hx => d.1 _ hx,d.2⟩) p hp
  let G := ZFSet.sep (fun x => ∃ i ∈ H, i.val = x) P.val
  have eq : {i : ↥M | i.val ∈ G} = H := by
    ext i
    exact ZFSet.mem_sep.trans ⟨fun ⟨_,j,h,e⟩ => (show j = i from Subtype.ext e) ▸ h,
      fun h => ⟨sub h,i,h,rfl⟩⟩
  refine ⟨G,(ExternalGround.groundGeneric M tr P R G (fun _ h => (ZFSet.mem_sep.mp h).1)).mp ?_,
    show p ∈ {i : ↥M | i.val ∈ G} by rw [eq]; exact pg⟩
  rw [eq]
  exact ⟨⟨fun _ h => sub h,⟨p,pg⟩,up,dir⟩,fun D d => meet _ ⟨D,d,rfl⟩⟩

omit [Nonempty ↥M] in
lemma internalGen (tr : Core.transSet Vmem M) (gen : isGeneric Vmem M P.val R.val G) :
    genericOver J P R {p | p.val ∈ G} :=
  (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen

variable (l : laws (M := ZFSet.{u}) Vmem L) (tr : Core.transSet Vmem M)
include l tr

omit [Nonempty ↥M] in
lemma childName {x y s : ↥M} (nx : name Vmem L P.val x.val) (h : graphValue J x y s) :
    name Vmem L P.val y.val ∧ J s P := by
  obtain ⟨z,hz,hp⟩ := (graphIff tr x y s).mp h
  obtain ⟨a,ha,b,hb,k⟩ := (l.2.1 _ _).mp nx z hz
  obtain ⟨rfl,rfl⟩ := (pairEquality Vmem ambient _ _ _ _ _ _ hp k).mp rfl
  exact ⟨ha,hb⟩

omit [Nonempty ↥M] in
lemma children {x : ↥M} {a b : ZFSet.{u}} (va : val Vmem L G x.val a) :
    b ∈ a ↔ ∃ y s : ↥M, graphValue J x y s ∧ s.val ∈ G ∧ val Vmem L G y.val b := by
  refine ((l.2.2.2.2.1 G).2 _ _ va b).trans ?_
  constructor
  · rintro ⟨y,⟨s,sg,h⟩,v⟩
    obtain ⟨hy,hs,k⟩ := graphDown tr (x := x) h
    exact ⟨⟨y,hy⟩,⟨s,hs⟩,k,sg,v⟩
  rintro ⟨y,s,h,sg,v⟩
  exact ⟨y.val,⟨s.val,sg,(graphIff tr x y s).mp h⟩,v⟩

omit [Nonempty ↥M] in
lemma checked (top : greatest J P R t) (gen : isGeneric Vmem M P.val R.val G)
    {a f : ↥M} (ck : check Vmem L t.val a.val f.val) :
    name Vmem L P.val f.val ∧ val Vmem L G f.val a.val := by
  have h := (internalGen tr gen).1
  obtain ⟨p,hp⟩ := h.2.1
  exact checkFacts ambient l _ _ _ top.1 (h.2.2.1 p hp t top.1 (top.2 p (h.1 p hp))) _ _ ck

lemma extension (base : Base C L M) (top : greatest J P R t)
    (gen : isGeneric Vmem M P.val R.val G) :
    ∃ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem L P.val x ∧ val Vmem L G x y) ∧
      Core.transSet Vmem W ∧ M ⊆ W := by
  let X := {x : ↥M // name Vmem L P.val x.val}
  have tot := (l.2.2.2.2.1 G).1
  let f := fun x : X => (tot x.val.val).exists.choose
  have spec (y) : y ∈ ZFSet.range f ↔ ∃ x ∈ M, name Vmem L P.val x ∧ val Vmem L G x y := by
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨x,e⟩ => ⟨_,x.val.property,x.property,e ▸ (tot x.val.val).exists.choose_spec⟩,
      fun ⟨x,h,n,v⟩ => ⟨⟨⟨x,h⟩,n⟩,(tot x).unique (tot x).exists.choose_spec v⟩⟩
  refine ⟨_,spec,?_,?_⟩
  · intro a ha b hb
    obtain ⟨x,hx,n,v⟩ := (spec a).mp ha
    obtain ⟨y,s,k,_,w⟩ := (children l tr (x := ⟨x,hx⟩) v).mp hb
    exact (spec b).mpr ⟨_,y.property,(childName l tr n k).1,w⟩
  intro a ha
  let x : ↥M := ⟨a,ha⟩
  obtain ⟨y,k,_⟩ := ((DecisionProof.Base.m base).2.2.1 t).1 x
  exact (spec a).mpr ⟨_,y.property,checked l tr top gen (a := x) (f := y)
    (((DecisionProof.Base.ab base).2.1 t x y).mp k)⟩

lemma atomicHits (tools : Tools C M) (ord : isPreorder J P R)
    (gen : isGeneric Vmem M P.val R.val G) {x y : ↥M} {a b : ZFSet.{u}}
    (nx : name Vmem L P.val x.val) (ny : name Vmem L P.val y.val)
    (vx : val Vmem L G x.val a) (vy : val Vmem L G y.val b) :
    (a = b ↔ hit J P R {p | p.val ∈ G} C.equal x y) ∧
    (a ∈ b ↔ hit J P R {p | p.val ∈ G} C.member x y) := by
  let H := {p : ↥M | p.val ∈ G}
  have g := internalGen tr gen
  have f := tools.1 P R
  let EqAt (i j : ↥M) := ∀ u v, val Vmem L G i.val u → val Vmem L G j.val v →
    (u = v ↔ hit J P R H C.equal i j)
  have memAt (i j : ↥M) (nj : name Vmem L P.val j.val)
      (step : ∀ k s, graphValue J j k s → EqAt i k)
      (u v) (hu : val Vmem L G i.val u) (hv : val Vmem L G j.val v) :
      u ∈ v ↔ hit J P R H C.member i j := by
    rw [children l tr (x := j) hv,hitM f ord.2.2 g i j (fun _ _ k => (childName l tr nj k).2)]
    refine exists_congr fun k => exists_congr fun s => and_congr_right fun e => and_congr_right' ?_
    obtain ⟨w,hw,uniq⟩ := (l.2.2.2.2.1 G).1 k.val
    rw [← step k s e u w hu hw]
    exact ⟨uniq u,fun e => e.symm ▸ hw⟩
  have subAt (i j : ↥M) (ni : name Vmem L P.val i.val) (nj : name Vmem L P.val j.val)
      (step : ∀ k s, graphValue J i k s → ∀ z t, graphValue J j z t → EqAt k z)
      (u v) (hu : val Vmem L G i.val u) (hv : val Vmem L G j.val v) :
      u ⊆ v ↔ hit J P R H C.inclusion i j := by
    rw [hitS f ord.2.2 g i j (fun _ _ k => (childName l tr ni k).2)]
    constructor
    · intro sub k s h sg
      obtain ⟨w,hw,_⟩ := (l.2.2.2.2.1 G).1 k.val
      exact (memAt k j nj (step k s h) w v hw hv).mp
        (sub ((children l tr (x := i) hu).mpr ⟨k,s,h,sg,hw⟩))
    intro h w hw
    obtain ⟨k,s,e,sg,valk⟩ := (children l tr (x := i) hu).mp hw
    exact (memAt k j nj (step k s e) w v valk hv).mpr (h k s e sg)
  have eq := hitE f.1 ord.2.2 g
  have all (i : ↥M) : name Vmem L P.val i.val → ∀ j : ↥M, name Vmem L P.val j.val → EqAt i j := by
    induction i using (InvImage.wf (fun i : ↥M => i.val.rank) wellFounded_lt).induction with
    | h i ih =>
      intro ni j nj u v hu hv
      have step (k s) (e : graphValue J i k s) (z t) (d : graphValue J j z t) :=
        ih k (smaller tr e) (childName l tr ni e).1 z (childName l tr nj d).1
      rw [eq,← subAt i j ni nj step u v hu hv,← subAt j i nj ni ?_ v u hv hu]
      · exact le_antisymm_iff
      intro z t d k s e a b va vb
      rw [eq_comm,step k s e z t d b a vb va,eq,eq z k,and_comm]
  exact ⟨all x nx y ny a b vx vy,memAt x y ny
    (fun k _ h => all x nx k (childName l tr ny h).1) a b vx vy⟩

omit l tr [Nonempty ↥M] in
lemma meetDense {H : Set ↥M} (ord : isPreorder J P R) (g : genericOver J P R H)
    {D : ↥M → Prop} (dec : Decided J P R D) {p} (hp : p ∈ H)
    (den : Atomic.denseAt J P R D p) : ∃ q ∈ H, D q := by
  obtain ⟨q,hq,h⟩ := FormulaTruth.meet ord g dec
  refine ⟨q,hq,h.resolve_right ?_⟩
  intro no
  obtain ⟨r,hr,rp,rq⟩ := g.1.2.2.2 p hp q hq
  obtain ⟨s,hs,sr,ds⟩ := den r (g.1.1 r hr) rp
  exact no s hs (ord.2.2.2 _ _ _ hs (g.1.1 r hr) (g.1.1 q hq) sr rq) ds

lemma treeHits (base : Base C L M) (tools : Tools C M) (ord : isPreorder J P R)
    (gen : isGeneric Vmem M P.val R.val G) {U : ZFSet.{u}}
    (ext : ∀ y, y ∈ U ↔ ∃ x ∈ M, name Vmem L P.val x ∧ val Vmem L G x y)
    (v : α → ↥M) (w : α → ↥U) (vw : Matches L P.val G v w)
    {n : ℕ} (t : Tree α n) (ready : Ready C M t)
    (b : Fin n → ↥M) (c : Fin n → ↥U) (bc : Matches L P.val G b c) :
    ForcingSyntax.truth (B U) w t c ↔ ∃ p : ↥M, p.val ∈ G ∧ F C J P R v t b p := by
  have g := internalGen tr gen
  have part := g.1.1
  have down {k} (s : Tree α k) (a : Fin k → ↥M) {p q : ↥M}
      (pg : p.val ∈ G) (hq : J q P) (qp : stronger J R q p) :=
    (lawsFor tr tools ord v s a).1 p q (part p pg) hq qp
  have atoms {k} (a : Fin k → ↥M) (z : Fin k → ↥U) (m : Matches L P.val G a z)
      (i j : α ⊕ Fin k) := by
    have h : Matches L P.val G (Sum.elim v a) (Sum.elim w z) := by
      rintro (i | i)
      · exact vw i
      · exact m i
    exact atomicHits l tr tools ord gen (x := Sum.elim v a i) (y := Sum.elim v a j)
      (a := (Sum.elim w z i).val) (b := (Sum.elim w z j).val) (h i).1 (h j).1 (h i).2 (h j).2
  induction t with
  | bot => exact ⟨False.elim,fun ⟨_,_,f⟩ => f⟩
  | equal i j => exact Subtype.ext_iff.trans (atoms b c bc i j).1
  | member i j => exact (atoms b c bc i j).2
  | neg s ih =>
    refine (not_congr (ih ready.1 b c bc)).trans ?_
    constructor
    · intro h
      obtain ⟨p,hp,k⟩ := FormulaTruth.meet ord g (ready.2 P R v b)
      exact ⟨p,hp,k.resolve_left (fun e => h ⟨p,hp,e⟩)⟩
    rintro ⟨p,hp,k⟩ ⟨q,hq,e⟩
    obtain ⟨r,hr,rp,rq⟩ := g.1.2.2.2 p hp q hq
    exact k r (part r hr) rp (down s b hq (part r hr) rq e)
  | conj s t i j =>
    refine (and_congr (i ready.1 b c bc) (j ready.2 b c bc)).trans ?_
    constructor
    · rintro ⟨⟨p,hp,k⟩,q,hq,e⟩
      obtain ⟨r,hr,rp,rq⟩ := g.1.2.2.2 p hp q hq
      exact ⟨r,hr,down s b hp (part r hr) rp k,down t b hq (part r hr) rq e⟩
    rintro ⟨p,hp,k⟩
    exact ⟨⟨p,hp,k.1⟩,p,hp,k.2⟩
  | @ex n s ih =>
    have extend (x : ↥M) (y : ↥U) (nx : name Vmem L P.val x.val)
        (vy : val Vmem L G x.val y.val) :=
      ih ready.1 (Fin.snoc b x) (Fin.snoc c y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using And.intro nx vy
        | cast i => simpa only [Fin.snoc_castSucc] using bc i)
    rw [ForcingSyntax.truth]
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨x,hx,nx,e⟩ := (ext _).mp y.property
      let a : ↥M := ⟨x,hx⟩
      obtain ⟨p,hp,k⟩ := (extend a y nx e).mp h
      exact ⟨p,hp,fun q hq qp => ⟨q,hq,ord.2.2.1 _ hq,a,(absName base P a).mpr nx,
        Set.mem_univ _,down s (Fin.snoc b a) hp hq qp k⟩⟩
    rintro ⟨p,hp,k⟩
    obtain ⟨q,hq,x,hx,_,e⟩ := meetDense ord g (ready.2 P R v b) (p := p) hp k
    obtain ⟨y,vy,_⟩ := (l.2.2.2.2.1 G).1 x.val
    have nx := (absName base P x).mp hx
    let z : ↥U := ⟨y,(ext _).mpr ⟨_,x.property,nx,vy⟩⟩
    exact ⟨z,(extend x z nx vy).mpr ⟨q,hq,e⟩⟩
end

def TestRule (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes) (rev : Bool) :=
  ∀ P R t p f o b co cb g, (isPreorder E P R ∧ greatest E P R t) → E p P → check E L t o co → check E L t b cb →
    (isName E P f → forced E C (unbounded rev) P R f co cb p →
      Conflict E P R p o b (Dec E C L rev P R t p f)) ∧
    (check E L t g f → Inj E g o b → forced E C injection P R f co cb p)

def test (L : Names.Codes) (a c j : TupleForm 6) (P R t p f o b co cb g : α) :=
  (orderF P R t ⊓ mem p P ⊓ useOne L.checkF t o co ⊓ useOne L.checkF t b cb).imp
    (((app nameCode Fin.elim0 P f ⊓ atF c P R p f co cb).imp (conflictF L a P R t p f o b)) ⊓
    ((useOne L.checkF t g f ⊓ Formula.relabel ![g,o,b] injection).imp (atF j P R p f co cb)))

lemma liftTests (d : Supported.{u} fun M _ => Countable ↥M → TestRule (B M) C L rev) :
    TestRule (A := ZFSet.{u}) Vmem C L rev ∧ Supported.{u} fun M _ => TestRule (B M) C L rev := by
  obtain ⟨S,hS,h⟩ := d
  obtain ⟨a,ha⟩ := code.{u+1} C (arc rev)
  obtain ⟨c,hc⟩ := code.{u+1} C (unbounded rev)
  obtain ⟨j,hj⟩ := code.{u+1} C injection
  let T := test L a c j (0 : Fin 10) 1 2 3 4 5 6 7 8 9
  have spec {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) :
      (∀ v, Core.truth E T v) ↔ TestRule E C L rev := by
    let _ := interpret E
    have aux (g o b : Fin 10) (s : Fin 10 → A) :
        Formula.Realize (Formula.relabel ![g,o,b] injection) s ↔ Inj E (s g) (s o) (s b) := by
      rw [Formula.realize_relabel,← injSpec]
      have e : s ∘ (![g,o,b] : Fin 3 → Fin 10) = ![s g,s o,s b] := by funext i; fin_cases i <;> rfl
      rw [e]
      rfl
    simp only [T,Core.truth,test,Formula.realize_imp,Formula.realize_inf,orderReal,memReal,
      oneReal,nameAt,atReal hc,atReal hj,conflictSpec ha,aux,and_imp]
    exact ⟨fun k P R t p f o b co cb g pos => k ![P,R,t,p,f,o,b,co,cb,g] pos.1 pos.2,
      fun k v h top => k _ _ _ _ _ _ _ _ _ _ ⟨h,top⟩⟩
  have k := LocalTest.liftTest.{u} S T (by
    intro M m
    let _ := m.1
    exact (spec _).mpr (h M m.2.1 m.2.2.2.1 m.2.2.1))
  refine ⟨(spec _).mp (k.2 ?_),S,hS,fun M _ tr H => (spec _).mp (k.1 M tr H)⟩
  intro σ hs
  have z := ambient.{u} σ (hS hs)
  unfold Core.satisfies at z
  unfold Core.truth
  convert z using 1


variable {M W : ZFSet.{u}} [Nonempty ↥M]

omit [Nonempty ↥M] in
lemma moveInj (tr : Core.transSet Vmem M) (tw : Core.transSet Vmem W)
    (j : ↥M → ↥W) (hj : ∀ x, (j x).val = x.val)
    {f a b : ↥M} (h : Inj (B M) f a b) : Inj (B W) (j f) (j a) (j b) := by
  have back {x y} (v : graphValue (B W) (j f) x y) :
      ∃ i z : ↥M, i.val = x.val ∧ z.val = y.val ∧ graphValue (B M) f i z := by
    have m := (ExternalGround.groundValue W tw _ _ _).mp v
    rw [hj] at m
    obtain ⟨hx,hy⟩ := coords tr (tr _ f.property _ m)
    exact ⟨⟨_,hx⟩,⟨_,hy⟩,rfl,rfl,(ExternalGround.groundValue M tr _ _ _).mpr m⟩
  refine ⟨(ExternalGround.groundFunction W tw _ _).mpr ?_,?_,?_⟩
  · rw [hj,hj]
    exact (ExternalGround.groundFunction M tr _ _).mp h.1
  · intro x y v
    obtain ⟨i,z,_,e,k⟩ := back v
    change y.val ∈ (j b).val
    rw [hj,← e]
    exact h.2.1 i z k
  intro x y z v w
  obtain ⟨i,t,ex,et,k⟩ := back v
  obtain ⟨u,s,ey,es,l⟩ := back w
  have e : s = t := Subtype.ext (es.trans et.symm)
  subst s
  exact Subtype.ext (ex.symm.trans ((congrArg Subtype.val (h.2.2 i u t k l)).trans ey))

variable (law : laws (M := ZFSet.{u}) Vmem L) (ev : evaluations (M := ZFSet.{u}) Vmem L)
  (tr : Core.transSet Vmem M) (d : Base C L M) (tools : Tools C M)
include law tr d tools

lemma readTruth {P R t f a b ca cb : ↥M} {G : ZFSet.{u}}
    (pos : (isPreorder (B M) P R ∧ greatest (B M) P R t)) (gen : isGeneric Vmem M P.val R.val G)
    (ext : ∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem L P.val x ∧ val Vmem L G x y)
    (sub : M ⊆ W) (nf : isName (B M) P f) {w : ↥W} (vw : val Vmem L G f.val w.val)
    (ha : check (B M) L t a ca) (hb : check (B M) L t b cb)
    {φ : TupleForm 3} (ready : Ready C M (parse φ)) :
    Core.truth (B W) φ ![w,⟨a.val,sub a.property⟩,⟨b.val,sub b.property⟩] ↔
      ∃ r : ↥M, r.val ∈ G ∧ forced (B M) C φ P R f ca cb r := by
  let j : ↥M → ↥W := fun i => ⟨i.val,sub i.property⟩
  refine (parseCorrect (B W) φ ![w,j a,j b] Fin.elim0).symm.trans
    (treeHits law tr d tools pos.1 gen ext
      ![f,ca,cb] ![w,j a,j b] ?_ (parse φ) ready Fin.elim0 Fin.elim0 (fun z => Fin.elim0 z))
  have chk (v cv : ↥M) (h : check (B M) L t v cv) :=
    checked law tr pos.2 gen (a := v) (f := cv) (((DecisionProof.Base.ab d).2.1 t v cv).mp h)
  intro z
  fin_cases z
  · exact ⟨(absName d P f).mp nf,vw⟩
  · exact chk a ca ha
  · exact chk b cb hb


include ev in
lemma localTests (hu : Ready C M (parse (unbounded rev))) (ha : Ready C M (parse (arc rev)))
    (hi : Ready C M (parse injection)) [Countable ↥M] : TestRule (B M) C L rev := by
  intro P R t p f o b co cb g pos hp co' cb'
  constructor
  · intro nf force
    constructor
    · intro q hq qp i ib
      obtain ⟨G,gen,qg⟩ := through tr pos.1 hq
      have fil := (internalGen tr gen).1
      obtain ⟨W,ext,_,sub⟩ := extension law tr d pos.2 gen
      obtain ⟨u,vu,_⟩ := (law.2.2.2.2.1 G).1 f.val
      let w : ↥W := ⟨u,(ext u).mpr ⟨_,f.property,(absName d P f).mp nf,vu⟩⟩
      have ub := (readTruth law tr d tools pos gen ext sub nf (w := w) vu co' cb' hu).mpr
        ⟨p,fil.2.2.1 q qg p hp qp,force⟩
      let _ : Nonempty ↥W := ⟨w⟩
      obtain ⟨x,hx,y,hy,v,iy⟩ := ((ubSpec _ _ _ _).mp ub).2 ⟨i.val,sub i.property⟩ ib
      let a : ↥M := ⟨x.val,tr _ o.property _ hx⟩
      let z : ↥M := ⟨y.val,tr _ b.property _ hy⟩
      obtain ⟨ca,hca,_⟩ := ((DecisionProof.Base.m d).2.2.1 t).1 a
      obtain ⟨cz,hcz,_⟩ := ((DecisionProof.Base.m d).2.2.1 t).1 z
      obtain ⟨r,rg,k⟩ := (readTruth law tr d tools pos gen ext sub nf (w := w) vu hca hcz ha).mp v
      obtain ⟨s,sg,sq,sr⟩ := fil.2.2.2 q qg r rg
      exact ⟨a,hx,z,hy,s,fil.1 s sg,sq,
        ⟨pos.1.2.2.2 s q p (fil.1 s sg) hq hp sq qp,ca,hca,cz,hcz,
          (lawsFor tr tools pos.1 ![f,ca,cz] (parse (arc rev)) Fin.elim0).1 r s
            (fil.1 r rg) (fil.1 s sg) sr k⟩,
        iy.imp (fun h => h) (fun e => Subtype.ext (congrArg (fun u : ↥W => u.val) e))⟩
    rintro x hx r hr y hy ⟨rp,cx,hx',cy,hy',vy⟩ s hs z hz ⟨_,cx',hx'',cz,hz',vz⟩
      ⟨q,hq,qr,qs⟩
    obtain ⟨G,gen,qg⟩ := through tr pos.1 hq
    have up := (internalGen tr gen).1.2.2.1
    obtain ⟨W,ext,_,sub⟩ := extension law tr d pos.2 gen
    obtain ⟨u,vu,_⟩ := (law.2.2.2.2.1 G).1 f.val
    let w : ↥W := ⟨u,(ext u).mpr ⟨_,f.property,(absName d P f).mp nf,vu⟩⟩
    have ub := (readTruth law tr d tools pos gen ext sub nf (w := w) vu co' cb' hu).mpr
      ⟨p,up r (up q qg r hr qr) p hp rp,force⟩
    have v := (readTruth law tr d tools pos gen ext sub nf (w := w) vu hx' hy' ha).mpr
      ⟨r,up q qg r hr qr,vy⟩
    have l := (readTruth law tr d tools pos gen ext sub nf (w := w) vu hx'' hz' ha).mpr
      ⟨s,up q qg s hs qs,vz⟩
    let _ : Nonempty ↥W := ⟨w⟩
    exact Subtype.ext (congrArg (fun u : ↥W => u.val) (((ubSpec _ _ _ _).mp ub).1 _ hx _ hy _ hz v l))
  intro cg inj
  have chk := ((DecisionProof.Base.ab d).2.1 t g f).mp cg
  have nf := (DecisionProof.Base.m d).1 P f |>.mp (by
    apply ((DecisionProof.Base.ab d).1 P f).mpr
    exact ev.1 _ _ pos.2.1 _ _ chk)
  have goodF := lawsFor tr tools pos.1 ![f,co,cb] (parse injection) Fin.elim0
  apply (goodF.2.1 p hp).mp
  intro q hq _
  obtain ⟨G,gen,qg⟩ := through tr pos.1 hq
  obtain ⟨W,ext,tw,sub⟩ := extension law tr d pos.2 gen
  let j : ↥M → ↥W := fun i => ⟨i.val,sub i.property⟩
  let _ : Nonempty ↥W := ⟨j g⟩
  obtain ⟨r,rg,k⟩ := (readTruth law tr d tools pos gen ext sub nf (w := j g)
    (checked law tr pos.2 gen (a := g) (f := f) chk).2 co' cb' hi).mp
      ((injSpec _ _ _).mpr (moveInj tr tw j (fun _ => rfl) inj))
  have fil := (internalGen tr gen).1
  obtain ⟨s,sg,sq,sr⟩ := fil.2.2.2 q qg r rg
  exact ⟨s,fil.1 s sg,sq,goodF.1 r s (fil.1 r rg) (fil.1 s sg) sr k⟩


omit tr d tools in
include ev in
lemma tests (base : Supported.{u} fun M _ => Base C L M) (ts : Supported.{u} fun M _ => Tools C M) (r : Bool) :
    TestRule (A := ZFSet.{u}) Vmem C L r ∧ Supported.{u} fun M _ => TestRule (B M) C L r := by
  apply liftTests
  apply weaken (join (join base ts) (join (readySupport C (parse (unbounded r)))
    (join (readySupport C (parse (arc r))) (readySupport C (parse injection)))))
  rintro M _ tr ⟨⟨d,tools⟩,h,k,i⟩ _
  exact localTests law ev tr d tools h k i

omit law tr d tools in
lemma groundProof (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (l : laws E L) (h : ∀ r, TestRule E C L r) : groundPreorder E C L := by
  intro K P R t o b pos pr ho sb co cb co' cb'
  constructor
  · intro p hp f nf rev force
    obtain ⟨T,gt,ht⟩ := decTable Z C L rev P R t p f o b
    exact impossible Z ac K pr pos.1 hp ho sb _ T gt ht
      ((h rev P R t p f o b co cb f pos hp co' cb').1 nf force)
  intro a ha
  obtain ⟨f,hf⟩ := (((successorBounds E Z o b sb).2.2 a).mp ha).2
  obtain ⟨ca,ka,_⟩ := (l.2.2.1 t).1 a
  obtain ⟨cf,kf,_⟩ := (l.2.2.1 t).1 f
  exact ⟨f,ca,cf,ka,kf,fun p hp => (h false P R t p cf a o ca co f pos hp ka co').2 kf hf⟩

omit law tr d tools in
lemma supportedZF {Q : Property.{u}} (s : Supported Q) (tr : Core.transSet Vmem M)
    (Z : modelsZF (B M)) : Q M := by
  obtain ⟨_,i,h⟩ := s
  exact h M tr (fun σ hs => Z σ (i hs))

end PreservationProof
open PreservationProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

set_option maxHeartbeats 800000 in
theorem properPreorderPreservation :
    Specs.JointFoundations.FND02.Preservation.properPreorderPreservation_type.{u} := by
  obtain ⟨C,_,_,hc⟩ := atomicForcing.{u+1}
  have cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, Atomic.clauses E C P R := fun E H P R => (hc E H P R).2.1
  obtain ⟨s,z,k⟩ := atomicTruth.{u} C cl
  have atS : Supported.{u} fun M _ => Specs.JointFoundations.FND02.atomicEquivalence C M :=
    ⟨s,z,fun M _ tr => (k M tr).2⟩
  obtain ⟨L,t,hn⟩ := names.{u+1}
  have ns := FormulaTruth.sentence.{u} t (fun E H =>
    (hn E).1.mpr ⟨((hn E).2 H).1,fun x y => (pairExists E H x y).exists⟩)
  obtain ⟨l,ev,ab⟩ := (hn (fun x y : ZFSet.{u} => x ∈ y)).2 ambient
  have base : Supported.{u} fun M _ => Base C L M := by
    apply weaken (join ns (join (lawSupport C cl) atS))
    rintro M _ tr ⟨h,⟨a,b⟩,c⟩
    have m := ((hn _).1.mp h).1
    have d := ab M tr h
    exact DecisionProof.Base.mk m d (buildExtension l ev M tr m d) a b c
  obtain ⟨am,sm⟩ := bothRules l ev base mapSem
  obtain ⟨ae,se⟩ := bothRules l ev base memSem
  have ts := toolsSupport.{u} (C := C) cl
  have rules := tests l ev base ts
  have ac : Core.satisfies (M := ZFSet.{u}) Vmem choiceAx default := by
    convert ambientChoice.{u} using 1
  refine ⟨C,L,⟨l,cl Vmem ambient,am,ae⟩,ev,fun φ => genericSupport l base φ,
    groundProof ambient ac l (fun r => (rules r).1),?_⟩
  intro M _ tr Z choice
  have d := supportedZF base tr Z
  have m := DecisionProof.Base.m d
  have g := groundProof Z choice m (fun r => supportedZF (rules r).2 tr Z)
  refine ⟨⟨m,cl _ Z,supportedZF sm tr Z,supportedZF se tr Z⟩,DecisionProof.Base.ab d,g,?_⟩
  intro K P R t o b pos pr ho sb G gen
  obtain ⟨W,ext,tw,sub⟩ := extension l tr d pos.2 gen
  let j : ↥M → ↥W := fun i => ⟨i.val,sub i.property⟩
  let _ : Nonempty ↥W := ⟨j o⟩
  obtain ⟨co,ko,_⟩ := (m.2.2.1 t).1 o
  obtain ⟨cb,kb,_⟩ := (m.2.2.1 t).1 b
  have bounded (w : ↥W) (rev : Bool) : ¬ Core.truth (B W) (unbounded rev) ![w,j o,j b] := by
    intro ub
    obtain ⟨f,hf,nf,vf⟩ := (ext w.val).mp w.property
    let a : ↥M := ⟨f,hf⟩
    have na := (absName d P a).mpr nf
    obtain ⟨p,pg,force⟩ := (readTruth l tr d (supportedZF ts tr Z) pos gen ext sub na (w := w) vf ko kb
      (supportedZF (readySupport C (parse (unbounded rev))) tr Z)).mp ub
    exact (g K P R t o b pos pr ho sb co cb ko kb).1 p (gen.1.1 p.val pg) a na rev force
  refine ⟨W,ext,tw,j,fun _ => rfl,bounded,?_,?_⟩
  · rintro ⟨f,hf,range,inj⟩
    apply bounded f true
    apply (ubSpec _ _ _ _).mpr
    constructor
    · intro x _ y _ z _ h k
      exact inj y z x ((graphFormulas (B W) ![f,x,y] 0 2 1).2.1.mp h)
        ((graphFormulas (B W) ![f,x,z] 0 2 1).2.1.mp k)
    intro i hi
    obtain ⟨x,v,_⟩ := hf.1.2 i hi
    exact ⟨x,range i x v,i,hi,(graphFormulas (B W) ![f,x,i] 0 2 1).2.1.mpr v,.inr rfl⟩
  intro a ha
  let x : ↥M := ⟨a.val,tr _ b.property _ ha⟩
  obtain ⟨f,hf⟩ := (((successorBounds (B M) Z o b sb).2.2 x).mp ha).2
  exact ⟨j f,moveInj tr tw j (fun _ => rfl) (f := f) (a := x) (b := o) hf⟩

theorem properPreservation :
    Specs.JointFoundations.FND02.Preservation.properPreservation_type.{u} := by
  obtain ⟨C,L,res,ev,sup,amb,innerResult⟩ := properPreorderPreservation.{u}
  have restrict {A : Type (u+1)} [Nonempty A] {E : A → A → Prop}
      (h : groundPreorder E C L) : ground E C L :=
    fun K P R t o b pos => h K P R t o b ⟨pos.1.1,pos.2⟩
  refine ⟨C,L,res,ev,sup,restrict amb,?_⟩
  intro M _ tr Z ac
  obtain ⟨r,a,g,h⟩ := innerResult M tr Z ac
  exact ⟨r,a,restrict g,fun K P R t o b pos => h K P R t o b ⟨pos.1.1,pos.2⟩⟩

end JointFoundations.FND02

