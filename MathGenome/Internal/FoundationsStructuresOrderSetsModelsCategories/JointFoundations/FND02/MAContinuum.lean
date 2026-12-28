import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAContinuum
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAContinuumTransfer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAViewZF
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAViewChoice
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAViewCardinals
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MACodes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Cohen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccSuccessor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_04
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAContinuumTransfer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAIteration
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAViewCardinals
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAViewChoice
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAViewZF
universe u w
namespace JointFoundations.FND02.MAContinuum
open Core Core.Forcing Core.Names Core.ForcingSyntax Core.Atomic Core.Iterations
open Core.MACodes Core.MAIteration FormulaTruth TruthProof CoverProof
open Specs.JointFoundations.FND02.MAContinuum
open private smaller from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private preTruth dataSupport from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private TwoStep.absoluteName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep

theorem localTests_conditional.{v} : local_type.{v} := Iterations.localTests

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
variable {M : ZFSet.{u}} [Nonempty ↥M] {P R : ↥M} {C D : Atomic.Codes}

/-- The recursive equations determine atomic forcing on a transitive ground,
even when the two presentations have different support outside the preorder. -/
theorem atomicAgreement (tr : transSet Vmem M) (c : clauses (B M) C P R)
    (d : clauses (B M) D P R) :
    ∀ x y p, (B M) p P → (test (B M) C.equal P R x y p ↔ test (B M) D.equal P R x y p) ∧
      (test (B M) C.member P R x y p ↔ test (B M) D.member P R x y p) := by
  let agree := fun x y => ∀ p, (B M) p P →
    (test (B M) C.equal P R x y p ↔ test (B M) D.equal P R x y p)
  have mem (x y p) (ih : ∀ a b, graphValue (B M) y a b → agree x a) :
      test (B M) C.member P R x y p ↔ test (B M) D.member P R x y p := by
    rw [c.1,d.1]
    unfold memberStep denseAt
    exact forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun r => and_congr_right fun hr => and_congr Iff.rfl
        (exists_congr fun a => exists_congr fun b => and_congr_right fun h =>
          and_congr Iff.rfl (ih a b h r hr))
  have inc (x y p) (ih : ∀ a b, graphValue (B M) x a b →
      ∀ i j, graphValue (B M) y i j → agree a i) :
      test (B M) C.inclusion P R x y p ↔ test (B M) D.inclusion P R x y p := by
    rw [c.2.1,d.2.1]
    exact forall_congr' fun a => forall_congr' fun b => forall_congr' fun h =>
      forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun _ => mem a y q (ih a b h)
  have symm (x y) (h : agree x y) : agree y x := by
    intro p hp
    specialize h p hp
    rw [c.2.2 _ _ _ hp,d.2.2 _ _ _ hp] at h ⊢
    unfold both at *
    exact and_comm.trans (h.trans and_comm)
  have eq (x) : ∀ y, agree x y := by
    induction x using (InvImage.wf (fun i : ↥M => i.val.rank) wellFounded_lt).induction with
    | h x ih =>
      intro y p hp
      rw [c.2.2 _ _ _ hp,d.2.2 _ _ _ hp]
      exact and_congr (inc x y p fun a _ h i _ _ => ih a (smaller tr h) i)
        (inc y x p fun i _ _ a _ h => symm a i (ih a (smaller tr h) i))
  exact fun x y p hp => ⟨eq x y p hp,mem x y p fun a _ _ => eq x a⟩

theorem forcingTreeAgreement (tr : transSet Vmem M) (c : clauses (B M) C P R)
    (d : clauses (B M) D P R) {α : Type} (v : α → ↥M) {n} (t : Tree α n)
    (b : Fin n → ↥M) (p) (hp : (B M) p P) :
    forces (B M) C P R Set.univ v t b p ↔ forces (B M) D P R Set.univ v t b p := by
  induction t generalizing p with
  | bot => exact Iff.rfl
  | equal x y => exact (atomicAgreement tr c d _ _ p hp).1
  | member x y => exact (atomicAgreement tr c d _ _ p hp).2
  | neg t ih =>
    rw [forces,forces]
    exact forall_congr' fun q => forall_congr' fun hq => forall_congr' fun _ =>
      not_congr (ih b q hq)
  | conj t s ih jh =>
    rw [forces,forces]
    exact and_congr (ih b p hp) (jh b p hp)
  | ex t ih =>
    rw [forces,forces]
    exact forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun r => and_congr_right fun hr => and_congr Iff.rfl
        (exists_congr fun x => and_congr Iff.rfl (and_congr Iff.rfl (ih _ r hr)))

/-- All name values form a set, without any antisymmetry condition on R. -/
theorem extensionExists {N : Names.Codes} (l : laws (M := ZFSet.{u}) Vmem N)
    (M : ZFSet.{u}) (P : ↥M) (G : ZFSet.{u}) : ∃ W, TwoStep.extension N M P G W := by
  let T := {x : ↥M // name Vmem N P.val x.val}
  have vt := (l.2.2.2.2.1 G).1
  refine ⟨ZFSet.range (fun x : T => (vt x.val.val).exists.choose),fun y => ZFSet.mem_range.trans ?_⟩
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,x.val.property,x.property,(vt _).exists.choose_spec⟩
  · rintro ⟨x,hx,nx,k⟩
    exact ⟨⟨⟨x,hx⟩,nx⟩,(vt x).unique (vt x).exists.choose_spec k⟩

theorem sentenceTruth {N : Names.Codes} (l : laws (M := ZFSet.{u}) Vmem N)
    (tr : transSet Vmem M) (H : modelsZF (B M)) (pre : isPreorder (B M) P R)
    (c : clauses (B M) C P R) {o} (top : greatest (B M) P R o)
    {G W : ZFSet.{u}} (gen : isGeneric Vmem M P.val R.val G)
    (ext : TwoStep.extension N M P G W) (φ : L.Sentence) :
    Core.truth (B W) φ Empty.elim ↔
      ∃ p : ↥M, p.val ∈ G ∧ forces (B M) C P R Set.univ Empty.elim (parse φ) Fin.elim0 p := by
  obtain ⟨D,_,_,hc⟩ := atomicForcing.{u+1}
  obtain ⟨S,hS,k⟩ := dataSupport.{u} D (fun E h P R => (hc E h P R).2.1)
  obtain ⟨T,hT,r⟩ := readySupport.{u} D (parse φ)
  have eq := preTruth tr (k M tr (fun σ h => H σ (hS h))) l P R o G W ⟨pre,top⟩ gen
    (TwoStep.absoluteName l tr H P) ext Empty.elim Empty.elim (fun i => Empty.elim i)
    (parse φ) (r M tr (fun σ h => H σ (hT h))) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  refine (parseCorrect (B W) φ Empty.elim Fin.elim0).symm.trans (eq.trans ?_)
  exact exists_congr fun p => and_congr_right fun pg =>
    forcingTreeAgreement tr (hc _ H P R).2.1 c _ _ _ p (gen.1.1 _ pg)

theorem actual_of_forced : forced_type.{u+1} → actual_type.{u} := by
  intro forced N l M _ tr E C o a k H φ corr f r z u X L Q S T F h P R D st G gen
  obtain ⟨t,top,_,ht⟩ := forced E C N o a k H φ corr f r z u X L Q S T F h P R D st
  obtain ⟨ord,inp,sys,fac,_⟩ := h.system
  have pre := ((Iterations.verification E H.zf H.ac C H.valid false k Q S T F ord inp sys fac).pre
    k P R D st).1
  obtain ⟨W,ext⟩ := extensionExists l M P G
  refine ⟨W,ext,(sentenceTruth l tr H.zf pre (H.valid P R pre).1 top gen ext continuum).mpr ?_⟩
  have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  obtain ⟨p,hp⟩ := g.1.2.1
  exact ⟨t,g.1.2.2.1 _ hp t top.1 (top.2 p (g.1.1 _ hp)),ht⟩

open private two extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
section GroundBounds
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {N : Names.Codes}
  {o l k T U V t : A}

/-- At every condition the subsets of check omega are exactly the elements
of a single name whose immediate subnames are indexed by k. -/
theorem powerName (H : Ground E C N o l k) (pre : isPreorder E U V)
    (top : greatest E U V t) (rest : isRestriction E T k t)
    (bound : (∃ f, listing E N T l k k U V o f) ∧ represents E C N T l k U V o) :
    ∃ f L W, graphOn E f k ∧ isRange E f L ∧ injectsInto E L k ∧ (∀ n, E n L ↔ nice E N T l k U V o n) ∧
      isName E U W ∧ (∀ x p, graphValue E W x p ↔ E x L ∧ p = t) ∧
      ∀ co, check E N t o co → ∀ x p, isName E U x → E p U →
        (test E C.member U V x W p ↔ test E C.inclusion U V x co p) := by
  obtain ⟨⟨f,g,L,ran,size,ls⟩,rep⟩ := bound
  obtain ⟨b,hb⟩ := two H.zf t t
  obtain ⟨W,hw,_⟩ := existsProduct E H.zf L b
  have entry (x p) : graphValue E W x p ↔ E x L ∧ p = t := by
    constructor
    · rintro ⟨z,hz,j⟩
      obtain ⟨y,hy,q,hq,e⟩ := (hw z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E H.zf _ _ _ _ _ _ j e).mp rfl
      exact ⟨hy,Or.elim ((hb p).mp hq) id id⟩
    · rintro ⟨hx,rfl⟩
      obtain ⟨z,j,_⟩ := pairExists E H.zf x p
      exact ⟨z,(hw z).mpr ⟨x,hx,p,(hb p).mpr (.inl rfl),j⟩,j⟩
  have nw : isName E U W := by
    apply (H.names.1 U W).mp
    apply (H.names.2.1 U W).mpr
    intro z hz
    obtain ⟨x,hx,q,hq,e⟩ := (hw z).mp hz
    have eq : q = t := Or.elim ((hb q).mp hq) id id
    exact ⟨x,(H.names.1 U x).mpr ((ls x).mp hx).1,t,top.1,eq ▸ e⟩
  refine ⟨f,L,W,g,ran,size,ls,nw,entry,?_⟩
  intro co ck x p nx hp
  have d : TwoStep.Data E C U V := ⟨H.zf,H.ac,pre,H.valid U V pre⟩
  have c := d.V.1
  rw [c.1]
  constructor
  · intro h
    apply (c.2.1 _ _ _).mpr
    intro a s ha q hq qp qs
    apply (c.1 _ _ _).mpr
    intro r hr rq
    obtain ⟨i,hi,ir,n,b',en,_,eq⟩ := h r hr (d.tr hr hq hp rq qp)
    have sub := (c.2.1 x n i).mp ((c.2.2 x n i hi).mp eq).1
    have m := sub a s ha i hi (d.refl hi)
      (pre.2.2.2 i q s hi hq (by
        obtain ⟨z,hz,j⟩ := qs
        obtain ⟨_,_,_,hv,e⟩ := pre.2.1 z hz
        obtain ⟨_,rfl⟩ := (pairEquality E H.zf _ _ _ _ _ _ j e).mp rfl
        exact hv) (d.tr hi hr hq ir rq) qs)
    obtain ⟨j,hj,ji,y,u,⟨z,hz,e⟩,_,ey⟩ := (c.1 a n i).mp m i hi (d.refl hi)
    obtain ⟨_,t',rt,items,_⟩ := (ls n).mp ((entry n b').mp en).1
    have et : t' = t := extSet H.zf fun z => (rt z).trans (rest z).symm
    subst t'
    obtain ⟨a',y',u',ha',cy,_,_,e'⟩ := items z hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H.zf _ _ _ _ _ _ e e').mp rfl
    obtain ⟨z',j',_⟩ := pairExists E H.zf y t
    exact ⟨j,hj,d.tr hj hi hr ji ir,y,t,
      ⟨z',((H.names.2.2.1 t).2 _ _ ck z').mpr ⟨a',ha',y,cy,j'⟩,j'⟩,top.2 j hj,ey⟩
  intro h
  obtain ⟨n,hn,e⟩ := rep p x t co hp nx rest ck h
  intro q hq qp
  exact ⟨q,hq,d.refl hq,n,t,(entry n t).mpr ⟨(ls n).mpr hn,rfl⟩,top.2 q hq,
    (d.V.2.2 x n).2.1 p q hp hq qp e⟩
end GroundBounds

open NameProof ExtensionProof
open private transfer graphDown graphUp checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

/-- The listed names exhaust all subsets of omega in each actual extension.
The set of these subsets is itself the value of a ground name. -/
theorem listedValues
    (pres : Specs.JointFoundations.FND02.MAIteration.preservation_type.{u+1})
    (reals : Specs.JointFoundations.FND02.MACodes.reals_type.{u+1})
    (desc : Specs.JointFoundations.FND02.MACodes.actual_type.{u})
    {N : Names.Codes} (law : laws (M := ZFSet.{u}) Vmem N)
    (tr : transSet Vmem M) {o l k : ↥M} (H : Ground (B M) C N o l k)
    {φ f r z a X L Q S T F D}
    (h : Construction (B M) C N φ o l k f r z a X L Q S T F)
    (st : stage (B M) F k P R D)
    {G W : ZFSet.{u}} (gen : isGeneric Vmem M P.val R.val G)
    (ext : TwoStep.extension N M P G W) :
    ∃ b A τ : ↥M, graphOn (B M) b k ∧ isRange (B M) b A ∧ injectsInto (B M) A k ∧
      (∀ n, (B M) n A → isName (B M) P n) ∧
      isName (B M) P τ ∧ ∃ Y ∈ W, val Vmem N G τ.val Y ∧
        (∀ y, y ∈ Y ↔ y ∈ W ∧ y ⊆ o.val) ∧
        ∀ y, y ∈ Y ↔ ∃ i n : ↥M, (B M) i k ∧ graphValue (B M) b i n ∧ val Vmem N G n.val y := by
  let E := B M
  have cc := pres E C N o l k H Q S T F h.system h.forced k P R D st
  obtain ⟨ord,inp,sys,fac,_⟩ := h.system
  obtain ⟨pre,t,top,rest⟩ := (Iterations.verification E H.zf H.ac C H.valid false k Q S T F
    ord inp sys fac).pre _ _ _ _ st
  have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  obtain ⟨p,hp⟩ := g.1.2.1
  have tg : t.val ∈ G := g.1.2.2.1 _ hp t top.1 (top.2 p (g.1.1 _ hp))
  have abs := transfer ambient tr law H.names (fun a b => (pairExists E H.zf a b).exists)
  have bound := reals E C N o l k H Q S T F h.system P R D st cc
  obtain ⟨b,A,τ,gb,ran,inj,ls,nt,entry,_⟩ := powerName H pre top rest bound
  obtain ⟨Y,vy,_⟩ := (law.2.2.2.2.1 G).1 τ.val
  have read (y) : y ∈ Y ↔ ∃ n : ↥M, E n A ∧ val Vmem N G n.val y := by
    apply ((law.2.2.2.2.1 G).2 _ _ vy y).trans
    constructor
    · rintro ⟨n,⟨q,_,e⟩,v⟩
      obtain ⟨nm,qm,j⟩ := graphDown tr (x := τ) e
      exact ⟨⟨n,nm⟩,((entry _ _).mp j).1,v⟩
    · rintro ⟨n,hn,v⟩
      exact ⟨_,⟨_,tg,graphUp tr ((entry n t).mpr ⟨hn,rfl⟩)⟩,v⟩
  refine ⟨b,A,τ,gb,ran,inj,fun n hn => ((ls n).mp hn).1,nt,Y,(ext Y).mpr ⟨_,τ.property,(TwoStep.absoluteName law tr H.zf P τ).mp nt,vy⟩,
    vy,?_,?_⟩
  · intro y
    rw [read]
    constructor
    · rintro ⟨n,hn,v⟩
      obtain ⟨nn,s,rs,items,_⟩ := (ls n).mp hn
      have et : s = t := extSet H.zf fun z => (rs z).trans (rest z).symm
      subst s
      refine ⟨(ext y).mpr ⟨_,n.property,(TwoStep.absoluteName law tr H.zf P n).mp nn,v⟩,?_⟩
      intro x hx
      obtain ⟨m,⟨q,_,j⟩,vm⟩ := ((law.2.2.2.2.1 G).2 _ _ v x).mp hx
      obtain ⟨hm,hq,i,hi,e⟩ := graphDown tr (x := n) j
      obtain ⟨a',m',q',ha,ck,_,_,e'⟩ := items i hi
      obtain ⟨eq,_⟩ := (pairEquality E H.zf _ _ _ _ _ _ e e').mp rfl
      subst m'
      have va := (checkFacts ambient law P.val t.val G top.1 tg a'.val _
        ((abs.2.1 _ _ _).mp ck)).2
      rw [((law.2.2.2.2.1 G).1 _).unique vm va]
      exact ha
    · rintro ⟨hy,sub⟩
      obtain ⟨x,hx,nx,vx⟩ := (ext y).mp hy
      have small : injectsInto E o l := inclusionInjection H.zf (H.first.2.1.1.1 o H.first.2.2.1)
      obtain ⟨n,hn,vn,_⟩ := desc N law M tr C o l k H Q S T F h.system P R D st cc G gen o
        ⟨x,hx⟩ small ((TwoStep.absoluteName law tr H.zf P _).mpr nx) y vx sub
      exact ⟨n,(ls n).mpr hn,vn⟩
  · intro y
    rw [read]
    constructor
    · rintro ⟨n,hn,vn⟩
      obtain ⟨i,j⟩ := (ran n).mp hn
      exact ⟨i,n,(gb.1.1 i).mpr ⟨n,j⟩,j,vn⟩
    · rintro ⟨i,n,_,j,vn⟩
      exact ⟨n,(ran n).mpr ⟨i,j⟩,vn⟩

section Sequence
open FirstOrder FirstOrder.Language
open private pairReal useOne oneReal evaluate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))
local notation "s₄" x:max => some (some (some (some x)))

def double (E : A → A → Prop) (t x y z : A) :=
  ∃ i j, kuratowski E x t i ∧ kuratowski E y t j ∧ twoSet E i j z

def ordered (E : A → A → Prop) (t x y z : A) :=
  ∃ i j, double E t x x i ∧ double E t x y j ∧ double E t i j z

private def doubleF (t x y z : α) :=
  exist (exist (Core.pair (s₂ x) (s₂ t) v1 ⊓ Core.pair (s₂ y) (s₂ t) v0 ⊓
    unordered v1 v0 (s₂ z)))

private def orderedF (t x y z : α) :=
  exist (exist (doubleF (s₂ t) (s₂ x) (s₂ x) v1 ⊓ doubleF (s₂ t) (s₂ x) (s₂ y) v0 ⊓
    doubleF (s₂ t) v1 v0 (s₂ z)))

private theorem doubleReal (t x y z : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (doubleF t x y z) s ↔ double E (s t) (s x) (s y) (s z) := by
  let _ := interpret E
  simp only [doubleF,existClause,Formula.realize_inf,pairReal,Core.unordered,univClause,Formula.realize_iff,
    memReal,Formula.realize_sup,eqReal,Option.elim,double,twoSet,and_assoc]

private theorem orderedReal (t x y z : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (orderedF t x y z) s ↔ ordered E (s t) (s x) (s y) (s z) := by
  let _ := interpret E
  simp only [orderedF,existClause,Formula.realize_inf,doubleReal,Option.elim,ordered,and_assoc]

theorem doubleUnique (H : modelsZF E) (t x y : A) : ∃! z, double E t x y z := by
  obtain ⟨i,hi,ui⟩ := pairExists E H x t
  obtain ⟨j,hj,uj⟩ := pairExists E H y t
  obtain ⟨z,hz⟩ := two H i j
  refine ⟨z,⟨i,j,hi,hj,hz⟩,?_⟩
  rintro z' ⟨a,b,ha,hb,h⟩
  rw [ui a ha,uj b hb] at h
  exact extSet H fun w => (h w).trans (hz w).symm

theorem orderedUnique (H : modelsZF E) (t x y : A) : ∃! z, ordered E t x y z := by
  obtain ⟨i,hi,ui⟩ := doubleUnique H t x x
  obtain ⟨j,hj,uj⟩ := doubleUnique H t x y
  obtain ⟨z,hz,uz⟩ := doubleUnique H t i j
  refine ⟨z,⟨i,j,hi,hj,hz⟩,?_⟩
  rintro z' ⟨a,b,ha,hb,h⟩
  rw [ui a ha,uj b hb] at h
  exact uz z' h

variable {N : Names.Codes} {t x y z U : A}
theorem doubleNamed (l : laws E N) (ht : E t U) (nx : name E N U x)
    (ny : name E N U y) (h : double E t x y z) : name E N U z := by
  obtain ⟨i,j,hi,hj,hz⟩ := h
  apply (l.2.1 U z).mpr
  intro a ha
  rcases (hz a).mp ha with rfl | rfl
  · exact ⟨x,nx,t,ht,hi⟩
  · exact ⟨y,ny,t,ht,hj⟩

theorem orderedNamed (l : laws E N) (ht : E t U) (nx : name E N U x)
    (ny : name E N U y) (h : ordered E t x y z) : name E N U z := by
  obtain ⟨i,j,hi,hj,hz⟩ := h
  exact doubleNamed l ht (doubleNamed l ht nx nx hi) (doubleNamed l ht nx ny hj) hz

def sequenceEntry (E : A → A → Prop) (N : Names.Codes) (t b i z : A) :=
  ∃ c n a, check E N t i c ∧ graphValue E b i n ∧ ordered E t c n a ∧ kuratowski E a t z

private def entryCode (N : Names.Codes) : ClassRec.Rel 2 :=
  exist (exist (exist (useOne N.checkF (s₃ (s₂ 0)) (s₃ v1) v2 ⊓
    Core.eval (s₃ (s₂ 1)) (s₃ v1) v1 ⊓ orderedF (s₃ (s₂ 0)) v2 v1 v0 ⊓
    Core.pair v0 (s₃ (s₂ 0)) (s₃ v0))))

private theorem entryReal (N : Names.Codes) (t b i z : A) :
    instanceRel E (entryCode N) ![t,b] i z ↔ sequenceEntry E N t b i z := by
  let _ := interpret E
  simp only [instanceRel,Core.satisfies,entryCode,existClause,Formula.realize_inf,oneReal,
    realEval,orderedReal,pairReal,Option.elim,and_assoc]
  rfl

/-- Replace each index by the top-tagged name of its ordered pair with the
corresponding value. Replacement is performed inside the ground. -/
theorem sequenceName (H : modelsZF E) (l : laws E N) (ht : E t U) {b k : A}
    (gb : graphOn E b k) (nm : ∀ i n, graphValue E b i n → isName E U n) :
    ∃ s, isName E U s ∧ ∀ z, E z s ↔ ∃ i, E i k ∧ sequenceEntry E N t b i z := by
  have one (i) (hi : E i k) : ∃! z, instanceRel E (entryCode N) ![t,b] i z := by
    simp only [entryReal]
    obtain ⟨c,hc,uc⟩ := (l.2.2.1 t).1 i
    obtain ⟨n,hn,un⟩ := gb.1.2 i hi
    obtain ⟨a,ha,ua⟩ := orderedUnique H t c n
    obtain ⟨z,hz,uz⟩ := pairExists E H a t
    refine ⟨z,⟨c,n,a,hc,hn,ha,hz⟩,?_⟩
    rintro w ⟨d,m,r,hd,hm,hr,hw⟩
    rw [uc d hd,un m hm] at hr
    rw [ua r hr] at hw
    exact uz w hw
  obtain ⟨s,hs,_⟩ := exactImage E H _ _ k one
  simp only [entryReal] at hs
  refine ⟨s,(l.1 U s).mp ((l.2.1 U s).mpr ?_),hs⟩
  intro z hz
  obtain ⟨i,_,c,n,a,hc,hn,ha,e⟩ := (hs z).mp hz
  exact ⟨a,orderedNamed l ht ((evaluate H l).1 U t ht i c hc)
    ((l.1 _ _).mpr (nm i n hn)) ha,t,ht,e⟩
end Sequence

section Evaluate
variable {N : Names.Codes} {G : ZFSet.{u}} {t x y z : ↥M} {a b : ZFSet.{u}}

theorem doubleValue (tr : transSet Vmem M) (H : modelsZF (B M))
    (law : laws (M := ZFSet.{u}) Vmem N) (tg : t.val ∈ G)
    (vx : val Vmem N G x.val a) (vy : val Vmem N G y.val b)
    (h : double (B M) t x y z) : val Vmem N G z.val {a,b} := by
  obtain ⟨i,j,hi,hj,hz⟩ := h
  obtain ⟨d,vd,_⟩ := (law.2.2.2.2.1 G).1 z.val
  suffices d = {a,b} from this ▸ vd
  apply ZFSet.ext
  intro w
  rw [ZFSet.mem_pair]
  apply ((law.2.2.2.2.1 G).2 _ _ vd w).trans
  constructor
  · rintro ⟨m,⟨p,_,e⟩,v⟩
    obtain ⟨hm,hp,q,hq,eq⟩ := graphDown tr (x := z) e
    rcases (hz q).mp hq with rfl | rfl
    · have u := (pairEquality _ H _ _ _ _ _ _ eq hi).mp rfl
      rw [← u.1] at vx
      exact .inl (((law.2.2.2.2.1 G).1 _).unique v vx)
    · have u := (pairEquality _ H _ _ _ _ _ _ eq hj).mp rfl
      rw [← u.1] at vy
      exact .inr (((law.2.2.2.2.1 G).1 _).unique v vy)
  · rintro (rfl | rfl)
    · exact ⟨_,⟨_,tg,graphUp tr (x := z) (s := x) (p := t)
        ⟨i,(hz i).mpr (.inl rfl),hi⟩⟩,vx⟩
    · exact ⟨_,⟨_,tg,graphUp tr (x := z) (s := y) (p := t)
        ⟨j,(hz j).mpr (.inr rfl),hj⟩⟩,vy⟩

theorem orderedValue (tr : transSet Vmem M) (H : modelsZF (B M))
    (law : laws (M := ZFSet.{u}) Vmem N) (tg : t.val ∈ G)
    (vx : val Vmem N G x.val a) (vy : val Vmem N G y.val b)
    (h : ordered (B M) t x y z) : val Vmem N G z.val (ZFSet.pair a b) := by
  obtain ⟨i,j,hi,hj,hz⟩ := h
  have m := doubleValue tr H law tg vx vx hi
  rw [ZFSet.pair_eq_singleton] at m
  exact doubleValue tr H law tg m (doubleValue tr H law tg vx vy hj) hz

theorem sequenceValue (tr : transSet Vmem M) (H : modelsZF (B M))
    (law : laws (M := ZFSet.{u}) Vmem N) (l : laws (B M) N)
    (ht : (B M) t P) (tg : t.val ∈ G) {k f s : ↥M}
    (hs : ∀ z, (B M) z s ↔ ∃ i, (B M) i k ∧ sequenceEntry (B M) N t f i z)
    {d} (vd : val Vmem N G s.val d) (w) :
    w ∈ d ↔ ∃ i n : ↥M, (B M) i k ∧ graphValue (B M) f i n ∧
      ∃ y, val Vmem N G n.val y ∧ w = ZFSet.pair i.val y := by
  have abs := transfer ambient tr law l (fun a b => (pairExists _ H a b).exists)
  have chk (i c : ↥M) (h : check (B M) N t i c) :=
    (checkFacts ambient law P.val t.val G ht tg i.val c.val ((abs.2.1 _ _ _).mp h)).2
  apply ((law.2.2.2.2.1 G).2 _ _ vd w).trans
  constructor
  · rintro ⟨m,⟨p,_,e⟩,v⟩
    obtain ⟨hm,hp,q,hq,eq⟩ := graphDown tr (x := s) e
    obtain ⟨i,hi,c,n,a,hc,hn,ha,ea⟩ := (hs q).mp hq
    obtain ⟨rfl,_⟩ := (pairEquality _ H _ _ _ _ _ _ eq ea).mp rfl
    obtain ⟨y,vy,_⟩ := (law.2.2.2.2.1 G).1 n.val
    exact ⟨i,n,hi,hn,y,vy,((law.2.2.2.2.1 G).1 _).unique v
      (orderedValue tr H law tg (chk _ _ hc) vy ha)⟩
  · rintro ⟨i,n,hi,hn,y,vy,rfl⟩
    obtain ⟨c,hc,_⟩ := (l.2.2.1 t).1 i
    obtain ⟨a,ha,_⟩ := orderedUnique H t c n
    obtain ⟨q,eq,_⟩ := pairExists _ H a t
    have hq := (hs q).mpr ⟨i,hi,c,n,a,hc,hn,ha,eq⟩
    exact ⟨_,⟨_,tg,graphUp tr (x := s) (s := a) (p := t) ⟨q,hq,eq⟩⟩,
      orderedValue tr H law tg (chk _ _ hc) vy ha⟩
end Evaluate

/-- A surjection in the extension, with domain the ground second uncountable
cardinal and range the full internal power set of ground omega. -/
theorem subsetSurjection
    (pres : Specs.JointFoundations.FND02.MAIteration.preservation_type.{u+1})
    (reals : Specs.JointFoundations.FND02.MACodes.reals_type.{u+1})
    (desc : Specs.JointFoundations.FND02.MACodes.actual_type.{u})
    {N : Names.Codes} (law : laws (M := ZFSet.{u}) Vmem N)
    (tr : transSet Vmem M) {o l k : ↥M} (H : Ground (B M) C N o l k)
    {φ f r z a X L Q S T F D}
    (h : Construction (B M) C N φ o l k f r z a X L Q S T F)
    (st : stage (B M) F k P R D)
    {G W : ZFSet.{u}} (gen : isGeneric Vmem M P.val R.val G)
    (ext : TwoStep.extension N M P G W) :
    ∃ K Y d : ↥W, K.val = k.val ∧ graphOn (B W) d K ∧ isRange (B W) d Y ∧
      ∀ y : ↥W, (B W) y Y ↔ y.val ⊆ o.val := by
  obtain ⟨b,A,τ,gb,ran,_,nm,_,Y,hy,_,sub,read⟩ :=
    listedValues pres reals desc law tr H h st gen ext
  obtain ⟨ord,inp,sys,fac,_⟩ := h.system
  obtain ⟨_,t,top,_⟩ := (Iterations.verification _ H.zf H.ac C H.valid false k Q S T F
    ord inp sys fac).pre _ _ _ _ st
  have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  obtain ⟨p,hp⟩ := g.1.2.1
  have tg : t.val ∈ G := g.1.2.2.1 _ hp t top.1 (top.2 p (g.1.1 _ hp))
  obtain ⟨s,ns,hs⟩ := sequenceName H.zf H.names top.1 gb
    (fun i n j => nm n ((ran n).mpr ⟨i,j⟩))
  obtain ⟨d,vd,_⟩ := (law.2.2.2.2.1 G).1 s.val
  have hd := (ext d).mpr ⟨_,s.property,(TwoStep.absoluteName law tr H.zf P s).mp ns,vd⟩
  have ev := sequenceValue tr H.zf law H.names top.1 tg hs vd
  have abs := transfer ambient tr law H.names (fun a b => (pairExists _ H.zf a b).exists)
  have old (x : ↥M) : x.val ∈ W := by
    obtain ⟨c,ck,_⟩ := (H.names.2.2.1 t).1 x
    exact (ext _).mpr ⟨_,c.property,checkFacts ambient law P.val t.val G top.1 tg _ _
      ((abs.2.1 _ _ _).mp ck)⟩
  have tw : transSet Vmem W := by
    intro y hy z hz
    obtain ⟨x,hx,nx,vx⟩ := (ext y).mp hy
    obtain ⟨u,⟨q,_,j⟩,vu⟩ := ((law.2.2.2.2.1 G).2 x y vx z).mp hz
    obtain ⟨um,_⟩ := graphDown tr (x := ⟨x,hx⟩) j
    obtain ⟨i,hi,e⟩ := j
    obtain ⟨v,nv,w,_,e'⟩ := (law.2.1 _ _).mp nx i hi
    obtain ⟨rfl,rfl⟩ := (pairEquality Vmem ambient _ _ _ _ _ _ e e').mp rfl
    exact (ext z).mpr ⟨u,um,nv,vu⟩
  let K : ↥W := ⟨_,old k⟩
  let D' : ↥W := ⟨d,hd⟩
  let j (i : ↥M) : ↥W := ⟨_,old i⟩
  have values (x y : ↥W) : graphValue (B W) D' x y ↔
      ∃ i n : ↥M, (B M) i k ∧ graphValue (B M) b i n ∧
        val Vmem N G n.val y.val ∧ x.val = i.val := by
    apply (ExternalGround.groundValue W tw D' x y).trans
    apply (ev _).trans
    constructor
    · rintro ⟨i,n,hi,hn,z,vz,e⟩
      obtain ⟨u,v⟩ := ZFSet.pair_inj.mp e
      exact ⟨i,n,hi,hn,v ▸ vz,u⟩
    · rintro ⟨i,n,hi,hn,v,e⟩
      exact ⟨i,n,hi,hn,_,v,ZFSet.pair_inj.mpr ⟨e,rfl⟩⟩
  have total (x : ↥W) (hx : (B W) x K) : ∃! y, graphValue (B W) D' x y := by
    let i : ↥M := ⟨x.val,tr _ k.property _ hx⟩
    obtain ⟨n,hn,un⟩ := gb.1.2 i hx
    obtain ⟨y,vy,uy⟩ := (law.2.2.2.2.1 G).1 n.val
    have yw := ((sub y).mp ((read y).mpr ⟨i,n,hx,hn,vy⟩)).1
    refine ⟨⟨y,yw⟩,(values _ _).mpr ⟨i,n,hx,hn,vy,rfl⟩,?_⟩
    intro z e
    obtain ⟨a,m,_,hm,vz,eq⟩ := (values _ _).mp e
    have ea : i = a := Subtype.ext eq
    subst a
    rw [un m hm] at vz
    exact Subtype.ext (uy _ vz)
  refine ⟨K,⟨Y,hy⟩,D',rfl,⟨⟨?_,total⟩,?_⟩,?_,fun y =>
    (sub y.val).trans (and_iff_right y.property)⟩
  · intro x
    refine ⟨fun hx => (total x hx).exists,?_⟩
    rintro ⟨y,v⟩
    obtain ⟨i,n,hi,_,_,e⟩ := (values _ _).mp v
    change x.val ∈ k.val
    rw [e]
    exact hi
  · intro w hw
    obtain ⟨i,n,hi,hn,y,vy,e⟩ := (ev w.val).mp hw
    have yw := ((sub y).mp ((read y).mpr ⟨i,n,hi,hn,vy⟩)).1
    exact ⟨j i,hi,⟨y,yw⟩,(ExternalGround.groundPair W tw _ _ w).mpr e⟩
  · intro y
    apply (read y.val).trans
    constructor
    · rintro ⟨i,n,hi,hn,vy⟩
      exact ⟨j i,(values _ _).mpr ⟨i,n,hi,hn,vy,rfl⟩⟩
    · rintro ⟨x,hx⟩
      obtain ⟨i,n,hi,hn,v,_⟩ := (values _ _).mp hx
      exact ⟨i,n,hi,hn,v⟩

section Cardinal
open FirstOrder FirstOrder.Language Arithmetic
open private chooseInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private graphExt memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private seqIff realGraph realEval cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {o l k z u b D Y d : A}

theorem rangeBound (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (g : graphOn E d k) (ran : isRange E d Y) : injectsInto E Y k := by
  refine chooseInj H ac Y k (fun x y => graphValue E d y x)
    (Core.eval (some (some (0 : Fin 1))) none (some none)) (fun _ => d) ?_ ?_ ?_
  · intro x y
    exact realEval (E := E) (α := Option (Option (Fin 1))) (some (some 0)) none (some none)
      (fun i => i.elim y (fun j => j.elim x (fun _ => d)))
  · intro x hx
    obtain ⟨i,h⟩ := (ran x).mp hx
    exact ⟨i,(g.1.1 i).mpr ⟨x,h⟩,h⟩
  · intro x y i _ _ hx hy
    exact (g.1.2 i ((g.1.1 i).mpr ⟨x,hx⟩)).unique hx hy

theorem binaryBound (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (hz : Omega.voidSet E z) (hu : Omega.nextSet E z u) (hb : Omega.nextSet E u b)
    (maps : isMaps E o b D) (power : ∀ y, E y Y ↔ setIncl E y o) :
    injectsInto E D Y := by
  let R := fun f y => ∀ i, E i o → (E i y ↔ graphValue E f i u)
  let p : ClassRec.Rel 2 := univ ((Core.mem none (some (some (some 0)))).imp
    ((Core.mem none (some none)).iff
      (Core.eval (some (some none)) none (some (some (some 1))))))
  refine chooseInj H ac D Y R p ![o,u] ?_ ?_ ?_
  · intro x y
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,univClause,Formula.realize_imp,Formula.realize_iff,
      memReal,realEval,Option.elim]
    rfl
  · intro f _
    obtain ⟨s,h⟩ := cut H o (fun i => graphValue E f i u)
      (Core.eval (some (0 : Fin 2)) none (some 1)) ![f,u] (by
        intro i
        let _ := interpret E
        simp only [Core.satisfies,realEval,Option.elim]
        rfl)
    exact ⟨s,(power s).mpr fun i hi => ((h i).mp hi).1,fun i hi =>
      (h i).trans (and_iff_right hi)⟩
  · have dir (f g y) (hf : E f D) (hg : E g D) (rf : R f y) (rg : R g y)
        (i a) (e : graphValue E f i a) : graphValue E g i a := by
      have fn := (seqIff H b o f).mpr ((maps f).mp hf)
      have gn := (seqIff H b o g).mpr ((maps g).mp hg)
      have hi := (fn.1.1.1 i).mpr ⟨a,e⟩
      obtain ⟨c,hc,_⟩ := gn.1.1.2 i hi
      by_cases eq : a = u
      · subst a
        exact (rg i hi).mp ((rf i hi).mpr e)
      have ne : c ≠ u := by
        intro he
        subst c
        exact eq ((fn.1.1.2 i hi).unique e ((rf i hi).mp ((rg i hi).mpr hc)))
      have zero (v) (h : E v b) (n : v ≠ u) : v = z :=
        ((hu v).mp (((hb v).mp h).resolve_right n)).resolve_left (hz v)
      rw [show a = c from (zero a (fn.2 i a e) eq).trans (zero c (gn.2 i c hc) ne).symm]
      exact hc
    intro f g y hf hg rf rg
    exact graphExt H ((maps f).mp hf).1 ((maps g).mp hg).1
      fun i a => ⟨dir f g y hf hg rf rg i a,dir g f y hg hf rg rf i a⟩

theorem twoInitial (H : modelsZF E) (ho : Omega.leastInductive E o)
    (io : isInitial E o) (hz : Omega.voidSet E z) (hu : Omega.nextSet E z u)
    (hb : Omega.nextSet E u b) : isInitial E b := by
  have close {x y} (hx : E x o) (hy : Omega.nextSet E x y) : E y o := by
    obtain ⟨a,ha,ea⟩ := ho.1.2 _ hx
    exact (show a = y from extSet H fun i => (ea i).trans (hy i).symm) ▸ ha
  obtain ⟨v,hv,ev⟩ := ho.1.1
  have ez : v = z := extSet H fun i => iff_of_false (ev i) (hz i)
  have bo := close (close (ez ▸ hv : E z o) hu) hb
  refine ⟨(ordinalSegments E H o b io.1).2 bo,?_⟩
  rintro t ht ⟨f,g,r,j⟩
  have zu := (hu z).mpr (.inr rfl)
  obtain ⟨a,ha,_⟩ := g.1.2 z ((hb z).mpr (.inl zu))
  obtain ⟨c,hc,_⟩ := g.1.2 u ((hb u).mpr (.inr rfl))
  have only (x) (h : E x t) : x = z := by
    rcases (hb t).mp ht with ht | rfl
    · have e := ((hu t).mp ht).resolve_left (hz t)
      subst t
      exact (hz x h).elim
    exact ((hu x).mp h).resolve_left (hz x)
  have e := (only a ((r a).mpr ⟨z,ha⟩)).trans (only c ((r c).mpr ⟨u,hc⟩)).symm
  subst c
  exact hz z (j z u a ha hc ▸ zu)

omit [Nonempty A] in
private theorem omegaSem {α : Type} (x : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (omegaSet x) s ↔ Omega.leastInductive E (s x) := by
  let _ := interpret E
  simp only [Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,Core.successor,Core.subset,
    univClause,existClause,Formula.realize_inf,Formula.realize_not,Formula.realize_sup,
    Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim,Omega.leastInductive,
    Omega.inductiveSet,Omega.voidSet,Omega.nextSet,Omega.incl]

private theorem omegaTwoSem {α : Type} (x : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (omegaTwo x) s ↔
      ∃ l, (∃ o, Omega.leastInductive E o ∧ isSuccessorCardinal E o l) ∧
        isSuccessorCardinal E l (s x) := (successorRealize E s x x).2.2

private theorem initSem {α : Type} (x : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (initialOrdinal x) s ↔ isInitial E (s x) :=
  (sizeRealize E s x x).2.2.1

private theorem cardSem {α : Type} (x y : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (cardinalOf x y) s ↔ isCardOf E (s x) (s y) :=
  (sizeRealize E s x y).2.1

/-- Interpret the fixed sentence using internal set functions. -/
theorem continuumOfBounds (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (ho : Omega.leastInductive E o) (hl : isSuccessorCardinal E o l)
    (hk : isSuccessorCardinal E l k) (hz : Omega.voidSet E z)
    (hu : Omega.nextSet E z u) (hb : Omega.nextSet E u b)
    (maps : isMaps E o b D) (lower : injectsInto E k D)
    (power : ∀ y, E y Y ↔ setIncl E y o) (g : graphOn E d k) (ran : isRange E d Y) :
    Core.truth E continuum Empty.elim := by
  have up := injectionTrans H (binaryBound H ac hz hu hb maps power) (rangeBound H ac g ran)
  have card : isCardOf E D k := by
    refine ⟨hk.2.1.1,cantorBernstein E H _ _ up lower,?_⟩
    intro t ht e
    exact hk.2.1.2 t ht (sizeTrans H (cantorBernstein E H _ _ lower up) e)
  let _ := interpret E
  simp only [Core.truth,continuum,existClause,Formula.realize_inf,omegaSem,omegaTwoSem,
    Core.twoPower,Core.numeral,Core.empty,Core.successor,univClause,Formula.realize_not,memReal,
    Formula.realize_iff,Formula.realize_sup,eqReal,Core.cardinalPow,initSem,cardSem,Core.functionSet,
    Core.ball,Core.bex,Formula.realize_imp,realGraph,realEval,Option.elim,and_assoc]
  refine ⟨o,ho,k,⟨l,⟨o,ho,hl⟩,hk⟩,b,⟨u,⟨z,hz,hu⟩,hb⟩,
    twoInitial H ho hl.1 hz hu hb,hl.1,D,?_,card⟩
  intro f
  apply (maps f).trans
  apply (seqIff H b o f).symm.trans
  constructor
  · rintro ⟨hf,into⟩
    refine ⟨hf,?_⟩
    intro x hx
    obtain ⟨y,v,_⟩ := hf.1.2 x hx
    exact ⟨y,into x y v,v⟩
  · rintro ⟨hf,onto⟩
    refine ⟨hf,?_⟩
    intro x y v
    have hx := (hf.1.1 x).mpr ⟨y,v⟩
    obtain ⟨a,ha,va⟩ := onto x hx
    rw [(hf.1.2 x hx).unique v va]
    exact ha
end Cardinal

open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem quotientCcc {A : Type w} [Nonempty A] {E : A → A → Prop} {U V Q S f : A}
    (H : modelsZF E) (ac : satisfies E choiceAx default)
    (j : Core.Reduction.Projection E U V Q S f) (cc : ccc E U V) : ccc E Q S := by
  intro B' ant
  obtain ⟨g,hg,sel⟩ := Arithmetic.uniform H ac B' U (fun a x => graphValue E f x a)
    (Core.eval (some (some (0 : Fin 1))) none (some none)) (fun _ => f)
    (fun _ _ => realEval (E := E) (α := Option (Option (Fin 1))) (some (some 0)) none
      (some none) (fun i => i.elim _ (fun r => r.elim _ (fun _ => f)))) (by
      intro a ha
      obtain ⟨x,hx⟩ := (j.onto a).mp (ant.1 a ha)
      exact ⟨x,(j.fn.1.1 x).mpr ⟨a,hx⟩,hx⟩)
  obtain ⟨D,ran,_⟩ := existsRange E H g
  have a : antichain E U V D := by
    constructor
    · intro x hx
      obtain ⟨i,hi⟩ := (ran x).mp hx
      exact (sel i x hi).1
    · rintro x y hx hy ne ⟨p,hp,px,py⟩
      obtain ⟨i,hi⟩ := (ran x).mp hx
      obtain ⟨k,hk⟩ := (ran y).mp hy
      obtain ⟨q,hq⟩ := (j.fn.1.1 p).mp hp
      have ib := (hg.1.1 i).mpr ⟨x,hi⟩
      refine ant.2 i k ib ((hg.1.1 k).mpr ⟨y,hk⟩) ?_ ⟨q,(j.onto q).mpr ⟨p,hq⟩,
        (j.order hq (sel i x hi).2).mp px,(j.order hq (sel k y hk).2).mp py⟩
      rintro rfl
      exact ne ((hg.1.2 i ib).unique hi hk)
  obtain ⟨o,ho,small⟩ := cc D a
  refine ⟨o,ho,injectionTrans H (b := D) ⟨g,hg,fun i x h => (ran x).mpr ⟨i,h⟩,?_⟩ small⟩
  intro i k x hi hk
  exact (j.fn.1.2 x (sel i x hi).1).unique (sel i x hi).2 (sel k x hk).2

theorem preorderPreservation {N : Names.Codes} (law : laws (M := ZFSet.{u}) Vmem N)
    (tr : transSet Vmem M) (H : modelsZF (B M)) (ac : satisfies (B M) choiceAx default)
    (pre : isPreorder (B M) P R) {t} (top : greatest (B M) P R t)
    (cc : ccc (B M) P R) {G W : ZFSet.{u}} (gen : isGeneric Vmem M P.val R.val G)
    (ext : TwoStep.extension N M P G W) :
    transSet Vmem W ∧ M ⊆ W ∧ ∀ [Nonempty ↥W], modelsZF (B W) ∧
      satisfies (B W) choiceAx default ∧
      ∀ (x : ↥M) (y : ↥W), x.val = y.val → (isInitial (B M) x ↔ isInitial (B W) y) := by
  obtain ⟨Q,S,f,j,pos,_⟩ := Reduction.quotientOrder _ H P R t pre top
  obtain ⟨a,ha⟩ := (j.fn.1.1 t).mp top.1
  have ord := pos a ha
  have ord' := (ExternalGround.groundPoset M tr Q S a).mp ord
  obtain ⟨c,d,transport⟩ := Reduction.transport.{u+1}
  obtain ⟨maps,inv⟩ := transport _ H P R Q S f pre j
  obtain ⟨_,N',l',actual⟩ := Reduction.actual.{u}
  obtain ⟨_,_,_,_,q⟩ := actual continuum
  obtain ⟨K,gk,_,_,_,same,_⟩ := q M tr H P R t Q S f pre top j c d maps inv G gen
  have ex : Preservation.Ext N' M Q.val K W :=
    fun y => (Preservation.changeExt law l' ext y).trans (same y)
  obtain ⟨D,ld,extension,_⟩ := extensionTheorem.{u}
  obtain ⟨facts,keep⟩ := extension M tr H
  obtain ⟨Z,ez,tw,sub,_⟩ := facts _ _ _ K Q.property S.property ord' gk.1
  have ew := Preservation.changeExt l' ld ex
  have zw : Z = W := ZFSet.ext fun y => (ez y).trans (ew y).symm
  subst Z
  refine ⟨tw,sub,?_⟩
  intro ne
  obtain ⟨zf,choice⟩ := keep Q S _ _ ord' gk W ew
  refine ⟨zf,choice ac,?_⟩
  obtain ⟨_,_,J,lj,_,_,_,⟨T,hT,r⟩,_⟩ := cccPreservation.{u}
  have agree := (r M tr (fun σ h => H σ (hT h))).2.2.2.2
  intro x y xy
  exact (agree ac Q S a ord (quotientCcc H ac j cc) K gk W
    (Preservation.changeExt l' lj ex) x x y y xy xy).1


open private Successor.omegaUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccSuccessor

/-- The only remaining cardinal inequality for an actual extension is an
internal injection from the ground k into the set of binary sequences. -/
theorem actualOfLower
    (pres : Specs.JointFoundations.FND02.MAIteration.preservation_type.{u+1})
    (reals : Specs.JointFoundations.FND02.MACodes.reals_type.{u+1})
    (desc : Specs.JointFoundations.FND02.MACodes.actual_type.{u})
    {N : Names.Codes} (law : laws (M := ZFSet.{u}) Vmem N)
    (tr : transSet Vmem M) {o l k : ↥M} (H : Ground (B M) C N o l k)
    {φ f r z a X L Q S T F D}
    (h : Construction (B M) C N φ o l k f r z a X L Q S T F)
    (st : stage (B M) F k P R D)
    {G W : ZFSet.{u}} (gen : isGeneric Vmem M P.val R.val G)
    (ext : TwoStep.extension N M P G W)
    (lower : ∀ K O b D : ↥W, K.val = k.val → O.val = o.val →
      (∃ z a, Omega.voidSet (B W) z ∧ Omega.nextSet (B W) z a ∧ Omega.nextSet (B W) a b) →
      isMaps (B W) O b D → injectsInto (B W) K D) :
    Core.truth (B W) continuum Empty.elim := by
  obtain ⟨K,Y,d,ek,g,ran,pow⟩ := subsetSurjection pres reals desc law tr H h st gen ext
  obtain ⟨ord,inp,sys,fac,_⟩ := h.system
  obtain ⟨pre,t,top,_⟩ := (Iterations.verification _ H.zf H.ac C H.valid false k Q S T F
    ord inp sys fac).pre _ _ _ _ st
  have cc := pres _ C N o l k H Q S T F h.system h.forced k P R D st
  obtain ⟨tw,sub,keep⟩ := preorderPreservation law tr H.zf H.ac pre top cc gen ext
  let _ : Nonempty ↥W := ⟨K⟩
  obtain ⟨zf,ac,init⟩ := @keep ‹Nonempty ↥W›
  let j (x : ↥M) : ↥W := ⟨_,sub x.property⟩
  have succ (x y : ↥M) (s : isSuccessorCardinal (B M) x y) :
      isSuccessorCardinal (B W) (j x) (j y) := by
    refine ⟨(init _ _ rfl).mp s.1,(init _ _ rfl).mp s.2.1,s.2.2.1,?_⟩
    rintro v hv ⟨iv,xv⟩
    let v' : ↥M := ⟨v.val,tr _ y.property _ hv⟩
    exact s.2.2.2 v' hv ⟨(init v' v rfl).mpr iv,xv⟩
  have ho := Successor.omegaUp tr tw sub H.zf o H.omega
  have sk : isSuccessorCardinal (B W) (j l) K := by
    rw [show K = j k from Subtype.ext ek]
    exact succ _ _ H.second
  obtain ⟨z',hz',hz⟩ := ho.1.1
  obtain ⟨a',ha',ha⟩ := ho.1.2 _ hz'
  obtain ⟨b,_,hb⟩ := ho.1.2 _ ha'
  obtain ⟨A,maps,_⟩ := existsMaps _ zf (j o) b
  refine continuumOfBounds zf ac ho (succ _ _ H.first) sk hz ha hb maps
    (lower K (j o) b A ek rfl ⟨z',a',hz,ha,hb⟩ maps) ?_ g ran
  intro y
  exact (pow y).trans (ExternalGround.groundSubset W tw y (j o)).symm

section FinalStage
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {N : Names.Codes}
  {o l k f r z a X L Q S T F U V D : A} {φ : Form (Fin 6)}

/-- No earlier stage contains the range of the reservation map. -/
theorem reservationAbove (H : Ground E C N o l k) (plan : schedule E k f r)
    (i : A) (hi : E i k) :
    ∃ j b, E j k ∧ graphValue E r j b ∧ E b k ∧ (E i b ∨ i = b) := by
  obtain ⟨fn,into,inj⟩ := plan.2.1
  have ok := H.second.2.1
  have oi := (ordinalSegments E H.zf k i ok.1).2 hi
  by_contra h
  have small : injectsInto E k i := by
    refine ⟨r,fn,?_,inj⟩
    intro j b e
    have hb := into j b e
    have ob := (ordinalSegments E H.zf k b ok.1).2 hb
    exact (ordinalComparison E H.zf b i ob oi).1.resolve_right fun l =>
      h ⟨j,b,(fn.1.1 j).mpr ⟨b,e⟩,e,hb,l.elim (fun eq => .inr eq.symm) Or.inl⟩
  exact ok.2 i hi (cantorBernstein E H.zf _ _ small (inclusionInjection H.zf (ok.1.1 i hi)))

/-- Produce both ground names at the actual top of the specified iteration. -/
theorem finalNames
    (pres : Specs.JointFoundations.FND02.MAIteration.preservation_type.{w})
    (reals : Specs.JointFoundations.FND02.MACodes.reals_type.{w})
    (H : Ground E C N o l k) (h : Construction E C N φ o l k f r z a X L Q S T F)
    (st : stage E F k U V D) :
    ∃ t b W d, greatest E U V t ∧ isRestriction E T k t ∧ graphOn E b k ∧
      isName E U W ∧ isName E U d ∧
      (∀ z, E z d ↔ ∃ i, E i k ∧ sequenceEntry E N t b i z) ∧
      (∀ n p, graphValue E W n p ↔ (∃ i, graphValue E b i n) ∧ p = t) ∧
      ∀ co, check E N t o co → ∀ x p, isName E U x → E p U →
        (test E C.member U V x W p ↔ test E C.inclusion U V x co p) := by
  obtain ⟨ord,inp,sys,fac,_⟩ := h.system
  obtain ⟨pre,t,top,rest⟩ := (Iterations.verification _ H.zf H.ac C H.valid false k Q S T F
    ord inp sys fac).pre _ _ _ _ st
  have cc := pres E C N o l k H Q S T F h.system h.forced k U V D st
  obtain ⟨b,A',W,gb,ran,_,ls,nw,entry,sub⟩ := powerName H pre top rest
    (reals E C N o l k H Q S T F h.system U V D st cc)
  obtain ⟨d,nd,hd⟩ := sequenceName H.zf H.names top.1 gb
    (fun i n j => ((ls n).mp ((ran n).mpr ⟨i,j⟩)).1)
  exact ⟨t,b,W,d,top,rest,gb,nw,nd,hd,
    fun n p => (entry n p).trans (and_congr (ran n) Iff.rfl),sub⟩
end FinalStage

namespace Rows
open FirstOrder FirstOrder.Language NameProof HierarchyProof Iterations.Verification
open private pairReal useOne oneReal coords evaluate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realRestr realEval cut seqIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private Arithmetic.finiteBound Arithmetic.chooseInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
set_option maxHeartbeats 1600000
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))
local notation "s₄" x:max => some (some (some (some x)))
local notation "s₅" x:max => some (some (some (some (some x))))

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {N : Names.Codes} {α : Type}
  {o l k f r z a X L' Q S T F U V D' i j b p x y : A} {φ : Form (Fin 6)}
local notation "gv" => graphValue E

omit [Nonempty A] in
private theorem unique {f d : A} (g : graphOn E f d) (h : gv f i x) (h' : gv f i y) :
    x = y := (g.1.2 i ((g.1.1 i).mpr ⟨x,h⟩)).unique h h'

/-- Taking just one bit from a reserved stage suffices. -/
theorem alternatives (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (one : Omega.nextSet E z a) {Y R : A} (h : cohenCopy E o l z a Y R) :
    ∃ i j, E i l ∧ E j l ∧ E i Y ∧ E j Y ∧ incompatible E Y R i j := by
  obtain ⟨b,B',Z,P,S',g,data,inj,ran,_,_,ord⟩ := h
  have hz := (Cohen.poset H data).2.1
  obtain ⟨ho,empty,⟨u,su,sb⟩,prod,_,carrier,order⟩ := data
  obtain ⟨n,hn,_⟩ := ho.1.1
  obtain ⟨t,ht,_⟩ := pairExists E H z n
  have tb := (prod t).mpr ⟨z,(one z).mpr (.inr rfl),n,hn,ht⟩
  have free (y) : ¬ gv z t y := fun ⟨v,hv,_⟩ => empty v hv
  have zu := (su z).mpr (.inr rfl)
  obtain ⟨c,hc,_,cz,_⟩ := Cohen.put H ac ho ((carrier z).mp hz) tb ((sb z).mpr (.inl zu)) free
  obtain ⟨d,hd,_,du,_⟩ := Cohen.put H ac ho ((carrier z).mp hz) tb ((sb u).mpr (.inr rfl)) free
  obtain ⟨i,ci⟩ := (inj.1.1.1 c).mp ((carrier c).mpr hc)
  obtain ⟨j,dj⟩ := (inj.1.1.1 d).mp ((carrier d).mpr hd)
  refine ⟨i,j,inj.2.1 _ _ ci,inj.2.1 _ _ dj,(ran i).mpr ⟨c,ci⟩,(ran j).mpr ⟨d,dj⟩,?_⟩
  rintro ⟨m,hm,mi,mj⟩
  obtain ⟨v,vm⟩ := (ran m).mp hm
  have hv := (inj.1.1.1 v).mpr ⟨m,vm⟩
  have cv := (Cohen.le_iff H order hv ((carrier c).mpr hc)).mp ((ord _ _ _ _ vm ci).mpr mi)
  have dv := (Cohen.le_iff H order hv ((carrier d).mpr hd)).mp ((ord _ _ _ _ vm dj).mpr mj)
  obtain ⟨_,_,_,fn,_⟩ := (carrier v).mp hv
  obtain ⟨w,hw,kw⟩ := cz
  obtain ⟨s,hs,ks⟩ := du
  have eq : z = u := unique fn ⟨w,cv w hw,kw⟩ ⟨s,dv s hs,ks⟩
  exact empty z (eq ▸ zu)

def split (E : A → A → Prop) (N : Names.Codes) (t l Y R v : A) :=
  ∃ i j x y, E i l ∧ E j l ∧ E i Y ∧ E j Y ∧ incompatible E Y R i j ∧
    check E N t i x ∧ check E N t j y ∧ kuratowski E x y v

def options (E : A → A → Prop) (N : Names.Codes) (Q S T l b v : A) :=
  ∃ q s t Y R, graphValue E Q b q ∧ graphValue E S b s ∧ isRestriction E T b t ∧
    check E N t Y q ∧ check E N t R s ∧ split E N t l Y R v

private def incF (Y R i j : α) : Form α :=
  (bex Y (Core.eval (some R) v0 (some i) ⊓ Core.eval (some R) v0 (some j))).not

private theorem incReal (Y R i j : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (incF Y R i j) s ↔
      incompatible E (s Y) (s R) (s i) (s j) := by
  let _ := interpret E
  simp only [incF,Core.bex,existClause,Formula.realize_not,Formula.realize_inf,memReal,
    realEval,Option.elim,incompatible,compatible,stronger]

private def splitF (N : Names.Codes) (t l Y R v : α) : Form α :=
  exist (exist (exist (exist (Core.mem v3 (s₄ l) ⊓ Core.mem v2 (s₄ l) ⊓
    Core.mem v3 (s₄ Y) ⊓ Core.mem v2 (s₄ Y) ⊓ incF (s₄ Y) (s₄ R) v3 v2 ⊓
    useOne N.checkF (s₄ t) v3 v1 ⊓ useOne N.checkF (s₄ t) v2 v0 ⊓ Core.pair v1 v0 (s₄ v)))))

private theorem splitReal (N : Names.Codes) (t l Y R v : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (splitF N t l Y R v) s ↔
      split E N (s t) (s l) (s Y) (s R) (s v) := by
  let _ := interpret E
  simp only [splitF,existClause,Formula.realize_inf,memReal,incReal,oneReal,pairReal,
    Option.elim,split,check,and_assoc]

private def optionsF (N : Names.Codes) (Q S T l b v : α) : Form α :=
  exist (exist (exist (exist (exist (Core.eval (s₅ Q) (s₅ b) v4 ⊓ Core.eval (s₅ S) (s₅ b) v3 ⊓
    Core.restriction (s₅ T) (s₅ b) v2 ⊓ useOne N.checkF v2 v1 v4 ⊓ useOne N.checkF v2 v0 v3 ⊓
    splitF N v2 (s₅ l) v1 v0 (s₅ v))))))

private theorem optionsReal (N : Names.Codes) (Q S T l b v : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (optionsF N Q S T l b v) s ↔
      options E N (s Q) (s S) (s T) (s l) (s b) (s v) := by
  let _ := interpret E
  simp only [optionsF,existClause,Formula.realize_inf,realEval,realRestr,oneReal,splitReal,
    Option.elim,options,check,and_assoc]

def selection (E : A → A → Prop) (N : Names.Codes) (Q S T l k r h : A) :=
  graphOn E h k ∧ ∀ j v b, graphValue E h j v → graphValue E r j b → options E N Q S T l b v

theorem select (H : Ground E C N o l k)
    (h : Construction E C N φ o l k f r z a X L' Q S T F) :
    ∃ g, selection E N Q S T l k r g := by
  obtain ⟨_,W,_,_,tr,qw,_⟩ := singletonClosure E H.zf Q
  obtain ⟨B',prod,_⟩ := existsProduct E H.zf W W
  let rel := fun j v => ∃ b, gv r j b ∧ options E N Q S T l b v
  let code : ClassRec.Rel 5 := exist (Core.eval (s₃ 0) v2 v0 ⊓ optionsF N (s₃ 1) (s₃ 2)
    (s₃ 3) (s₃ 4) v0 v1)
  have spec (j v) : instanceRel E code ![r,Q,S,T,l] j v ↔ rel j v := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,code,existClause,Formula.realize_inf,realEval,
      optionsReal,Option.elim]
    rfl
  obtain ⟨ord,inp,sys,fac,_⟩ := h.system
  obtain ⟨g,gg,chosen⟩ := Arithmetic.uniform H.zf H.ac k B' rel code _ spec (by
    intro j hj
    obtain ⟨b,rb⟩ := (h.plan.2.1.1.1.1 j).mp hj
    have bk := h.plan.2.1.2.1 j b rb
    obtain ⟨P,R,B'',st⟩ := sys.full b (.inl bk)
    obtain ⟨q,hq⟩ := (inp.1.1.1 b).mp bk
    obtain ⟨s,hs⟩ := (inp.2.1.1.1 b).mp bk
    obtain ⟨t,rt,_⟩ := existsRestriction E H.zf T b
    obtain ⟨Y,V,copy,cy,cv⟩ := h.reserved j b P R B'' t q s rb st rt hq hs
    obtain ⟨i,m,il,ml,iy,my,inc⟩ := alternatives H.zf H.ac h.one copy
    obtain ⟨x,hx,_⟩ := (H.names.2.2.1 t).1 i
    obtain ⟨y,hy,_⟩ := (H.names.2.2.1 t).1 m
    obtain ⟨v,hv,_⟩ := pairExists E H.zf x y
    have inside (i x) (hi : E i Y) (ck : check E N t i x) : E x W := by
      obtain ⟨u,hu,ku⟩ := hq
      have qW := (coords tr (tr _ qw _ hu) ku).2
      obtain ⟨w,kw,_⟩ := pairExists E H.zf x t
      have wq := ((H.names.2.2.1 t).2 _ _ cy w).mpr ⟨i,hi,x,ck,kw⟩
      exact (coords tr (tr _ qW _ wq) kw).1
    exact ⟨v,(prod v).mpr ⟨x,inside i x iy hx,y,inside m y my hy,hv⟩,b,rb,
      q,s,t,Y,V,hq,hs,rt,cy,cv,i,m,x,y,il,ml,iy,my,inc,hx,hy,hv⟩)
  refine ⟨g,gg,?_⟩
  intro j v b e rb
  obtain ⟨b',rb',hv⟩ := (chosen j v e).2
  rwa [unique h.plan.2.1.1 rb rb']

/-- Replacing a top coordinate by a checked condition leaves every other
coordinate literally unchanged, including all names in the tail. -/
theorem writeBit (H : Ground E C N o l k)
    (h : Construction E C N φ o l k f r z a X L' Q S T F)
    (st : stage E F k U V D') (hp : E p U) (bk : E b k)
    (free : ∀ u, gv p b u → gv T b u)
    {q t Y m : A} (gq : gv Q b q) (rt : isRestriction E T b t)
    (cy : check E N t Y q) (ml : E m l) (my : E m Y) (cx : check E N t m x) :
    ∃ w, E w U ∧ stronger E V w p ∧ gv w b x ∧
      ∀ j, j ≠ b → ∀ u, gv w j u ↔ gv p j u := by
  obtain ⟨ok,inp,sys,fac,code⟩ := h.system
  have ctx : Context E C false k Q S T F := ⟨H.zf,H.ac,H.valid,ok,inp,sys,fac⟩
  have res := Iterations.verification E H.zf H.ac C H.valid false k Q S T F ok inp sys fac
  have ob := (ordinalSegments E H.zf k b ok).2 bk
  obtain ⟨j,oj,nj⟩ := successorOrd H.zf ob
  have jk := (ordinalComparison E H.zf j k oj ok).2.2.2.1.mp (by
    intro u hu
    rcases (nj u).mp hu with ub|rfl
    · exact ok.1 b bk u ub
    · exact bk)
  obtain ⟨P,R,B',sb⟩ := sys.full b (.inl bk)
  obtain ⟨W,Z,D'',sj⟩ := sys.full j jk
  obtain ⟨s,gs⟩ := (inp.2.1.1.1 b).mp bk
  obtain ⟨u,gu⟩ := (inp.2.2.1.1 b).mp bk
  obtain ⟨pre,t',top,re⟩ := res.pre _ _ _ _ sb
  have et := (existsRestriction E H.zf T b).unique re rt
  subst t'
  have factor := fac _ _ _ _ _ _ _ sb gq gs gu pre ⟨t,top⟩
  have data : TwoStep.Data E C P R := ⟨H.zf,H.ac,pre,H.valid P R pre⟩
  obtain ⟨e,d,pr,_,rd,lift,_⟩ := res.project _ _ _ _ _ _ _ _ sj st jk
  obtain ⟨v,dv⟩ := (pr.res.1.1 p).mp hp
  have hv := (pr.onto v).mpr ⟨p,dv⟩
  obtain ⟨p',rp,_⟩ := existsRestriction E H.zf p b
  have hp' := Iterations.stageRestrict H.zf sys sb st (.inl bk) hp rp
  have sub := nested H.zf (oj.1 b ((nj b).mpr (.inr rfl))) ((rd p v).mp dv).2 rp
  have pu : gv p b u := by
    obtain ⟨w,hw⟩ := ((ctx.fn st hp).1.1 b).mp bk
    rwa [← unique inp.2.2 (free w hw) gu]
  have vu := (subValue H.zf ((rd p v).mp dv).2).mpr ⟨(nj b).mpr (.inr rfl),pu⟩
  have hx := (code _ _ _ _ _ _ _ sb gq gu rt).2.1 m x ml cx
  have mx : test E C.member P R x q p' := by
    obtain ⟨c,kc,_⟩ := pairExists E H.zf x t
    apply (data.V.1.1 x q p').mpr
    intro w hw _
    exact ⟨w,hw,data.refl hw,x,t,⟨c,((H.names.2.2.1 t).2 _ _ cy c).mpr ⟨m,my,x,cx,kc⟩,kc⟩,
      top.2 w hw,data.selfEq hw x⟩
  obtain ⟨v',⟨hv',av⟩,_⟩ := ctx.append sb sj nj gq hp' hx mx
  obtain ⟨rv',vx⟩ := splitAppend H.zf (ctx.fn sb hp') av
  have vv : stronger E Z v' v := by
    apply (Iterations.stageOrder H.zf sys sj hv' hv).mpr
    intro i hi
    rcases (nj i).mp hi with ib|rfl
    · exact ctx.prefixOrder sb sj (.inl ((nj b).mpr (.inr rfl))) hv' hv rv' sub (data.refl hp') ib
    exact ⟨P,R,B',q,s,x,u,p',sb,gq,gs,vx,vu,rv',
      factor.greatest p' x hp' ((H.names.1 _ _).mp ((evaluate H.zf H.names).1 _ _ top.1 m x cx)) mx⟩
  obtain ⟨w,dw,wp,sp⟩ := lift p v v' dv hv' vv
  have rw' := ((rd w v').mp dw).2
  refine ⟨w,((rd w v').mp dw).1,wp,((subValue H.zf rw').mp vx).2,?_⟩
  intro i ne y
  by_cases ij : E i j
  · have ib := ((nj i).mp ij).resolve_right ne
    have wb := through H.zf (oj.1 b ((nj b).mpr (.inr rfl))) rw' rv'
    exact (and_iff_right ib).symm.trans ((subValue H.zf wb).symm.trans
      ((subValue H.zf rp).trans (and_iff_right ib)))
  exact sp.2 i ij y

def slotAt (E : A → A → Prop) (f r i n j b : A) :=
  assigned E f i n j ∧ graphValue E r j b

private def slotF (f r i n j b : α) : Form α :=
  exist (Core.pair (some i) (some n) v0 ⊓ Core.eval (some f) v0 (some j)) ⊓ Core.eval r j b

private theorem slotReal (f r i n j b : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (slotF f r i n j b) s ↔
      slotAt E (s f) (s r) (s i) (s n) (s j) (s b) := by
  let _ := interpret E
  simp only [slotF,existClause,Formula.realize_inf,pairReal,realEval,Option.elim,slotAt,assigned]

theorem slotExists (H : Ground E C N o l k) (plan : schedule E k f r) (hi : E i k)
    {n} (hn : E n o) : ∃ j b, slotAt E f r i n j b ∧ E j k ∧ E b k := by
  obtain ⟨D,pr,g⟩ := plan.1
  obtain ⟨u,e,_⟩ := pairExists E H.zf i n
  have nk := H.second.2.1.1.1 l H.second.2.2.1 n (H.first.2.1.1.1 o H.first.2.2.1 n hn)
  obtain ⟨j,v⟩ := (g.1.1.1 u).mp ((pr u).mpr ⟨i,hi,n,nk,e⟩)
  have jk := g.2.1 _ _ v
  obtain ⟨b,rb⟩ := (plan.2.1.1.1.1 j).mp jk
  exact ⟨j,b,⟨⟨u,e,v⟩,rb⟩,jk,plan.2.1.2.1 _ _ rb⟩

theorem slotInjective (H : modelsZF E) (plan : schedule E k f r) {m n i' j'}
    (s : slotAt E f r i n j b) (s' : slotAt E f r i' m j' b) : i = i' ∧ n = m := by
  obtain ⟨_,_,g⟩ := plan.1
  obtain ⟨⟨t,e,v⟩,rb⟩ := s
  obtain ⟨⟨u,d,w⟩,rb'⟩ := s'
  obtain rfl := plan.2.1.2.2 _ _ _ rb rb'
  exact (pairEquality _ H _ _ _ _ _ _ e d).mp (g.2.2 _ _ _ v w)

theorem slotUnique (H : modelsZF E) (plan : schedule E k f r) {n j' b'}
    (s : slotAt E f r i n j b) (s' : slotAt E f r i n j' b') : j = j' ∧ b = b' := by
  obtain ⟨_,_,g⟩ := plan.1
  obtain ⟨⟨t,e,v⟩,rb⟩ := s
  obtain ⟨⟨u,d,w⟩,rb'⟩ := s'
  obtain rfl := (pairExists _ H i n).unique e d
  obtain rfl := unique g.1 v w
  exact ⟨rfl,unique plan.2.1.1 rb rb'⟩

/-- Each row has a bounded set of touched positions, since the support
injects into a finite ordinal and the position can be recovered from the slot. -/
theorem rowBound (H : Ground E C N o l k) (plan : schedule E k f r)
    (sm : small E false T p) (i : A) :
    ∃ m, E m o ∧ ∀ n j b, E n o → slotAt E f r i n j b →
      ¬ E n m → ∀ x, gv p b x → gv T b x := by
  obtain ⟨D,w,h,g,supp,hw,fin,fn,into,inj⟩ := sm
  have ew : w = o := extSet H.zf fun u => ⟨hw.2 o H.omega.1 u,H.omega.2 w hw.1 u⟩
  subst w
  let rel := fun x n => E n o ∧ ∃ j b, slotAt E f r i n j b ∧ gv g b x
  let code : ClassRec.Rel 5 := Core.mem v0 (s₂ 0) ⊓ exist (exist
    (slotF (s₄ 1) (s₄ 2) (s₄ 3) v2 v1 v0 ⊓ Core.eval (s₄ 4) v0 v3))
  have spec (x n) : instanceRel E code ![o,f,r,i,g] x n ↔ rel x n := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,code,existClause,Formula.realize_inf,slotReal,
      realEval,memReal,Option.elim]
    rfl
  obtain ⟨m,hm,lt⟩ := Arithmetic.finiteBound H.zf H.omega rel code _ spec (by
    intro x
    by_cases ex : ∃ n, rel x n
    · obtain ⟨n,hn,j,b,s,v⟩ := ex
      obtain ⟨a,ha,next⟩ := H.omega.1.2 n hn
      refine ⟨a,ha,?_⟩
      rintro n' ⟨_,j',b',s',v'⟩
      obtain rfl := inj _ _ _ v v'
      exact (next n').mpr (.inr (slotInjective H.zf plan s' s).2)
    obtain ⟨a,ha,_⟩ := H.omega.1.1
    exact ⟨a,ha,fun n h => (ex ⟨n,h⟩).elim⟩) h fin
  refine ⟨m,hm,?_⟩
  intro n j b hn s ne x px
  by_contra bad
  obtain ⟨v,hv⟩ := (fn.1.1 b).mp ((supp b).mpr ⟨x,px,bad⟩)
  exact ne (lt v (into _ _ hv) n ⟨hn,j,b,s,hv⟩)


def mark (E : A → A → Prop) (g f r i n p : A) (side : Bool) :=
  ∃ j b v x y, slotAt E f r i n j b ∧ graphValue E g j v ∧ kuratowski E x y v ∧
    graphValue E p b (if side then x else y)

private def markF (g f r i n p : α) (side : Bool) : Form α :=
  exist (exist (exist (exist (exist (slotF (s₅ f) (s₅ r) (s₅ i) (s₅ n) v4 v3 ⊓
    Core.eval (s₅ g) v4 v2 ⊓ Core.pair v1 v0 v2 ⊓ Core.eval (s₅ p) v3 (if side then v1 else v0))))))

private theorem markReal (g f r i n p : α) (side : Bool) (s : α → A) :
    @Formula.Realize L A (interpret E) α (markF g f r i n p side) s ↔
      mark E (s g) (s f) (s r) (s i) (s n) (s p) side := by
  let _ := interpret E
  cases side <;> simp only [markF,existClause,Formula.realize_inf,slotReal,realEval,pairReal,
    Option.elim,mark,and_assoc,Bool.false_eq_true,ite_false,ite_true]

variable {g : A}
theorem different (H : Ground E C N o l k)
    (h : Construction E C N φ o l k f r z a X L' Q S T F)
    (st : stage E F k U V D') (sel : selection E N Q S T l k r g)
    (hi : E i k) (hj : E j k) (ne : i ≠ j) :
    ∃ Z, dense E U V Z ∧ ∀ p, E p Z →
      ∃ n, E n o ∧ mark E g f r i n p true ∧ mark E g f r j n p false := by
  let prop := fun p => ∃ n, E n o ∧ mark E g f r i n p true ∧ mark E g f r j n p false
  obtain ⟨Z,hZ⟩ := cut H.zf U prop (k := 6)
    (bex (some 0) (markF (s₂ 1) (s₂ 2) (s₂ 3) (s₂ 4) v0 v1 true ⊓
      markF (s₂ 1) (s₂ 2) (s₂ 3) (s₂ 5) v0 v1 false)) ![o,g,f,r,i,j] (by
        intro p
        let _ := interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,markReal,Option.elim]
        rfl)
  refine ⟨Z,⟨fun p hp => ((hZ p).mp hp).1,?_⟩,fun p hp => ((hZ p).mp hp).2⟩
  intro p hp
  have sm := ((h.system.2.2.1.carrier _ _ _ _ st p).mp hp).2.1
  obtain ⟨u,hu,fu⟩ := rowBound H h.plan sm i
  obtain ⟨v,hv,fv⟩ := rowBound H h.plan sm j
  have m : ∃ n, E n o ∧ ¬ E n u ∧ ¬ E n v := by
    rcases H.first.1.1.2.2.2.1 u hu v hv with e|e|e
    · subst v
      exact ⟨u,hu,noSelf H.zf _,noSelf H.zf _⟩
    · exact ⟨v,hv,fun vu => noSelf H.zf v ((ordMember H.first.1.1 hv).1 u e v vu),noSelf H.zf _⟩
    · exact ⟨u,hu,noSelf H.zf _,fun uv => noSelf H.zf u ((ordMember H.first.1.1 hu).1 v e u uv)⟩
  obtain ⟨n,hn,nu,nv⟩ := m
  obtain ⟨e,b,se,ek,bk⟩ := slotExists H h.plan hi hn
  obtain ⟨d,c,sd,dk,ck⟩ := slotExists H h.plan hj hn
  have bc : b ≠ c := by
    rintro rfl
    exact ne (slotInjective H.zf h.plan se sd).1
  obtain ⟨w,ew⟩ := (sel.1.1.1 e).mp ek
  obtain ⟨w',dw⟩ := (sel.1.1.1 d).mp dk
  obtain ⟨q,_,t,Y,_,hq,_,rt,cy,_,m,_,x,y,ml,_,my,_,_,cx,_,xy⟩ := sel.2 e w b ew se.2
  obtain ⟨q',_,t',Y',_,hq',_,rt',cy',_,_,m',x',y',_,ml',_,my',_,_,cy'',xy'⟩ :=
    sel.2 d w' c dw sd.2
  obtain ⟨p',hp',le,px,rest⟩ := writeBit H h st hp bk (fu n e b hn se nu) hq rt cy ml my cx
  obtain ⟨p'',hp'',le',py,rest'⟩ := writeBit H h st hp' ck
    (fun u h => fv n d c hn sd nv u ((rest c bc.symm u).mp h)) hq' rt' cy' ml' my' cy''
  obtain ⟨ord,inp,sys,fac,_⟩ := h.system
  have pre := ((Iterations.verification E H.zf H.ac C H.valid false k Q S T F ord inp sys fac).pre
    k U V D' st).1
  exact ⟨p'',(hZ p'').mpr ⟨hp'',n,hn,⟨e,b,w,x,y,se,ew,xy,(rest' b bc x).mpr px⟩,
    ⟨d,c,w',x',y',sd,dw,xy',py⟩⟩,pre.2.2.2 _ _ _ hp'' hp' hp le' le⟩

open private TwoStep.modelView TwoStep.pack from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private imageVal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
section Actual
variable {G : ZFSet.{u}}
local notation "I" => (inner Vmem M)

theorem viewAt (tr : transSet Vmem M) (H : modelsZF I) (l : laws I N)
    (law : laws (M := ZFSet.{u}) Vmem N)
    (pre : isPreorder I P R) {t} (top : greatest I P R t)
    (c : clauses I C P R) (gen : isGeneric Vmem M P.val R.val G) :
    ∃ W : ZFSet.{u}, transSet Vmem W ∧ ∃ v : ↥M → ↥W,
      TwoStep.View I C P R {p | p.val ∈ G} (B W) v ∧
      ∀ x y : ↥M, check I N t x y → (v y).val = x.val := by
  obtain ⟨W,hw⟩ := extensionExists law M P G
  have na := TwoStep.absoluteName law tr H P
  obtain ⟨D,_,_,hc⟩ := atomicForcing.{u+1}
  obtain ⟨S,hS,k⟩ := dataSupport.{u} D (fun E h P R => (hc E h P R).2.1)
  obtain ⟨ct,ckt,_⟩ := (l.2.2.1 t).1 t
  have nct := (l.1 P ct).mp ((evaluate H l).1 P t top.1 t ct ckt)
  obtain ⟨_,tw,v,read,view⟩ := TwoStep.modelView (C := C) law tr H P R ct nct G gen na hw (by
      intro α n a b c' e ab ce φ
      obtain ⟨T,hT,r⟩ := readySupport.{u} D φ
      refine (preTruth tr (k M tr (fun σ h => H σ (hS h))) law P R t G W ⟨pre,top⟩ gen
        na hw a b ab φ (r M tr (fun σ h => H σ (hT h))) c' e ce).trans ?_
      exact exists_congr fun p => and_congr_right fun pg =>
        forcingTreeAgreement tr (hc _ H P R).2.1 c _ _ _ p (gen.1.1 _ pg))
  refine ⟨W,tw,v,view,?_⟩
  intro x y ck
  have g := (ExternalGround.groundGeneric M tr P R G gen.1.1).mpr gen
  obtain ⟨p,hp⟩ := g.1.2.1
  have tg : t.val ∈ G := g.1.2.2.1 _ hp t top.1 (top.2 p (g.1.1 _ hp))
  have abs := transfer ambient tr law l (fun a b => (pairExists I H a b).exists)
  obtain ⟨ny,vy⟩ := checkFacts ambient law P.val t.val G top.1 tg x.val y.val
    ((abs.2.1 _ _ _).mp ck)
  exact (read y ((na y).mpr ny) _).mp vy

/-- Two selected opposite values cannot both occur in the same final generic.
Use the actual projected generic only at the relevant coordinate. -/
theorem exclusive (law : laws (M := ZFSet.{u}) Vmem N) (tr : transSet Vmem M)
    {o l k : ↥M} (H : Ground I C N o l k)
    {φ f r z a X L' Q S T F D' g}
    (h : Construction I C N φ o l k f r z a X L' Q S T F)
    (st : stage I F k P R D') (sel : selection I N Q S T l k r g)
    (gen : isGeneric Vmem M P.val R.val G) {p p' i n : ↥M}
    (pg : p.val ∈ G) (pg' : p'.val ∈ G)
    (m : mark I g f r i n p true) (m' : mark I g f r i n p' false) : False := by
  obtain ⟨j,b,v,x,y,s,e,xy,px⟩ := m
  obtain ⟨j',b',v',x',y',s',e',xy',py⟩ := m'
  obtain ⟨rfl,rfl⟩ := slotUnique H.zf h.plan s s'
  obtain rfl := unique sel.1 e e'
  obtain ⟨rfl,rfl⟩ := (pairEquality I H.zf _ _ _ _ _ _ xy xy').mp rfl
  change graphValue I p b x at px
  change graphValue I p' b y at py
  obtain ⟨q,d,t,Y,V,gq,gd,rt,cy,cv,u,w,X',Y',_,_,_,_,inc,cx,cz,ex⟩ := sel.2 j v b e s.2
  obtain ⟨rfl,rfl⟩ := (pairEquality I H.zf _ _ _ _ _ _ xy ex).mp rfl
  have bk := h.plan.2.1.2.1 j b s.2
  obtain ⟨ord,inp,sys,fac,_⟩ := h.system
  have ctx : Context I C false k Q S T F := ⟨H.zf,H.ac,H.valid,ord,inp,sys,fac⟩
  have res := Iterations.verification I H.zf H.ac C H.valid false k Q S T F ord inp sys fac
  obtain ⟨U,Z,D,sb⟩ := sys.full b (.inl bk)
  obtain ⟨pre,t',top,re⟩ := res.pre _ _ _ _ sb
  obtain rfl := (existsRestriction I H.zf T b).unique rt re
  obtain ⟨tt,gt⟩ := (inp.2.2.1.1 b).mp bk
  have factor := fac _ _ _ _ _ _ _ sb gq gd gt pre ⟨t,top⟩
  have fil := (ExternalGround.groundGeneric M tr P R G gen.1.1).mpr gen
  obtain ⟨c,cg,cp,cp'⟩ := fil.1.2.2.2 p pg p' pg'
  have hc := fil.1.1 _ cg
  obtain ⟨m,v',cm,hm,rv,hv,mem⟩ := ctx.atCoordinate sb st bk gq hc
  have nm := (sys.reps _ _ _ _ _ _ _ sb gq gd gt pre factor).2.1 m hm
  obtain ⟨emb,rr,proj,_,rrs,_,pres⟩ := res.project _ _ _ _ _ _ _ _ sb st (.inl bk)
  obtain ⟨K,gk,ek⟩ := TwoStep.pack tr U Z _ (pres.2.2 _ fil).1
  have vk : v'.val ∈ K := (Set.ext_iff.mp ek v').mpr ⟨c,cg,(rrs c v').mpr ⟨hc,rv⟩⟩
  obtain ⟨W,tw,vw,view,read⟩ := viewAt tr H.zf H.names law pre top (H.valid U Z pre).1 gk
  let _ : Nonempty ↥W := ⟨vw m⟩
  have inY := (view.memIff nm factor.carrier).mpr ⟨v',vk,mem⟩
  have mv : (vw m).val ∈ Y.val := by
    rw [← read _ _ cy]
    exact inY
  let m' : ↥M := ⟨(vw m).val,tr _ Y.property _ mv⟩
  have below {p' x a : ↥M} (gp : p'.val ∈ G) (le : stronger I R c p')
      (hx : graphValue I p' b x) (ck : check I N t a x) : stronger I V m' a := by
    have nx := (H.names.1 U x).mp ((evaluate H.zf H.names).1 U t top.1 a x ck)
    have edge := (view.orderIff factor nm nx).mpr
      ⟨v',vk,ctx.compareAt sb st bk gq gd hc (fil.1.1 _ gp) le cm hx rv⟩
    have val := (ExternalGround.groundValue W tw (vw d) (vw m) (vw x)).mp edge
    rw [read _ _ cv,read _ _ ck] at val
    exact (ExternalGround.groundValue M tr V m' a).mpr val
  exact inc ⟨m',mv,below pg cp px cx,below pg' cp' py cz⟩


theorem genericIn (law : laws (M := ZFSet.{u}) Vmem N) (tr : transSet Vmem M)
    (H : modelsZF I) (l : laws I N) {t : ↥M} (top : greatest I P R t)
    (gen : isGeneric Vmem M P.val R.val G)
    {W : ZFSet.{u}} (ext : TwoStep.extension N M P G W) : G ∈ W := by
  obtain ⟨y,hy,_⟩ := (l.2.2.2.1 t).1 P
  have abs := transfer ambient tr law l (fun a b => (pairExists I H a b).exists)
  have gy := (abs.2.2.1 t P y).mp hy
  have g := (ExternalGround.groundGeneric M tr P R G gen.1.1).mpr gen
  obtain ⟨p,hp⟩ := g.1.2.1
  have tg : t.val ∈ G := g.1.2.2.1 _ hp t top.1 (top.2 p (g.1.1 _ hp))
  exact (ext G).mpr ⟨_,y.property,(evaluate ambient law).2.1 _ _ top.1 _ gy,
    imageVal ambient law t.val G y.val P.val G id ((law.2.2.2.1 t.val).2 _ _ gy)
      (fun i => ⟨fun hi => ⟨gen.1.1 i hi,hi⟩,And.right⟩)
      (fun i _ s ck => (checkFacts ambient law _ _ _ top.1 tg i s ck).2)⟩

private def liftOld {W : ZFSet.{u}} (sub : M ⊆ W) (x : ↥M) : ↥W := ⟨x.val,sub x.property⟩

omit [Nonempty ↥M] in
theorem markAbs (tr : transSet Vmem M) {W : ZFSet.{u}} (tw : transSet Vmem W) (sub : M ⊆ W)
    (g f r i n p : ↥M) :
    mark I g f r i n p true ↔
      mark (B W) (liftOld sub g) (liftOld sub f) (liftOld sub r) (liftOld sub i)
        (liftOld sub n) (liftOld sub p) true := by
  let j := liftOld sub
  have val (f x y : ↥M) : graphValue I f x y ↔ graphValue (B W) (j f) (j x) (j y) :=
    (ExternalGround.groundValue M tr _ _ _).trans (ExternalGround.groundValue W tw (j f) (j x) (j y)).symm
  have pair (x y z : ↥M) : kuratowski I x y z ↔ kuratowski (B W) (j x) (j y) (j z) :=
    (ExternalGround.groundPair M tr _ _ _).trans (ExternalGround.groundPair W tw (j x) (j y) (j z)).symm
  constructor
  · rintro ⟨a,b,v,x,y,⟨⟨t,k,h⟩,l⟩,e,o,m⟩
    exact ⟨j a,j b,j v,j x,j y,⟨⟨j t,(pair _ _ _).mp k,(val _ _ _).mp h⟩,
      (val _ _ _).mp l⟩,(val _ _ _).mp e,(pair _ _ _).mp o,(val p b x).mp m⟩
  · have down {f : ↥M} {x y : ↥W} (h : graphValue (B W) (j f) x y) :=
      graphDown tr (x := f) (graphUp tw h)
    rintro ⟨a,b,v,x,y,⟨⟨t,k,h⟩,l⟩,e,o,m⟩
    obtain ⟨ht,ha,h'⟩ := down (f := f) h
    obtain ⟨_,hb,l'⟩ := down (f := r) l
    obtain ⟨_,hv,e'⟩ := down (f := g) e
    have op := (ExternalGround.pairs x.val y.val v.val).mpr
      ((ExternalGround.groundPair W tw x y v).mp o)
    obtain ⟨hx,hy⟩ := coords tr hv op
    exact ⟨⟨_,ha⟩,⟨_,hb⟩,⟨_,hv⟩,⟨_,hx⟩,⟨_,hy⟩,
      ⟨⟨⟨_,ht⟩,(pair i n ⟨_,ht⟩).mpr k,h'⟩,l'⟩,e',
      (pair ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hv⟩).mpr o,(val p ⟨_,hb⟩ ⟨_,hx⟩).mpr m⟩
end Actual

def hit (E : A → A → Prop) (G g f r i n : A) := ∃ p, E p G ∧ mark E g f r i n p true

private def hitF (G g f r i n : α) :=
  bex G (markF (some g) (some f) (some r) (some i) (some n) v0 true)

private theorem hitReal (G g f r i n : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (hitF G g f r i n) s ↔
      hit E (s G) (s g) (s f) (s r) (s i) (s n) := by
  let _ := interpret E
  simp only [hitF,hit,Core.bex,existClause,Formula.realize_inf,memReal,markReal,Option.elim]

theorem rowInjection (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    {G D : A} (hz : Omega.voidSet E z) (ha : Omega.nextSet E z a) (hb : Omega.nextSet E a b)
    (maps : isMaps E o b D)
    (sep : ∀ i j, E i k → E j k → i ≠ j →
      ∃ n, E n o ∧ hit E G g f r i n ∧ ¬ hit E G g f r j n) :
    injectsInto E k D := by
  let rel := fun i d => ∀ n, E n o → (graphValue E d n a ↔ hit E G g f r i n)
  let test : ClassRec.Rel 6 := ball (s₂ 0) ((Core.eval v1 v0 (s₃ 1)).iff
    (hitF (s₃ 2) (s₃ 3) (s₃ 4) (s₃ 5) v2 v0))
  have spec (i d) : instanceRel E test ![o,a,G,g,f,r] i d ↔ rel i d := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,test,Core.ball,univClause,Formula.realize_imp,
      Formula.realize_iff,memReal,realEval,hitReal,Option.elim]
    rfl
  refine Arithmetic.chooseInj H ac k D rel test _ spec ?_ ?_
  · intro i _
    let p : ClassRec.Rel 7 := (hitF (s₂ 0) (s₂ 1) (s₂ 2) (s₂ 3) (s₂ 4) v1 ⊓
        Core.eq v0 (s₂ 5)) ⊔
      ((hitF (s₂ 0) (s₂ 1) (s₂ 2) (s₂ 3) (s₂ 4) v1).not ⊓ Core.eq v0 (s₂ 6))
    have ps (n y) : instanceRel E p ![G,g,f,r,i,a,z] n y ↔
        (hit E G g f r i n ∧ y = a) ∨ (¬ hit E G g f r i n ∧ y = z) := by
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,p,Formula.realize_sup,Formula.realize_inf,
        Formula.realize_not,hitReal,eqReal,Option.elim]
      rfl
    obtain ⟨d,⟨fn,ev⟩,_⟩ := exactGraph E H p ![G,g,f,r,i,a,z] o (by
      simp only [ps]
      intro n _
      by_cases h : hit E G g f r i n
      · exact ⟨a,.inl ⟨h,rfl⟩,fun _ l => (l.resolve_right fun v => v.1 h).2⟩
      exact ⟨z,.inr ⟨h,rfl⟩,fun _ l => (l.resolve_left fun v => h v.1).2⟩)
    have za := (ha z).mpr (.inr rfl)
    have az : a ≠ z := by rintro rfl; exact hz _ za
    refine ⟨d,(maps d).mpr ((seqIff H b o d).mp ⟨fn,?_⟩),?_⟩
    · intro n y hy
      rcases (ps n y).mp ((ev n y).mp hy).2 with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact (hb _).mpr (.inr rfl)
      · exact (hb _).mpr (.inl za)
    intro n hn
    rw [ev,ps]
    simp [hn,az]
  · intro i j d hi hj u v
    by_contra ne
    obtain ⟨n,hn,yes,no⟩ := sep i j hi hj ne
    exact no ((v n hn).mp ((u n hn).mpr yes))


end Rows
open Rows
/-- Realize the lower bound by rows of independently writable bits. -/
theorem actualOfCodes.{v} :
    Specs.JointFoundations.FND02.MAIteration.preservation_type.{v+1} →
    Specs.JointFoundations.FND02.MACodes.reals_type.{v+1} →
    Specs.JointFoundations.FND02.MACodes.actual_type.{v} →
    actual_type.{v} := by
  intro pres reals desc N law M _ tr E C o l k H φ _ f r z a X L' Q S T F h P R D st G gen
  obtain ⟨W,ext⟩ := extensionExists law M P G
  refine ⟨W,ext,actualOfLower pres reals desc law tr H h st gen ext ?_⟩
  rintro K O b A ek eo ⟨zero,one,hz,ha,hb⟩ maps
  obtain ⟨ord,inp,sys,fac,_⟩ := h.system
  obtain ⟨pre,t,top,_⟩ := (Iterations.verification E H.zf H.ac C H.valid false k Q S T F
    ord inp sys fac).pre _ _ _ _ st
  have cc := pres E C N o l k H Q S T F h.system h.forced k P R D st
  obtain ⟨tw,sub,keep⟩ := preorderPreservation law tr H.zf H.ac pre top cc gen ext
  let _ : Nonempty ↥W := ⟨K⟩
  obtain ⟨zf,ac,_⟩ := @keep ‹Nonempty ↥W›
  obtain ⟨g,sel⟩ := Rows.select H h
  let J := Rows.liftOld sub
  let G' : ↥W := ⟨G,Rows.genericIn law tr H.zf H.names top gen ext⟩
  have fil := (ExternalGround.groundGeneric M tr P R G gen.1.1).mpr gen
  refine rowInjection (G := G') (g := J g) (f := J f) (r := J r) (o := O)
    zf ac hz ha hb maps ?_
  intro i j hi hj ne
  change i.val ∈ K.val at hi
  change j.val ∈ K.val at hj
  rw [ek] at hi hj
  let i' : ↥M := ⟨i.val,tr _ k.property _ hi⟩
  let j' : ↥M := ⟨j.val,tr _ k.property _ hj⟩
  have neq : i' ≠ j' := fun e => ne (Subtype.ext (congrArg (fun v : ↥M => v.val) e))
  obtain ⟨Z,dense,diff⟩ := different (i := i') (j := j') H h st sel hi hj neq
  obtain ⟨p,pg,pz⟩ := fil.2 Z dense
  obtain ⟨n,hn,yes,no⟩ := diff p pz
  have hno : (B W) (J n) O := by
    change n.val ∈ O.val
    rw [eo]
    exact hn
  refine ⟨J n,hno,⟨J p,pg,(markAbs tr tw sub g f r i' n p).mp yes⟩,?_⟩
  rintro ⟨q,qg,mark⟩
  let q' : ↥M := ⟨q.val,tr _ P.property _ (gen.1.1 _ qg)⟩
  exact exclusive (p := q') (p' := p) law tr H h st sel gen qg pg
    ((markAbs tr tw sub g f r j' n q').mpr mark) no

/-- The actual extension argument works for every generic over the transitive
ground. Only the ccc preservation theorem for the iteration remains a premise. -/
theorem actual_conditional.{v} :
    Specs.JointFoundations.FND02.MAIteration.preservation_type.{v+1} →
    actual_type.{v} :=
  fun pres => actualOfCodes pres MACodes.reals MACodes.actual

namespace GenericModel
open AtomicProof SyntaxProof
open private TwoStep.Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private Mixing.Context Mixing.Context.compose Mixing.Context.transport Mixing.Context.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private hitM hitS hitE facts hit from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {U V : A} {G : Set A}
  {Y : Type w} {J : Y → Y → Prop} {v : A → Y}

private theorem sound (d : TwoStep.Data E C U V) (g : genericOver E U V G)
    (onto : ∀ y, ∃ x, isName E U x ∧ v x = y)
    (eq : ∀ x y, isName E U x → isName E U y → (v x = v y ↔ hit E U V G C.equal x y))
    (mem : ∀ x y, isName E U x → isName E U y → (J (v x) (v y) ↔ hit E U V G C.member x y))
    {α : Type} {n} (a : α → A) (b : Fin n → A)
    (na : ∀ i, isName E U (a i)) (nb : ∀ i, isName E U (b i)) (φ : Tree α n) :
    ForcingSyntax.truth J (v ∘ a) φ (v ∘ b) ↔
      ∃ p ∈ G, forces E C U V Set.univ a φ b p := by
  have dir := g.1.2.2.2
  have m := g.1.1
  induction φ with
  | bot => exact ⟨False.elim,fun ⟨_,_,h⟩ => h⟩
  | member i j =>
    cases i <;> cases j <;> apply mem <;> first | apply na | apply nb
  | equal i j =>
    cases i <;> cases j <;> apply eq <;> first | apply na | apply nb
  | neg t ih =>
    apply (not_congr (ih b nb)).trans
    constructor
    · intro no
      let D : ClassCode A := ⟨0,⊤,Fin.elim0⟩
      have un : Core.classSet E D = Set.univ := by
        let _ := interpret E
        ext x
        simp [D,Core.classSet,Core.satisfies]
      have k := (forcingSets E d.H U V C D a t b).2.1
      rw [un] at k
      obtain ⟨p,hp,h⟩ := meet d.ord g k
      exact ⟨p,hp,h.resolve_left (fun f => no ⟨p,hp,f⟩)⟩
    · rintro ⟨p,hp,k⟩ ⟨q,hq,j⟩
      obtain ⟨z,hz,zp,zq⟩ := dir p hp q hq
      exact k z (m z hz) zp ((d.goodF a t b).1 q z (m q hq) (m z hz) zq j)
  | conj t u it iu =>
    apply (and_congr (it b nb) (iu b nb)).trans
    constructor
    · rintro ⟨⟨p,hp,k⟩,q,hq,j⟩
      obtain ⟨z,hz,zp,zq⟩ := dir p hp q hq
      exact ⟨z,hz,(d.goodF a t b).1 p z (m p hp) (m z hz) zp k,
        (d.goodF a u b).1 q z (m q hq) (m z hz) zq j⟩
    · rintro ⟨p,hp,k⟩
      exact ⟨⟨p,hp,k.1⟩,p,hp,k.2⟩
  | ex t ih =>
    have lift (x : A) (nx : isName E U x) := ih (Fin.snoc b x) (by
      intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using nx
      | cast i => simpa only [Fin.snoc_castSucc] using nb i)
    rw [ForcingSyntax.truth]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,nx,rfl⟩ := onto y
      rw [← Fin.comp_snoc] at hy
      obtain ⟨p,hp,k⟩ := (lift x nx).mp hy
      exact ⟨p,hp,fun q hq qp => ⟨q,hq,d.refl hq,x,nx,Set.mem_univ _,
        (d.goodF a t (Fin.snoc b x)).1 p q (m p hp) hq qp k⟩⟩
    · rintro ⟨p,hp,k⟩
      obtain ⟨x,nx,hx⟩ := (Mixing.ground E d.H d.ac C U V d.ord d.V).2.1 a b t p (m p hp) k
      exact ⟨v x,by rw [← Fin.comp_snoc]; exact (lift x nx).mpr ⟨p,hp,hx⟩⟩

/-- Interpret names modulo generic equality. This construction does not require
the ground membership relation to be externally well founded. -/
theorem view (d : TwoStep.Data E C U V) (g : genericOver E U V G)
    (seed : ∃ x, isName E U x) :
    ∃ (Y : Type w) (J : Y → Y → Prop) (v : A → Y), TwoStep.View E C U V G J v := by
  classical
  let e := hit E U V G C.equal
  let m := hit E U V G C.member
  have h := g.1.1
  have dir := g.1.2.2.2
  have refl (x) : e x x := by
    obtain ⟨p,hp⟩ := g.1.2.1
    exact ⟨p,hp,d.selfEq (h _ hp) x⟩
  have symm {x y} : e x y → e y x := fun ⟨p,hp,k⟩ => ⟨p,hp,d.symEq (h _ hp) k⟩
  have trans {x y z} : e x y → e y z → e x z := by
    rintro ⟨p,hp,k⟩ ⟨q,hq,l⟩
    obtain ⟨r,hr,rp,rq⟩ := dir p hp q hq
    exact ⟨r,hr,Mixing.Context.compose (TwoStep.Data.ctx d) y x z r (h _ hr)
      ((d.V.2.2 x y).2.1 p r (h _ hp) (h _ hr) rp k)
      ((d.V.2.2 y z).2.1 q r (h _ hq) (h _ hr) rq l)⟩
  have subst {x y z} : e y z → m x y → m x z := by
    rintro ⟨p,hp,k⟩ ⟨q,hq,l⟩
    obtain ⟨r,hr,rp,rq⟩ := dir p hp q hq
    exact ⟨r,hr,Mixing.Context.transport (TwoStep.Data.ctx d) (h _ hr) (d.selfEq (h _ hr) x)
      ((d.V.2.2 y z).2.1 p r (h _ hp) (h _ hr) rp k) (d.down (h _ hq) (h _ hr) rq l)⟩
  let Y := {s : Set A // ∃ x, isName E U x ∧ s = {y | e x y}}
  obtain ⟨x₀,n₀⟩ := seed
  let v : A → Y := fun x => if nx : isName E U x then ⟨_,x,nx,rfl⟩ else ⟨_,x₀,n₀,rfl⟩
  have val (x) (nx : isName E U x) : (v x).val = {y | e x y} := by simp [v,nx]
  have onto (s : Y) : ∃ x, isName E U x ∧ v x = s := by
    obtain ⟨x,nx,hx⟩ := s.property
    exact ⟨x,nx,Subtype.ext ((val x nx).trans hx.symm)⟩
  have eq (x y) (nx : isName E U x) (ny : isName E U y) : v x = v y ↔ e x y := by
    rw [Subtype.ext_iff,val x nx,val y ny]
    constructor
    · intro k
      exact (Set.ext_iff.mp k y).mpr (refl y)
    · intro k
      exact Set.ext fun _ => ⟨trans (symm k),trans k⟩
  let J : Y → Y → Prop := fun a b => ∃ x, isName E U x ∧ v x = b ∧
    ∃ p ∈ G, ∃ z, graphValue E x z p ∧ v z = a
  have fs : facts E C U V := ⟨d.V.1,conditionSet d.H _ U V,conditionSet d.H _ U V⟩
  have child (x y) (nx : isName E U x) (ny : isName E U y) :
      m x y ↔ ∃ p ∈ G, ∃ z, graphValue E y z p ∧ v z = v x := by
    refine (hitM fs d.ord.2.2 g x y (fun _ _ k => (Mixing.Context.childName (TwoStep.Data.ctx d) ny k).2)).trans ?_
    constructor
    · rintro ⟨z,p,k,hp,l⟩
      exact ⟨p,hp,z,k,(eq x z nx (Mixing.Context.childName (TwoStep.Data.ctx d) ny k).1).mpr l |>.symm⟩
    · rintro ⟨p,hp,z,k,l⟩
      exact ⟨z,p,k,hp,(eq x z nx (Mixing.Context.childName (TwoStep.Data.ctx d) ny k).1).mp l.symm⟩
  have mem (x y) (nx : isName E U x) (ny : isName E U y) : J (v x) (v y) ↔ m x y := by
    constructor
    · rintro ⟨z,nz,k,l⟩
      exact subst ((eq z y nz ny).mp k) ((child x z nx nz).mpr l)
    · exact fun k => ⟨y,ny,rfl,(child x y nx ny).mp k⟩
  refine ⟨Y,J,v,g,onto,?_,sound d g onto eq mem⟩
  intro y ny s
  obtain ⟨x,nx,rfl⟩ := onto s
  exact (mem x y nx ny).trans (child x y nx ny)


theorem testCountable [Countable A] (d : TwoStep.Data E C U V)
    (seed : ∃ x, isName E U x) (φ : L.Sentence) (p : A) (hp : E p U)
    (all : ∀ (G : Set A) (Y : Type w) (J : Y → Y → Prop) (v : A → Y),
      TwoStep.View E C U V G J v → p ∈ G → Core.truth J φ Empty.elim) :
    forces E C U V Set.univ Empty.elim (parse φ) Fin.elim0 p := by
  have law := d.goodF Empty.elim (parse φ) Fin.elim0
  apply (law.2.1 p hp).mp
  intro q hq qp
  let el := fun a : A => {x | E x a}
  let D := {a | dense E U V a}
  obtain ⟨G,sub,qg,up,dir,hits⟩ := Forcing.countableDenseFilter (el U)
    (stronger E V) d.ord.2.2.1 (fun x hx y hy z hz => d.ord.2.2.2 x y z hx hy hz)
    _ ((Set.to_countable D).image el) (by
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨fun {_} h => ha.1 _ h,ha.2⟩) q hq
  have g : genericOver E U V G :=
    ⟨⟨fun _ h => sub h,⟨q,qg⟩,up,dir⟩,fun a ha => hits _ ⟨a,ha,rfl⟩⟩
  obtain ⟨Y,J,v,s⟩ := view d g seed
  have h := (parseCorrect J φ (v ∘ Empty.elim) (v ∘ Fin.elim0)).mpr (by
    rw [show v ∘ (Empty.elim : Empty → A) = Empty.elim from funext fun i => i.elim,
        show v ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 from funext fun i => Fin.elim0 i]
    exact all G Y J v s (up q qg p hp qp))
  obtain ⟨r,rg,fr⟩ := (s.sound Empty.elim Fin.elim0 (fun i => i.elim)
    (fun i => Fin.elim0 i) (parse φ)).mp h
  obtain ⟨z,zg,zq,zr⟩ := dir q qg r rg
  exact ⟨z,sub zg,zq,law.1 r z (sub rg) (sub zg) zr fr⟩

end GenericModel

open private through from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover

/-- Specialization of the forcing assertion to countable transitive grounds. -/
theorem forcedTransitive [Countable ↥M]
    (pres : Specs.JointFoundations.FND02.MAIteration.preservation_type.{u+1})
    (reals : Specs.JointFoundations.FND02.MACodes.reals_type.{u+1})
    (desc : Specs.JointFoundations.FND02.MACodes.actual_type.{u})
    {N : Names.Codes} (law : laws (M := ZFSet.{u}) Vmem N)
    (tr : transSet Vmem M) {o l k} (H : Ground (B M) C N o l k)
    {φ} (corr : Specs.JointFoundations.FND02.MAIteration.correct.{u+1} φ)
    {f r z a X L' Q S T F} (h : Construction (B M) C N φ o l k f r z a X L' Q S T F)
    {D : ↥M} (st : stage (B M) F k P R D) :
    ∃ t, greatest (B M) P R t ∧ isRestriction (B M) T k t ∧
      forces (B M) C P R Set.univ Empty.elim (parse continuum) Fin.elim0 t := by
  obtain ⟨ord,inp,sys,fac,_⟩ := h.system
  obtain ⟨pre,t,top,restr⟩ := (Iterations.verification (B M) H.zf H.ac C H.valid false k Q S T F
    ord inp sys fac).pre _ _ _ _ st
  have d : TwoStep.Data (B M) C P R := ⟨H.zf,H.ac,pre,H.valid P R pre⟩
  have good := d.goodF Empty.elim (parse continuum) Fin.elim0
  refine ⟨t,top,restr,(good.2.1 t top.1).mp ?_⟩
  intro p hp _
  obtain ⟨G,gen,pg⟩ := through tr ⟨pre,top⟩ p hp
  obtain ⟨W,ext,hc⟩ := actualOfCodes pres reals desc N law M tr C o l k H φ corr
    f r z a X L' Q S T F h P R D st G gen
  obtain ⟨q,qg,hq⟩ := (sentenceTruth law tr H.zf pre d.V.1 top gen ext continuum).mp hc
  have g := (ExternalGround.groundGeneric M tr P R G gen.1.1).mpr gen
  obtain ⟨s,sg,sp,sq⟩ := g.1.2.2.2 p pg q qg
  exact ⟨s,g.1.1 s sg,sp,good.1 q s (g.1.1 q qg) (g.1.1 s sg) sq hq⟩

namespace GenericModel
open FirstOrder FirstOrder.Language NameProof SyntaxProof
open private inductionOn useOne oneReal evaluate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {U V t : A} {N : Names.Codes}

private theorem matchChild (d : TwoStep.Data E C U V) (l : laws E N)
    (top : greatest E U V t) {x y a b p i : A}
    (cx : check E N t x a) (cy : check E N t y b) (hp : E p U)
    (eq : test E C.equal U V a b p) (hi : E i x) :
    ∃ j u v q, E j y ∧ check E N t i u ∧ check E N t j v ∧ E q U ∧
      test E C.equal U V u v q := by
  obtain ⟨u,cu,_⟩ := (l.2.2.1 t).1 i
  obtain ⟨z,k,_⟩ := pairExists E d.H u t
  have gu : graphValue E a u t := ⟨z,((l.2.2.1 t).2 x a cx z).mpr ⟨i,hi,u,cu,k⟩,k⟩
  have sub := (d.V.1.2.1 a b p).mp ((d.V.1.2.2 a b p hp).mp eq).1
  have mem := sub u t gu p hp (d.refl hp) (top.2 p hp)
  obtain ⟨q,hq,_,v,s,⟨w,hw,h⟩,_,e⟩ := (d.V.1.1 u b p).mp mem p hp (d.refl hp)
  obtain ⟨j,hj,v',cv,k'⟩ := ((l.2.2.1 t).2 y b cy w).mp hw
  obtain ⟨rfl,_⟩ := (pairEquality E d.H _ _ _ _ _ _ h k').mp rfl
  exact ⟨j,u,v,q,hj,cu,cv,hq,e⟩

/-- Induct in the ground, since its external membership relation need not be well founded. -/
theorem reflectCheck (d : TwoStep.Data E C U V) (l : laws E N)
    (top : greatest E U V t) (x : A) :
    ∀ y a b p, check E N t x a → check E N t y b → E p U →
      test E C.equal U V a b p → x = y := by
  let lift := fun i : Fin 3 => some (some (some (some (some i))))
  let X : Option (Option (Option (Option (Option (Fin 3))))) := some (some (some (some none)))
  let Y : Option (Option (Option (Option (Option (Fin 3))))) := some (some (some none))
  let I : Option (Option (Option (Option (Option (Fin 3))))) := some (some none)
  let J : Option (Option (Option (Option (Option (Fin 3))))) := some none
  refine inductionOn d.H (fun x => ∀ y a b p, check E N t x a → check E N t y b → E p U →
      test E C.equal U V a b p → x = y) (k := 3)
    (univ (univ (univ (univ ((useOne N.checkF (lift 2) X I).imp
      ((useOne N.checkF (lift 2) Y J).imp ((mem none (lift 0)).imp
        ((Formula.relabel ![lift 0,lift 1,I,J,none] C.equal).imp (Core.eq X Y)))))))))
    ![U,V,t] ?_ ?_ x
  · intro z
    let _ := interpret E
    simp only [ClassRec.point,Core.satisfies,univClause,Formula.realize_imp,memReal,
      eqReal,oneReal,atomAt,Option.elim,lift,X,Y,I,J]
    rfl
  intro z ih y a b p ca cb hp e
  apply extSet d.H
  intro i
  constructor
  · intro hi
    obtain ⟨j,u,v,q,hj,cu,cv,hq,eq⟩ := matchChild d l top ca cb hp e hi
    exact (ih i (.inl hi) j u v q cu cv hq eq).symm ▸ hj
  · intro hi
    obtain ⟨j,u,v,q,hj,cu,cv,hq,eq⟩ := matchChild d l top cb ca hp (d.symEq hp e) hi
    exact (ih j (.inl hj) i v u q cv cu hq (d.symEq hq eq)) ▸ hj

variable {Y : Type w} {J : Y → Y → Prop} {v : A → Y} {G : Set A}

structure Inclusion (E : A → A → Prop) (J : Y → Y → Prop) (j : A → Y) : Prop where
  inj : Function.Injective j
  elements : ∀ x a, J a (j x) ↔ ∃ y, E y x ∧ j y = a

theorem embedding (d : TwoStep.Data E C U V) (l : laws E N)
    (top : greatest E U V t) (s : TwoStep.View E C U V G J v) :
    ∃ j, Inclusion E J j ∧ (∀ x a, check E N t x a → v a = j x) ∧
      ∃ b, ∀ z, J z b ↔ ∃ p ∈ G, j p = z := by
  choose c hc _ using (l.2.2.1 t).1
  let _ : Nonempty Y := ⟨v U⟩
  let j := v ∘ c
  have read (x a) (ha : check E N t x a) : v a = j x :=
    congrArg v (((l.2.2.1 t).1 x).unique ha (hc x))
  have nc (x) := (l.1 U _).mp ((evaluate d.H l).1 U t top.1 x _ (hc x))
  have g := s.gen.1
  obtain ⟨p,hp⟩ := g.2.1
  have tg := g.2.2.1 p hp t top.1 (top.2 p (g.1 _ hp))
  refine ⟨j,⟨?_,?_⟩,read,?_⟩
  · intro x y e
    obtain ⟨q,hq,eq⟩ := (s.eqIff (nc x) (nc y)).mp e
    exact reflectCheck d l top x y _ _ _ (hc x) (hc y) (g.1 _ hq) eq
  · intro x a
    apply (s.eval _ (nc x) a).trans
    constructor
    · rintro ⟨q,_,b,⟨z,hz,k⟩,rfl⟩
      obtain ⟨y,hy,b',cb,k'⟩ := ((l.2.2.1 t).2 x _ (hc x) z).mp hz
      obtain ⟨rfl,_⟩ := (pairEquality E d.H _ _ _ _ _ _ k k').mp rfl
      exact ⟨y,hy,(read y b cb).symm⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,k,_⟩ := pairExists E d.H (c y) t
      exact ⟨t,tg,c y,⟨z,((l.2.2.1 t).2 x _ (hc x) z).mpr ⟨y,hy,_,hc y,k⟩,k⟩,rfl⟩
  · obtain ⟨a,ga,_⟩ := (l.2.2.2.1 t).1 U
    refine ⟨v a,fun z => (s.eval a ((l.1 U a).mp
      ((evaluate d.H l).2.1 _ _ top.1 a ga)) z).trans ?_⟩
    constructor
    · rintro ⟨q,qg,b,⟨w,hw,k⟩,rfl⟩
      obtain ⟨i,_,b',cb,k'⟩ := ((l.2.2.2.1 t).2 U a ga w).mp hw
      obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k k').mp rfl
      exact ⟨q,qg,(read q b cb).symm⟩
    · rintro ⟨q,qg,rfl⟩
      obtain ⟨w,k,_⟩ := pairExists E d.H (c q) q
      exact ⟨q,qg,c q,⟨w,((l.2.2.2.1 t).2 U a ga w).mpr ⟨q,g.1 _ qg,_,hc q,k⟩,k⟩,rfl⟩

namespace Inclusion
omit [Nonempty A]
variable {j : A → Y} (h : Inclusion E J j)
include h

theorem mem (x y) : J (j x) (j y) ↔ E x y := by
  rw [h.elements]
  exact ⟨fun ⟨_,hy,e⟩ => h.inj e ▸ hy,fun hx => ⟨_,hx,rfl⟩⟩

theorem two (x y z) : twoSet J (j x) (j y) (j z) ↔ twoSet E x y z := by
  constructor
  · intro k a
    rw [← h.mem,k,h.inj.eq_iff,h.inj.eq_iff]
  · intro k a
    rw [h.elements]
    constructor
    · rintro ⟨b,hb,rfl⟩
      rcases (k b).mp hb with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl|rfl)
      · exact ⟨_,(k _).mpr (.inl rfl),rfl⟩
      · exact ⟨_,(k _).mpr (.inr rfl),rfl⟩

theorem pair (x y z) : kuratowski J (j x) (j y) (j z) ↔ kuratowski E x y z := by
  constructor
  · rintro ⟨a,ha,b,hb,hz⟩
    obtain ⟨u,_,rfl⟩ := (h.elements z a).mp ((hz _).mpr (.inl rfl))
    obtain ⟨w,_,rfl⟩ := (h.elements z b).mp ((hz _).mpr (.inr rfl))
    exact ⟨u,(h.two _ _ _).mp ha,w,(h.two _ _ _).mp hb,(h.two _ _ _).mp hz⟩
  · rintro ⟨a,ha,b,hb,hz⟩
    exact ⟨j a,(h.two _ _ _).mpr ha,j b,(h.two _ _ _).mpr hb,(h.two _ _ _).mpr hz⟩

theorem graph (f x y) : graphValue J (j f) (j x) (j y) ↔ graphValue E f x y := by
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨a,ha,rfl⟩ := (h.elements f z).mp hz
    exact ⟨a,ha,(h.pair _ _ _).mp k⟩
  · rintro ⟨z,hz,k⟩
    exact ⟨j z,(h.mem _ _).mpr hz,(h.pair _ _ _).mpr k⟩
end Inclusion
end GenericModel

namespace Rows
open NameProof Iterations.Verification
open private evaluate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {N : Names.Codes}
set_option maxHeartbeats 1600000

theorem exclusiveOver {P R : A} {G : Set A}
    {o l k : A} (H : Ground E C N o l k)
    {φ f r z a X L' Q S T F D' g}
    (h : Construction E C N φ o l k f r z a X L' Q S T F)
    (st : stage E F k P R D') (sel : selection E N Q S T l k r g)
    (gen : genericOver E P R G) {p p' i n : A}
    (pg : p ∈ G) (pg' : p' ∈ G)
    (m : mark E g f r i n p true) (m' : mark E g f r i n p' false) : False := by
  obtain ⟨j,b,v,x,y,s,e,xy,px⟩ := m
  obtain ⟨j',b',v',x',y',s',e',xy',py⟩ := m'
  obtain ⟨rfl,rfl⟩ := slotUnique H.zf h.plan s s'
  obtain rfl := unique sel.1 e e'
  obtain ⟨rfl,rfl⟩ := (pairEquality E H.zf _ _ _ _ _ _ xy xy').mp rfl
  change graphValue E p b x at px
  change graphValue E p' b y at py
  obtain ⟨q,d,t,Y,V,gq,gd,rt,cy,cv,u,w,X',Y',_,_,_,_,inc,cx,cz,ex⟩ := sel.2 j v b e s.2
  obtain ⟨rfl,rfl⟩ := (pairEquality E H.zf _ _ _ _ _ _ xy ex).mp rfl
  have bk := h.plan.2.1.2.1 j b s.2
  obtain ⟨ord,inp,sys,fac,_⟩ := h.system
  have ctx : Context E C false k Q S T F := ⟨H.zf,H.ac,H.valid,ord,inp,sys,fac⟩
  have res := Iterations.verification E H.zf H.ac C H.valid false k Q S T F ord inp sys fac
  obtain ⟨U,Z,D,sb⟩ := sys.full b (.inl bk)
  obtain ⟨pre,t',top,re⟩ := res.pre _ _ _ _ sb
  obtain rfl := (existsRestriction E H.zf T b).unique rt re
  obtain ⟨tt,gt⟩ := (inp.2.2.1.1 b).mp bk
  have factor := fac _ _ _ _ _ _ _ sb gq gd gt pre ⟨t,top⟩
  have fil := gen
  obtain ⟨c,cg,cp,cp'⟩ := fil.1.2.2.2 p pg p' pg'
  have hc := fil.1.1 _ cg
  obtain ⟨m,v',cm,hm,rv,hv,mem⟩ := ctx.atCoordinate sb st bk gq hc
  have nm := (sys.reps _ _ _ _ _ _ _ sb gq gd gt pre factor).2.1 m hm
  obtain ⟨emb,rr,proj,_,rrs,_,pres⟩ := res.project _ _ _ _ _ _ _ _ sb st (.inl bk)
  have gk := (pres.2.2 _ fil).1
  have vk : v' ∈ Core.Reduction.direct E rr G := ⟨c,cg,(rrs c v').mpr ⟨hc,rv⟩⟩
  have data : TwoStep.Data E C U Z := ⟨H.zf,H.ac,pre,H.valid U Z pre⟩
  obtain ⟨W,J,vw,view⟩ := GenericModel.view data gk ⟨m,nm⟩
  let _ : Nonempty W := ⟨vw m⟩
  obtain ⟨ι,incJ,read,_⟩ := GenericModel.embedding data H.names top view
  have inY := (view.memIff nm factor.carrier).mpr ⟨v',vk,mem⟩
  rw [read _ _ cy] at inY
  obtain ⟨m',mv,em⟩ := (incJ.elements Y _).mp inY
  have below {p' x a : A} (gp : p' ∈ G) (le : stronger E R c p')
      (hx : graphValue E p' b x) (ck : check E N t a x) : stronger E V m' a := by
    have nx := (H.names.1 U x).mp ((evaluate H.zf H.names).1 U t top.1 a x ck)
    have edge := (view.orderIff factor nm nx).mpr
      ⟨v',vk,ctx.compareAt sb st bk gq gd hc (fil.1.1 _ gp) le cm hx rv⟩
    rw [read _ _ cv,read _ _ ck,← em] at edge
    exact (incJ.graph V m' a).mp edge
  exact inc ⟨m',mv,below pg cp px cx,below pg' cp' py cz⟩
end Rows

namespace GenericModel.Inclusion
variable {A Y : Type w} {E : A → A → Prop} {J : Y → Y → Prop} {j : A → Y}
    (h : Inclusion E J j)
include h

theorem coords {x y z} (k : kuratowski J x y (j z)) :
    ∃ a b, j a = x ∧ j b = y := by
  obtain ⟨_,_,w,hw,hz⟩ := k
  obtain ⟨u,_,rfl⟩ := (h.elements z w).mp ((hz _).mpr (.inr rfl))
  obtain ⟨a,_,ea⟩ := (h.elements u x).mp ((hw _).mpr (.inl rfl))
  obtain ⟨b,_,eb⟩ := (h.elements u y).mp ((hw _).mpr (.inr rfl))
  exact ⟨a,b,ea,eb⟩

theorem output {x y f} (g : graphValue J (j f) x y) : ∃ a b, j a = x ∧ j b = y := by
  obtain ⟨w,hw,k⟩ := g
  obtain ⟨u,_,rfl⟩ := (h.elements f w).mp hw
  exact h.coords k

theorem markIff (g f r i n p : A) :
    mark J (j g) (j f) (j r) (j i) (j n) (j p) true ↔ mark E g f r i n p true := by
  constructor
  · rintro ⟨a,b,v,x,y,⟨⟨t,k,hf⟩,l⟩,e,o,m⟩
    obtain ⟨t',a',rfl,rfl⟩ := h.output hf
    obtain ⟨_,b',_,rfl⟩ := h.output l
    obtain ⟨_,v',_,rfl⟩ := h.output e
    obtain ⟨x',y',rfl,rfl⟩ := h.coords o
    exact ⟨a',b',v',x',y',⟨⟨t',(h.pair _ _ _).mp k,(h.graph _ _ _).mp hf⟩,
      (h.graph _ _ _).mp l⟩,(h.graph _ _ _).mp e,(h.pair _ _ _).mp o,(h.graph p b' x').mp m⟩
  · rintro ⟨a,b,v,x,y,⟨⟨t,k,hf⟩,l⟩,e,o,m⟩
    exact ⟨j a,j b,j v,j x,j y,⟨⟨j t,(h.pair _ _ _).mpr k,(h.graph _ _ _).mpr hf⟩,
      (h.graph _ _ _).mpr l⟩,(h.graph _ _ _).mpr e,(h.pair _ _ _).mpr o,(h.graph p b x).mpr m⟩

variable [Nonempty A] [Nonempty Y]

theorem lower {N : Names.Codes} {P R D o l k : A} (H : Ground E C N o l k)
    {φ f r z a X L' Q S T F}
    (it : Construction E C N φ o l k f r z a X L' Q S T F)
    (st : stage E F k P R D) {G : Set A} (gen : genericOver E P R G)
    {Bg : Y} (bg : ∀ y, J y Bg ↔ ∃ p ∈ G, j p = y)
    (zf : modelsZF J) (ac : Core.satisfies J choiceAx default)
    {zero one b D' : Y} (hz : Omega.voidSet J zero) (ha : Omega.nextSet J zero one)
    (hb : Omega.nextSet J one b) (maps : isMaps J (j o) b D') :
    injectsInto J (j k) D' := by
  obtain ⟨g,sel⟩ := Rows.select H it
  refine rowInjection (G := Bg) (g := j g) (f := j f) (r := j r) zf ac hz ha hb maps ?_
  intro x y hx hy ne
  obtain ⟨u,hu,rfl⟩ := (h.elements k x).mp hx
  obtain ⟨v,hv,rfl⟩ := (h.elements k y).mp hy
  obtain ⟨Z,dense,diff⟩ := different H it st sel hu hv (fun e => ne (congrArg j e))
  obtain ⟨p,pg,pz⟩ := gen.2 Z dense
  obtain ⟨n,hn,yes,no⟩ := diff p pz
  refine ⟨j n,(h.mem _ _).mpr hn,⟨j p,(bg _).mpr ⟨p,pg,rfl⟩,(h.markIff _ _ _ _ _ _).mpr yes⟩,?_⟩
  rintro ⟨q,qb,m⟩
  obtain ⟨s,sg,rfl⟩ := (bg q).mp qb
  exact exclusiveOver H it st sel gen sg pg ((h.markIff _ _ _ _ _ _).mp m) no
end GenericModel.Inclusion

namespace GenericModel
open NameProof AtomicProof
open private evaluate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private hitS facts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private TwoStep.Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private Mixing.Context.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
variable {A Y : Type w} [Nonempty A] [Nonempty Y] {E : A → A → Prop} {J : Y → Y → Prop}
  {v j : A → Y} {G : Set A} {N : Names.Codes} {U V t x y z : A}

omit [Nonempty Y] in
private theorem doubleEval (d : TwoStep.Data E C U V) (s : TwoStep.View E C U V G J v)
    (l : laws E N) (tg : t ∈ G) (nx : name E N U x) (ny : name E N U y)
    (h : double E t x y z) : twoSet J (v x) (v y) (v z) := by
  have nz := (l.1 U _).mp (doubleNamed l (s.gen.1.1 _ tg) nx ny h)
  obtain ⟨i,k,hi,hk,hz⟩ := h
  intro a
  rw [s.eval z nz]
  constructor
  · rintro ⟨p,_,b,⟨w,hw,kw⟩,rfl⟩
    rcases (hz w).mp hw with rfl|rfl
    · exact .inl (congrArg v ((pairEquality E d.H _ _ _ _ _ _ kw hi).mp rfl).1)
    · exact .inr (congrArg v ((pairEquality E d.H _ _ _ _ _ _ kw hk).mp rfl).1)
  · rintro (rfl|rfl)
    · exact ⟨t,tg,x,⟨i,(hz _).mpr (.inl rfl),hi⟩,rfl⟩
    · exact ⟨t,tg,y,⟨k,(hz _).mpr (.inr rfl),hk⟩,rfl⟩

omit [Nonempty Y] in
private theorem orderedEval (d : TwoStep.Data E C U V) (s : TwoStep.View E C U V G J v)
    (l : laws E N) (tg : t ∈ G) (nx : name E N U x) (ny : name E N U y)
    (h : ordered E t x y z) : kuratowski J (v x) (v y) (v z) := by
  obtain ⟨a,b,ha,hb,hz⟩ := h
  have ht := s.gen.1.1 _ tg
  exact ⟨v a,doubleEval d s l tg nx nx ha,v b,doubleEval d s l tg nx ny hb,
    doubleEval d s l tg (doubleNamed l ht nx nx ha) (doubleNamed l ht nx ny hb) hz⟩

set_option maxHeartbeats 1600000 in
theorem upper (d : TwoStep.Data E C U V) (s : TwoStep.View E C U V G J v)
    (l : laws E N) (top : greatest E U V t) (inc : Inclusion E J j)
    (read : ∀ x a, check E N t x a → v a = j x) (zf : modelsZF J)
    {b W D k o : A} (gb : graphOn E b k) (nw : isName E U W) (nd : isName E U D)
    (seq : ∀ z, E z D ↔ ∃ i, E i k ∧ sequenceEntry E N t b i z)
    (entry : ∀ n p, graphValue E W n p ↔ (∃ i, graphValue E b i n) ∧ p = t)
    (sub : ∀ co, check E N t o co → ∀ x p, isName E U x → E p U →
      (test E C.member U V x W p ↔ test E C.inclusion U V x co p)) :
    graphOn J (v D) (j k) ∧ isRange J (v D) (v W) ∧
      ∀ y, J y (v W) ↔ setIncl J y (j o) := by
  obtain ⟨p,hp⟩ := s.gen.1.2.1
  have tg := s.gen.1.2.2.1 p hp t top.1 (top.2 p (s.gen.1.1 _ hp))
  have cn := (evaluate d.H l).1 U t top.1
  have ev (a) : J a (v D) ↔ ∃ i n, E i k ∧ graphValue E b i n ∧ kuratowski J (j i) (v n) a := by
    rw [s.eval D nd]
    constructor
    · rintro ⟨q,_,u,⟨z,hz,kz⟩,rfl⟩
      obtain ⟨i,hi,c,n,u',ck,gn,ord,ku⟩ := (seq z).mp hz
      obtain ⟨rfl,_⟩ := (pairEquality E d.H _ _ _ _ _ _ kz ku).mp rfl
      have nn := (Mixing.Context.childName (TwoStep.Data.ctx d) nw
        ((entry n t).mpr ⟨⟨i,gn⟩,rfl⟩)).1
      refine ⟨i,n,hi,gn,?_⟩
      rw [← read _ _ ck]
      exact orderedEval d s l tg (cn i c ck) ((l.1 U n).mpr nn) ord
    · rintro ⟨i,n,hi,gn,ka⟩
      obtain ⟨c,ck,_⟩ := (l.2.2.1 t).1 i
      obtain ⟨u,ord,_⟩ := orderedUnique d.H t c n
      obtain ⟨z,kz,_⟩ := pairExists E d.H u t
      have nn := (Mixing.Context.childName (TwoStep.Data.ctx d) nw
        ((entry n t).mpr ⟨⟨i,gn⟩,rfl⟩)).1
      have ku := orderedEval d s l tg (cn i c ck) ((l.1 U n).mpr nn) ord
      rw [read _ _ ck] at ku
      exact ⟨t,tg,u,⟨z,(seq z).mpr ⟨i,hi,c,n,u,ck,gn,ord,kz⟩,kz⟩,
        (pairEquality J zf _ _ _ _ _ _ ku ka).mpr ⟨rfl,rfl⟩⟩
  have values (a y) : graphValue J (v D) a y ↔
      ∃ i n, E i k ∧ graphValue E b i n ∧ a = j i ∧ y = v n := by
    constructor
    · rintro ⟨z,hz,kz⟩
      obtain ⟨i,n,hi,gn,ku⟩ := (ev z).mp hz
      exact ⟨i,n,hi,gn,(pairEquality J zf _ _ _ _ _ _ kz ku).mp rfl⟩
    · rintro ⟨i,n,hi,gn,rfl,rfl⟩
      obtain ⟨z,kz,_⟩ := pairExists J zf (j i) (v n)
      exact ⟨z,(ev z).mpr ⟨i,n,hi,gn,kz⟩,kz⟩
  have tot (a) (ha : J a (j k)) : ∃! y, graphValue J (v D) a y := by
    obtain ⟨i,hi,rfl⟩ := (inc.elements k a).mp ha
    obtain ⟨n,gn,un⟩ := gb.1.2 i hi
    refine ⟨v n,(values _ _).mpr ⟨i,n,hi,gn,rfl,rfl⟩,?_⟩
    intro z hz
    obtain ⟨u,m,_,gm,e,rfl⟩ := (values _ _).mp hz
    obtain rfl := inc.inj e
    exact congrArg v (un m gm)
  refine ⟨⟨⟨?_,tot⟩,?_⟩,?_,?_⟩
  · intro a
    refine ⟨fun ha => (tot a ha).exists,?_⟩
    rintro ⟨y,gy⟩
    obtain ⟨i,_,hi,_,rfl,_⟩ := (values _ _).mp gy
    exact (inc.mem _ _).mpr hi
  · intro z hz
    obtain ⟨i,n,hi,_,kz⟩ := (ev z).mp hz
    exact ⟨j i,(inc.mem _ _).mpr hi,v n,kz⟩
  · intro y
    rw [s.eval W nw]
    constructor
    · rintro ⟨q,_,n,gn,rfl⟩
      obtain ⟨⟨i,g⟩,_⟩ := (entry n q).mp gn
      exact ⟨j i,(values _ _).mpr ⟨i,n,(gb.1.1 i).mpr ⟨n,g⟩,g,rfl,rfl⟩⟩
    · rintro ⟨a,gy⟩
      obtain ⟨i,n,_,g,_,rfl⟩ := (values _ _).mp gy
      exact ⟨t,tg,n,(entry n t).mpr ⟨⟨i,g⟩,rfl⟩,rfl⟩
  · intro y
    obtain ⟨x,nx,rfl⟩ := s.onto y
    obtain ⟨co,ck,_⟩ := (l.2.2.1 t).1 o
    have nc := (l.1 U _).mp (cn _ _ ck)
    have fs : facts E C U V := ⟨d.V.1,conditionSet d.H _ U V,conditionSet d.H _ U V⟩
    rw [s.memIff nx nw,← read _ _ ck]
    apply (exists_congr fun q => and_congr_right fun hq =>
      sub co ck x q nx (s.gen.1.1 q hq)).trans
    refine (hitS fs d.ord.2.2 s.gen x co (fun _ _ k =>
      (Mixing.Context.childName (TwoStep.Data.ctx d) nx k).2)).trans ?_
    constructor
    · intro h a ha
      obtain ⟨q,hq,u,k,rfl⟩ := (s.eval x nx a).mp ha
      exact (s.memIff (Mixing.Context.childName (TwoStep.Data.ctx d) nx k).1 nc).mpr (h u q k hq)
    · intro h u q k hq
      exact (s.memIff (Mixing.Context.childName (TwoStep.Data.ctx d) nx k).1 nc).mp
        (h _ ((s.eval x nx _).mpr ⟨q,hq,u,k,rfl⟩))
end GenericModel

/-- Combine the two internal cardinal bounds in each generic view, then
use the local forcing test for an externally countable ground. -/
theorem forcedOfPreservation {A : Type w} [Nonempty A] [Countable A]
    {E : A → A → Prop} {N : Names.Codes} {o l k U V D : A}
    (pres : Specs.JointFoundations.FND02.MAIteration.preservation_type.{w})
    (reals : Specs.JointFoundations.FND02.MACodes.reals_type.{w})
    (H : Ground E C N o l k) {φ f r z a X L' Q S T F}
    (it : Construction E C N φ o l k f r z a X L' Q S T F)
    (st : stage E F k U V D)
    (keep : isPreorder E U V → ∀ t, greatest E U V t → ccc E U V →
      ∀ (G : Set A) (Y : Type w) [Nonempty Y] (J : Y → Y → Prop) (v j : A → Y),
        TwoStep.View E C U V G J v → GenericModel.Inclusion E J j →
        (∀ x b, check E N t x b → v b = j x) →
        modelsZF J ∧ Core.satisfies J choiceAx default ∧ Omega.leastInductive J (j o) ∧
          isSuccessorCardinal J (j o) (j l) ∧ isSuccessorCardinal J (j l) (j k)) :
    ∃ t, greatest E U V t ∧ isRestriction E T k t ∧
      forces E C U V Set.univ Empty.elim (parse continuum) Fin.elim0 t := by
  obtain ⟨t,b,W,d,top,rest,gb,nw,nd,seq,entry,sub⟩ := finalNames pres reals H it st
  obtain ⟨ord,inp,sys,fac,_⟩ := it.system
  have pre := ((Iterations.verification _ H.zf H.ac C H.valid false k Q S T F
    ord inp sys fac).pre _ _ _ _ st).1
  have data : TwoStep.Data E C U V := ⟨H.zf,H.ac,pre,H.valid U V pre⟩
  have cc := pres E C N o l k H Q S T F it.system it.forced k U V D st
  refine ⟨t,top,rest,GenericModel.testCountable data ⟨W,nw⟩ continuum t top.1 ?_⟩
  intro G Y J v s _
  let _ : Nonempty Y := ⟨v W⟩
  obtain ⟨j,inc,read,Bg,bg⟩ := GenericModel.embedding data H.names top s
  obtain ⟨zf,ac,ho,hl,hk⟩ := keep pre t top cc G Y J v j s inc read
  obtain ⟨gd,ran,pow⟩ := GenericModel.upper data s H.names top inc read zf gb nw nd seq entry sub
  obtain ⟨z',hz',hz⟩ := ho.1.1
  obtain ⟨a',ha',ha⟩ := ho.1.2 _ hz'
  obtain ⟨b',_,hb⟩ := ho.1.2 _ ha'
  obtain ⟨M',maps,_⟩ := existsMaps _ zf (j o) b'
  exact continuumOfBounds zf ac ho hl hk hz ha hb maps
    (inc.lower H it st s.gen bg zf ac hz ha hb maps) pow gd ran

/-- Transfer the countable assertion after proving it for the specified final
stage. All three preservation arguments use the same valuation and check map. -/
theorem forced_conditional.{v} :
    Specs.JointFoundations.FND02.MAIteration.preservation_type.{v} →
    Specs.JointFoundations.FND02.MAViewZF.extension_type.{v} →
    Specs.JointFoundations.FND02.MAViewChoice.choice_type.{v} →
    Specs.JointFoundations.FND02.MAViewCardinals.preserve_type.{v} →
    Specs.JointFoundations.FND02.MAContinuumTransfer.transfer_type.{v} →
    forced_type.{v} := by
  intro pres extend choice card transferAll
  apply transferAll
  intro A _ _ E C N o l k H φ _ f r z a X L' Q S T F it U V D st
  refine forcedOfPreservation pres MACodes.reals H it st ?_
  intro pre t top cc G Y _ J val j s inc read
  have zf := extend E J C N o l k H U V t pre top cc G val j
    s.gen s.onto s.eval s.sound inc.inj inc.elements read
  have ac := choice E J C N o l k H U V t pre top cc G val j
    s.gen s.onto s.eval s.sound inc.inj inc.elements read zf
  exact ⟨zf, ac, card E J C N o l k H U V t pre top cc G val j
    s.gen s.onto s.eval s.sound inc.inj inc.elements read zf ac⟩

end JointFoundations.FND02.MAContinuum

universe v8_closure_6449d5bf61f41a94_u0
theorem _root_.«JointFoundations».«FND02».«MAContinuum».«actual» : _root_.«Specs».«JointFoundations».«FND02».«MAContinuum».«actual_type».{v8_closure_6449d5bf61f41a94_u0} :=
  @_root_.«JointFoundations».«FND02».«MAContinuum».«actual_conditional».{v8_closure_6449d5bf61f41a94_u0} (@_root_.«JointFoundations».«FND02».«MAIteration».«preservation».{(v8_closure_6449d5bf61f41a94_u0 + 1)})
theorem _root_.«JointFoundations».«FND02».«MAContinuum».«forced» : _root_.«Specs».«JointFoundations».«FND02».«MAContinuum».«forced_type».{v8_closure_6449d5bf61f41a94_u0} :=
  @_root_.«JointFoundations».«FND02».«MAContinuum».«forced_conditional».{v8_closure_6449d5bf61f41a94_u0} (@_root_.«JointFoundations».«FND02».«MAIteration».«preservation».{v8_closure_6449d5bf61f41a94_u0}) (@_root_.«JointFoundations».«FND02».«MAViewZF».«extension».{v8_closure_6449d5bf61f41a94_u0}) (@_root_.«JointFoundations».«FND02».«MAViewChoice».«choice».{v8_closure_6449d5bf61f41a94_u0}) (@_root_.«JointFoundations».«FND02».«MAViewCardinals».«preserve».{v8_closure_6449d5bf61f41a94_u0}) (@_root_.«JointFoundations».«FND02».«MAContinuumTransfer».«transfer».{v8_closure_6449d5bf61f41a94_u0})
theorem _root_.«JointFoundations».«FND02».«MAContinuum».«localTests» : _root_.«Specs».«JointFoundations».«FND02».«MAContinuum».«local_type».{v8_closure_6449d5bf61f41a94_u0} :=
  @_root_.«JointFoundations».«FND02».«MAContinuum».«localTests_conditional».{v8_closure_6449d5bf61f41a94_u0}
