import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Cohen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_04
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02.Cohen
open Core Core.Omega Core.Names Core.Forcing FormulaTruth Preservation ExternalGround
open Specs.JointFoundations.FND02.Cohen
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realGraph realEval seqIff voidEq nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private CoverProof.omegaReal CoverProof.initialOmega CoverProof.initReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private Delta.injF Delta.ri from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D01_01
open private CccProof.ordAbs from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_04
open private graphIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "Vof" W:max => inner Vmem W
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
local notation "sat" => @Formula.Realize L _ (interpret E) _
set_option maxHeartbeats 1000000

private theorem secondReal (x : α) (s : α → A) :
    sat (omegaTwo x) s ↔ second E (s x) := (successorRealize E s x x).2.2

private theorem firstReal (x : α) (s : α → A) :
    sat (omegaOne x) s ↔ ∃ o, leastInductive E o ∧ isSuccessorCardinal E o (s x) :=
  (successorRealize E s x x).2.1

private theorem cardReal (x y : α) (s : α → A) :
    sat (cardinalOf x y) s ↔ isCardOf E (s x) (s y) := (sizeRealize E s x y).2.1

private def bitSet (E : A → A → Prop) (b : A) :=
  ∃ i, (∃ z, voidSet E z ∧ nextSet E z i) ∧ nextSet E i b

omit [Nonempty A] in
private theorem twoReal (x : α) (s : α → A) :
    sat (numeral 2 x) s ↔ bitSet E (s x) := by
  let _ := interpret E
  simp only [Core.numeral,bitSet,Core.empty,Core.successor,existClause,univClause,
    Formula.realize_inf,Formula.realize_not,Formula.realize_iff,Formula.realize_sup,
    memReal,eqReal,Option.elim,voidSet,nextSet]

private theorem functionsReal (H : modelsZF E) (x y d : α) (s : α → A) :
    sat (functionSet x y d) s ↔ isMaps E (s x) (s y) (s d) := by
  let _ := interpret E
  simp only [Core.functionSet,Core.ball,Core.bex,univClause,existClause,
    Formula.realize_iff,Formula.realize_imp,Formula.realize_inf,memReal,realGraph,
    realEval,Option.elim,isMaps]
  apply forall_congr'
  intro f
  apply iff_congr Iff.rfl
  rw [← seqIff H]
  constructor
  · rintro ⟨g,k⟩
    refine ⟨g,fun i a v => ?_⟩
    have hi := (g.1.1 i).mpr ⟨a,v⟩
    obtain ⟨b,hb,u⟩ := k i hi
    exact (g.1.2 i hi).unique u v ▸ hb
  · rintro ⟨g,k⟩
    refine ⟨g,fun i hi => ?_⟩
    obtain ⟨a,v⟩ := (g.1.1 i).mp hi
    exact ⟨a,k i a v,v⟩

private theorem omegaEq (H : modelsZF E) {a b : A}
    (h : leastInductive E a) (k : leastInductive E b) : a = b :=
  extSet H fun x => ⟨h.2 b k.1 x,k.2 a h.1 x⟩

private theorem noCH (H : modelsZF E) {θ o b D : A}
    (h : second E θ) (ho : leastInductive E o) (hb : bitSet E b)
    (hd : isMaps E o b D) (j : injectsInto E θ D) : ¬ satisfies E CH default := by
  let _ := interpret E
  intro ch
  simp only [Core.satisfies,Core.CH,Core.twoPower,Core.cardinalPow,existClause,Formula.realize_inf,
    CoverProof.omegaReal,firstReal,twoReal,CoverProof.initReal,functionsReal H,cardReal,Option.elim] at ch
  obtain ⟨l,⟨m,hm,ml⟩,lt⟩ := h
  obtain ⟨r,hr,a,⟨n,hn,na⟩,c,hc,⟨_,_⟩,d,hd',k⟩ := ch
  obtain rfl := omegaEq H ho hr
  obtain rfl := omegaEq H hm hn
  obtain rfl := successorUnique H ml na
  obtain ⟨i,⟨z,hz,zi⟩,ib⟩ := hb
  obtain ⟨i',⟨z',hz',zi'⟩,ic⟩ := hc
  obtain rfl := voidEq H hz hz'
  obtain rfl := nextEq H zi zi'
  obtain rfl := nextEq H ib ic
  obtain rfl := (existsMaps E H _ _).unique hd hd'
  exact (successorBounds E H _ _ lt).1 (injectionTrans H j (sizeInjections H k.2.1).1)

-- These fixed consequences suffice in both the ground and the extension.
private def arithmetic (E : A → A → Prop) :=
  (∃ θ, second E θ) ∧ (∃ o, leastInductive E o ∧ isInitial E o) ∧
  (∀ o b, ∃ D, isMaps E o b D) ∧
  ((∃ θ o b D, second E θ ∧ leastInductive E o ∧ bitSet E b ∧
    isMaps E o b D ∧ injectsInto E θ D) → ¬ satisfies E CH default)

private def arithmeticF : L.Sentence :=
  exist (omegaTwo v0) ⊓ (exist (omegaSet v0 ⊓ initialOrdinal v0) ⊓
  (univ (univ (exist (MapsF v2 v1 v0))) ⊓
  ((exist (exist (exist (exist (omegaTwo v3 ⊓ (omegaSet v2 ⊓ (numeral 2 v1 ⊓
    (MapsF v2 v1 v0 ⊓ Delta.injF v3 v0)))))))).imp CH.not)))

private theorem arithmeticReal : satisfies E arithmeticF default ↔ arithmetic E := by
  let _ := interpret E
  simp only [arithmeticF,arithmetic,Core.satisfies,Formula.realize_inf,Formula.realize_imp,
    Formula.realize_not,existClause,univClause,secondReal,CoverProof.omegaReal,
    CoverProof.initReal,twoReal,rMaps,Delta.ri,Option.elim]

private theorem supportedArithmetic :
    Supported.{u} fun W _ => arithmetic (Vof W) := by
  apply weaken (sentence arithmeticF ?_)
  · exact fun _ _ _ h => arithmeticReal.mp h
  intro A _ E H
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  have i := CoverProof.initialOmega H ho
  obtain ⟨a,ha,_⟩ := hartogsSuccessor E H o i
  obtain ⟨θ,ht,_⟩ := hartogsSuccessor E H a ha.2.1
  apply arithmeticReal.mpr
  refine ⟨⟨θ,a,⟨o,ho,ha⟩,ht⟩,⟨o,ho,i⟩,fun r b => (existsMaps E H r b).exists,?_⟩
  rintro ⟨t,r,b,D,h,k,l,m,j⟩
  exact noCH H h k l m j

section Transfer
variable {M W : ZFSet.{u}}

private def up (inc : M ⊆ W) (x : ↥M) : ↥W := ⟨x.val,inc x.property⟩

private theorem voidAbs (tr : Core.transSet Vmem M) (x : ↥M) :
    voidSet (Vof M) x ↔ voidSet Vmem x.val :=
  ⟨fun h y hy => h ⟨y,tr _ x.property _ hy⟩ hy,fun h y => h y.val⟩

private theorem nextAbs (tr : Core.transSet Vmem M) (x y : ↥M) :
    nextSet (Vof M) x y ↔ nextSet Vmem x.val y.val := by
  constructor
  · intro h t
    constructor
    · intro ht
      exact ((h ⟨t,tr _ y.property _ ht⟩).mp ht).imp id (congrArg Subtype.val)
    rintro (ht|rfl)
    · exact (h ⟨t,tr _ x.property _ ht⟩).mpr (.inl ht)
    exact (h x).mpr (.inr rfl)
  intro h t
  exact (h t.val).trans (or_congr Iff.rfl Subtype.val_inj)

private theorem indAbs (tr : Core.transSet Vmem M) (x : ↥M) :
    Omega.inductiveSet (Vof M) x ↔ Omega.inductiveSet Vmem x.val := by
  constructor
  · rintro ⟨⟨z,hz,v⟩,k⟩
    refine ⟨⟨z.val,hz,(voidAbs tr z).mp v⟩,?_⟩
    intro t ht
    let a : ↥M := ⟨t,tr _ x.property _ ht⟩
    obtain ⟨b,hb,s⟩ := k a ht
    exact ⟨b.val,hb,(nextAbs tr a b).mp s⟩
  rintro ⟨⟨z,hz,v⟩,k⟩
  let c : ↥M := ⟨z,tr _ x.property _ hz⟩
  refine ⟨⟨c,hz,(voidAbs tr c).mpr v⟩,?_⟩
  intro a ha
  obtain ⟨b,hb,s⟩ := k a.val ha
  let d : ↥M := ⟨b,tr _ x.property _ hb⟩
  exact ⟨d,hb,(nextAbs tr a d).mpr s⟩

private theorem liftOmega (tr : Core.transSet Vmem M) (tw : Core.transSet Vmem W)
    (inc : M ⊆ W) (ord : ∀ y, isOrdSet Vmem y → (y ∈ W ↔ y ∈ M))
    {o : ↥M} (ho : leastInductive (Vof M) o)
    (hw : ∃ w, leastInductive (Vof W) w ∧ isInitial (Vof W) w) :
    leastInductive (Vof W) (up inc o) := by
  obtain ⟨w,h,i⟩ := hw
  let a : ↥M := ⟨w.val,(ord _ ((CccProof.ordAbs tw w).mp i.1)).mp w.property⟩
  have ha := (indAbs tr a).mpr ((indAbs tw w).mp h.1)
  refine ⟨(indAbs tw _).mpr ((indAbs tr o).mp ho.1),?_⟩
  intro d hd x hx
  exact h.2 d hd x (ho.2 a ha ⟨x.val,tr _ o.property _ hx⟩ hx)

private theorem liftSucc (tr : Core.transSet Vmem M) (inc : M ⊆ W)
    (agree : ∀ x : ↥M, isInitial (Vof M) x ↔ isInitial (Vof W) (up inc x))
    {x y : ↥M} (h : isSuccessorCardinal (Vof M) x y) :
    isSuccessorCardinal (Vof W) (up inc x) (up inc y) := by
  refine ⟨(agree x).mp h.1,(agree y).mp h.2.1,h.2.2.1,?_⟩
  rintro t ht ⟨i,k⟩
  let a : ↥M := ⟨t.val,tr _ y.property _ ht⟩
  exact h.2.2.2 a ht ⟨(agree a).mpr i,k⟩

end Transfer

private theorem columnInjection {W : ZFSet.{u}} (tw : Core.transSet Vmem W)
    (θ o b D f : ↥W) (hd : isMaps (Vof W) o b D)
    (hf : graphOn Vmem f.val θ.val)
    (hj : ∀ i j a, graphValue Vmem f.val i a → graphValue Vmem f.val j a → i = j)
    (hv : ∀ i a, graphValue Vmem f.val i a → finiteSeq Vmem b.val o.val a) :
    injectsInto (Vof W) θ D := by
  refine ⟨f,(groundFunction W tw f θ).mpr hf,?_,?_⟩
  · intro i a v
    have k := (seqAbs tw b o a).mpr (hv _ _ ((graphIff tw f i a).mp v))
    apply (hd a).mpr
    refine ⟨k.1,?_⟩
    intro t ht
    obtain ⟨x,hx,y,p⟩ := k.1.2 t ht
    exact ⟨x,hx,y,k.2 x y ⟨t,ht,p⟩,p⟩
  intro i j a v w
  exact Subtype.ext (hj _ _ _ ((graphIff tw f i a).mp v) ((graphIff tw f j a).mp w))

theorem failureCH : failure_type.{u} := by
  classical
  obtain ⟨_,N,_,_,S,ln,sz,_,coh⟩ := extension.{u}
  obtain ⟨_,_,D,ld,_,_,_,pres,_⟩ := cccPreservation.{u}
  have ag : Supported.{u} (Specs.JointFoundations.FND02.Ccc.agreement D) := by
    apply weaken pres
    exact fun _ _ _ h => h.2.2.2.2
  obtain ⟨T,tz,arith⟩ := FormulaTruth.join ag
    (FormulaTruth.join supportedArithmetic (liftSupport ln supportedArithmetic))
  refine ⟨N,insert choiceAx (S ∪ T),ln,?_,?_⟩
  · intro σ h
    rcases Finset.mem_insert.mp h with e|h
    · exact .inl e
    exact (Finset.mem_union.mp h).elim (fun s => sz s) (fun t => .inr (tz t))
  intro M _ tr hs
  have ac := hs choiceAx (Finset.mem_insert_self _ _)
  obtain ⟨g,ex,_,_,cols⟩ := coh M tr
    (fun σ h => hs σ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
  obtain ⟨agree,am,aw⟩ := arith M tr
    (fun σ h => hs σ (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
  refine ⟨am.1,g,?_⟩
  intro θ o z b X B P R ht d
  obtain ⟨pos,_,actual⟩ := cols θ o z b X B P R d
  obtain ⟨po,cc,_⟩ := g.2 θ o z b X B P R d
  refine ⟨pos,?_⟩
  intro G gen
  obtain ⟨W,hw,tw,inc,gw,ord⟩ := ex _ _ _ G P.property R.property pos gen.1
  let _ : Nonempty ↥W := ⟨⟨G,gw⟩⟩
  have ar := aw P R z.val G pos gen W hw
  have same (x : ↥M) : isInitial (Vof M) x ↔ isInitial (Vof W) (up inc x) :=
    (agree ac P R z po cc G gen W (changeExt ln ld hw) x x (up inc x) (up inc x) rfl rfl).1
  obtain ⟨a,⟨m,hm,ma⟩,at'⟩ := ht
  have t : second (Vof W) (up inc θ) :=
    ⟨up inc a,⟨up inc m,liftOmega tr tw inc ord hm ar.2.1,liftSucc tr inc same ma⟩,
      liftSucc tr inc same at'⟩
  have w := liftOmega tr tw inc ord d.1 ar.2.1
  obtain ⟨i,zi,ib⟩ := d.2.2.1
  have v := (voidAbs tw (up inc z)).mpr ((voidAbs tr z).mp d.2.1)
  have n := (nextAbs tw (up inc z) (up inc i)).mpr ((nextAbs tr z i).mp zi)
  have l := (nextAbs tw (up inc i) (up inc b)).mpr ((nextAbs tr i b).mp ib)
  obtain ⟨U,hu,_,f,_,fw,_,_,hf,hj,hv⟩ := actual G gen
  have eq : U = W := ZFSet.ext fun y => (hu y).trans (hw y).symm
  obtain ⟨Y,hy⟩ := ar.2.2.1 (up inc o) (up inc b)
  have j := columnInjection tw (up inc θ) (up inc o) (up inc b) Y
    ⟨f,eq ▸ fw⟩ hy hf hj (fun x y k => (hv x y k).1)
  exact ⟨W,hw,tw,inc,⟨t,w,⟨up inc z,up inc i,v,n,l⟩,Y,hy,j⟩,
    ar.2.2.2 ⟨_,_,_,Y,t,w,⟨up inc i,⟨up inc z,v,n⟩,l⟩,hy,j⟩⟩

end JointFoundations.FND02.Cohen
