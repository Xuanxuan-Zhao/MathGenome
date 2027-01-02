import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Absorption
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SmallForcing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InnerDC
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SolovayDecisions
open FirstOrder FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open PC2D1.FND06.GroundCodes
open private allMaps initialTwo realMaps realTwo realInitial from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private MahloProof.siReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_01
open private powerBound byInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private smallOrdinal tables from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SmallForcing
open private setExtension from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Forcing
open private omegaEq initialSub from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
open private NameProof.useOne NameProof.oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private closedApp closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

universe u
namespace PC2D1.FND06.D01_11
set_option maxHeartbeats 800000
variable {M : Set ZFSet.{u}} [Nonempty M] {κ δ G : ZFSet.{u}}
open SmallForcing

private theorem inaccessibleReal {A : Type (u+1)} [Nonempty A] {E : A → A → Prop}
    (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default) {k : A}
    (hk : Inaccessible E k) :
    Core.satisfies E (Core.stronglyInaccessible ()) (fun _ => k) := by
  let _ := Core.interpret E
  apply (MahloProof.siReal () (fun _ => k)).mpr
  refine ⟨hk.1,hk.1.1,?_⟩
  intro i hi ii
  obtain ⟨w,ow,wk⟩ := hk.1.2.2
  obtain ⟨z,zw,hz⟩ := ow.1.1
  obtain ⟨o,wo,ho⟩ := ow.1.2 z zw
  obtain ⟨t,wt,ht⟩ := ow.1.2 o wo
  have two : twoSet E z o t := by
    intro x
    rw [ht,ho,or_iff_right (hz x)]
  have tk := hk.1.1.1.1 w wk t wt
  have it := initialTwo H (ordMember hk.1.1.1 tk) hz ho two
  obtain ⟨S,hs⟩ := allMaps H i t
  obtain ⟨d,s,hd,ps,m,cm,hm⟩ := tables H ac hk (smallOrdinal H ac hk hi) (smallOrdinal H ac hk tk)
  have sub : setIncl E S s := by
    intro f hf
    obtain ⟨g,h⟩ := (hs f).mp hf
    apply (ps f).mpr
    intro p hp
    obtain ⟨x,hx,y,q⟩ := g.2 p hp
    obtain ⟨b,hb,r⟩ := h x hx
    obtain rfl := (g.1.2 x hx).unique (show graphValue E f x y from ⟨p,hp,q⟩) r
    exact (hd p).mpr ⟨x,hx,_,hb,q⟩
  obtain ⟨l,cl,hl⟩ := byInj H ac hk.1.1.1 hm
    (injectionTrans H (inclusionInjection H sub) (sizeInjections H cm.2.1).1)
  refine ⟨l,hl,?_⟩
  simp only [MahloProof.powSize,Core.satisfies,Core.twoPower,Core.cardinalPow,existClause,
    Formula.realize_inf,realTwo,realInitial,realMaps,realCard,Option.elim]
  exact ⟨t,⟨o,⟨z,hz,ho⟩,ht⟩,⟨it,ii⟩,S,hs,cl⟩


private theorem groundExtension {P R t : ZFSet.{u}} (p : forcing M P R t)
    (g : generic M P R G) : ground (extension M P G) := by
  obtain ⟨m,i,_,_⟩ := Forcing.preservation M P R t G p g
  rcases p.1 with ⟨B,rfl,h⟩|⟨c,rfl,h⟩
  · obtain ⟨N,e,k,_⟩ := setExtension B P R t G h p.2.1 p.2.2.1 p.2.2.2 g
    exact .inl ⟨N,Set.ext fun y => (e y).symm,k⟩
  let j : Option (Fin c.arity) → Option (Option (Fin (c.arity+2))) :=
    Option.map (fun a => some (Fin.succ (Fin.succ a)))
  let d : ClassCode ZFSet.{u} := ⟨c.arity+2,
    Core.exist (Formula.relabel j c.predicate ⊓
      (closedApp codes.{u}.nameF (some (some 0)) none ⊓
       NameProof.useOne codes.{u}.valF (some (some (Fin.succ 0))) none (some none))),
    Fin.cons P (Fin.cons G c.params)⟩
  have e : extension (Core.classSet Vmem c) P G = Core.classSet Vmem d := by
    ext y
    let _ := Core.interpret Vmem.{u}
    change (∃ x ∈ Core.classSet Vmem c, name P x ∧ valuation G x y) ↔
      Core.satisfies Vmem d.predicate (fun i => i.elim y d.params)
    simp only [d,Core.satisfies,existClause,Formula.realize_inf,Formula.realize_relabel,
      closedReal,NameProof.oneReal,Option.elim,Fin.cons_zero,Fin.cons_succ]
    apply exists_congr
    intro x
    refine and_congr ?_ (and_congr (API.nameLaws.1 P x).symm Iff.rfl)
    change Core.satisfies Vmem c.predicate _ ↔ Core.satisfies Vmem c.predicate _
    apply iff_of_eq
    apply congrArg (Core.satisfies Vmem c.predicate)
    funext a
    cases a <;> simp [j]
  refine .inr ⟨d,e,(definableInnerModel_iff Vmem Core.ZFC d).mpr ?_⟩
  rw [← e]
  exact ⟨m.2.1,fun a ha => i (h.2.1 a ha),m.2.2⟩

private theorem cutContext (c : context M κ) (hd : δ ∈ κ)
    (g : generic M (initial κ δ) (order (initial κ δ)) G) :
    context (extension M (initial κ δ) G) κ := by
  let k : M := ⟨κ,c.2.choose⟩
  obtain ⟨D⟩ := ChainCondition.getData (k := k) c
  have p := (Absorption.cutOrders c hd).1
  have s := (ChainCondition.API.bounded M κ (below κ δ) δ c
    (fun _ h => (ZFSet.mem_inter.mp h).1) hd
    (fun _ h => (ZFSet.mem_inter.mp h).2)).2 p.2.1
  have hk : Inaccessible (rel M) k := by
    refine ⟨⟨D.init,D.reg,D.o,D.ho,D.ok⟩,?_⟩
    intro a ha b hb
    exact powerBound D.zf D.ac (v := fun _ => k) (i := ()) D.lim (D.belowSmall ha) hb
  let P : M := ⟨_,p.2.1⟩
  let R : M := ⟨_,p.2.2.1⟩
  let t : M := ⟨top,D.down (a := P) p.2.2.2.2.1⟩
  obtain ⟨i,h,_⟩ := SmallForcing.preservation M P R t k G p g hk s.choose_spec
  let V := extension M (initial κ δ) G
  let _ : Nonempty V := ⟨Set.inclusion i k⟩
  have z : SetTheory.models (rel V) Core.ZFC := (Forcing.preservation M _ _ _ _ p g).1.2.2
  exact ⟨groundExtension p g,i k.property,inaccessibleReal
    (fun σ hs => z σ (Set.mem_insert_of_mem _ hs)) (z _ (Set.mem_insert _ _)) h⟩

open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private voidEq nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

private theorem twoExists {A : Type u} {E : A → A → Prop} {o : A}
    (h : leastInductive E o) : ∃ a, Two E a := by
  obtain ⟨z,hz,v⟩ := h.1.1
  obtain ⟨b,hb,s⟩ := h.1.2 z hz
  obtain ⟨a,_,t⟩ := h.1.2 b hb
  exact ⟨a,z,v,b,s,t⟩

private theorem twoEq {A : Type u} [Nonempty A] {E : A → A → Prop} (H : modelsZF E)
    {a b : A} (ha : Two E a) (hb : Two E b) : a = b := by
  obtain ⟨z,v,i,s,t⟩ := ha
  obtain ⟨y,w,j,u,r⟩ := hb
  obtain rfl := voidEq H v w
  obtain rfl := nextEq H s u
  exact nextEq H t r

private theorem tailRegular (dec : SolovayDecisions.Expected.decisions.{u})
    (c : context M κ) (hd : δ ∈ κ)
    (g : generic M (tail κ δ) (order (tail κ δ)) G) :
    let V := extension M (tail κ δ) G
    ∀ [Nonempty V], modelsZF (rel V) → ∀ o a : V, leastInductive (rel V) o → Two (rel V) a →
    ∀ n (φ : Form (Option (Fin n))) (v : Fin n → V), (∀ j, (v j).val ∈ M) →
      Regular (rel V) o a (fun x => Core.satisfies (rel V) φ (fun j => j.elim x v)) := by
  intro V _ H o a ho ha n φ v hv
  obtain ⟨i,h⟩ := dec M κ δ G c hd g
  let k : M := ⟨κ,c.2.choose⟩
  obtain ⟨D⟩ := ChainCondition.getData (k := k) c
  obtain ⟨b,hb⟩ := twoExists D.ho
  have down {x : M} {y : V} (hy : rel V y (Set.inclusion i x)) :
      ∃ z : M, y = Set.inclusion i z := ⟨⟨y.val,D.down (a := x) hy⟩,rfl⟩
  have step {x y : M} (s : nextSet (rel M) x y) :
      nextSet (rel V) (Set.inclusion i x) (Set.inclusion i y) := by
    intro z
    constructor
    · intro hz
      obtain ⟨t,rfl⟩ := down hz
      exact ((s t).mp hz).imp id (congrArg (Set.inclusion i))
    rintro (hz|rfl)
    · obtain ⟨t,rfl⟩ := down hz
      exact (s t).mpr (.inl hz)
    exact (s x).mpr (.inr rfl)
  have void {z : M} (e : voidSet (rel M) z) : voidSet (rel V) (Set.inclusion i z) := by
    intro t ht
    obtain ⟨u,rfl⟩ := down ht
    exact e u ht
  have ea : a = Set.inclusion i b := by
    apply twoEq H ha
    obtain ⟨z,e,u,s,t⟩ := hb
    exact ⟨_,void e,_,step s,step t⟩
  have eo : o = Set.inclusion i D.o := by
    have ind : inductiveSet (rel V) (Set.inclusion i D.o) := by
      obtain ⟨z,hz,e⟩ := D.ho.1.1
      refine ⟨⟨Set.inclusion i z,hz,void e⟩,?_⟩
      intro y hy
      obtain ⟨x,rfl⟩ := down hy
      obtain ⟨t,ht,s⟩ := D.ho.1.2 x hy
      exact ⟨Set.inclusion i t,ht,step s⟩
    apply extSet H
    intro x
    refine ⟨ho.2 _ ind x,?_⟩
    intro hx
    obtain ⟨t,rfl⟩ := down hx
    have aux : ∀ n : M, rel M n D.o → rel V (Set.inclusion i n) o := by
      intro n
      induction n using WellFounded.induction (InvImage.wf (fun y : M => y.val) ZFSet.mem_wf) with
      | h n ih =>
        intro hn
        rcases ((omegaOrder _ D.zf D.o D.ho).2 n hn).2.2.1 with e|⟨u,hu,s⟩
        · obtain ⟨z,hz,vz⟩ := ho.1.1
          exact (voidEq H vz (void e)) ▸ hz
        obtain ⟨z,hz,vz⟩ := ho.1.2 _ (ih u ((s u).mpr (.inr rfl)) hu)
        exact (nextEq H vz (step s)) ▸ hz
    exact aux t hx
  rw [ea,eo]
  intro I
  obtain ⟨q,_,valid,f,cov,agr⟩ := h D.o b D.ho hb n φ (fun j => ⟨_,hv j⟩) I
  refine ⟨_,valid,f,cov,?_⟩
  intro x hx out
  exact (agr x hx).2 (Classical.byContradiction fun bad => out ((agr x hx).1 bad))

private theorem cutReal (c : context M κ)
    (g : generic M (full κ) (order (full κ)) G) {x : ZFSet.{u}}
    (hx : x ∈ extension M (full κ) G) (r : x ⊆ ZFSet.omega) :
    ∃ δ ∈ κ, ∃ U K, context U κ ∧ M ⊆ U ∧ x ∈ U ∧
      generic U (tail κ δ) (order (tail κ δ)) K ∧
      extension M (full κ) G = extension U (tail κ δ) K := by
  obtain ⟨δ,d,J,j,e,hx⟩ := Collapse.boundedReals M κ G c g x hx r
  obtain ⟨H,K,h,k,f,b⟩ := Collapse.factorization M κ G δ c d g
  have tk : top ∈ K := by
    obtain ⟨p,hp⟩ := k.1.2.1
    have t := (CollapseOrder.API.productOrder (above κ δ)).2
    exact k.1.2.2.1 p hp top t.1 (t.2 p (k.1.1 p hp))
  have same : J = H := by
    apply ZFSet.ext
    intro p
    by_cases hp : p ∈ initial κ δ
    · obtain ⟨t,l,q⟩ := initialSub hp
      rw [e p hp,f p t,l,q,and_iff_left tk]
    exact iff_of_false (fun u => hp (j.1.1 p u)) (fun u => hp (h.1.1 p u))
  subst J
  exact ⟨δ,d,_,K,cutContext c d h,
    (Forcing.preservation M _ _ _ _ (Absorption.cutOrders c d).1 h).2.1,hx,k,b⟩

omit [Nonempty M] in
private theorem fullModel (c : context M κ)
    (g : generic M (full κ) (order (full κ)) G) :
    SetTheory.transitiveModel Vmem (extension M (full κ) G) Core.ZFC ∧
    ∀ y, isOrdSet Vmem y → y ∈ extension M (full κ) G → y ∈ M := by
  obtain ⟨hi,p⟩ := Collapse.orders M κ c
  obtain ⟨m,_,_,ord⟩ := Forcing.preservation M _ _ _ _ (p _ hi fun _ h => h) g
  exact ⟨m,fun y hy => (ord y hy).mp⟩

private theorem applyCut (dec : SolovayDecisions.Expected.decisions.{u})
    (c : context M κ) (g : generic M (full κ) (order (full κ)) G) :
    let V := extension M (full κ) G
    ∀ [Nonempty V], ∀ o a : V, leastInductive (rel V) o → Two (rel V) a →
    ∀ r : V, r.val ⊆ ZFSet.omega →
    ∃ U : Set ZFSet.{u}, M ⊆ U ∧ r.val ∈ U ∧ context U κ ∧
    ∀ n (φ : Form (Option (Fin n))) (v : Fin n → V), (∀ j, (v j).val ∈ U) →
      Regular (rel V) o a (fun x => Core.satisfies (rel V) φ (fun j => j.elim x v)) := by
  obtain ⟨m,_⟩ := fullModel c g
  dsimp only
  generalize hV : extension M (full κ) G = V at *
  intro _ o a ho ha r hr
  have mem : r.val ∈ extension M (full κ) G := Set.mem_of_subset_of_mem (le_of_eq hV.symm) r.property
  obtain ⟨δ,d,U,K,cu,i,hu,k,b⟩ := cutReal c g mem hr
  refine ⟨U,i,hu,cu,?_⟩
  rw [hV] at b
  clear hV
  subst V
  let _ : Nonempty U := ⟨⟨_,hu⟩⟩
  exact tailRegular dec cu d k (fun σ h => m.2.2 σ (Set.mem_insert_of_mem _ h)) o a ho ha

theorem regularity_conditional (dec : SolovayDecisions.Expected.decisions.{u}) :
    Expected.regularity.{u} := by
  intro M κ G c g
  let _ : Nonempty M := ⟨⟨κ,c.2.choose⟩⟩
  let V := extension M (full κ) G
  obtain ⟨m,ord⟩ := fullModel c g
  let _ : Nonempty V := m.1.to_subtype
  have z : modelsZF (rel V) := fun σ h => m.2.2 σ (Set.mem_insert_of_mem _ h)
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists _ z
  obtain ⟨a,ha⟩ := twoExists ho
  refine ⟨o,a,ho,ha,?_⟩
  intro r hr n φ v hv
  obtain ⟨U,i,h,_,f⟩ := applyCut dec c g o a ho ha r hr
  apply f n φ v
  intro j
  rcases hv j with hj|hj
  · exact i (ord _ hj (v j).property)
  rw [hj]
  exact h

open Core.Absolute Core.Truth Codes Codes.Grid
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private ExtensionProof.ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))
local notation "s4" x:max => some (some (some (some x)))
local notation "s5" x:max => some (some (some (some (some x))))

section Trace
variable {A : Type u} [Nonempty A] {E : A → A → Prop} {S : Set A} [Nonempty S]
  (H : modelsZF E) (d : Down E S) (Z : modelsZF (sub E S))
  {w : S} (hw : leastInductive (sub E S) w)
  (re : ∀ r, setIncl E r w.val → r ∈ S)
local notation "F" => sub E S

private def Trace (E : A → A → Prop) (w b : S) :=
  ∀ R : A, ∃ r : S, ∀ i : S, sub E S i w → ∀ y : S, sub E S y b →
    (graphValue (sub E S) r i y ↔ graphValue E R i.val y.val)

include H d Z hw re in
private theorem squareTrace : Trace E w w := by
  obtain ⟨B⟩ := baseExists Z hw
  obtain ⟨U⟩ := enumerate B
  intro R
  obtain ⟨t,ht⟩ := cut H w.val (fun i => ∃ p, graphValue E U.f.val i p ∧ E p R)
    (Core.exist (Core.eval (s2 0) v1 v0 ⊓ Core.mem v0 (s2 1))) ![U.f.val,R] (by
      intro i
      simp only [sat_ex,sat_inf,sat_eval,memClause,Option.elim]
      rfl)
  let T : S := ⟨t,re t (fun i hi => ((ht i).mp hi).1)⟩
  obtain ⟨r,_,hr⟩ := relationOf Z w w
    (fun i j => ∃ n, F n T ∧ ∃ p, graphValue F U.f n p ∧ kuratowski F i j p)
    (Core.bex (s2 0) (Core.exist (Core.eval (s4 1) v1 v0 ⊓ Core.pair v3 v2 v0)))
    ![T,U.f] (by
      intro i j
      simp only [instanceRel,sat_bex,sat_ex,sat_inf,sat_eval,sat_pair,Option.elim]
      rfl)
  refine ⟨r,fun i hi j hj => ?_⟩
  rw [hr,and_iff_right hi,and_iff_right hj]
  constructor
  · rintro ⟨n,hn,p,v,q⟩
    obtain ⟨hn,b,hb,hbr⟩ := (ht n.val).mp hn
    have eq := ((graphIff d U.f w).mp U.hist.1).1.2 n.val hn
    exact ⟨_,eq.unique hb ((valueIff d U.f n p).mp v) ▸ hbr,pairUp d q⟩
  rintro ⟨p,hp,q⟩
  let x : Num F w := ⟨i,hi⟩
  let y : Num F w := ⟨j,hj⟩
  have v := U.val (U.back x y)
  rw [U.at_back] at v
  have e := (pairExists _ H _ _).unique q (pairUp d (B.kp_spec x y))
  exact ⟨_,(ht _).mpr ⟨(U.back x y).property,_,(valueIff d _ _ _).mp v,e ▸ hp⟩,
    _,v,B.kp_spec x y⟩

include H d Z hw re in
private theorem productTrace {b : S} (hb : isProduct F w w b) : Trace E w b := by
  obtain ⟨B⟩ := baseExists Z hw
  obtain ⟨U⟩ := enumerate B
  intro R
  obtain ⟨t,_,ht⟩ := relationOf H w.val w.val
    (fun i j => ∃ p, graphValue E U.f.val j p ∧ graphValue E R i p)
    (Core.exist (Core.eval (s3 0) v1 v0 ⊓ Core.eval (s3 1) v2 v0))
    ![U.f.val,R] (by
      intro i j
      simp only [instanceRel,sat_ex,sat_inf,sat_eval,Option.elim]
      rfl)
  obtain ⟨T,hT⟩ := squareTrace H d Z hw re t
  obtain ⟨r,_,hr⟩ := relationOf Z w b
    (fun i p => ∃ j, F j w ∧ graphValue F U.f j p ∧ graphValue F T i j)
    (Core.bex (s2 0) (Core.eval (s3 1) v0 v1 ⊓ Core.eval (s3 2) v2 v0))
    ![w,U.f,T] (by
      intro i p
      simp only [instanceRel,sat_bex,sat_inf,sat_eval,Option.elim]
      rfl)
  refine ⟨r,fun i hi p hp => ?_⟩
  rw [hr,and_iff_right hi,and_iff_right hp]
  constructor
  · rintro ⟨j,hj,v,g⟩
    obtain ⟨_,_,a,u,h⟩ := (ht _ _).mp ((hT i hi j hj).mp g)
    have e := (((graphIff d U.f w).mp U.hist.1).1.2 j.val hj).unique u ((valueIff d _ _ _).mp v)
    exact e ▸ h
  intro h
  obtain ⟨x,hx,y,hy,q⟩ := (hb p).mp hp
  let a : Num F w := ⟨x,hx⟩
  let z : Num F w := ⟨y,hy⟩
  let j := U.back a z
  have v : graphValue F U.f j.val p := by
    have v := U.val (U.back a z)
    rw [U.at_back] at v
    exact (pairExists _ Z _ _).unique (B.kp_spec a z) q ▸ v
  exact ⟨_,j.property,v,(hT i hi _ j.property).mpr ((ht _ _).mpr
    ⟨hi,j.property,_,(valueIff d _ _ _).mp v,h⟩)⟩

include H d Z hw in
private theorem upOmega : leastInductive E w.val :=
  omegaUp H d hw (fun n hn => ((omegaOrder _ Z w hw).2 n hn).2.2.1)

omit [Nonempty A] [Nonempty S] in
include d in
private theorem upTwo {a : S} (ha : Two F a) : Two E a.val := by
  obtain ⟨z,v,b,s,t⟩ := ha
  exact ⟨_,voidUp d v,_,nextUp d s,nextUp d t⟩

include H d Z hw re in
private theorem wordTrace (ac : Core.satisfies E Core.choiceAx default)
    {a : S} (ha : Two F a) {L : S} (hL : ∀ s, F s L ↔ Word F w a s) :
    Trace E w L := by
  have ho := upOmega H d Z hw
  have inc : setIncl E a.val w.val := by
    obtain ⟨z,v,b,s,t⟩ := upTwo d ha
    obtain ⟨u,hu,vu⟩ := ho.1.1
    have hz : E z w.val := voidEq H vu v ▸ hu
    obtain ⟨y,hy,sy⟩ := ho.1.2 z hz
    have hb : E b w.val := nextEq H sy s ▸ hy
    intro i hi
    rcases (t i).mp hi with h|rfl
    · exact ((s i).mp h).resolve_left (v i) ▸ hz
    exact hb
  obtain ⟨A',hA,⟨f,hf,into,inj⟩,_⟩ := (finitePowers E H ac _ _
    (omegaInitial H ac ho) ho (fun _ h => h) _ (inclusionInjection H inc)).2
  have mem (s : S) (hs : F s L) : E s.val A' :=
    (hA _).mpr ((wordIff d w a s).mp ((hL s).mp hs))
  obtain ⟨B,hB,_⟩ := existsProduct _ Z w w
  have bounded (s : S) (hs : F s L) : setIncl E s.val B.val := by
    obtain ⟨n,hn,g,v⟩ := (hL s).mp hs
    intro p hp
    let q : S := ⟨p,d _ _ hp s.property⟩
    obtain ⟨x,hx,y,k⟩ := g.2 q hp
    have hx' := (omegaOrder _ Z _ hw).1
    exact (hB q).mpr ⟨x,hx' n hn x hx,y,
      inc _ (v x y ⟨q,hp,k⟩),k⟩
  obtain ⟨m,_,hm⟩ := relationOf H w.val B.val
    (fun i p => ∃ s, graphValue E f s i ∧ E p s)
    (Core.exist (Core.eval (s3 0) v0 v2 ⊓ Core.mem v1 v0)) ![f] (by
      intro i p
      simp only [instanceRel,sat_ex,sat_inf,sat_eval,memClause,Option.elim]
      rfl)
  obtain ⟨u,hu⟩ := productTrace H d Z hw re hB m
  intro R
  obtain ⟨t,_,ht⟩ := relationOf H w.val w.val
    (fun n i => ∃ s, graphValue E f s i ∧ graphValue E R n s)
    (Core.exist (Core.eval (s3 0) v0 v1 ⊓ Core.eval (s3 1) v2 v0)) ![f,R] (by
      intro n i
      simp only [instanceRel,sat_ex,sat_inf,sat_eval,Option.elim]
      rfl)
  obtain ⟨v,hv⟩ := squareTrace H d Z hw re t
  let matchRow := fun (i s : S) => ∀ p, F p B → (graphValue F u i p ↔ F p s)
  obtain ⟨r,_,hr⟩ := relationOf Z w L
    (fun n s => ∃ i, F i w ∧ graphValue F v n i ∧ matchRow i s)
    (Core.bex (s2 0) (Core.eval (s3 1) v2 v0 ⊓
      Core.ball (s3 2) ((Core.eval (s4 3) v1 v0).iff (Core.mem v0 v2))))
    ![w,v,B,u] (by
      intro n s
      simp only [instanceRel,sat_bex,sat_inf,sat_eval,Core.ball,sat_all,sat_imp,sat_iff,
        memClause,Option.elim,matchRow]
      rfl)
  refine ⟨r,fun n hn s hs => ?_⟩
  rw [hr,and_iff_right hn,and_iff_right hs]
  have row (i : S) (hi : F i w) (b : A) (h : graphValue E f b i.val)
      (p : S) (hp : F p B) : graphValue F u i p ↔ E p.val b := by
    rw [hu i hi p hp,hm,and_iff_right hi,and_iff_right hp]
    exact ⟨fun ⟨y,g,k⟩ => inj y b _ g h ▸ k,fun k => ⟨b,h,k⟩⟩
  constructor
  · rintro ⟨i,hi,g,e⟩
    obtain ⟨_,_,b,h,k⟩ := (ht _ _).mp ((hv n hn i hi).mp g)
    have hb := (hA b).mp ((hf.1.1 b).mpr ⟨_,h⟩)
    let y : S := ⟨b,wordMem H d Z hw (a := a) hb⟩
    have hy := (hL y).mpr ((wordIff d w a y).mpr hb)
    have eq : b = s.val := by
      apply extSet H
      intro p
      by_cases hp : E p B.val
      · let q : S := ⟨p,d _ _ hp B.property⟩
        exact (row i hi b h q hp).symm.trans (e q hp)
      exact iff_of_false (mt (bounded y hy p) hp) (mt (bounded s hs p) hp)
    exact eq ▸ k
  intro k
  obtain ⟨i,g⟩ := (hf.1.1 _).mp (mem s hs)
  have hi := into _ _ g
  let j : S := ⟨i,d _ _ hi w.property⟩
  exact ⟨j,hi,(hv n hn j hi).mpr ((ht _ _).mpr ⟨hn,hi,_,g,k⟩),row j hi _ g⟩

open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

include H d Z hw re in
private theorem coverMem (ac : Core.satisfies E Core.choiceAx default)
    {a : S} (ha : Two F a) {I : Ideal} {f : A}
    (hf : GroundCodes.Cover E w.val a.val I f) : f ∈ S := by
  obtain ⟨L,hL,_⟩ := (finiteSequences _ Z w hw a).1
  obtain ⟨R,t⟩ := CoverBits.encode H (upOmega H d Z hw) hf.1
    (a := a.val) (fun n hn u v => (hf.2 n hn u v).1)
  obtain ⟨r,hr⟩ := wordTrace H d Z hw re ac ha hL R
  obtain ⟨g,u⟩ := CoverBits.decode Z hw a r
  have gg := (graphIff d g w).mp u.1
  have same (i : A) (hi : E i w.val) (x y : A) (hx : graphValue E f i x)
      (hy : graphValue E g.val i y) : x = y := by
    let n : S := ⟨i,d _ _ hi w.property⟩
    let Y : S := ⟨y,(valueMem d (f := g) hy).2⟩
    have v := (valueIff d g n Y).mpr hy
    apply extSet H
    intro s
    rw [t.2 i hi x hx]
    by_cases h : s ∈ S
    · let z : S := ⟨s,h⟩
      refine Iff.trans ?_ (u.2 n hi Y v z).symm
      rw [← wordIff d w a z]
      exact and_congr_right fun hz => (hr n hi z ((hL z).mpr hz)).symm
    exact iff_of_false (fun p => h (wordMem H d Z hw (a := a) p.1))
      (fun p => h (d _ _ p Y.property))
  suffices f = g.val by rw [this]; exact g.property
  apply graphExt H hf.1 gg
  intro i x
  constructor
  · intro v
    have hi := (hf.1.1.1 i).mpr ⟨x,v⟩
    obtain ⟨y,k⟩ := (gg.1.1 i).mp hi
    exact (same i hi x y v k).symm ▸ k
  intro v
  have hi := (gg.1.1 i).mpr ⟨x,v⟩
  obtain ⟨y,k⟩ := (hf.1.1.1 i).mp hi
  exact same i hi y x k v ▸ k

include H d Z hw re in
private theorem lowerCode {c : Code A} (hc : Valid E w.val c) :
    ∃ b : Code S, Valid F w b ∧ RealCode.Agree E w.val c (liftCode b) := by
  have nodes : c.nodes ∈ S := re _ hc.2.1
  have root := d _ _ hc.1 nodes
  obtain ⟨t,ht⟩ := cut H w.val (fun i => E i c.neg)
    (Core.mem none (some 0)) ![c.neg] (by
      intro i
      simp only [memClause,Option.elim]
      rfl)
  have neg := re t (fun x h => ((ht x).mp h).1)
  have trace (R : A) : ∃ r : S, ∀ i j, E i w.val → E j w.val →
      (graphValue E R i j ↔ graphValue E r.val i j) := by
    obtain ⟨r,h⟩ := squareTrace H d Z hw re R
    refine ⟨r,fun i j hi hj => ?_⟩
    let x : S := ⟨i,d _ _ hi w.property⟩
    let y : S := ⟨j,d _ _ hj w.property⟩
    exact (h x hi y hj).symm.trans (valueIff d r x y)
  obtain ⟨e,he⟩ := trace c.edges
  obtain ⟨i,hi⟩ := trace c.indices
  obtain ⟨j,hj⟩ := trace c.digits
  let b : Code S := ⟨⟨_,nodes⟩,e,⟨_,root⟩,⟨_,neg⟩,i,j⟩
  refine ⟨b,⟨hc.1,(inclIff d b.nodes w).mpr hc.2.1,?_⟩,
    rfl,rfl,fun x hx => ((ht x).trans (and_iff_right hx)).symm,he,hi,hj⟩
  intro B sub ne
  obtain ⟨x,hx⟩ := ne
  have inc := (inclIff d B b.nodes).mp sub
  obtain ⟨y,hy,m⟩ := hc.2.2 B.val inc ⟨x.val,hx⟩
  let z : S := ⟨y,d _ _ hy B.property⟩
  exact ⟨z,hy,fun q hq v => m _ hq ((he _ _ (hc.2.1 _ (inc _ hq))
    (hc.2.1 _ (inc _ hy))).mpr ((valueIff d e q z).mp v))⟩

open private stepFormula env stepReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes
open Core.Recursion

/- Only the ZF recursion theorem is needed on the inner side. -/
omit [Nonempty A] in
include Z in
private theorem innerAssignment {b : Code S} (h : Valid F w b) (x : S) :
    ∃ f, Assignment F w b x f := by
  have t : totalRule F stepFormula (env w b x) b.nodes b.edges := by
    intro i _ B _ g _
    simp only [stepReal,GroundCodes.Step]
    by_cases yes : Hit F w b x i g ↔ ¬ F i b.neg
    · simp [yes]
    · simp [yes]
  obtain ⟨f,hf,_⟩ := (closureAndSetRecursion _ Z).2 _ _ _ _ h.2.2 t
  refine ⟨f,hf.2.1,?_⟩
  intro i hi
  obtain ⟨a,p,g,q,y,v,r⟩ := hf.2.2 i hi
  exact ⟨a,p,g,q,y,v,(stepReal ..).mp r⟩

include H d Z hw re in
private theorem descend (K : SetTheory.models E Core.ZFC) {a : S} (ha : Two F a)
    {P : A → Prop} (reg : Regular E w.val a.val P) :
    Regular F w a (fun x => P x.val) := by
  intro I
  obtain ⟨c,hc,f,hf,test⟩ := reg I
  obtain ⟨b,hb,h⟩ := lowerCode H d Z hw re hc
  let g : S := ⟨_,coverMem H d Z hw re (K _ (Set.mem_insert _ _)) ha hf⟩
  refine ⟨b,hb,g,(coverIff H d Z hw ha I g).mpr hf,?_⟩
  intro x hx out
  refine (test _ ((finiteIff d a w x).mp hx)
    (mt (coveredIff d w I g x).mpr out)).trans ?_
  have up (t : S) (v : Assignment F w b x t) : Assignment E w.val c x.val t.val :=
    (checksIff H _ _ _ _).mpr ((h.checks hc _ _).mpr
      ((checksIff H _ _ _ _).mp (assignmentUp d v)))
  constructor
  · rintro ⟨t,v,r⟩
    obtain ⟨u,hu⟩ := innerAssignment Z hb x
    have eq := (GroundCodes.recursion E K _ (upOmega H d Z hw) c hc x.val).unique v (up u hu)
    rw [eq,h.root] at r
    exact ⟨u,hu,(valueIff d u b.root w).mpr r⟩
  rintro ⟨t,v,r⟩
  exact ⟨t.val,up t v,h.root.symm ▸ (valueIff d t b.root w).mp r⟩
end Trace

open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

private theorem realSubset {V : Set ZFSet.{u}} [Nonempty V] (d : Down Vmem V)
    (Z : modelsZF (rel V)) {w : V} (hw : leastInductive (rel V) w) {r : V}
    (hr : setIncl (rel V) r w) : r.val ⊆ ZFSet.omega := by
  have ho := omegaUp (E := Vmem) ambient d hw
    (fun n hn => ((omegaOrder _ Z w hw).2 n hn).2.2.1)
  have ind : inductiveSet Vmem.{u} ZFSet.omega := by
    refine ⟨⟨∅,ZFSet.omega_zero,fun x => ZFSet.notMem_empty x⟩,?_⟩
    intro x hx
    exact ⟨insert x x,ZFSet.omega_succ hx,fun y => ZFSet.mem_insert_iff.trans or_comm⟩
  exact fun x hx => ho.2 _ ind x (hr ⟨x,d _ _ hx r.property⟩ hx)

private theorem satRelabel {A : Type u} [Nonempty A] {E : A → A → Prop}
    {α β : Type} (v : β → A) (j : α → β) (p : Form α) :
    Core.satisfies E (Formula.relabel j p) v ↔ Core.satisfies E p (v ∘ j) := by
  let _ := Core.interpret E
  exact Formula.realize_relabel

private theorem innerOfRegular {V : Set ZFSet.{u}}
    (m : SetTheory.transitiveModel Vmem V Core.ZFC) (reg : Conclusions V) : Inner V := by
  obtain ⟨o,a,ho,ha,reg⟩ := reg
  let _ : Nonempty V := ⟨o⟩
  have K : SetTheory.models (rel V) Core.ZFC := m.2.2
  have H : modelsZF (rel V) := fun σ h => K σ (Set.mem_insert_of_mem _ h)
  obtain ⟨P,_,_,prog⟩ := Definability.available.{u+1}
  obtain ⟨D,C⟩ := (prog (rel V) H).2 o ho
  obtain ⟨_,U,model⟩ := InnerDC.model.{u+1}
  obtain ⟨G,h⟩ := model (rel V) K
  obtain ⟨inner,re⟩ := h D P C
  let S := Definability.W (rel V) D P U
  let _ : Nonempty S := ⟨⟨o,re o (fun _ h => h)⟩⟩
  have d : Down (rel V) S := inner.1
  have Z : modelsZF (sub (rel V) S) := fun σ hs => inner.2.2 σ (Set.mem_insert_of_mem _ hs)
  obtain ⟨w,⟨hw,_⟩,_⟩ := omegaExists _ Z
  obtain ⟨b,hb⟩ := twoExists hw
  have up := upOmega H d Z hw
  have ew : w.val = o := extSet H fun x => ⟨up.2 o ho.1 x,ho.2 _ up.1 x⟩
  have eb : b.val = a := twoEq H (upTwo d hb) ha
  refine ⟨o,ho,S,inner,re,w,b,ew,hw,hb,?_⟩
  intro A _
  obtain ⟨p,decode⟩ := RealDecoder.decode C G
  obtain ⟨s,t,r,hs,ht,hr,eq⟩ := decode A.val (InnerDC.memberOD C A.property)
  have rs := realSubset m.2.1 H ho hr
  have os := (ordIff (E := Vmem) ambient m.2.1 s).mp hs
  have ot := (ordIff (E := Vmem) ambient m.2.1 t).mp ht
  let j : Fin 4 → Option (Option (Fin 3)) := ![none,s2 0,s2 1,s2 2]
  let φ := Core.exist (Formula.relabel j p ⊓ Core.mem v1 v0)
  let v := ![s,t,r]
  have params : ∀ i, isOrdSet Vmem (v i).val ∨ v i = r := by
    intro i
    fin_cases i
    · exact .inl os
    · exact .inl ot
    · exact .inr rfl
  have q := reg r rs 3 φ v params
  have e : (fun x => Core.satisfies (rel V) φ (fun i => i.elim x v)) =
      (fun x => rel V x A.val) := by
    funext x
    apply propext
    simp only [φ,sat_ex,sat_inf,satRelabel,memClause,Option.elim]
    change (∃ y, Core.satisfies (rel V) p
      ((fun i => i.elim y (fun k => k.elim x v)) ∘ j) ∧ rel V x y) ↔ _
    have envEq (y : V) : ((fun i => i.elim y (fun k => k.elim x v)) ∘ j) = ![y,s,t,r] := by
      funext i
      fin_cases i <;> rfl
    simp only [envEq,eq,exists_eq_left]
  rw [e,← ew,← eb] at q
  have rw' : ∀ r, setIncl (rel V) r w.val → r ∈ S := by rw [ew]; exact re
  exact descend H d Z hw rw' K hb q

theorem inner_conditional (dec : SolovayDecisions.Expected.decisions.{u}) :
    Expected.inner.{u} := by
  intro M κ G c g
  exact innerOfRegular (fullModel c g).1 (regularity_conditional dec M κ G c g)

section Projective
variable {A : Type u} [Nonempty A] {E : A → A → Prop} {α : Type}
    {o : A} {D : Machine E o} {P : Truth.Programs} (C : Context D P)

private def testForm (R n k i j : α) : Form α :=
  Core.exist (Core.exist (Core.pair (s2 n) (s2 k) v1 ⊓
    (Core.pair (s2 i) (s2 j) v0 ⊓ Core.eval (s2 R) v1 v0)))

private theorem testSpec (v : α → A) (R n k i j : α) :
    Core.satisfies E (testForm R n k i j) v ↔ Test E (v R) (v n) (v k) (v i) (v j) := by
  simp only [testForm,Test,sat_ex,sat_inf,sat_pair,sat_eval,Option.elim]

private def columnForm (w R m : α) (k : ℕ) (x : α) : Form α :=
  Core.ball w ((Core.numeral k v0).imp
    (Core.ball (some w) (Core.ball (s2 w)
      ((testForm (s3 R) (s3 m) v2 v1 v0).imp (Core.eval (s3 x) v1 v0)))))

include C in
private theorem columnSpec (v : α → A) (w R m : α) (k : ℕ) (x : α) :
    Core.satisfies E (columnForm w R m k x) v ↔ Column E (v w) (v R) (v m) k (v x) := by
  simp only [columnForm,Column,Core.ball,sat_all,sat_imp,numSpec C,testSpec,
    sat_eval,memClause,Option.elim]

private def allFin : {n : ℕ} → (Fin n → Form α) → Form α
  | 0, _ => ⊤
  | _+1, f => f 0 ⊓ allFin (fun i => f i.succ)

private theorem allFinSpec (v : α → A) {n : ℕ} (f : Fin n → Form α) :
    Core.satisfies E (allFin f) v ↔ ∀ i, Core.satisfies E (f i) v := by
  induction n with
  | zero =>
    let _ := Core.interpret E
    simp [allFin,Core.satisfies]
  | succ n ih => rw [allFin,sat_inf,ih,Fin.forall_fin_succ]

private def compileScheme {n} (p : Scheme n) : {β : Type} → β → β → (Fin n → β) → Form β :=
  match p with
  | .matrix => fun w R x => (Core.bex w (allFin fun k =>
      columnForm (some w) (some R) none k.val (some (x k)))).not
  | .neg q => fun w R x => (compileScheme q w R x).not
  | .proj q => fun w R x => Core.exist (seqForm (some w) (some w) none ⊓
      compileScheme q (some w) (some R) (Fin.cons none (some ∘ x)))

include C in
private theorem schemeSpec {n} (p : Scheme n) (v : α → A) (w R : α) (x : Fin n → α) :
    Core.satisfies E (compileScheme p w R x) v ↔ Eval E (v w) (v R) p (v ∘ x) := by
  induction p generalizing α with
  | matrix =>
    simp only [compileScheme,Eval,sat_not,sat_bex,allFinSpec,columnSpec C,
      Function.comp_apply,Option.elim]
  | neg p ih => rw [compileScheme,sat_not,ih,Eval]
  | proj p ih =>
    rw [compileScheme,sat_ex,Eval]
    apply exists_congr
    intro y
    rw [sat_inf,seqSpec,ih]
    refine and_congr Iff.rfl ?_
    apply iff_of_eq
    apply congrArg (Eval E (v w) (v R) p)
    funext i
    cases i using Fin.cases <;> simp
end Projective

section Tables
variable {A : Type u} [Nonempty A] {E : A → A → Prop} {S : Set A} [Nonempty S]
  (H : modelsZF E) (d : Down E S) (Z : modelsZF (sub E S))
  {w : S} (hw : leastInductive (sub E S) w)
  (re : ∀ r, setIncl E r w.val → r ∈ S)
local notation "F" => sub E S

include H d Z hw re in
private theorem tableTrace (R : A) :
    ∃ r : S, ∀ n k i j, E n w.val → E k w.val → E i w.val → E j w.val →
      (Test E R n k i j ↔ Test E r.val n k i j) := by
  obtain ⟨B⟩ := baseExists Z hw
  obtain ⟨U⟩ := enumerate B
  obtain ⟨b,hb,_⟩ := existsProduct _ Z w w
  obtain ⟨t,_,ht⟩ := relationOf H w.val b.val
    (fun l q => ∃ p, graphValue E U.f.val l p ∧ graphValue E R p q)
    (Core.exist (Core.eval (s3 0) v2 v0 ⊓ Core.eval (s3 1) v0 v1))
    ![U.f.val,R] (by
      intro l q
      simp only [instanceRel,sat_ex,sat_inf,sat_eval,Option.elim]
      rfl)
  obtain ⟨T,hT⟩ := productTrace H d Z hw re hb t
  obtain ⟨r,_,hr⟩ := relationOf Z b b
    (fun p q => ∃ l, F l w ∧ graphValue F U.f l p ∧ graphValue F T l q)
    (Core.bex (s2 0) (Core.eval (s3 1) v0 v2 ⊓ Core.eval (s3 2) v0 v1))
    ![w,U.f,T] (by
      intro p q
      simp only [instanceRel,sat_bex,sat_inf,sat_eval,Option.elim]
      rfl)
  refine ⟨r,fun n k i j hn hk hi hj => ?_⟩
  let num (x : A) (h : E x w.val) : Num F w := ⟨⟨x,d _ _ h w.property⟩,h⟩
  let x := num n hn
  let y := num k hk
  let a := num i hi
  let c := num j hj
  let p := B.kp x y
  let q := B.kp a c
  have hp : F p b := (hb _).mpr ⟨_,x.property,_,y.property,B.kp_spec x y⟩
  have hq : F q b := (hb _).mpr ⟨_,a.property,_,c.property,B.kp_spec a c⟩
  have lhs : kuratowski E n k p.val := pairUp d (B.kp_spec x y)
  have rhs : kuratowski E i j q.val := pairUp d (B.kp_spec a c)
  have read (X : A) : Test E X n k i j ↔ graphValue E X p.val q.val := by
    constructor
    · rintro ⟨u,v,h,g,l⟩
      exact (pairExists _ H _ _).unique h lhs ▸ (pairExists _ H _ _).unique g rhs ▸ l
    exact fun h => ⟨_,_,lhs,rhs,h⟩
  rw [read,read,← valueIff d r p q,hr,and_iff_right hp,and_iff_right hq]
  constructor
  · intro h
    have v := U.val (U.back x y)
    rw [U.at_back] at v
    have l := (U.back x y).property
    exact ⟨_,l,v,(hT _ l q hq).mpr ((ht _ _).mpr
      ⟨l,hq,_,(valueIff d _ _ _).mp v,h⟩)⟩
  rintro ⟨l,hl,v,g⟩
  obtain ⟨_,_,a',u,h⟩ := (ht _ _).mp ((hT l hl q hq).mp g)
  have e := (((graphIff d U.f w).mp U.hist.1).1.2 l.val hl).unique u ((valueIff d _ _ _).mp v)
  exact e ▸ h

omit [Nonempty S] in
private theorem evalCongr {o R r : A}
    (h : ∀ n k i j, E n o → E k o → E i o → E j o →
      (Test E R n k i j ↔ Test E r n k i j)) {n} (p : Scheme n) (x : Fin n → A) :
    Eval E o R p x ↔ Eval E o r p x := by
  induction p with
  | matrix =>
    rw [Eval,Eval]
    refine not_congr (exists_congr fun m => and_congr_right fun hm => forall_congr' fun k =>
      forall_congr' fun l => forall_congr' fun hl => forall_congr' fun _ =>
      forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j => forall_congr' fun hj => ?_)
    rw [h m l i j hm hl hi hj]
  | neg q ih => exact not_congr (ih x)
  | proj q ih => exact exists_congr fun y => and_congr Iff.rfl (ih (Fin.cons y x))
end Tables

theorem projective_conditional (dec : SolovayDecisions.Expected.decisions.{u}) :
    Expected.projective.{u} := by
  intro M κ G c g V
  obtain ⟨o,a,ho,ha,reg⟩ := regularity_conditional dec M κ G c g
  refine ⟨o,a,ho,ha,?_⟩
  intro R p
  let _ : Nonempty V := ⟨o⟩
  have m := (fullModel c g).1
  have K : SetTheory.models (rel V) Core.ZFC := m.2.2
  have H : modelsZF (rel V) := fun σ h => K σ (Set.mem_insert_of_mem _ h)
  obtain ⟨P,_,_,prog⟩ := Definability.available.{u+1}
  obtain ⟨D,C⟩ := (prog (rel V) H).2 o ho
  obtain ⟨_,U,model⟩ := InnerDC.model.{u+1}
  obtain ⟨hier,h⟩ := model (rel V) K
  obtain ⟨inner,re⟩ := h D P C
  let S := Definability.W (rel V) D P U
  let _ : Nonempty S := ⟨⟨o,re o (fun _ h => h)⟩⟩
  have d : Down (rel V) S := inner.1
  have Z : modelsZF (sub (rel V) S) := fun σ hs => inner.2.2 σ (Set.mem_insert_of_mem _ hs)
  obtain ⟨w,⟨hw,_⟩,_⟩ := omegaExists _ Z
  have up := upOmega H d Z hw
  have ew : w.val = o := extSet H fun x => ⟨up.2 o ho.1 x,ho.2 _ up.1 x⟩
  have rw' : ∀ r, setIncl (rel V) r w.val → r ∈ S := by rw [ew]; exact re
  obtain ⟨b,trace⟩ := tableTrace H d Z hw rw' R
  rw [ew] at trace
  obtain ⟨q,decode⟩ := RealDecoder.decode C hier
  obtain ⟨s,t,r,hs,ht,hr,eq⟩ := decode b.val (InnerDC.memberOD C b.property)
  have rs := realSubset m.2.1 H ho hr
  have os := (ordIff (E := Vmem) ambient m.2.1 s).mp hs
  have ot := (ordIff (E := Vmem) ambient m.2.1 t).mp ht
  have oo := (ordIff (E := Vmem) ambient m.2.1 o).mp
    (omegaInitial H (K _ (Set.mem_insert _ _)) ho).1
  let j : Fin 4 → Option (Option (Fin 4)) := ![none,s2 0,s2 1,s2 2]
  let φ := Core.exist (Formula.relabel j q ⊓ compileScheme p (s2 3) v0 ![v1])
  let v := ![s,t,r,o]
  have params : ∀ i, isOrdSet Vmem (v i).val ∨ v i = r := by
    intro i
    fin_cases i
    · exact .inl os
    · exact .inl ot
    · exact .inr rfl
    · exact .inl oo
  have res := reg r rs 4 φ v params
  have e : (fun x => Core.satisfies (rel V) φ (fun i => i.elim x v)) =
      (fun x => Eval (rel V) o R p ![x]) := by
    funext x
    apply propext
    let u := fun y : V => fun i : Option (Option (Fin 4)) => i.elim y (fun k => k.elim x v)
    have envEq (y : V) : u y ∘ j = ![y,s,t,r] := by
      funext i
      fin_cases i <;> rfl
    have inp (y : V) : u y ∘ ![v1] = ![x] := by
      funext i
      fin_cases i
      rfl
    unfold φ
    rw [sat_ex]
    change (∃ y, Core.satisfies (rel V)
      (Formula.relabel j q ⊓ compileScheme p (s2 3) v0 ![v1]) (u y)) ↔ _
    simp only [sat_inf,satRelabel,envEq,eq,schemeSpec C,inp,exists_eq_left]
    exact (evalCongr trace p ![x]).symm
  exact e ▸ res
end PC2D1.FND06.D01_11

universe v8_closure_3a463d3888aa538d_u0
theorem _root_.«PC2D1».«FND06».«D01_11».«inner» : _root_.«PC2D1».«FND06».«D01_11».«Expected».«inner».{v8_closure_3a463d3888aa538d_u0} :=
  @_root_.«PC2D1».«FND06».«D01_11».«inner_conditional».{v8_closure_3a463d3888aa538d_u0} (@_root_.«PC2D1».«FND06».«SolovayDecisions».«decisions».{v8_closure_3a463d3888aa538d_u0})
theorem _root_.«PC2D1».«FND06».«D01_11».«projective» : _root_.«PC2D1».«FND06».«D01_11».«Expected».«projective».{v8_closure_3a463d3888aa538d_u0} :=
  @_root_.«PC2D1».«FND06».«D01_11».«projective_conditional».{v8_closure_3a463d3888aa538d_u0} (@_root_.«PC2D1».«FND06».«SolovayDecisions».«decisions».{v8_closure_3a463d3888aa538d_u0})
theorem _root_.«PC2D1».«FND06».«D01_11».«regularity» : _root_.«PC2D1».«FND06».«D01_11».«Expected».«regularity».{v8_closure_3a463d3888aa538d_u0} :=
  @_root_.«PC2D1».«FND06».«D01_11».«regularity_conditional».{v8_closure_3a463d3888aa538d_u0} (@_root_.«PC2D1».«FND06».«SolovayDecisions».«decisions».{v8_closure_3a463d3888aa538d_u0})
