import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.NewGround
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Absorption
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SmallForcing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_05
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Quotient
open FirstOrder FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open PC2D1.FND06.BorelForcing
open private MahloProof.siReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_01
open private seqIff realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private power extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private byInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private tables from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SmallForcing
open private setExtension from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Forcing
open private inclLift from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceAtomic
open private sepIn initialSub omegaEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
universe u
namespace PC2D1.FND06.NewGround
set_option maxHeartbeats 800000
variable {W : Set ZFSet.{u}} [Nonempty W] {k : W}
local notation "E" => rel W

private theorem inaccessible (D : ChainCondition.Data W k) :
    SmallForcing.Inaccessible E k := by
  refine ⟨⟨D.init,D.reg,D.o,D.ho,D.ok⟩,?_⟩
  intro a ha s hs
  obtain ⟨b,sb,hb⟩ := D.powerSmall (D.belowSmall ha)
  apply D.mono sb
  intro x hx
  let t : W := ⟨x,D.down hx⟩
  exact hb t (fun y hy => (hs t).mp hx ⟨y,D.down (a := t) hy⟩ hy)

open Core.Truth Codes Codes.Grid in
private theorem contextOf (w : ground W) (h : SmallForcing.Inaccessible E k) :
    context W k.val := by
  have H := (groundZF W w).2
  obtain ⟨o,ho,_⟩ := h.1.2.2
  refine ⟨w,k.property,(MahloProof.siReal () (fun _ => k) («E» := E)).mpr
    ⟨h.1,h.1.1,?_⟩⟩
  intro a ha ia
  obtain ⟨z,hz,zero⟩ := ho.1.1
  obtain ⟨b,hb,one⟩ := ho.1.2 z hz
  obtain ⟨d,hd,two⟩ := ho.1.2 b hb
  obtain ⟨p,hp⟩ := power H a
  obtain ⟨s,hs,_⟩ := existsMaps E H a d
  have seq (f) := (hs f).trans (seqIff H d a f).symm
  have eq := GCHProof.characteristic H zero one two hp seq
  obtain ⟨l,cl,hl⟩ := h.2 a ha p hp
  have card := Arithmetic.squeezeCard H (cardInitial H cl)
    (injectionTrans H (sizeInjections H eq).1 (sizeInjections H cl.2.1).1)
    (injectionTrans H (sizeInjections H cl.2.1).2 (sizeInjections H eq).2)
  refine ⟨l,hl,?_⟩
  change Core.satisfies E (Core.twoPower (0 : Fin 2) 1) ![a,l]
  rw [Core.twoPower,sat_ex]
  refine ⟨d,(sat_inf ..).mpr ⟨?_,?_⟩⟩
  · simp only [Core.numeral,sat_ex,sat_inf,sat_empty,Compiler.sat_succ,Option.elim]
    exact ⟨b,⟨z,zero,one⟩,two⟩
  rw [Core.cardinalPow,sat_inf,sat_inf,sat_ex]
  refine ⟨⟨(sizeRealize E _ none none).2.2.1.mpr (GCHProof.initialTwo H ho hd zero one two),
    (sizeRealize E _ (some (0 : Fin 2)) (some 0)).2.2.1.mpr ia⟩,s,(sat_inf ..).mpr
      ⟨GCHProof.functionSpec _ _ _ _ seq,(sizeRealize E _ none (some (some 1))).2.1.mpr card⟩⟩

omit [Nonempty W] in
theorem extensionGround {P R t G : ZFSet.{u}} (pos : forcing W P R t)
    (g : generic W P R G) : ground (extension W P G) := by
  obtain ⟨m,sub,_⟩ := Forcing.preservation W P R t G pos g
  rcases pos with ⟨(⟨M,rfl,w⟩|⟨c,rfl,w⟩),p,r,f⟩
  · obtain ⟨N,h,n,_⟩ := setExtension M P R t G w p r f g
    exact Or.inl ⟨N,Set.ext fun y => (h y).symm,n⟩
  let i : Option (Fin c.arity) → Option (Option (Fin (c.arity+2))) :=
    Option.map (fun j => some j.succ.succ)
  let j : Option (Option (Fin 0)) → Option (Option (Fin (c.arity+2))) :=
    fun v => v.elim none (fun a => a.elim (some (some 0)) Fin.elim0)
  let l : Option (Option (Fin 1)) → Option (Option (Fin (c.arity+2))) :=
    fun v => v.elim (some none) (fun a => a.elim none (fun _ => some (some 1)))
  let d : ClassCode ZFSet.{u} := ⟨c.arity+2, Core.exist
    (c.predicate.relabel i ⊓ (codes.{u}.nameF.relabel j ⊓ codes.{u}.valF.relabel l)),
    Fin.cons P (Fin.cons G c.params)⟩
  have e : extension (Core.classSet Vmem c) P G = Core.classSet Vmem d := by
    apply Set.ext
    intro y
    let _ := Core.interpret (Vmem.{u})
    change (∃ x ∈ Core.classSet Vmem c, name P x ∧ valuation G x y) ↔
      Core.satisfies Vmem d.predicate (fun a => a.elim y d.params)
    simp only [d,Core.satisfies,existClause,Formula.realize_inf,Formula.realize_relabel]
    apply exists_congr
    intro x
    unfold name
    rw [← API.nameLaws.1 P x]
    simp only [Core.classSet,Set.mem_ofPred_eq,Names.name,valuation,Names.val,instanceRel,
      Core.satisfies,Function.comp_def,i,j,l,Option.map]
    refine and_congr ?_ (and_congr ?_ ?_)
    all_goals apply iff_of_eq; congr 1; funext v; cases v <;> simp [Option.elim]
    all_goals rename_i v; cases v <;> simp
    exact Fin.elim0 (by assumption : Fin 0)
  refine Or.inr ⟨d,e,(definableInnerModel_iff Vmem Core.ZFC d).mpr ?_⟩
  rw [← e]
  exact ⟨m.2.1,fun a ha => sub (w.2.1 a ha),m.2.2⟩

theorem borelSmall (D : ChainCondition.Data W k) {o a : W} (ho : leastInductive E o)
    (ha : GroundCodes.Two E a) {I} {B : Data W} (pres : Presentation E o a I B) :
    SmallForcing.Small E k B.P := by
  obtain ⟨_,_,_,pos,_,_,_,uniq,dom,onto,_⟩ := pres
  obtain ⟨z,hz,b,hb,hd⟩ := ha
  obtain ⟨z',hz',h⟩ := ho.1.1
  have ez : z' = z := extSet D.zf fun x => iff_of_false (h x) (hz x)
  subst z'
  obtain ⟨b',hb',h⟩ := ho.1.2 z hz'
  have eb : b' = b := extSet D.zf fun x => (h x).trans (hb x).symm
  subst b'
  have ao : incl E a o := by
    intro x hx
    rcases (GCHProof.binary hz hb hd x).mp hx with rfl|rfl
    · exact hz'
    · exact hb'
  have ok : E o k := by
    have eq : o = D.o := extSet D.zf fun x => ⟨ho.2 _ D.ho.1 x,D.ho.2 _ ho.1 x⟩
    exact eq.symm ▸ D.ok
  obtain ⟨d,s,prod,pow,sm⟩ := tables D.zf D.ac (inaccessible D)
    (D.belowSmall ok) (D.belowSmall ok)
  obtain ⟨t,⟨l,cl,hl⟩,bound⟩ := D.powerSmall (a := s) sm
  let F : Form (Option (Option (Fin 1))) := Core.eval (some (some 0)) none (some none)
  obtain ⟨f,g,hf⟩ := Arithmetic.uniform D.zf D.ac B.P t
    (fun p y => graphValue E B.Q y p) F ![B.Q] (by
      intro p y
      let _ := Core.interpret E
      simp only [Core.satisfies,instanceRel,F,realEval,Option.elim]; rfl) (by
      intro p hp
      obtain ⟨y,v⟩ := onto p ((pos p).mp hp).1
      obtain ⟨c,_,h⟩ := (dom y p v).2
      refine ⟨y,bound y ?_,v⟩
      intro x hx
      let x' : W := ⟨x,D.down (a := y) hx⟩
      have seq := ((h x').mp hx).1
      apply (pow x').mpr
      intro q hq
      obtain ⟨i,hi,j,e⟩ := seq.1.2 q hq
      exact (prod q).mpr ⟨i,hi,j,ao j (seq.2 i j ⟨q,hq,e⟩),e⟩)
  refine byInj D.zf D.ac D.init.1 hl (injectionTrans D.zf ?_ (sizeInjections D.zf cl.2.1).1)
  refine ⟨f,g,fun x y v => (hf x y v).1,?_⟩
  intro p q y v w
  have r := (hf p y v).2
  exact ((uniq y).mp (dom y p r).2).unique r (hf q y w).2

private theorem tailFull {δ G : ZFSet.{u}} (c : context W k.val) (hd : δ ∈ k.val)
    (g : generic W (tail k.val δ) (order (tail k.val δ)) G) :
    Absorption.possible W (full k.val) (order (full k.val)) (extension W (tail k.val δ) G) := by
  obtain ⟨D⟩ := ChainCondition.getData (k := k) c
  obtain ⟨z,hz,h⟩ := D.ho.1.1
  have ez : (∅ : ZFSet.{u}) = z.val := ZFSet.ext fun x => iff_of_false (ZFSet.notMem_empty _)
    (fun hx => h ⟨x,D.down (a := z) hx⟩ hx)
  have em : (∅ : ZFSet.{u}) ∈ W := ez.symm ▸ z.property
  have pos := (Collapse.orders W _ c).2 ∅ em (by simp)
  rw [empty_product] at pos
  let P : W := ⟨{top},pos.2.1⟩
  let R : W := ⟨_,pos.2.2.1⟩
  let t : W := ⟨top,D.down (a := P) (ZFSet.mem_singleton.mpr rfl)⟩
  have ht : top ∈ P.val := ZFSet.mem_singleton.mpr rfl
  have gp : generic W P.val R.val P.val := by
    refine ⟨⟨fun _ h => h,⟨_,ht⟩,fun _ _ _ h _ => h,?_⟩,?_⟩
    · intro x hx y hy
      obtain rfl := ZFSet.mem_singleton.mp (show x ∈ ({top} : ZFSet) from hx)
      obtain rfl := ZFSet.mem_singleton.mp (show y ∈ ({top} : ZFSet) from hy)
      exact ⟨_,ht,pos.2.2.2.2.2 _ ht,pos.2.2.2.2.2 _ ht⟩
    intro A _ h
    obtain ⟨p,hp,_⟩ := h.2 _ ht
    exact ⟨p,h.1 _ hp,hp⟩
  have e : extension W P.val P.val = W :=
    Set.Subset.antisymm (Forcing.minimality W _ _ _ _ pos gp W
      ⟨⟨_,P.property⟩,D.tr,D.zf⟩ (fun _ h => h) P.property)
      (Forcing.preservation W _ _ _ _ pos gp).2.1
  have sm := ChainCondition.API.bounded W _ ∅ δ c (by simp) hd (by simp)
  rw [empty_product] at sm
  apply (Absorption.absorption W _ δ P R t c hd pos (sm.2 P.property) _).mp
  refine ⟨_,gp,?_⟩
  rw [e]
  exact ⟨_,g,rfl⟩

private def digits (o b x : ZFSet.{u}) :=
  ZFSet.sep (fun i => graphValue Vmem x i b) o

omit [Nonempty W] in
private theorem digitsIn {U : Set ZFSet.{u}} (m : SetTheory.transitiveModel Vmem U Core.ZFC)
    (sub : W ⊆ U) (o b : W) {x} (hx : x ∈ U) : digits o.val b.val x ∈ U := by
  let _ : Nonempty U := ⟨⟨x,hx⟩⟩
  let _ := Core.interpret (rel U)
  apply sepIn m.2.1 (fun σ h => m.2.2 σ (Set.mem_insert_of_mem _ h))
    ⟨_,sub o.property⟩ _ (Core.eval (some 0) none (some 1)) ![⟨x,hx⟩,⟨_,sub b.property⟩]
  intro i
  simp only [Core.satisfies,realEval,Option.elim]
  exact (inclLift m.2.1).graph ..

omit [Nonempty W] in
private theorem recoverReal {U : Set ZFSet.{u}} (m : SetTheory.transitiveModel Vmem U Core.ZFC)
    (sub : W ⊆ U) (tr : Core.transitiveClass Vmem W) (o a z b : W)
    (bin : ∀ t, E t a ↔ t = z ∨ t = b) (ne : z ≠ b)
    {x} (seq : finiteSeq Vmem a.val o.val x) (h : digits o.val b.val x ∈ U) : x ∈ U := by
  let O : U := ⟨_,sub o.property⟩
  let _ : Nonempty U := ⟨O⟩
  let _ := Core.interpret (rel U)
  have H : modelsZF (rel U) := fun σ hs => m.2.2 σ (Set.mem_insert_of_mem _ hs)
  let v : Fin 3 → U := ![⟨_,h⟩,⟨_,sub b.property⟩,⟨_,sub z.property⟩]
  let p : Form (Option (Option (Fin 3))) :=
    Core.mem (some none) (some (some 0))
  let F := (p ⊓ Core.eq none (some (some 1))) ⊔ (p.not ⊓ Core.eq none (some (some 2)))
  have test (i y : U) (hi : rel U i O) :
      instanceRel (rel U) F v i y ↔ graphValue Vmem x i.val y.val := by
    simp only [instanceRel,Core.satisfies,F,p,Formula.realize_sup,Formula.realize_inf,
      Formula.realize_not,memReal,eqReal,Option.elim]
    change (i.val ∈ digits o.val b.val x ∧ y = v 1 ∨
      i.val ∉ digits o.val b.val x ∧ y = v 2) ↔ _
    have e : i.val ∈ digits o.val b.val x ↔ graphValue Vmem x i.val b.val :=
      ZFSet.mem_sep.trans (and_iff_right hi)
    rw [e]
    have uniq := seq.1.1.2 i.val hi
    have cases' (t) (ht : graphValue Vmem x i.val t) : t = z.val ∨ t = b.val :=
      ((bin ⟨t,tr _ _ (seq.2 _ _ ht) a.property⟩).mp (seq.2 _ _ ht)).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    constructor
    · rintro (⟨g,rfl⟩|⟨ng,rfl⟩)
      · exact g
      obtain ⟨t,ht⟩ := uniq.exists
      have et := (cases' t ht).resolve_right (fun e => ng (e ▸ ht))
      exact et ▸ ht
    intro g
    rcases cases' _ g with ez|eb
    · exact .inr ⟨fun r => ne (Subtype.ext (ez.symm.trans (uniq.unique g r))),Subtype.ext ez⟩
    exact .inl ⟨eb ▸ g,Subtype.ext eb⟩
  obtain ⟨f,⟨gf,vf⟩,_⟩ := exactGraph _ H F v O (by
    intro i hi
    obtain ⟨t,ht,u⟩ := seq.1.1.2 i.val hi
    exact ⟨⟨t,sub (tr _ _ (seq.2 _ _ ht) a.property)⟩,(test _ _ hi).mpr ht,
      fun y hy => Subtype.ext (u _ ((test _ _ hi).mp hy))⟩)
  have lift := inclLift m.2.1
  have eq : x = f.val := by
    apply ZFSet.ext
    intro q
    constructor
    · intro hq
      obtain ⟨i,hi,y,k⟩ := seq.1.2 q hq
      let j : U := ⟨i,sub (tr _ _ hi o.property)⟩
      let t : U := ⟨y,sub (tr _ _ (seq.2 i y ⟨q,hq,k⟩) a.property)⟩
      have g := (lift.graph f j t).mp ((vf j t).mpr ⟨hi,(test j t hi).mpr ⟨q,hq,k⟩⟩)
      exact (ExternalGround.values _ _ _).mp g |> fun h' => by
        rwa [show q = ZFSet.pair i y from ExternalGround.pairs _ _ _ |>.mp k]
    intro hq
    let q' : U := ⟨q,m.2.1 _ _ hq f.property⟩
    obtain ⟨i,hi,y,k⟩ := gf.2 q' hq
    have g := (test i y hi).mp ((vf i y).mp ⟨q',hq,k⟩).2
    rw [show q = ZFSet.pair i.val y.val from (ExternalGround.pairs _ _ _).mp ((lift.pair ..).mp k)]
    exact (ExternalGround.values _ _ _).mp g
  exact eq.symm ▸ f.property

private theorem boundedSequence {G x : ZFSet.{u}} (c : context W k.val)
    (g : generic W (full k.val) (order (full k.val)) G)
    (hx : x ∈ extension W (full k.val) G) {o a : W} (ho : leastInductive E o)
    (ha : GroundCodes.Two E a) (seq : finiteSeq Vmem a.val o.val x) :
    ∃ δ ∈ k.val, ∃ H K, generic W (initial k.val δ) (order (initial k.val δ)) H ∧
      x ∈ extension W (initial k.val δ) H ∧
      generic (extension W (initial k.val δ) H) (tail k.val δ) (order (tail k.val δ)) K ∧
      extension W (full k.val) G = extension (extension W (initial k.val δ) H) (tail k.val δ) K := by
  obtain ⟨D⟩ := ChainCondition.getData (k := k) c
  obtain ⟨z,hz,b,hb,hd⟩ := ha
  obtain ⟨hi,r⟩ := Collapse.orders W _ c
  obtain ⟨m,sub,_⟩ := Forcing.preservation W _ _ _ _ (r _ hi fun _ h => h) g
  have eq : o = D.o := extSet D.zf fun x => ⟨ho.2 _ D.ho.1 x,D.ho.2 _ ho.1 x⟩
  have ds : digits o.val b.val x ⊆ ZFSet.omega := by
    rw [← omegaEq D,← eq]
    exact fun _ h => (ZFSet.mem_sep.mp h).1
  obtain ⟨δ,hδ,J,gj,j,hj⟩ := Collapse.boundedReals W _ _ c g _ (digitsIn m sub o b hx) ds
  obtain ⟨H,K,gh,gk,f,e⟩ := Collapse.factorization W _ _ δ c hδ g
  have tk : top ∈ K := by
    obtain ⟨p,hp⟩ := gk.1.2.1
    have t := (CollapseOrder.API.productOrder (above k.val δ)).2
    exact gk.1.2.2.1 p hp top t.1 (t.2 p (gk.1.1 p hp))
  have jh : J = H := by
    apply ZFSet.ext
    intro p
    by_cases hp : p ∈ initial k.val δ
    · obtain ⟨t,l,r⟩ := initialSub hp
      rw [j p hp,f p t,l,r,and_iff_left tk]
    exact iff_of_false (fun h => hp (gj.1.1 _ h)) (fun h => hp (gh.1.1 _ h))
  subst J
  obtain ⟨n,i,_⟩ := Forcing.preservation W _ _ _ _ (Absorption.cutOrders c hδ).1 gh
  exact ⟨δ,hδ,H,K,gh,recoverReal n i D.tr o a z b (GCHProof.binary hz hb hd)
    (fun h => hz z (h.symm ▸ (hb z).mpr (.inr rfl))) seq hj,gk,e⟩

/-- First absorb the omitted coordinates over M. After bounding the real
in this presentation, absorb the quotient over the new ground. -/
theorem newGround_conditional (quot : Quotient.Expected.quotient.{u}) :
    Expected.newGround.{u} := by
  intro M _ κ δ G c hd g o a ho ha I B pres comp corr pos x hx avoid
  let k : M := ⟨κ,c.2.choose⟩
  obtain ⟨D⟩ := ChainCondition.getData (k := k) c
  obtain ⟨L,gl,el⟩ := tailFull (k := k) c hd g
  rw [el] at hx ⊢
  obtain ⟨β,hβ,H,K,gh,xh,gk,eq⟩ :=
    boundedSequence (k := k) c gl hx ho ha avoid.1
  obtain ⟨U,gu,reads,xu,fac⟩ := quot M o a c.1 ho ha I B pres comp corr pos
    _ _ _ H (Absorption.cutOrders c hβ).1 gh x xh avoid
  let X := extension M B.P.val U
  have w : ground X := extensionGround pos gu
  obtain ⟨i,hk,_⟩ := SmallForcing.preservation M B.P B.R B.one k U pos gu
    (inaccessible D) (borelSmall D ho ha pres)
  let k' : X := ⟨κ,i k.property⟩
  let _ : Nonempty X := ⟨k'⟩
  have cx : context X κ := contextOf (k := k') w hk
  refine ⟨U,gu,reads,xu,cx,?_⟩
  obtain ⟨p,Q,S,τ,f,_,coneEq,_,_,_,_,N,C,_,_,_,_,A,hA,hR,mem,ord,gen,ext⟩ := fac
  let P : X := ⟨A,hA⟩
  let R : X := ⟨_,hR⟩
  let t : X := ⟨_,i p.property⟩
  have force : forcing X P.val R.val t.val := ⟨w,hA,hR,ord⟩
  have small : ChainCondition.small X κ A := by
    obtain ⟨D'⟩ := ChainCondition.getData (k := k') cx
    let b : X := ⟨β,D'.down (a := k') hβ⟩
    obtain ⟨d,sd,bd⟩ := D'.boundedProduct (δ := b) hβ (I := below κ β)
      (fun _ h => (ZFSet.mem_inter.mp h).2)
    refine ⟨hA,D'.mono (a := P) sd ?_⟩
    intro s hs
    have h := ((mem s).mp hs).1
    rw [coneEq] at h
    exact bd (ZFSet.mem_sep.mp h).1
  apply (Absorption.absorption X κ β P R t cx hβ force small _).mp
  rw [eq,ext]
  exact ⟨_,gen,K,gk |> fun h => ext ▸ h,rfl⟩

end PC2D1.FND06.NewGround

universe v8_closure_e81038ff27c3487d_u0
theorem _root_.«PC2D1».«FND06».«NewGround».«newGround» : _root_.«PC2D1».«FND06».«NewGround».«Expected».«newGround».{v8_closure_e81038ff27c3487d_u0} :=
  @_root_.«PC2D1».«FND06».«NewGround».«newGround_conditional».{v8_closure_e81038ff27c3487d_u0} (@_root_.«PC2D1».«FND06».«Quotient».«quotient».{v8_closure_e81038ff27c3487d_u0})
