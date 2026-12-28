import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HOD
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDefinable
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Truth Core.Omega Codes Codes.Grid Reflection
open Core.ClassRec (Dom Rel point)
open private extSet two power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private closureIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure
open private Hartogs.rwOrder from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01

abbrev hereditaryOD := @Core.hereditaryOD
namespace Core.HOD
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
  {od : Dom 0} {x y z : M} {n : ℕ}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "A" => point E od Fin.elim0
local notation "W" => Core.hereditaryOD E A
set_option maxHeartbeats 180000

def useF (p : Dom n) (x : α) (v : Fin n → α) : Form α :=
  Formula.relabel (fun i => i.elim x v) p

theorem useSpec (p : Dom n) (x : α) (v : Fin n → α) (s : α → M) :
    satisfies E (useF p x v) s ↔ point E p (s ∘ v) (s x) := by
  let _ := interpret E
  refine Formula.realize_relabel.trans (iff_of_eq ?_)
  unfold point satisfies
  congr 1
  funext i
  cases i <;> rfl

def test (od : Dom 0) (x : α) := useF od x Fin.elim0
theorem testSpec (s : α → M) (x : α) :
    satisfies E (test od x) s ↔ A (s x) := by
  rw [test,useSpec,show s ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 from Subsingleton.elim _ _]

def form (od : Dom 0) : Dom 0 :=
  exist (exist (univ ((mem v0 v2).iff (Core.eq v0 v3)) ⊓ TC v1 v0 ⊓
    ball v0 (test od v0)))

theorem tcReal (s : α → M) (a b : α) :
    satisfies E (TC a b) s ↔ closureGraph E (s a) (s b) :=
  (TCClause E s a b).trans (closureIff _ _).symm

theorem formSpec (x : M) : point E (form od) Fin.elim0 x ↔ x ∈ W := by
  unfold point form
  simp only [sat_ex,sat_inf,sat_all,sat_iff,memClause,sat_eq,tcReal,ball,sat_imp,
    testSpec,Option.elim,and_assoc]
  rfl

theorem get (hx : x ∈ W) : A x := by
  obtain ⟨s,b,hs,hb,h⟩ := hx
  exact h x (((closureIff _ _).mp hb).1.2 x ((hs x).mpr rfl))

variable (H : modelsZF E)
include H

theorem down : transitiveClass E W := by
  rintro x y h ⟨s,b,hs,hb,k⟩
  obtain ⟨t,c,ht,hc,_⟩ := singletonClosure E H x
  have g := ((closureIff _ _).mp hb).1
  have xb := g.1 y (g.2 y ((hs y).mpr rfl)) x h
  refine ⟨t,c,ht,hc,fun i hi => k i (((closureIff _ _).mp hc).2 b ⟨g.1,?_⟩ i hi)⟩
  intro i hi
  rwa [(ht i).mp hi]

theorem join (hx : A x) (h : ∀ t, E t x → t ∈ W) : x ∈ W := by
  obtain ⟨s,b,hs,hb,tr,xb,_⟩ := singletonClosure E H x
  let p : Dom 1 := Core.eq v0 (some 0) ⊔ test (form od) v0
  obtain ⟨c,hc,_⟩ := exactSubset E H p ![x] b
  have cut (i : M) : E i c ↔ E i b ∧ (i = x ∨ i ∈ W) := by
    unfold p at hc
    rw [hc,JointFoundations.FND02.satisfies,sat_or,sat_eq,testSpec,formSpec]
    rfl
  have sub : incl E b c := by
    apply ((closureIff _ _).mp hb).2
    constructor
    · intro i hi j hj
      obtain ⟨ib,k⟩ := (cut i).mp hi
      refine (cut j).mpr ⟨tr i ib j hj,.inr ?_⟩
      rcases k with rfl|k
      · exact h j hj
      exact down H j i hj k
    intro i hi
    rw [(hs i).mp hi]
    exact (cut x).mpr ⟨xb,.inl rfl⟩
  refine ⟨s,b,hs,hb,fun i hi => ?_⟩
  rcases ((cut i).mp (sub i hi)).2 with rfl|k
  · exact hx
  exact get k

variable (cl : ∀ t, OD.definedFrom E (point E od Fin.elim0) t → point E od Fin.elim0 t)
include cl

theorem close (p : Dom n) (v : Fin n → M) (hv : ∀ i, A (v i))
    (h : ∀ t, E t x ↔ point E p v t) (hW : ∀ t, E t x → t ∈ W) : x ∈ W := by
  refine join H ?_ hW
  apply cl
  refine ⟨n,univ ((mem v0 v1).iff (useF p v0 (fun i => some (some i)))),v,hv,?_⟩
  intro y
  simp only [sat_all,sat_iff,memClause,useSpec,Option.elim]
  exact ⟨fun k => extSet H (fun t => (k t).trans (h t).symm),by rintro rfl; exact h⟩

theorem pairMem (hx : x ∈ W) (hy : y ∈ W) (k : twoSet E x y z) : z ∈ W := by
  apply close H cl (Core.eq v0 (some 0) ⊔ Core.eq v0 (some 1)) ![x,y]
  · intro i
    exact Fin.cases (get hx) (fun j => Fin.cases (get hy) (fun t => Fin.elim0 t) j) i
  · intro t
    unfold point
    rw [sat_or,sat_eq,sat_eq]
    exact k t
  · intro t ht
    rcases (k t).mp ht with rfl|rfl <;> assumption

theorem orderedPair (hx : x ∈ W) (hy : y ∈ W) (k : kuratowski E x y z) : z ∈ W := by
  obtain ⟨s,hs,p,hp,hz⟩ := k
  exact pairMem H cl (pairMem H cl hx hx hs) (pairMem H cl hx hy hp) hz

theorem unionMem (hx : x ∈ W) (k : ∀ t, E t y ↔ ∃ i, E i x ∧ E t i) : y ∈ W := by
  apply close H cl (bex (some 0) (mem v1 v0)) ![x] (fun i => by rw [Subsingleton.elim i (0 : Fin 1)]; exact get hx)
  · intro t
    unfold point
    rw [sat_bex]
    exact k t
  · intro t ht
    obtain ⟨i,hi,u⟩ := (k t).mp ht
    exact down H _ _ u (down H _ _ hi hx)

theorem powMem (hx : x ∈ W) : ∃ y ∈ W, ∀ t, E t y ↔ setIncl E t x ∧ t ∈ W := by
  obtain ⟨b,hb⟩ := power H x
  obtain ⟨y,hy,_⟩ := exactSubset E H (form od) Fin.elim0 b
  have k (t : M) : E t y ↔ setIncl E t x ∧ t ∈ W :=
    (hy t).trans (and_congr (hb t) (formSpec t))
  refine ⟨y,?_,k⟩
  refine close H cl (subset v0 (some 0) ⊓ test (form od) v0) ![x] (fun i => by rw [Subsingleton.elim i (0 : Fin 1)]; exact get hx) ?_
    (fun t ht => ((k t).mp ht).2)
  intro t
  unfold point
  simp only [sat_inf,subset,ball,sat_all,sat_imp,memClause,testSpec,formSpec,Option.elim]
  exact k t

omit cl in
theorem ordMem (oa : ∀ t, isOrdSet E t → A t) (hx : isOrdSet E x) : x ∈ W := by
  have small (t : M) (ht : E t x) : t ∈ W := by
    obtain ⟨s,b,hs,hb,_⟩ := singletonClosure E H t
    have sub : incl E b x := ((closureIff _ _).mp hb).2 x
      ⟨hx.1,fun i hi => by rwa [(hs i).mp hi]⟩
    exact ⟨s,b,hs,hb,fun i hi => oa i (ordMember hx (sub i hi))⟩
  exact join H (oa _ hx) small

open Absolute
local notation "R" => sub E W

def relativized (od : Dom 0) (p : Form α) : Form α :=
  translate (test (form od) none) id p

omit H cl in
theorem relative (p : Form α) (s : α → W) (v : α → M) (hv : ∀ i, v i = (s i).val) :
    satisfies E (relativized od p) v ↔ inside E W p s := by
  apply Iff.symm
  apply interpretation E W _ id p s v hv
  intro a
  exact (testSpec (E := E) (od := form od) (fun i => i.elim a v) none).trans (formSpec a)

omit H cl in
theorem params (x : W) (v : Fin n → W) :
    ∀ i, A (Fin.cons (α := fun _ => M) x.val (Subtype.val ∘ v) i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact get x.property
  | succ j => simp only [Fin.cons_succ]; exact get (v j).property

theorem sep [Nonempty W] (p : Dom n) : satisfies R (separation p) default := by
  apply (separationSemantics R p).mpr
  intro a v
  let q := relativized od p
  let u := Subtype.val ∘ v
  obtain ⟨b,hb,_⟩ := exactSubset E H q u a.val
  have k : b ∈ W := by
    refine close H cl (mem v0 (some 0) ⊓ useF q v0 (fun i => some i.succ))
      _ (params a v) ?_ (fun t ht => down H _ _ ((hb t).mp ht).1 a.property)
    intro t
    unfold point
    simp only [sat_inf,memClause,useSpec]
    simp only [Option.elim,Fin.cons_zero,Function.comp_def,Fin.cons_succ]
    exact hb t
  refine ⟨⟨b,k⟩,fun t => (hb t.val).trans (and_congr_right' ?_)⟩
  exact relative p (fun i => i.elim t v) _ (by intro i; cases i <;> rfl)

theorem repl [Nonempty W] (p : Rel n) : satisfies R (replacement p) default := by
  apply (replacementSemantics R p).mpr
  intro a v f
  let u := Subtype.val ∘ v
  let q : Rel n := test (form od) v0 ⊓ relativized od p
  have spec (i : W) (t : M) : instanceRel E q u i.val t ↔
      ∃ ht : t ∈ W, instanceRel R p v i ⟨t,ht⟩ := by
    unfold instanceRel q
    rw [sat_inf,testSpec,formSpec]
    exact ⟨fun h => ⟨h.1,(relative p (fun j => j.elim ⟨t,h.1⟩ (fun k => k.elim i v)) _
      (by intro j; rcases j with _|(_|k) <;> rfl)).mp h.2⟩,
      fun ⟨ht,g⟩ => ⟨ht,(relative p (fun j => j.elim ⟨t,ht⟩ (fun k => k.elim i v)) _
        (by intro j; rcases j with _|(_|k) <;> rfl)).mpr g⟩⟩
  have lift (i : M) (hi : E i a.val) : ∃! t, instanceRel E q u i t := by
    let j : W := ⟨i,down H _ _ hi a.property⟩
    obtain ⟨t,g,uniq⟩ := f j hi
    refine ⟨t.val,(spec j _).mpr ⟨t.property,g⟩,?_⟩
    intro s hs
    obtain ⟨k,hk⟩ := (spec j s).mp hs
    exact congrArg Subtype.val (uniq ⟨s,k⟩ hk)
  obtain ⟨b,hb,_⟩ := exactImage E H q u a.val lift
  have k : b ∈ W := by
    apply close H cl (bex (some 0) (applyReplacement q v0 v1 (fun i => some (some i.succ))))
      _ (params a v)
    · intro t
      unfold point
      simp only [sat_bex,sat_apply,Option.elim,Fin.cons_zero,Function.comp_def,Fin.cons_succ]
      exact hb t
    intro t ht
    obtain ⟨i,hi,g⟩ := (hb t).mp ht
    exact ((spec ⟨i,down H _ _ hi a.property⟩ t).mp g).choose
  refine ⟨⟨b,k⟩,fun t => (hb t.val).trans ?_⟩
  constructor
  · rintro ⟨i,hi,g⟩
    let j : W := ⟨i,down H _ _ hi a.property⟩
    obtain ⟨_,r⟩ := (spec j _).mp g
    exact ⟨j,hi,r⟩
  rintro ⟨i,hi,g⟩
  exact ⟨i.val,hi,(spec i _).mpr ⟨t.property,g⟩⟩

theorem zf (oa : ∀ t, isOrdSet E t → A t) {o : M} (ho : leastInductive E o) :
    innerModel E ZF W := by
  have d : transitiveClass E W := down H
  have w : o ∈ W := ordMem H oa (Verify.omegaOrd H ho)
  let : Nonempty W := ⟨⟨o,w⟩⟩
  refine ⟨d,fun t ht => ordMem H oa ((ordIff E t).mp ht),?_⟩
  intro σ h
  change satisfies R σ default
  obtain ⟨z,hz,h0⟩ := ho.1.1
  let e : W := ⟨z,d _ _ hz w⟩
  rcases (memZF σ).mp h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨n,p,rfl⟩|⟨n,p,rfl⟩
  · apply (extensionalitySemantics R).mpr
    intro a b g
    apply Subtype.ext
    apply extSet H
    intro t
    exact ⟨fun k => (g ⟨t,d _ _ k a.property⟩).mp k,
      fun k => (g ⟨t,d _ _ k b.property⟩).mpr k⟩
  · exact (emptySetSemantics R).mpr ⟨e,fun t => h0 t.val⟩
  · apply (pairingSemantics R).mpr
    intro a b
    obtain ⟨p,hp⟩ := two H a.val b.val
    exact ⟨⟨p,pairMem H cl a.property b.property hp⟩,
      fun t => (hp t.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩
  · apply (unionSemantics R).mpr
    intro a
    obtain ⟨b,hb⟩ := unionSet H a.val
    refine ⟨⟨b,unionMem H cl a.property hb⟩,fun t => (hb t.val).trans ?_⟩
    exact ⟨fun ⟨i,k,g⟩ => ⟨⟨i,d _ _ k a.property⟩,k,g⟩,fun ⟨i,k,g⟩ => ⟨i.val,k,g⟩⟩
  · apply (powerSetSemantics R).mpr
    intro a
    obtain ⟨b,k,hb⟩ := powMem H cl a.property
    exact ⟨⟨b,k⟩,fun t => (hb t.val).trans ((and_iff_left t.property).trans
      (Verify.subIff d t a).symm)⟩
  · apply (infinitySemantics R).mpr
    refine ⟨⟨o,w⟩,⟨e,hz,fun t => h0 t.val⟩,?_⟩
    intro t ht
    obtain ⟨u,k,g⟩ := ho.1.2 t.val ht
    exact ⟨⟨u,d _ _ k w⟩,k,fun s => (g s.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩
  · apply (foundationSemantics R).mpr
    rintro a ⟨t,ht⟩
    obtain ⟨u,k,g⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) a.val ⟨t.val,ht⟩
    exact ⟨⟨u,d _ _ k a.property⟩,k,fun i => g i.val⟩
  · exact sep H cl p
  · exact repl H cl p

def restrictionF (lt : Rel 0) : Dom 1 :=
  exist (exist (mem v1 (some (some (some 0))) ⊓ (mem v0 (some (some (some 0))) ⊓
    (OD.atRel lt v1 v0 ⊓ pair v1 v0 v2))))

theorem restrict (lt : Rel 0) (x : M) (hx : x ∈ W) :
    ∃ b ∈ W, ∀ p, E p b ↔ ∃ y z, E y x ∧ E z x ∧ OD.rel E lt y z ∧ kuratowski E y z p := by
  obtain ⟨a,ha,_⟩ := existsProduct E H x x
  obtain ⟨b,hb,_⟩ := exactSubset E H (restrictionF lt) ![x] a
  have testR (p : M) : point E (restrictionF lt) ![x] p ↔
      ∃ y z, E y x ∧ E z x ∧ OD.rel E lt y z ∧ kuratowski E y z p := by
    simp only [point,restrictionF,sat_ex,sat_inf,memClause,OD.relSpec,sat_pair,Option.elim]
    rfl
  have k (p : M) : E p b ↔ point E (restrictionF lt) ![x] p := by
    refine (hb p).trans (and_iff_right_of_imp ?_)
    intro hp
    obtain ⟨y,z,u,v,_,g⟩ := (testR p).mp hp
    exact (ha p).mpr ⟨y,u,z,v,g⟩
  refine ⟨b,close H cl (restrictionF lt) ![x] (fun i => by rw [Subsingleton.elim i (0 : Fin 1)]; exact get hx) k ?_,fun p => (k p).trans (testR p)⟩
  intro p hp
  obtain ⟨y,z,u,v,_,g⟩ := (testR p).mp ((k p).mp hp)
  exact orderedPair H cl (down H _ _ u hx) (down H _ _ v hx) g

open private Enumeration.wellIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice

theorem well [Nonempty W] (lt : Rel 0) (order : OD.wellOrderOn E A (OD.rel E lt)) :
    satisfies R wellOrderingAx default := by
  apply Enumeration.wellIff.mpr
  intro a
  obtain ⟨b,hb,k⟩ := restrict H cl lt a.val a.property
  let B : W := ⟨b,hb⟩
  have d : transitiveClass E W := down H
  have ax (x : M) (hx : E x a.val) : A x := get (d _ _ hx a.property)
  have edge (i j : W) (hi : R i a) (hj : R j a) :
      graphValue R B i j ↔ OD.rel E lt i.val j.val := by
    refine (valueIff d B i j).trans ?_
    constructor
    · rintro ⟨p,hp,g⟩
      obtain ⟨u,v,_,_,r,h⟩ := (k p).mp hp
      obtain ⟨rfl,rfl⟩ := (pairEquality E H u v i.val j.val p p h g).mp rfl
      exact r
    intro r
    obtain ⟨p,g,_⟩ := pairExists E H i.val j.val
    exact ⟨p,(k p).mpr ⟨_,_,hi,hj,r,g⟩,g⟩
  obtain ⟨_,ir,tr,cmp,mn,_⟩ := order
  refine ⟨B,?_,?_,fun i hi h => ir _ ((edge i i hi hi).mp h),?_,?_⟩
  · intro p hp
    obtain ⟨i,j,u,v,_,g⟩ := (k p.val).mp hp
    exact ⟨⟨i,d _ _ u a.property⟩,u,⟨j,d _ _ v a.property⟩,v,pairDown d g⟩
  · rintro t h ⟨x,hx⟩
    have s := (Verify.subIff d t a).mp h
    obtain ⟨i,hi,g⟩ := mn t.val (fun j hj => ax j (s j hj)) ⟨x.val,hx⟩
    let l : W := ⟨i,d _ _ hi t.property⟩
    exact ⟨l,hi,fun y hy r => g _ hy ((edge y l (h _ hy) (h _ hi)).mp r)⟩
  · intro i hi j hj
    rw [edge i j hi hj,edge j i hj hi,← Subtype.val_inj]
    exact cmp _ _ (ax _ hi) (ax _ hj)
  intro i hi j hj l hl u v
  exact (edge i l hi hl).mpr (tr _ _ _ ((edge i j hi hj).mp u) ((edge j l hj hl).mp v))

end Core.HOD

theorem hodModel : Specs.JointFoundations.FND02.hodModel_type.{w} := by
  obtain ⟨P,rank,V,od,lt,decode,defn⟩ := ordinalDefinable.{w}
  obtain ⟨Q,minimal⟩ := leastInnerModel.{w}
  refine ⟨P,Q,rank,V,od,lt,decode,HOD.form od,?_⟩
  intro M _ E H
  obtain ⟨hier,desc⟩ := defn E H
  obtain ⟨machine,_,_,_,least⟩ := minimal E H
  obtain ⟨o,ho,program⟩ := machine
  obtain ⟨D,_,_,_,_,_,_,_,_,wo,_,char,cl⟩ := desc o ho
  let W := Core.hereditaryOD E (point E od Fin.elim0)
  have oa (a : M) (ha : isOrdSet E a) : point E od Fin.elim0 a := by
    apply (char a).mpr
    refine ⟨1,Core.eq none (some 0),fun _ => a,fun _ => ha,fun y => Iff.rfl⟩
  have model := HOD.zf H cl oa ho
  refine ⟨hier,desc,Set.ext (fun x => (HOD.formSpec x).symm),?_,
    HOD.restrict H cl lt,⟨o,ho,program⟩,(least W model).1⟩
  let : Nonempty W := ⟨⟨o,HOD.ordMem H oa (Verify.omegaOrd H ho)⟩⟩
  have hz : modelsZF (Absolute.sub E W) := model.2.2
  refine ⟨model.1,model.2.1,?_⟩
  intro σ h
  rcases Set.mem_insert_iff.mp h with rfl|g
  · exact (choiceEquivalences _ hz).1.mpr (HOD.well H cl lt wo)
  exact model.2.2 σ g

end JointFoundations.FND02
