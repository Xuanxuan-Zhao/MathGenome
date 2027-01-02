import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Hereditary
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Definability
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Reflection
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RealDecoder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RealSubstitution
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02
open JointFoundations.FND02.Core Core.Omega Core.Truth Core.ClassRec Codes Codes.Grid
open Core.OD
open private makeSeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
universe u
namespace PC2D1.FND06.Hereditary
open Definability
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
  {D : Machine E o} {P : Programs} {V : Rel 0} {T : M → M → Prop}
  (C : Context D P) (G : hierarchy E T (rel E V))
set_option maxHeartbeats 1200000
local notation "η" => D.ops.num

def Reflects (E : M → M → Prop) (V : Rel 0) :=
  ∀ k (p : TupleForm k) (b γ : M), isOrdSet E γ →
    ∃ a m e, isOrdSet E a ∧ E γ a ∧ rel E V a m ∧ incl E b m ∧ Core.membershipGraph E m e ∧
      ∀ s : Fin k → {y // E y m}, Core.truth E p (fun i => (s i).val) ↔
        Core.inside E {y | E y m} p s

include C
theorem bound {k : ℕ} (v : Fin k → M) (hv : ∀ i, isOrdSet E (v i)) :
    ∃ γ, isOrdSet E γ ∧ ∀ i, E (v i) γ := by
  induction k with
  | zero => exact ⟨_,natOrd C _ D.ops.zero.property,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨b,hb,h⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    obtain ⟨a,ha,l,r⟩ := JointFoundations.FND02.Reflection.common C.H (hv 0) hb
    exact ⟨a,ha,Fin.cases l (fun i => ha.1 _ r _ (h i))⟩

theorem reflectReal (F : Reflects E V) {k : ℕ} (p : TupleForm (k+2))
    (v : Fin k → M) (hv : ∀ i, isOrdSet E (v i)) (r x : M) (hr : setIncl E r o)
    (hp : ∀ y, Core.satisfies E p (Fin.snoc (Fin.snoc v r) y) ↔ y = x) :
    realOD E D P V x := by
  obtain ⟨γ,hγ,lt⟩ := bound C v hv
  obtain ⟨b,hx,hb⟩ := containsTuple C.H x (Fin.snoc v r)
  obtain ⟨a,m,e,oa,ga,hm,sub,he,agreeT⟩ := F _ p b γ hγ
  have memv (i : Fin k) : E (v i) m := sub _ (by simpa using hb i.castSucc)
  have mr : E r m := sub _ (by simpa using hb (Fin.last k))
  let u : Fin k → {y // E y m} := fun i => ⟨v i,memv i⟩
  obtain ⟨f,hf,vals⟩ := makeSeq C u
  let c := η (code (tree Fin.val p))
  have read (j z : M) (l : graphValue E f j z) : ∃ i, j = (η i.val).val ∧ z = v i := by
    obtain ⟨i,rfl⟩ := stdIndex C k j ((hf.1.1.1 _).mpr ⟨_,l⟩)
    exact ⟨i,rfl,valEq hf.1 l (vals i)⟩
  refine ⟨⟨a,c.val,(η k).val,f⟩,r,hr,(η k).property,_,C.Lw.next (η k),
    ⟨c,η (k+1),rfl,rfl,(tupleFit C p).1,(tupleFit C p).2⟩,m,e,hm,he,mr,hf,?_,?_⟩
  · intro j z l
    obtain ⟨i,_,rfl⟩ := read j z l
    exact ⟨hv i,oa.1 _ ga _ (lt i)⟩
  intro y
  by_cases hy : E y m
  · let w : Fin (k+2) → {y // E y m} := Fin.snoc (Fin.snoc u ⟨r,mr⟩) ⟨y,hy⟩
    have ew : (fun i => (w i).val) = Fin.snoc (Fin.snoc v r) y := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [w]
      | cast i => cases i using Fin.lastCases <;> simp [w,u]
    have sat (s : M) (hs : finiteSeq E m o s)
        (l : ∀ i, graphValue E s (η i.val).val (w i).val) :
        TrueAt E P false m e m c.val s ↔ y = x :=
      (standardSat E C.H o C.ho D P C.Lw C.R m e he.1 (fun a b => E a.val b.val)
        (fun i j => he.2 _ _ i.property j.property) p Fin.val w s hs l).trans
        ((agreeT w).symm.trans (by rw [ew]; exact hp y))
    constructor
    · rintro ⟨_,s,hs,ag,real,last,truthS⟩
      refine (sat s hs ?_).mp truthS
      intro i
      rw [show (w i).val = _ from congrFun ew i]
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact last
      | cast i =>
        rw [Fin.snoc_castSucc]
        cases i using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact real
        | cast i =>
          rw [Fin.snoc_castSucc]
          exact ag _ ((C.Lw.lt_num _ _).mpr i.isLt) _ (vals i)
    · intro eq
      obtain ⟨s,hs,l⟩ := (finiteSat E C.H o C.ho D P C.Lw C.R m e he.1 _ p w).1
      refine ⟨hy,s,hs,?_,?_,?_,(sat s hs l).mpr eq⟩
      · intro j _ z lz
        obtain ⟨i,rfl,rfl⟩ := read j z lz
        simpa [w,u] using l i.castSucc.castSucc
      · simpa [w] using l (Fin.last k).castSucc
      · simpa [w] using! l (Fin.last (k+1))
  · exact iff_of_false (fun l => hy l.1) (fun eq => hy (eq.symm ▸ sub _ hx))

/-- A subset of omega is itself an admissible real parameter. -/
theorem real (F : Reflects E V) (r : M) (hr : setIncl E r o) :
    realOD E D P V r := by
  refine reflectReal C F (k := 0) (Core.eq (Fin.last 1) (Fin.last 0).castSucc)
    Fin.elim0 (fun i => Fin.elim0 i) r r hr ?_
  intro y
  rw [sat_eq, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]

/-- To name an ordinal we can ignore the real slot and fill it with omega. -/
theorem ordinal (F : Reflects E V) (x : M) (hx : isOrdSet E x) :
    realOD E D P V x := by
  refine reflectReal C F (k := 1) (Core.eq (Fin.last 2) (0 : Fin 1).castSucc.castSucc)
    (fun _ => x) (fun _ => hx) o x (fun _ => id) ?_
  intro y
  rw [sat_eq, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc]

include G in
theorem closed (F : Reflects E V) (x : M) (hx : definedFrom E (realOD E D P V) x) :
    realOD E D P V x := by
  obtain ⟨k,p,v,r,hv,hr,hp⟩ :=
    RealSubstitution.substitute E D P V C (RealDecoder.decode C G) x hx
  exact reflectReal C F p v hv r x hr hp

omit C in
theorem model : Expected.model.{u} := by
  obtain ⟨rank,V,hV⟩ := PC2D1.FND06.Reflection.reflection.{u}.1.2
  refine ⟨rank,V,?_⟩
  intro M _ E H
  obtain ⟨G,ref⟩ := hV E H Fin.elim0
  refine ⟨G,?_⟩
  intro o D P C
  have F : Reflects E V := by
    intro k p b γ hγ
    obtain ⟨a,m,_,ga,hm,_,sub,agree,sat⟩ :=
      ref [⟨k,p⟩] γ ((JointFoundations.FND02.Reflection.ordIff E γ).mpr hγ) b
    obtain ⟨e,he,_⟩ := sat o C.ho D P C.Lw C.R
    exact ⟨a,m,e,G.2.1 _ _ hm,ga,hm,sub,he,agree k p (by simp)⟩
  -- Use the first-order predicate for the generic hereditary-class construction.
  have pred : realOD E D P V = point E (odForm P V) Fin.elim0 :=
    funext fun x => propext (odSpec C V x).symm
  have cl := closed C G F
  have oa := ordinal C F
  have re := real C F
  unfold W
  rw [pred] at cl oa re ⊢
  refine ⟨HOD.zf H cl oa C.ho,?_,fun _ hx => HOD.powMem H cl hx,cl⟩
  intro r hr
  exact HOD.join H (re r hr) (fun t ht => HOD.ordMem H oa (natOrd C t (hr t ht)))

end PC2D1.FND06.Hereditary
