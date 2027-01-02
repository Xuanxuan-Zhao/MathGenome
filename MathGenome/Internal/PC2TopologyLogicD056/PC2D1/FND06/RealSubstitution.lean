import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RealSubstitution
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Definability
import Batteries.Tactic.OpenPrivate

open FirstOrder.Language JointFoundations.FND02
open JointFoundations.FND02.Core Core.Omega Core.Truth Core.ClassRec Codes Codes.Grid
open Core.OD
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe u
namespace PC2D1.FND06.RealSubstitution
open Definability
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
  {D : Machine E o} {P : Programs} {α : Type}
set_option maxHeartbeats 600000

local notation "u2" x:max => (some (some x))
local notation "u3" x:max => (some (some (some x)))

private def slice (P : Programs) (i z r : α) : Form α :=
  Core.exist (omegaForm none ⊓ Core.univ ((Core.mem none (u2 r)).iff
    (Core.mem none (some none) ⊓ Core.bex (some none)
      (call P .pair (u2 none) (u3 i) (some none) (some none) none ⊓
        Core.mem none (u3 z)))))

private theorem sliceSpec (C : Context D P) (s : α → M) (i z r : α)
    (n : Num E o) (hi : s i = n.val) (t : M) (ht : setIncl E t o)
    (bits : ∀ j : Num E o, E (D.ops.pair n j).val (s z) ↔ E j.val t) :
    Core.satisfies E (slice P i z r) s ↔ s r = t := by
  simp only [slice,sat_ex,sat_inf,omegaSpec C,sat_all,sat_iff,memClause,sat_bex,
    call_clause,Option.elim,exists_eq_left,hi,subEx (E := E) (o := o)]
  have read (x : M) :
      (E x o ∧ ∃ w : Num E o, Core.satisfies E (P .pair) ![o,n.val,x,x,w.val] ∧
        E w.val (s z)) ↔ E x t := by
    constructor
    · rintro ⟨hx,w,hw,mem⟩
      let j : Num E o := ⟨x,hx⟩
      have eq : w.val = (D.ops.pair n j).val := (C.R .pair n j j _).mp hw
      rw [eq] at mem
      exact (bits j).mp mem
    · intro hx
      let j : Num E o := ⟨x,ht x hx⟩
      exact ⟨j.property,D.ops.pair n j,(C.R .pair n j j _).mpr rfl,(bits j).mpr hx⟩
  simp only [read]
  exact ⟨extSet C.H,fun e x => by rw [e]⟩

private def applyFour (q : TupleForm 4) (y a b r : α) : Form α :=
  Formula.relabel ![y,a,b,r] q

private theorem applyFourSpec (q : TupleForm 4) (s : α → M) (y a b r : α) :
    Core.satisfies E (applyFour q y a b r) s ↔
    Core.satisfies E q ![s y,s a,s b,s r] := by
  let _ := Core.interpret E
  simp only [Core.satisfies,applyFour,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext x
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) x

private def recover (P : Programs) (q : TupleForm 4) (y a b i z : α) : Form α :=
  Core.exist (slice P (some i) (some z) none ⊓
    applyFour q (some y) (some a) (some b) none)

private theorem recoverSpec (C : Context D P) (q : TupleForm 4) (s : α → M)
    (y a b i z : α) (n : Num E o) (hi : s i = n.val) (t : M) (ht : setIncl E t o)
    (bits : ∀ j : Num E o, E (D.ops.pair n j).val (s z) ↔ E j.val t) :
    Core.satisfies E (recover P q y a b i z) s ↔ Core.satisfies E q ![s y,s a,s b,t] := by
  rw [recover,sat_ex]
  refine Iff.trans (b := ∃ w, w = t ∧ Core.satisfies E q ![s y,s a,s b,w]) ?_ (by simp)
  exact exists_congr fun w => (sat_inf _ _ _).trans
    (and_congr (sliceSpec C (fun j : Option α => j.elim w s) (some i) (some z) none n hi t ht bits) (applyFourSpec q _ _ _ _ _))

theorem substitute : Expected.substitute.{u} := by
  intro M _ E o D P V C decoder x hx
  obtain ⟨q,hq⟩ := decoder
  obtain ⟨k,p,v,hv,hp⟩ := hx
  choose a b t ha hb ht dec using fun i => hq (v i) (hv i)
  obtain ⟨z,hz,bits⟩ := (Definability.join E D P C).2 t ht
  -- Each parameter contributes two decoder ordinals and its slice number.
  let m := Fintype.card (Fin k × Fin 3)
  let e : Fin k × Fin 3 ≃ Fin m := Fintype.equivFin _
  let n := fun i : Fin k => D.ops.num i.val
  let row := fun i : Fin k => ![a i,b i,(n i).val]
  let w := fun j : Fin m => row (e.symm j).1 (e.symm j).2
  have hw (j : Fin m) : isOrdSet E (w j) := by
    suffices ∀ i l, isOrdSet E (row i l) from this _ _
    intro i l
    exact Fin.cases (ha i) (Fin.cases (hb i)
      (Fin.cases (natOrd C _ (n i).property) (fun j => Fin.elim0 j))) l
  let slot := fun (i : Fin k) (l : Fin 3) => (e (i,l)).castSucc.castSucc
  let real := (Fin.last m).castSucc
  let out := Fin.last (m+1)
  let rename : Option (Fin k) → Fin (m+2) ⊕ Fin k :=
    fun j => j.elim (.inl out) Sum.inr
  let check := fun i : Fin k => recover P q (Sum.inr i)
    (.inl (slot i 0)) (.inl (slot i 1)) (.inl (slot i 2)) (.inl real)
  let f := Formula.iExs (Fin k) (Formula.relabel rename p ⊓ Formula.iInf check)
  refine ⟨m,f,w,z,hw,hz,?_⟩
  intro y
  let _ := Core.interpret E
  let s : Fin (m+2) → M := Fin.snoc (Fin.snoc w z) y
  have slots (i : Fin k) (l : Fin 3) : s (slot i l) = row i l := by
    simp [s,slot,w]
  have realEq : s real = z := by simp [s,real]
  have outEq : s out = y := by simp [s,out]
  have valid (u : Fin k → M) (i : Fin k) :
      Core.satisfies E (check i) (Sum.elim s u) ↔ u i = v i := by
    refine (recoverSpec C q (Sum.elim s u) (.inr i) (.inl (slot i 0))
      (.inl (slot i 1)) (.inl (slot i 2)) (.inl real) (n i) (slots i 2)
      (t i) (ht i) ?_).trans ?_
    · intro j
      change E _ (s real) ↔ _
      rw [realEq]
      exact bits i j
    · change Core.satisfies E q ![u i,s (slot i 0),s (slot i 1),t i] ↔ _
      rw [slots,slots]
      exact dec i (u i)
  have eqn : Core.satisfies E f s ↔
      ∃ u : Fin k → M, Core.satisfies E p (fun j => j.elim y u) ∧ ∀ i, u i = v i := by
    refine Formula.realize_iExs.trans (exists_congr fun u =>
      Formula.realize_inf.trans (and_congr (Formula.realize_relabel.trans ?_)
        (Formula.realize_iInf.trans (forall_congr' (valid u)))))
    apply iff_of_eq
    unfold Core.satisfies
    congr 1
    funext j
    cases j with
    | none => exact outEq
    | some => rfl
  refine eqn.trans (Iff.trans ?_ (hp y))
  constructor
  · rintro ⟨u,h,hu⟩
    rwa [← funext hu]
  · exact fun h => ⟨v,h,fun _ => rfl⟩

end PC2D1.FND06.RealSubstitution
