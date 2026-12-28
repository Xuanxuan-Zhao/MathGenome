import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.FormulaCodes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_01
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Codes

namespace Codes
theorem node_inj {t x y s a b} : node t x y = node s a b ↔ t = s ∧ x = a ∧ y = b := by
  simp [node, Nat.pair_eq_pair]

theorem var_inj : Function.Injective varCode := by
  rintro (x|x) (y|y) <;> simp [varCode, Nat.pair_eq_pair]

theorem code_inj : Function.Injective code := by
  intro p
  induction p <;> intro q <;> cases q <;>
    simp [code, node_inj, var_inj.eq_iff, show ∀ t x y, node t x y ≠ 0 from
      fun _ _ _ => Nat.succ_ne_zero _, show ∀ t x y, 0 ≠ node t x y from
      fun _ _ _ => Ne.symm (Nat.succ_ne_zero _)] <;> aesop

theorem run_zero (m i j) : run m i j 0 = 0 := by rw [run]

theorem run_node (m i j t x y) : run m i j (node t x y) =
    natOps.branch m i j t x y (run m i j x) (run m i j y) := by
  unfold node
  rw [run]
  simp [Ops.step, Ops.tag, Ops.xArg, Ops.yArg, natOps]

def varResult (m : Test) (i j : ℕ) (a : Var) :=
  match m with
  | .subst => varCode (rename false i j a)
  | .bind => varCode (rename true i j a)
  | _ => varStat m i a

theorem var_eval (m i j a) : natOps.variableStep m i j (varCode a) = varResult m i j a := by
  cases m <;> cases a <;>
    simp [Ops.variableStep, varCode, varResult, varStat, rename, natOps] <;>
    split <;> rfl

theorem num_nat (n) : natOps.num n = n := by induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem run_code (m i j p) : run m i j (code p) = result m i j p := by
  induction p <;>
    simp only [code, run_node, run_zero, *, Ops.branch, var_eval, num_nat] <;>
    cases m <;> simp [natOps, result, stat, varResult, mapVars, code, Ops.mkNode, node, varStat] <;> split <;> simp_all <;> split <;> rfl

theorem recoverVar (x) (h : natOps.variableStep .malformed 0 0 x = 0) :
    ∃ a, varCode a = x := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Nat.pairEquiv.surjective x
  change natOps.variableStep .malformed 0 0 (Nat.pair a b) = 0 at h
  cases a with
  | zero => exact ⟨.inl b,rfl⟩
  | succ n =>
    simp [Ops.variableStep,natOps] at h
    subst b
    exact ⟨.inr n,rfl⟩

theorem recover (c) (h : run .malformed 0 0 c = 0) : ∃ p, code p = c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    cases c with
    | zero => exact ⟨.bot,rfl⟩
    | succ k =>
      obtain ⟨⟨t,l⟩,rfl⟩ := Nat.pairEquiv.surjective k
      obtain ⟨⟨x,y⟩,rfl⟩ := Nat.pairEquiv.surjective l
      change run .malformed 0 0 (node t x y) = 0 at h
      have hx := ih x (Nat.lt_succ_of_le ((Nat.left_le_pair x y).trans (Nat.right_le_pair t _)))
      have hy := ih y (Nat.lt_succ_of_le ((Nat.right_le_pair x y).trans (Nat.right_le_pair t _)))
      rw [run_node] at h
      simp only [Ops.branch,num_nat, show natOps.zero = 0 from rfl,
        show natOps.succ = Nat.succ from rfl, show natOps.max = max from rfl,
        show natOps.sel = fun a b x y => if a = b then x else y from rfl] at h
      split_ifs at h <;> try simp at h
      all_goals subst_vars
      · obtain ⟨a,rfl⟩ := recoverVar _ h.1
        obtain ⟨b,rfl⟩ := recoverVar _ h.2
        exact ⟨.equal a b,rfl⟩
      · obtain ⟨a,rfl⟩ := recoverVar _ h.1
        obtain ⟨b,rfl⟩ := recoverVar _ h.2
        exact ⟨.mem a b,rfl⟩
      · obtain ⟨a,rfl⟩ := recoverVar _ h
        exact ⟨.unary a,rfl⟩
      · obtain ⟨a,rfl⟩ := hx h.1
        obtain ⟨b,rfl⟩ := hy h.2
        exact ⟨.imp a b,rfl⟩
      · obtain ⟨a,rfl⟩ := hx h
        exact ⟨.all a,rfl⟩

theorem clean (p) : stat .malformed 0 p = 0 := by
  have v : ∀ x, varStat .malformed 0 x = 0 := by rintro (_|_) <;> rfl
  induction p <;> simp [stat, *]

end Codes
theorem treeAgreement : Specs.JointFoundations.FND02.treeAgreement_type := by
  refine ⟨code_inj,run_code,fun b n c => ⟨fun h => ?_,?_⟩⟩
  · obtain ⟨p,rfl⟩ := recover c h.1
    exact ⟨p,rfl,by simpa [valid,run_code,result,clean,fits] using h⟩
  · rintro ⟨p,rfl,h⟩
    simpa [valid,run_code,result,clean,fits] using h

namespace Codes
variable {α : Type} {n : ℕ}

theorem level_term (f : α → ℕ) (a : L.Term (α ⊕ Fin n)) :
    varStat .levels 0 (term f a) ≤ n := by
  cases a with
  | func g => cases g
  | var x => cases x with
    | inl => exact Nat.zero_le _
    | inr k => exact k.isLt

theorem plain (f : α → ℕ) (p : L.BoundedFormula α n) : fits false n (tree f p) := by
  have v : ∀ x, varStat .usesUnary 0 x = 0 := by rintro (_|_) <;> rfl
  induction p <;> simp [tree,fits,stat,level_term,v] at *  <;> omega

theorem width {k} (p : L.BoundedFormula (Fin k) n) : stat .width 0 (tree Fin.val p) ≤ k := by
  have v {l} (a : L.Term (Fin k ⊕ Fin l)) : varStat .width 0 (term Fin.val a) ≤ k := by
    cases a with
    | func g => cases g
    | var x => cases x with
      | inl i => exact i.isLt
      | inr => exact Nat.zero_le _
  induction p <;> simp_all [tree,stat]

theorem decodeTerm (a : Var) (h : varStat .levels 0 a ≤ n) :
    ∃ t : L.Term (ℕ ⊕ Fin n), term id t = a := by
  cases a with
  | inl x => exact ⟨.var (.inl x),rfl⟩
  | inr x => exact ⟨.var (.inr ⟨x,h⟩),rfl⟩

theorem decodePlain (n p) (h : fits false n p) :
    ∃ q : L.BoundedFormula ℕ n, tree id q = p := by
  induction p generalizing n <;> simp [fits,stat] at h
  · exact ⟨.falsum,rfl⟩
  · obtain ⟨a,rfl⟩ := decodeTerm _ h.1.1
    obtain ⟨b,rfl⟩ := decodeTerm _ h.1.2
    exact ⟨.equal a b,rfl⟩
  · obtain ⟨a,rfl⟩ := decodeTerm _ h.1.1
    obtain ⟨b,rfl⟩ := decodeTerm _ h.1.2
    exact ⟨.rel symbol ![a,b],rfl⟩
  · rename_i p q ih jh
    obtain ⟨a,rfl⟩ := ih n ⟨h.1.1,.inr h.2.1⟩
    obtain ⟨b,rfl⟩ := jh n ⟨h.1.2,.inr h.2.2⟩
    exact ⟨.imp a b,rfl⟩
  · rename_i p ih
    obtain ⟨a,rfl⟩ := ih (n+1) ⟨by omega,.inr h.2⟩
    exact ⟨.all a,rfl⟩

theorem substTree (p : L.BoundedFormula ℕ n) (i j : ℕ) :
    tree id (p.subst (fun x => .var (if x = i then j else x))) =
    mapVars (rename false i j) (tree id p) := by
  have t {k} (a : L.Term (ℕ ⊕ Fin k)) :
      term id (a.subst (Sum.elim (Term.relabel Sum.inl ∘
        (fun x => (.var (if x = i then j else x) : L.Term ℕ))) (Term.var ∘ Sum.inr))) =
      rename false i j (term id a) := by
    cases a with
    | func g => cases g
    | var x => cases x <;> simp [term,rename]; split <;> rfl
  unfold BoundedFormula.subst
  induction p <;> simp only [BoundedFormula.mapTermRel, tree, mapVars, id_eq, *]

theorem bindTree (p : L.BoundedFormula ℕ n) (i : ℕ) :
    tree id (BoundedFormula.relabel (n := 1)
      (fun x => if x = i then .inr 0 else .inl x) p) =
    mapVars (rename true i 0) (tree id p) := by
  have t {k} (a : L.Term (ℕ ⊕ Fin k)) :
      term id (a.relabel (BoundedFormula.relabelAux (n := 1)
        (fun x => if x = i then .inr 0 else .inl x) k)) =
      rename true i 0 (term id a) := by
    cases a with
    | func g => cases g
    | var x =>
      cases x <;> simp [term,rename,BoundedFormula.relabelAux, Nat.add_comm]; split <;> simp_all
  unfold BoundedFormula.relabel
  induction p <;> simp only [BoundedFormula.mapTermRel, tree, mapVars, *, BoundedFormula.castLE_rfl]
end Codes

theorem formulaAgreement : Specs.JointFoundations.FND02.formulaAgreement_type :=
  ⟨fun {_} f {_} p => plain f p, fun _ p => width p, substTree, bindTree, decodePlain⟩

namespace Codes
open Primrec
variable {X : Type} [Primcodable X] {i j a b c d e : X → ℕ}

theorem prSel (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Primrec fun x => natOps.sel (a x) (b x) (c x) (d x) :=
  Primrec.ite (Primrec.eq.comp ha hb) hc hd

theorem prNode (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => natOps.mkNode (a x) (b x) (c x) :=
  Primrec.succ.comp (Primrec₂.natPair.comp ha (Primrec₂.natPair.comp hb hc))

theorem prVar (m : Test) (hi : Primrec i) (hj : Primrec j) (ha : Primrec a) :
    Primrec fun x => natOps.variableStep m (i x) (j x) (a x) := by
  have l : Primrec fun x => natOps.left (a x) := fst.comp (unpair.comp ha)
  have r : Primrec fun x => natOps.right (a x) := snd.comp (unpair.comp ha)
  have extra : Primrec fun x => natOps.pair (natOps.succ (natOps.left (a x))) natOps.zero :=
    Primrec₂.natPair.comp (Primrec.succ.comp l) (Primrec.const 0)
  cases m <;> simp only [Ops.variableStep]
  all_goals repeat' first | assumption | apply Primrec.const | apply prSel |
    apply Primrec₂.natPair.comp | apply Primrec.succ.comp

theorem prBranch (m : Test) (hi : Primrec i) (hj : Primrec j)
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) (he : Primrec e) :
    Primrec fun x => natOps.branch m (i x) (j x) (a x) (b x) (c x) (d x) (e x) := by
  have l := prVar m hi hj hb
  have r := prVar m hi hj hc
  cases m <;> simp only [Ops.branch]
  all_goals repeat' first | assumption | apply Primrec.const | apply prSel | apply prNode |
    apply Primrec.nat_max.comp | apply Primrec.succ.comp | apply Primrec.pred.comp

def listStep (m : Test) (p : ℕ × ℕ) (l : List ℕ) :=
  some (natOps.step m p.1 p.2 l.length (l.getD (natOps.xArg l.length) 0)
    (l.getD (natOps.yArg l.length) 0))

theorem prListStep (m : Test) : Primrec₂ (listStep m) := by
  let X := (ℕ × ℕ) × List ℕ
  have len : Primrec (fun p : X => p.2.length) := list_length.comp snd
  have k := Primrec.unpair.comp (Primrec.pred.comp len)
  have t : Primrec (fun p : X => natOps.tag p.2.length) := fst.comp k
  have u := Primrec.unpair.comp (snd.comp k)
  have x : Primrec (fun p : X => natOps.xArg p.2.length) := fst.comp u
  have y : Primrec (fun p : X => natOps.yArg p.2.length) := snd.comp u
  have b := prBranch m (fst.comp fst) (snd.comp fst) t x y
    ((list_getD 0).comp snd x) ((list_getD 0).comp snd y)
  exact Primrec.option_some_iff.mpr (prSel len (const 0) (const 0) b)

theorem prRun (m : Test) : Primrec₂ (fun p : ℕ × ℕ => run m p.1 p.2) := by
  apply Primrec.nat_strong_rec _ (prListStep m)
  intro p n
  unfold listStep
  simp only [List.length_map,List.length_range]
  cases n with
  | zero => rw [run_zero]; rfl
  | succ n =>
    have h (k : ℕ) (hk : k ≤ n) :
        ((List.range (n+1)).map (run m p.1 p.2)).getD k 0 = run m p.1 p.2 k := by
      simp [List.getD_eq_getElem?_getD,Nat.lt_succ_of_le hk]
    erw [h _ ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _)),
        h _ ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))]
    congr 1
    exact (run.eq_2 _ _ _ _).symm
end Codes

theorem primitiveCodes : Specs.JointFoundations.FND02.primitiveCodes_type := by
  refine ⟨Primrec₂.natPair, Primrec.unpair, fun t => ?_, fun m => ?_⟩
  · exact Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const t) Primrec₂.natPair)
  · exact (prRun m).comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)

namespace Codes.Machine.Laws
variable {M : Type w} {E : M → M → Prop} {o : M} {D : Machine E o}
variable (H : D.Laws)
include H

local notation "η" => D.ops.num
theorem inject : Function.Injective η := by
  have nz (n : ℕ) : η (n+1) ≠ η 0 := by
    intro e
    have h : E (η n).val (η (n+1)).val := (H.next (η n) _).mpr (.inr rfl)
    rw [e] at h
    exact H.empty _ h
  intro i j
  induction i generalizing j with
  | zero => cases j with
    | zero => simp
    | succ j => exact fun e => (nz j e.symm).elim
  | succ i ih => cases j with
    | zero => exact fun e => (nz i e).elim
    | succ j =>
      intro h
      apply congrArg Nat.succ
      apply ih
      exact (H.predSucc _).symm.trans ((congrArg D.ops.pred h).trans (H.predSucc _))

theorem lt_num (i j) : E (η i).val (η j).val ↔ i < j := by
  induction j with
  | zero => exact iff_of_false (H.empty _) (Nat.not_lt_zero _)
  | succ j ih =>
    change E _ (D.ops.succ (η j)).val ↔ _
    rw [H.next, ih, Subtype.val_inj, H.inject.eq_iff]
    omega

theorem left_num (n) : D.ops.left (η n) = η (natOps.left n) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Nat.pairEquiv.surjective n
  change D.ops.left (η (Nat.pair a b)) = η (Nat.pair a b).unpair.1
  rw [← H.standardPair,H.fst,Nat.unpair_pair]

theorem right_num (n) : D.ops.right (η n) = η (natOps.right n) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Nat.pairEquiv.surjective n
  change D.ops.right (η (Nat.pair a b)) = η (Nat.pair a b).unpair.2
  rw [← H.standardPair,H.snd,Nat.unpair_pair]

theorem pred_num (n) : D.ops.pred (η n) = η (natOps.pred n) := by
  cases n with
  | zero => exact H.predZero
  | succ n => exact H.predSucc _

theorem max_num (i j) : D.ops.max (η i) (η j) = η (natOps.max i j) := by
  change _ = η (max i j)
  by_cases h : i < j
  · rw [max_eq_right h.le]
    exact (H.maximum _ _).1 ((H.lt_num i j).mpr h)
  · rw [max_eq_left (le_of_not_gt h)]
    exact (H.maximum _ _).2 (mt (H.lt_num i j).mp h)

theorem sel_num (i j x y) : D.ops.sel (η i) (η j) (η x) (η y) = η (natOps.sel i j x y) := by
  change _ = η (if i = j then x else y)
  split
  · exact (H.select _ _ _ _).1 (congrArg _ ‹_›)
  · exact (H.select _ _ _ _).2 (mt H.inject.eq_iff.mp ‹_›)

omit H in
theorem succ_num (A : Ops (Num E o)) (i) : A.succ (A.num i) = A.num (natOps.succ i) := rfl

omit H in
theorem zero_num (A : Ops (Num E o)) : A.zero = A.num 0 := rfl

theorem var_num (m i j a) : D.ops.variableStep m (η i) (η j) (η a) =
    η (natOps.variableStep m i j a) := by
  cases m <;> simp only [Ops.variableStep,H.left_num,H.right_num,zero_num D.ops,
    succ_num,H.standardPair,H.sel_num] <;> rfl

theorem branch_num (m i j t x y u v) : D.ops.branch m (η i) (η j) (η t) (η x) (η y) (η u) (η v) =
    η (natOps.branch m i j t x y u v) := by
  cases m <;> simp only [Ops.branch,Ops.mkNode,H.var_num,H.max_num,zero_num D.ops,
    H.pred_num,succ_num,H.standardPair,H.sel_num,num_nat] <;> rfl

theorem compute_num (m i j c) : D.compute m (η i) (η j) (η c) = η (run m i j c) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    rw [H.recursion]
    cases c with
    | zero =>
      rw [run_zero]
      exact (H.select _ _ _ _).1 rfl
    | succ n =>
      simp only [Ops.step,Ops.tag,Ops.xArg,Ops.yArg,H.pred_num,H.left_num,H.right_num]
      erw [(H.select _ _ _ _).2 (show η (n+1) ≠ η 0 from mt H.inject.eq_iff.mp (Nat.succ_ne_zero n))]
      erw [ih _ (Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le n))),
        ih _ (Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le n)))]
      rw [H.branch_num,run]
      rfl

theorem accept_num (b n c) : D.accepts b (η n) (η c) ↔ valid b n c := by
  simp only [accepts,valid,zero_num D.ops,H.compute_num,H.inject.eq_iff,H.lt_num,not_lt]

theorem section_num (b c) : D.sectionOK b (η c) ↔
    valid b 0 c.unpair.2 ∧ run .width 0 0 c.unpair.2 ≤ c.unpair.1 + 1 := by
  simp only [sectionOK,zero_num D.ops,H.left_num,H.right_num,H.accept_num,H.compute_num,
    succ_num,H.lt_num,not_lt]
  rfl

theorem onto [Nonempty M] (Z : modelsZF E) (ho : leastInductive E o)
    (wf : WellFounded E) : Function.Surjective η := by
  rintro ⟨x,hx⟩
  induction x using wf.induction with
  | h x ih =>
    have ext := (extensionalitySemantics E).mp (Z _ (by simp [memZF]))
    rcases ((omegaOrder E Z o ho).2 x hx).2.2.1 with h|⟨i,hi,s⟩
    · exact ⟨0,Subtype.ext (ext _ _ fun t => iff_of_false (H.empty t) (h t))⟩
    obtain ⟨n,e⟩ := ih i ((s i).mpr (.inr rfl)) hi
    refine ⟨n+1,Subtype.ext (ext _ _ fun t => ?_)⟩
    exact (H.next (η n) t).trans (by rw [e]; exact (s t).symm)

end Codes.Machine.Laws

theorem standardCodes : Specs.JointFoundations.FND02.standardCodes_type.{w} := by
  intro M _ E Z o ho D H
  refine ⟨H.compute_num,H.accept_num,H.section_num,?_⟩
  intro wf b n c
  obtain ⟨k,rfl⟩ := H.onto Z ho wf c
  rw [H.accept_num,treeAgreement.2.2]
  simp only [H.inject.eq_iff]

namespace Codes
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
  {P : Instr → TupleForm 5} {α : Type}

def call (P : Instr → TupleForm 5) (s : Instr) (o i j c y : α) : Form α :=
  Formula.relabel ![o,i,j,c,y] (P s)

theorem call_clause (v : α → M) (s : Instr) (a i j c y : α) :
    Core.satisfies E (call P s a i j c y) v ↔ Core.satisfies E (P s) ![v a,v i,v j,v c,v y] := by
  let _ := interpret E
  simp only [Core.satisfies,call,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext x
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))))) x

theorem sat_inf (v : α → M) (p q : Form α) :
    Core.satisfies E (p ⊓ q) v ↔ Core.satisfies E p v ∧ Core.satisfies E q v := by
  let _ := interpret E
  exact Formula.realize_inf

theorem sat_ex (v : α → M) (p : Form (Option α)) :
    Core.satisfies E (exist p) v ↔ ∃ x, Core.satisfies E p (fun i => i.elim x v) := by
  let _ := interpret E
  exact existClause v p

theorem sat_not (v : α → M) (p : Form α) :
    Core.satisfies E p.not v ↔ ¬ Core.satisfies E p v := Iff.rfl

local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

def acceptForm (P : Instr → TupleForm 5) (b : Bool) (o z n c : α) : Form α :=
  call P (.test .malformed) o z z c z ⊓
    (exist (call P (.test .levels) (↑₁ o) (↑₁ z) (↑₁ z) (↑₁ c) none ⊓
      (mem (↑₁ n) none).not) ⊓
    (if b then Core.eq z z else call P (.test .usesUnary) o z z c z))

theorem accepts_clause (R : D.represents P) (b : Bool) (v : α → M) (a z n c : α)
    (k x : Num E o) (ha : v a = o) (hz : v z = D.ops.zero.val)
    (hn : v n = k.val) (hc : v c = x.val) :
    Core.satisfies E (acceptForm P b a z n c) v ↔ D.accepts b k x := by
  have eqz : Core.satisfies E (Core.eq z z) v ↔ True := iff_true_intro (show v z = v z from rfl)
  unfold Machine.represents at R
  cases b <;> simp only [acceptForm,sat_inf,sat_ex,sat_not,call_clause,memClause,
    Option.elim,ha,hz,hn,hc,R,Machine.exec,Machine.accepts,Subtype.val_inj] <;>
    simp [eq_comm,call_clause,eqz,ha,hz,hc,R,Machine.exec,Subtype.val_inj]

def sectionForm (P : Instr → TupleForm 5) (b : Bool) (o z c : α) : Form α :=
  exist (call P .left (↑₁ o) (↑₁ z) (↑₁ z) (↑₁ c) none ⊓
    exist (call P .right (↑₂ o) (↑₂ z) (↑₂ z) (↑₂ c) none ⊓
      (acceptForm P b (↑₂ o) (↑₂ z) (↑₂ z) none ⊓
        exist (call P (.test .width) (↑₃ o) (↑₃ z) (↑₃ z) (some none) none ⊓
          (exist (successor (some (some (some none))) none ⊓ mem none (some none))).not))))

theorem section_clause (Z : modelsZF E) (H : D.Laws) (R : D.represents P)
    (b : Bool) (v : α → M) (a z c : α) (x : Num E o)
    (ha : v a = o) (hz : v z = D.ops.zero.val) (hc : v c = x.val) :
    Core.satisfies E (sectionForm P b a z c) v ↔ D.sectionOK b x := by
  have succ (w : Option (Option (Option (Option α))) → M) :
      Core.satisfies E (successor (some (some (some none))) none) w ↔
      nextSet E (w (some (some (some none)))) (w none) := by
    let _ := interpret E
    simp only [Core.satisfies,Core.successor,univClause,Formula.realize_iff,Formula.realize_sup,
      Option.elim,nextSet]
    rfl
  have W := R (.test .width) D.ops.zero D.ops.zero (D.ops.right x)
  have Lf := R .left D.ops.zero D.ops.zero x
  have Rt := R .right D.ops.zero D.ops.zero x
  simp only [sectionForm,sat_inf,sat_ex,sat_not,call_clause,memClause,succ,Option.elim,
    ha,hz,hc,Lf,Rt,W,Machine.exec,exists_eq_left]
  rw [accepts_clause R b _ (↑₂ a) (↑₂ z) (↑₂ z) none D.ops.zero (D.ops.right x) (by exact ha) (by exact hz) (by exact hz) (by rfl)]
  unfold Machine.sectionOK
  apply and_congr_right'
  apply not_congr
  constructor
  · rintro ⟨y,hy,ey⟩
    have e := (extensionalitySemantics E).mp (Z _ (by simp [memZF])) y _
      (fun t => (hy t).trans (H.next (D.ops.left x) t).symm)
    rwa [← e]
  · exact fun h => ⟨_,H.next _,h⟩

theorem separateCodes (Z : modelsZF E) (H : D.Laws) (R : D.represents P) : D.codeSets := by
  intro b
  constructor
  · intro n
    obtain ⟨S,hS,_⟩ := exactSubset E Z
      (acceptForm P b (some 0) (some 1) (some 2) none) ![o,D.ops.zero.val,n.val] o
    refine ⟨S,fun x => (hS x).trans ⟨fun ⟨hx,h⟩ => ⟨hx,?_⟩,?_⟩⟩
    · exact (accepts_clause R b _ _ _ _ _ n ⟨x,hx⟩ rfl rfl rfl rfl).mp h
    · rintro ⟨hx,h⟩
      exact ⟨hx,(accepts_clause R b _ _ _ _ _ n ⟨x,hx⟩ rfl rfl rfl rfl).mpr h⟩
  · obtain ⟨S,hS,_⟩ := exactSubset E Z
      (sectionForm P b (some 0) (some 1) none) ![o,D.ops.zero.val] o
    refine ⟨S,fun x => (hS x).trans ⟨fun ⟨hx,h⟩ => ⟨hx,?_⟩,?_⟩⟩
    · exact (section_clause Z H R b _ _ _ _ ⟨x,hx⟩ rfl rfl rfl).mp h
    · rintro ⟨hx,h⟩
      exact ⟨hx,(section_clause Z H R b _ _ _ _ ⟨x,hx⟩ rfl rfl rfl).mpr h⟩
end Codes
end JointFoundations.FND02

namespace JointFoundations.FND02.Codes
open Core Core.Omega
open private recFormula recSpec restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

abbrev Step (k : ℕ) := Form (Option (Option (Fin k)))

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M}
  {k : ℕ} {α : Type}

theorem sat_apply (p : Step k) (x y : α) (u : Fin k → α) (s : α → M) :
    Core.satisfies E (Core.applyReplacement p x y u) s ↔ instanceRel E p (s ∘ u) (s x) (s y) := by
  let _ := Core.interpret E
  simp only [Core.satisfies,instanceRel,Core.applyReplacement,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with (_|_|i) <;> rfl

theorem sat_all (v : α → M) (p : Form (Option α)) :
    Core.satisfies E (Core.univ p) v ↔ ∀ x, Core.satisfies E p (fun i => i.elim x v) := by
  let _ := Core.interpret E
  exact univClause v p

theorem sat_imp (v : α → M) (p q : Form α) :
    Core.satisfies E (p.imp q) v ↔ (Core.satisfies E p v → Core.satisfies E q v) := Iff.rfl

theorem sat_or (v : α → M) (p q : Form α) :
    Core.satisfies E (p ⊔ q) v ↔ Core.satisfies E p v ∨ Core.satisfies E q v := by
  let _ := Core.interpret E
  exact Formula.realize_sup

theorem sat_eq (v : α → M) (x y : α) :
    Core.satisfies E (Core.eq x y) v ↔ v x = v y := Iff.rfl

def single (p : Step k) (x y : α) (v : Fin k → α) :=
  Core.applyReplacement p x y v ⊓
    Core.univ ((Core.applyReplacement p (some x) none (some ∘ v)).imp (Core.eq none (some y)))

theorem single_spec (p : Step k) (x y : α) (v : Fin k → α) (s : α → M) :
    Core.satisfies E (single p x y v) s ↔
    instanceRel E p (s ∘ v) (s x) (s y) ∧ ∀ t, instanceRel E p (s ∘ v) (s x) t → t = s y := by
  simp only [single,sat_inf,sat_apply,sat_all,sat_imp,sat_eq]
  rfl

/-- Totalize an update on arbitrary histories, even those containing junk. -/
def total (p : Step k) : Step (k+1) :=
  single p (some none) none (fun i => some (some i.succ)) ⊔
  (Core.eq none (some (some 0)) ⊓
    (Core.exist (single p (some (some none)) none (fun i => some (some (some i.succ))))).not)

theorem total_spec (p : Step k) (a : M) (v : Fin k → M) (r y : M) :
    instanceRel E (total p) (Fin.cons a v) r y ↔
    (instanceRel E p v r y ∧ ∀ t, instanceRel E p v r t → t = y) ∨
    (y = a ∧ ¬ ∃! t, instanceRel E p v r t) := by
  unfold instanceRel
  simp only [total,sat_or,sat_inf,sat_eq,sat_not,sat_ex,single_spec,instanceRel,
    Function.comp_def,Option.elim,Fin.cons_zero,Fin.cons_succ]
  rfl

theorem total_unique (p : Step k) (a : M) (v : Fin k → M) (r : M) :
    ∃! y, instanceRel E (total p) (Fin.cons a v) r y := by
  by_cases h : ∃! y, instanceRel E p v r y
  · obtain ⟨y,hy,u⟩ := h
    refine ⟨y,(total_spec ..).mpr (.inl ⟨hy,u⟩),fun z hz => ?_⟩
    rcases (total_spec ..).mp hz with t|t
    · exact u z t.1
    · exact (t.2 ⟨y,hy,u⟩).elim
  · refine ⟨a,(total_spec ..).mpr (.inr ⟨rfl,h⟩),fun z hz => ?_⟩
    rcases (total_spec ..).mp hz with t|t
    · exact (h ⟨z,t⟩).elim
    · exact t.1

def iteration (p : Step k) (a o x y : α) (u : Fin k → α) :=
  Core.exist (Core.applyReplacement (recFormula (total p)) (some o) none
    (Fin.cons (some a) (Fin.cons (some a) (some ∘ u))) ⊓ Core.eval none (some x) (some y))

theorem iteration_spec (p : Step k) (a d x y : α) (u : Fin k → α) (s : α → M) :
    Core.satisfies E (iteration p a d x y u) s ↔
    ∃ f, historyRec E (total p) (Fin.cons (s a) (s ∘ u)) (s a) (s d) f ∧
      graphValue E f (s x) (s y) := by
  rw [iteration,sat_ex]
  apply exists_congr
  intro f
  rw [sat_inf,sat_apply,← recSpec]
  have h : (fun i : Option α => i.elim f s) ∘
      Fin.cons (some a) (Fin.cons (some a) (some ∘ u)) = Fin.cons (s a) (Fin.cons (s a) (s ∘ u)) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> simp
  rw [h]
  exact and_congr_right' ((graphFormulas E (fun i : Option α => i.elim f s)
    none (some x) (some y)).2.1)

def Iterates (E : M → M → Prop) (o a : M) (p : Step k) (v : Fin k → M)
    (x y : M) := ∃ f, historyRec E (total p) (Fin.cons a v) a o f ∧ graphValue E f x y

theorem iterateNat (Z : modelsZF E) (ho : leastInductive E o)
    (a : Num E o) (p : Step k) (v : Fin k → M)
    (closed : ∀ r y, instanceRel E p v r y → E y o) :
    ∃ F : Num E o → Num E o,
      (∀ (x : Num E o) y, Iterates E o a.val p v x.val y ↔ y = (F x).val) ∧
      (∀ x : Num E o, voidSet E x.val → F x = a) ∧
      ∀ x : Num E o, ¬ voidSet E x.val → ∃ r, graphOn E r x.val ∧
        (∀ i : Num E o, E i.val x.val → graphValue E r i.val (F i).val) ∧
        ∀ y, instanceRel E p v r y → (∀ z, instanceRel E p v r z → z = y) → (F x).val = y := by
  obtain ⟨f,hf,u⟩ := (omegaRecursion E Z o ho (total p) (Fin.cons a.val v) a.val
    (fun _ _ _ r _ => total_unique p a.val v r)).2.1
  have vals (x : Num E o) : ∃ y : Num E o, graphValue E f x.val y.val := by
    obtain ⟨y,hy,r,_,h⟩ := hf.2 _ x.property
    refine ⟨⟨y,?_⟩,hy⟩
    rcases h with h|h
    · rw [h.2]; exact a.property
    rcases (total_spec ..).mp h.2 with h|h
    · exact closed r y h.1
    · rw [h.1]; exact a.property
  choose F hF using vals
  have unique (x : Num E o) (y : M) (h : graphValue E f x.val y) : y = (F x).val :=
    (hf.1.1.2 x.val x.property).unique h (hF x)
  refine ⟨F,fun x y => ⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨g,hg,h⟩
    rw [u _ hg] at h
    exact unique x y h
  · rintro rfl
    exact ⟨f,hf,hF x⟩
  · intro x hx
    obtain ⟨y,hy,r,_,h⟩ := hf.2 _ x.property
    exact Subtype.ext ((unique x y hy).symm.trans ((h.resolve_right (fun t => t.1 hx)).2))
  · intro x hx
    obtain ⟨y,hy,r,hr,h⟩ := hf.2 _ x.property
    refine ⟨r,restrOn Z hf.1 ((omegaOrder E Z o ho).1 _ x.property) hr,?_,?_⟩
    · intro i hi
      obtain ⟨z,hz,kz⟩ := hF i
      exact ⟨z,(hr z).mpr ⟨hz,i.val,hi,_,kz⟩,kz⟩
    · intro t ht ut
      have st := (h.resolve_left (fun q => hx q.1)).2
      exact (unique x y hy).symm.trans ((total_unique (E := E) p a.val v r).unique st
        ((total_spec ..).mpr (.inl ⟨ht,ut⟩)))

/-- Course-of-values update. Only the two indicated child values are needed. -/
def LocalStep (E : M → M → Prop) (o : M) (A : Ops (Num E o)) (m : Test)
    (i j : Num E o) (p : Step k) (v : Fin k → M) :=
  (∀ r y, instanceRel E p v r y → E y o) ∧
  ∀ (c : Num E o), ¬ voidSet E c.val → ∀ r, graphOn E r c.val →
    ∀ u w : Num E o, graphValue E r (A.xArg c).val u.val →
      graphValue E r (A.yArg c).val w.val →
      ∀ y, instanceRel E p v r y ↔ y = (A.step m i j c u w).val

theorem foldNat (Z : modelsZF E) (ho : leastInductive E o) (A : Ops (Num E o))
    (empty : voidSet E A.zero.val)
    (sel : ∀ u v, A.sel A.zero A.zero u v = u)
    (smaller : ∀ c : Num E o, ¬ voidSet E c.val → E (A.xArg c).val c.val ∧ E (A.yArg c).val c.val)
    (m : Test) (i j : Num E o) (p : Step k) (v : Fin k → M)
    (localStep : LocalStep E o A m i j p v) :
    ∃ F : Num E o → Num E o,
      (∀ (x : Num E o) y, Iterates E o A.zero.val p v x.val y ↔ y = (F x).val) ∧
      ∀ c, F c = A.step m i j c (F (A.xArg c)) (F (A.yArg c)) := by
  obtain ⟨F,hF,b,s⟩ := iterateNat Z ho A.zero p v localStep.1
  refine ⟨F,hF,fun c => ?_⟩
  by_cases h : voidSet E c.val
  · have e : c = A.zero := Subtype.ext ((extensionalitySemantics E).mp
      (Z _ (by simp [memZF])) _ _ (fun t => iff_of_false (h t) (empty t)))
    rw [b c h,e,Ops.step,sel]
  obtain ⟨r,hr,vals,eqn⟩ := s c h
  have iff := localStep.2 c h r hr _ _ (vals _ (smaller c h).1) (vals _ (smaller c h).2)
  exact Subtype.ext (eqn _ ((iff _).mpr rfl) (fun z => (iff z).mp))
end JointFoundations.FND02.Codes

namespace JointFoundations.FND02.Codes
open Core Core.Omega
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M} {α : Type}

structure Arithmetic (E : M → M → Prop) (o : M) where
  A : Ops (Num E o)
  empty : voidSet E A.zero.val
  next : ∀ x : Num E o, nextSet E x.val (A.succ x).val
  predZero : A.pred A.zero = A.zero
  predSucc : ∀ x, A.pred (A.succ x) = x
  maximum : ∀ x y : Num E o, (E x.val y.val → A.max x y = y) ∧
    (¬ E x.val y.val → A.max x y = x)
  select : ∀ x y a b, (x = y → A.sel x y a b = a) ∧
    (x ≠ y → A.sel x y a b = b)
  fst : ∀ x y, A.left (A.pair x y) = x
  snd : ∀ x y, A.right (A.pair x y) = y
  rebuild : ∀ c, A.pair (A.left c) (A.right c) = c
  bounds : ∀ x y, ¬ E (A.pair x y).val x.val ∧ ¬ E (A.pair x y).val y.val
  standardPair : ∀ i j, A.pair (A.num i) (A.num j) = A.num (Nat.pair i j)

theorem Arithmetic.smaller (B : Arithmetic E o) (Z : modelsZF E) (ho : leastInductive E o)
    (c : Num E o) (h : ¬ voidSet E c.val) :
    E (B.A.xArg c).val c.val ∧ E (B.A.yArg c).val c.val := by
  have le (x : Num E o) :
      (E (B.A.left x).val x.val ∨ B.A.left x = x) ∧
      (E (B.A.right x).val x.val ∨ B.A.right x = x) := by
    have k := B.bounds (B.A.left x) (B.A.right x)
    rw [B.rebuild] at k
    have cmp (y : Num E o) (hy : ¬ E x.val y.val) : E y.val x.val ∨ y = x := by
      rcases ((omegaOrder E Z o ho).2 _ x.property).2.2.2.1 _ y.property with l|l|l
      · exact .inl l
      · exact .inr (Subtype.ext l)
      · exact (hy l).elim
    exact ⟨cmp _ k.1, cmp _ k.2⟩
  obtain ⟨n,hn,s⟩ := (((omegaOrder E Z o ho).2 _ c.property).2.2.1.resolve_left h)
  have e : c = B.A.succ ⟨n,hn⟩ := Subtype.ext ((extensionalitySemantics E).mp
    (Z _ (by simp [memZF])) _ _ (fun t => (s t).trans (B.next ⟨n,hn⟩ t).symm))
  have memPred : E (B.A.pred c).val c.val := by
    rw [e,B.predSucc]
    exact (B.next _ _).mpr (.inr rfl)
  have below {x y : Num E o} (l : E x.val y.val ∨ x = y) (h' : E y.val c.val) :
      E x.val c.val := by
    rcases l with l|rfl
    · exact ((omegaOrder E Z o ho).2 _ c.property).1 _ h' _ l
    · exact h'
  have r := below (le _).2 memPred
  exact ⟨below (le _).1 r,below (le _).2 r⟩

def runForm (p : Step 4) : TupleForm 5 :=
  Core.exist (Core.empty none ⊓ iteration p none (some 0) (some 3) (some 4)
    ![some 0,none,some 1,some 2])

theorem runForm_spec (Z : modelsZF E) (B : Arithmetic E o) (p : Step 4)
    (i j c : Num E o) (y : M) :
    Core.satisfies E (runForm p) ![o,i.val,j.val,c.val,y] ↔
    Iterates E o B.A.zero.val p ![o,B.A.zero.val,i.val,j.val] c.val y := by
  have emp (s : Option (Fin 5) → M) : Core.satisfies E (Core.empty none) s ↔ voidSet E (s none) := by
    rw [Core.empty,sat_all]
    exact forall_congr' fun x => Iff.rfl
  simp only [runForm,sat_ex,sat_inf,emp,iteration_spec]
  let v := ![o,i.val,j.val,c.val,y]
  have vv (z : M) : (fun t : Option (Fin 5) => t.elim z v) ∘
      ![some 0,none,some 1,some 2] = ![o,z,i.val,j.val] := by
    funext x
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun k => Fin.elim0 k)))) x
  constructor
  · rintro ⟨z,hz,h⟩
    change voidSet E z at hz
    have e : z = B.A.zero.val := (extensionalitySemantics E).mp
      (Z _ (by simp [memZF])) _ _ (fun t => iff_of_false (hz t) (B.empty t))
    subst z
    rw [← vv]
    exact h
  · intro h
    rw [← vv] at h
    exact ⟨_,B.empty,h⟩

def PairForms (B : Arithmetic E o) (Q : Instr → TupleForm 5) :=
  ∀ (i j c : Num E o) y,
    (Core.satisfies E (Q .pair) ![o,i.val,j.val,c.val,y] ↔ y = (B.A.pair i j).val) ∧
    (Core.satisfies E (Q .left) ![o,i.val,j.val,c.val,y] ↔ y = (B.A.left c).val) ∧
    (Core.satisfies E (Q .right) ![o,i.val,j.val,c.val,y] ↔ y = (B.A.right c).val)

def programs (Q : Instr → TupleForm 5) (p : Test → Step 4) : Instr → TupleForm 5
  | .test m => runForm (p m)
  | s => Q s

theorem assemble (Z : modelsZF E) (ho : leastInductive E o)
    (B : Arithmetic E o) (Q : Instr → TupleForm 5) (q : PairForms B Q)
    (p : Test → Step 4)
    (hp : ∀ m (i j : Num E o), LocalStep E o B.A m i j (p m) ![o,B.A.zero.val,i.val,j.val]) :
    ∃ D : Machine E o, D.Laws ∧ D.represents (programs Q p) ∧ D.codeSets := by
  have f (m) (i j : Num E o) := foldNat Z ho B.A B.empty
    (fun u v => (B.select _ _ u v).1 rfl) (B.smaller Z ho) m i j _ _ (hp m i j)
  choose F hF using f
  let D : Machine E o := ⟨B.A,F⟩
  have H : D.Laws := ⟨B.empty,B.next,B.predZero,B.predSucc,B.maximum,B.select,
    B.fst,B.snd,B.rebuild,B.bounds,B.standardPair,fun m i j => (hF m i j).2⟩
  have R : D.represents (programs Q p) := by
    intro s i j c y
    cases s with
    | pair => exact (q i j c y).1
    | left => exact (q i j c y).2.1
    | right => exact (q i j c y).2.2
    | test m => exact (runForm_spec Z B _ i j c y).trans ((hF m i j).1 c y)
  exact ⟨D,H,R,separateCodes Z H R⟩
end JointFoundations.FND02.Codes

namespace JointFoundations.FND02.Codes.Compiler
open Core Core.Omega
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M}
  {α : Type} {B : Arithmetic E o} {Q : Instr → TupleForm 5}

/-- Free slots for omega, zero, two numerical inputs, and the history. -/
abbrev Expr := ∀ {α : Type}, (Fin 5 → α) → α → Form α

def arg (i : Fin 5) : Expr := fun v y => Core.eq y (v i)
def index : Expr := fun v y => Core.domain (v 4) y

def letE (p : Expr) (f : ∀ {α : Type}, (Fin 5 → α) → α → α → Form α) : Expr :=
  fun v y => Core.exist (p (some ∘ v) none ⊓ f (some ∘ v) none (some y))

def readAt (p : Expr) : Expr := letE p fun v x y => Core.eval (v 4) x y

def op₂ (p q : Expr) (f : ∀ {α : Type}, (Fin 5 → α) → α → α → α → Form α) : Expr :=
  letE p fun v x y => Core.exist (q (some ∘ v) none ⊓ f (some ∘ v) (some x) none (some y))

def condE (p q a b : Expr) : Expr :=
  op₂ p q fun v x z y => (Core.eq x z ⊓ a v y) ⊔ ((Core.eq x z).not ⊓ b v y)

def ops (Q : Instr → TupleForm 5) : Ops Expr where
  zero := arg 1
  succ p := letE p fun _ x y => Core.successor x y
  pred p := letE p fun v x y => (Core.eq x (v 1) ⊓ Core.eq y (v 1)) ⊔
    (Core.mem y (v 0) ⊓ Core.successor y x)
  pair p q := op₂ p q fun v x z y => call Q .pair (v 0) x z (v 1) y
  left p := letE p fun v x y => call Q .left (v 0) (v 1) (v 1) x y
  right p := letE p fun v x y => call Q .right (v 0) (v 1) (v 1) x y
  max p q := op₂ p q fun _ x z y => (Core.mem x z ⊓ Core.eq y z) ⊔
    ((Core.mem x z).not ⊓ Core.eq y x)
  sel := condE

def Value (E : M → M → Prop) (ρ : Fin 5 → M) (p : Expr) (x : M) :=
  ∀ (α : Type) (s : α → M) (v : Fin 5 → α), s ∘ v = ρ → ∀ y,
    Core.satisfies E (p v y) s ↔ s y = x

variable {ρ : Fin 5 → M} {p q : Expr} {x z : M}

theorem let_spec (hp : Value E ρ p x)
    (f : ∀ {α : Type}, (Fin 5 → α) → α → α → Form α)
    (s : α → M) (v : Fin 5 → α) (h : s ∘ v = ρ) (y : α) :
    Core.satisfies E (letE p f v y) s ↔
    Core.satisfies E (f (some ∘ v) none (some y)) (fun i => i.elim x s) := by
  rw [letE,sat_ex]
  have aux (a : M) : Core.satisfies E (p (some ∘ v) none)
      (fun i : Option α => i.elim a s) ↔ a = x := hp _ (fun i : Option α => i.elim a s) (some ∘ v) h none
  simp only [sat_inf,aux,exists_eq_left]

theorem binary_spec (hp : Value E ρ p x) (hq : Value E ρ q z)
    (f : ∀ {α : Type}, (Fin 5 → α) → α → α → α → Form α)
    (s : α → M) (v : Fin 5 → α) (h : s ∘ v = ρ) (y : α) :
    Core.satisfies E (op₂ p q f v y) s ↔
    Core.satisfies E (f (some ∘ some ∘ v) (some none) none (some (some y)))
      (fun i => i.elim z (fun j => j.elim x s)) := by
  rw [op₂,let_spec hp _ _ _ h,sat_ex]
  have aux (a : M) : Core.satisfies E (q (some ∘ some ∘ v) none)
      (fun i : Option (Option α) => i.elim a (fun j => j.elim x s)) ↔ a = z :=
    hq _ (fun i : Option (Option α) => i.elim a (fun j => j.elim x s)) (some ∘ some ∘ v) h none
  simp only [sat_inf,aux,exists_eq_left]

theorem sat_succ (s : α → M) (x y : α) :
    Core.satisfies E (Core.successor x y) s ↔ nextSet E (s x) (s y) := by
  let _ := Core.interpret E
  simp only [Core.satisfies,Core.successor,univClause,Formula.realize_iff,
    Formula.realize_sup,nextSet]
  rfl

structure Env (B : Arithmetic E o) (Q : Instr → TupleForm 5) (ρ : Fin 5 → M) : Prop where
  zf : modelsZF E
  forms : PairForms B Q
  om : ρ 0 = o
  zero : ρ 1 = B.A.zero.val

variable {a b : Num E o} (H : Env B Q ρ)
include H

theorem valueZero : Value E ρ (ops Q).zero B.A.zero.val := by
  intro α s v h y
  exact (sat_eq s y (v 1)).trans (by rw [← H.zero,← h]; rfl)

theorem valueSucc (hp : Value E ρ p a.val) :
    Value E ρ ((ops Q).succ p) (B.A.succ a).val := by
  intro α s v h y
  simp only [ops,let_spec hp _ s v h,sat_succ,Option.elim]
  exact ⟨fun k => (extensionalitySemantics E).mp (H.zf _ (by simp [memZF])) _ _
    (fun t => (k t).trans (B.next a t).symm),fun e => e.symm ▸ B.next a⟩

theorem valueLeft (hp : Value E ρ p a.val) :
    Value E ρ ((ops Q).left p) (B.A.left a).val := by
  intro α s v h y
  have l (k) : s (v k) = ρ k := congrFun h k
  simp only [ops,let_spec hp _ s v h,call_clause,Function.comp_apply,Option.elim,l,H.om,H.zero]
  exact (H.forms _ _ _ _).2.1

theorem valueRight (hp : Value E ρ p a.val) :
    Value E ρ ((ops Q).right p) (B.A.right a).val := by
  intro α s v h y
  have l (k) : s (v k) = ρ k := congrFun h k
  simp only [ops,let_spec hp _ s v h,call_clause,Function.comp_apply,Option.elim,l,H.om,H.zero]
  exact (H.forms _ _ _ _).2.2

theorem valuePair (hp : Value E ρ p a.val) (hq : Value E ρ q b.val) :
    Value E ρ ((ops Q).pair p q) (B.A.pair a b).val := by
  intro α s v h y
  have l (k) : s (v k) = ρ k := congrFun h k
  simp only [ops,binary_spec hp hq _ s v h,call_clause,Function.comp_apply,Option.elim,l,H.om,H.zero]
  exact (H.forms _ _ _ _).1

omit H in
theorem valueMax (hp : Value E ρ p a.val) (hq : Value E ρ q b.val) :
    Value E ρ ((ops Q).max p q) (B.A.max a b).val := by
  intro α s v h y
  simp only [ops,binary_spec hp hq _ s v h,sat_or,sat_inf,sat_eq,sat_not,memClause,Option.elim]
  by_cases e : E a.val b.val
  · simp [e,(B.maximum a b).1 e]
  · simp [e,(B.maximum a b).2 e]

omit H in
theorem valueSel {r t : Expr} {u w : Num E o} (hp : Value E ρ p a.val)
    (hq : Value E ρ q b.val) (hr : Value E ρ r u.val) (ht : Value E ρ t w.val) :
    Value E ρ ((ops Q).sel p q r t) (B.A.sel a b u w).val := by
  intro α s v h y
  let s' := fun i : Option (Option α) => i.elim b.val (fun j => j.elim a.val s)
  have h' : s' ∘ (some ∘ some ∘ v) = ρ := h
  simp only [ops,condE,binary_spec hp hq _ s v h,sat_or,sat_inf,sat_eq,sat_not,
    Option.elim,Subtype.val_inj]
  erw [hr _ s' _ h' (some (some y)),ht _ s' _ h' (some (some y))]
  by_cases e : a = b
  · rw [(B.select _ _ _ _).1 e]
    simp [e,s']
  · rw [(B.select _ _ _ _).2 e]
    simp [e,s']

theorem valuePred (ho : leastInductive E o) (hp : Value E ρ p a.val) :
    Value E ρ ((ops Q).pred p) (B.A.pred a).val := by
  intro α s v h y
  have l (k) : s (v k) = ρ k := congrFun h k
  simp only [ops,let_spec hp _ s v h,sat_or,sat_inf,sat_eq,sat_succ,memClause,
    Function.comp_apply,Option.elim,l,H.om,H.zero,Subtype.val_inj]
  have ext := (extensionalitySemantics E).mp (H.zf _ (by simp [memZF]))
  have pre (b : Num E o) (k : nextSet E b.val a.val) : B.A.succ b = a :=
    Subtype.ext (ext _ _ fun t => (B.next b t).trans (k t).symm)
  constructor
  · rintro (⟨rfl,e⟩|⟨hy,k⟩)
    · rwa [B.predZero]
    · have e := congrArg B.A.pred (pre ⟨_,hy⟩ k)
      rw [B.predSucc] at e
      exact congrArg Subtype.val e
  · intro e
    rw [e]
    rcases ((omegaOrder E H.zf o ho).2 _ a.property).2.2.1 with hz|⟨j,hj,k⟩
    · have z : a = B.A.zero := Subtype.ext (ext _ _ fun t => iff_of_false (hz t) (B.empty t))
      exact .inl ⟨z,by rw [z,B.predZero]⟩
    · have d := congrArg B.A.pred (pre ⟨_,hj⟩ k)
      rw [B.predSucc] at d
      rw [← d]
      exact .inr ⟨hj,k⟩

theorem valueNum (n : ℕ) : Value E ρ ((ops Q).num n) (B.A.num n).val := by
  induction n with
  | zero => exact valueZero H
  | succ n ih => exact valueSucc H ih

theorem valueVar (m : Test) {r : Expr} {t : Num E o} (hp : Value E ρ p a.val)
    (hq : Value E ρ q b.val) (hr : Value E ρ r t.val) :
    Value E ρ ((ops Q).variableStep m p q r) (B.A.variableStep m a b t).val := by
  have l : Value E ρ ((ops Q).left r) (B.A.left t).val := valueLeft H hr
  have z : Value E ρ ((ops Q).right r) (B.A.right t).val := valueRight H hr
  cases m <;> simp only [Ops.variableStep]
  all_goals with_reducible repeat' first | assumption | exact valueZero H | apply valueSel | apply valuePair H | apply valueSucc H

theorem valueNode {r : Expr} {t : Num E o} (hp : Value E ρ p a.val)
    (hq : Value E ρ q b.val) (hr : Value E ρ r t.val) :
    Value E ρ ((ops Q).mkNode p q r) (B.A.mkNode a b t).val :=
  valueSucc H (valuePair H hp (valuePair H hq hr))

theorem valueBranch (ho : leastInductive E o) (m : Test)
    {r s t u v : Expr} {c d e f g : Num E o}
    (hp : Value E ρ p a.val) (hq : Value E ρ q b.val)
    (hr : Value E ρ r c.val) (hs : Value E ρ s d.val) (ht : Value E ρ t e.val)
    (hu : Value E ρ u f.val) (hv : Value E ρ v g.val) :
    Value E ρ ((ops Q).branch m p q r s t u v) (B.A.branch m a b c d e f g).val := by
  have l : Value E ρ ((ops Q).variableStep m p q s) (B.A.variableStep m a b d).val :=
    valueVar H m hp hq hs
  have k : Value E ρ ((ops Q).variableStep m p q t) (B.A.variableStep m a b e).val :=
    valueVar H m hp hq ht
  cases m <;> simp only [Ops.branch]
  all_goals with_reducible repeat' first | assumption | exact valueZero H | apply valueNum H | apply valueSel | apply valueNode H | apply valueMax | apply valueSucc H | apply valuePred H ho

theorem valueIndex {c : Num E o} (g : graphOn E (ρ 4) c.val) :
    Value E ρ index c.val := by
  intro α s v h y
  have l : s (v 4) = ρ 4 := congrFun h _
  have aux : Core.satisfies E (index v y) s ↔ isDomain E (s (v 4)) (s y) := by
    let _ := Core.interpret E
    simp only [index,Core.domain,Core.satisfies,univClause,Formula.realize_iff,existClause,
      isDomain]
    apply forall_congr'
    intro i
    apply iff_congr Iff.rfl
    apply exists_congr
    intro j
    exact (graphFormulas E (fun k : Option (Option α) =>
      k.elim j (fun t => t.elim i s)) (some (some (v 4))) (some none) none).2.1
  rw [aux,l]
  exact ⟨fun k => (extensionalitySemantics E).mp (H.zf _ (by simp [memZF])) _ _
    (fun t => (k t).trans (g.1.1 t).symm),fun e => e.symm ▸ g.1.1⟩

omit H in
theorem valueRead {c : Num E o} (g : graphOn E (ρ 4) c.val) (hp : Value E ρ p a.val)
    (hv : graphValue E (ρ 4) a.val b.val) : Value E ρ (readAt p) b.val := by
  intro α s v h y
  unfold readAt
  rw [let_spec hp _ _ _ h]
  have l : s (v 4) = ρ 4 := congrFun h _
  have e := (graphFormulas E (fun i : Option α => i.elim a.val s) (some (v 4)) none (some y)).2.1
  change _ ↔ graphValue E (s (v 4)) a.val (s y) at e
  rw [l] at e
  exact e.trans ⟨fun k => (g.1.2 _ ((g.1.1 _).mpr ⟨_,hv⟩)).unique k hv,
    fun k => k.symm ▸ hv⟩

def update (Q : Instr → TupleForm 5) (m : Test) : Expr :=
  (ops Q).step m (arg 2) (arg 3) index
    (readAt ((ops Q).xArg index)) (readAt ((ops Q).yArg index))

theorem valueUpdate (ho : leastInductive E o) (m : Test) (i j c u w : Num E o)
    (hi : ρ 2 = i.val) (hj : ρ 3 = j.val)
    (g : graphOn E (ρ 4) c.val)
    (hx : graphValue E (ρ 4) (B.A.xArg c).val u.val)
    (hy : graphValue E (ρ 4) (B.A.yArg c).val w.val) :
    Value E ρ (update Q m) (B.A.step m i j c u w).val := by
  have ai : Value E ρ (arg 2) i.val := by
    intro α s v h y
    exact (sat_eq s y (v 2)).trans (by rw [← hi,← h]; rfl)
  have aj : Value E ρ (arg 3) j.val := by
    intro α s v h y
    exact (sat_eq s y (v 3)).trans (by rw [← hj,← h]; rfl)
  have ix := valueIndex H g
  have d := valuePred H ho ix
  have r := valueRight H d
  exact valueSel ix (valueZero H) (valueZero H)
    (valueBranch H ho m ai aj (valueLeft H d) (valueLeft H r) (valueRight H r)
      (valueRead g (valueLeft H r) hx) (valueRead g (valueRight H r) hy))

def transition (Q : Instr → TupleForm 5) (m : Test) : Step 4 :=
  Core.mem none (some (some 0)) ⊓ update Q m
    ![some (some 0),some (some 1),some (some 2),some (some 3),some none] none

omit H in
theorem transition_spec (Z : modelsZF E) (ho : leastInductive E o) (qf : PairForms B Q)
    (m : Test) (i j : Num E o) :
    LocalStep E o B.A m i j (transition Q m) ![o,B.A.zero.val,i.val,j.val] := by
  constructor
  · intro r y h
    exact ((sat_inf _ _ _).mp h).1
  intro c _ r g u w hx hy y
  let ρ := ![o,B.A.zero.val,i.val,j.val,r]
  have env : Env B Q ρ := ⟨Z,qf,rfl,rfl⟩
  let s := fun t : Option (Option (Fin 4)) =>
    t.elim y (fun l => l.elim r ![o,B.A.zero.val,i.val,j.val])
  let v : Fin 5 → Option (Option (Fin 4)) :=
    ![some (some 0),some (some 1),some (some 2),some (some 3),some none]
  have h : s ∘ v = ρ := by
    funext x
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun k => Fin.elim0 k))))) x
  have l := valueUpdate env ho m i j c u w rfl rfl g hx hy _ s v h none
  refine (sat_inf s _ _).trans ?_
  rw [l]
  change E y o ∧ y = _ ↔ _
  exact and_iff_right_of_imp (fun e => e.symm ▸ (B.A.step m i j c u w).property)

end JointFoundations.FND02.Codes.Compiler

namespace JointFoundations.FND02.Codes
open Core Core.Omega
theorem internalOfPairing
    (Q : Instr → TupleForm 5)
    (h : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
      ∀ o, leastInductive E o → ∃ B : Arithmetic E o, PairForms B Q) :
    Specs.JointFoundations.FND02.internalCodes_type.{w} := by
  refine ⟨programs Q (Compiler.transition Q),?_⟩
  intro M _ E Z o ho
  obtain ⟨B,q⟩ := h E Z o ho
  exact assemble Z ho B Q q _ (Compiler.transition_spec Z ho q)
end JointFoundations.FND02.Codes

namespace JointFoundations.FND02.Codes.Grid
open Core Core.Omega
open private indBy restrOn voidEq nextEq noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M} {α : Type}

structure Base (E : M → M → Prop) (o : M) where
  Z : modelsZF E
  ho : leastInductive E o
  z : Num E o
  s : Num E o → Num E o
  hz : voidSet E z.val
  hs : ∀ i : Num E o, nextSet E i.val (s i).val

theorem baseExists (Z : modelsZF E) (ho : leastInductive E o) : Nonempty (Base E o) := by
  obtain ⟨z,hz,h⟩ := ho.1.1
  have u (i : Num E o) : ∃ j : Num E o, nextSet E i.val j.val := by
    obtain ⟨j,hj,k⟩ := ho.1.2 _ i.property
    exact ⟨⟨j,hj⟩,k⟩
  choose s hs using u
  exact ⟨Z,ho,⟨z,hz⟩,s,h,hs⟩

namespace Base
variable (B : Base E o)
local notation:50 a:51 " ≺ " b:51 => E (Subtype.val a) (Subtype.val b)
theorem ltS (a b : Num E o) : a ≺ B.s b ↔ a ≺ b ∨ a = b := by
  rw [B.hs,Subtype.val_inj]

theorem self (a) : a ≺ B.s a := (B.ltS a a).mpr (.inr rfl)
theorem nz (a) : B.s a ≠ B.z := fun e => B.hz _ (e ▸ B.self a : a ≺ B.z)

include B
theorem asymm {a b : Num E o} (h : a ≺ b) (k : b ≺ a) : False :=
  noLoop B.Z _ (((omegaOrder E B.Z o B.ho).2 _ a.property).1 _ k _ h)

theorem cmp (a b : Num E o) : a ≺ b ∨ a = b ∨ b ≺ a := by
  simpa only [Subtype.val_inj] using ((omegaOrder E B.Z o B.ho).2 _ b.property).2.2.2.1 _ a.property

theorem gap (a b : Num E o) : a ≺ b ↔ B.s a = b ∨ B.s a ≺ b := by
  obtain ⟨s,_,hs,g⟩ := ((omegaOrder E B.Z o B.ho).2 _ a.property).2.2.2.2
  rw [nextEq B.Z hs (B.hs a)] at g
  simpa only [Subtype.val_inj] using g _ b.property

theorem inj : Function.Injective B.s := by
  intro a b h
  have l := B.self a
  have r := B.self b
  rw [h] at l
  rw [← h] at r
  exact ((B.ltS a b).mp l).resolve_left (fun t =>
    ((B.ltS b a).mp r).elim (B.asymm t) (fun e => noLoop B.Z _ (e ▸ t : a ≺ a)))

theorem sLt (a b : Num E o) : B.s a ≺ B.s b ↔ a ≺ b := by
  rw [B.ltS,B.gap a b,or_comm]

theorem casesN (a : Num E o) : a = B.z ∨ ∃ b, a = B.s b := by
  rcases ((omegaOrder E B.Z o B.ho).2 _ a.property).2.2.1 with h|⟨x,hx,s⟩
  · exact .inl (Subtype.ext (voidEq B.Z h B.hz))
  · exact .inr ⟨⟨x,hx⟩,Subtype.ext (nextEq B.Z s (B.hs _))⟩

noncomputable def move (a b : Num E o) : Num E o × Num E o := by
  classical
  exact if a ≺ b then if B.s a = b then (b,B.z) else (B.s a,b)
    else if a = b then (B.z,B.s b) else (a,B.s b)

theorem diag (a) : B.move a a = (B.z,B.s a) := by simp [move,noLoop B.Z]
theorem turn (a) : B.move a (B.s a) = (B.s a,B.z) := by simp [move,B.self]
theorem row {a b : Num E o} (h : B.s a ≺ b) : B.move a b = (B.s a,b) := by
  have n : B.s a ≠ b := fun e => noLoop B.Z _ (e ▸ h : b ≺ b)
  simp [move,(B.gap _ _).mpr (.inr h),n]
theorem col {a b : Num E o} (h : b ≺ a) : B.move a b = (a,B.s b) := by
  have n : a ≠ b := fun e => noLoop B.Z _ (e ▸ h : b ≺ b)
  simp [move, show ¬ a ≺ b from B.asymm h,n]

inductive Case (a b : Num E o) : Num E o × Num E o → Prop
  | diag (e : a = b) : Case a b (B.z,B.s b)
  | turn (e : B.s a = b) : Case a b (b,B.z)
  | row (h : B.s a ≺ b) : Case a b (B.s a,b)
  | col (h : b ≺ a) : Case a b (a,B.s b)

theorem moves (a b) : B.Case a b (B.move a b) := by
  rcases B.cmp a b with h|rfl|h
  · rcases (B.gap a b).mp h with e|e
    · subst b; rw [B.turn]; exact .turn rfl
    · rw [B.row e]; exact .row e
  · rw [B.diag]; exact .diag rfl
  · rw [B.col h]; exact .col h

theorem moveNZ (a b) : B.move a b ≠ (B.z,B.z) := by
  generalize h : B.move a b = p
  have k := B.moves a b
  rw [h] at k
  cases k <;> subst_vars <;> simp [B.nz]
end Base

local notation:50 a:51 " ≺ " b:51 => E (Subtype.val a) (Subtype.val b)
variable (B : Base E o)

theorem Base.moveInj {a b c d} (e : B.move a b = B.move c d) : a = c ∧ b = d := by
  have h := B.moves a b
  have k := B.moves c d
  have n : ∀ a, B.s a ≠ B.z := B.nz
  have z : ∀ a : Num E o, ¬ a ≺ B.z := fun _ => B.hz _
  have l : ∀ a b : Num E o, a ≺ b → ¬ b ≺ a := fun _ _ => B.asymm
  have r : ∀ a b : Num E o, a ≺ b → B.s a = b ∨ B.s a ≺ b := fun _ _ => (B.gap _ _).mp
  have u : ∀ a b, B.s a = B.s b → a = b := fun _ _ => B.inj.eq_iff.mp
  have t : ∀ a : Num E o, ¬ a ≺ a := fun _ => noLoop B.Z _
  generalize B.move a b = x at h e
  generalize B.move c d = y at k e
  cases h <;> cases k <;> simp only [Prod.mk.injEq] at e <;> grind

local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

def moveForm (z a b y : α) : Form α :=
  Core.exist (Core.successor (↑₁ a) none ⊓
    Core.exist (Core.successor (↑₂ b) none ⊓
      ((Core.eq (↑₂ a) (↑₂ b) ⊓ Core.pair (↑₂ z) none (↑₂ y)) ⊔
      (Core.eq (some none) (↑₂ b) ⊓ Core.pair (↑₂ b) (↑₂ z) (↑₂ y)) ⊔
      (Core.mem (some none) (↑₂ b) ⊓ Core.pair (some none) (↑₂ b) (↑₂ y)) ⊔
      (Core.mem (↑₂ b) (↑₂ a) ⊓ Core.pair (↑₂ a) none (↑₂ y)))))

theorem sat_pair (v : α → M) (x y z : α) :
    Core.satisfies E (Core.pair x y z) v ↔ kuratowski E (v x) (v y) (v z) :=
  (graphFormulas E v x y z).1

theorem sat_eval (v : α → M) (x y z : α) :
    Core.satisfies E (Core.eval x y z) v ↔ graphValue E (v x) (v y) (v z) :=
  (graphFormulas E v x y z).2.1

theorem next_iff (a : Num E o) (y : M) : nextSet E a.val y ↔ y = (B.s a).val :=
  ⟨fun h => nextEq B.Z h (B.hs a),fun h => h.symm ▸ B.hs a⟩

theorem move_spec (v : α → M) (z a b y : α) (i j : Num E o)
    (hz : v z = B.z.val) (ha : v a = i.val) (hb : v b = j.val) :
    Core.satisfies E (moveForm z a b y) v ↔
      kuratowski E (B.move i j).1.val (B.move i j).2.val (v y) := by
  simp only [moveForm,sat_ex,sat_inf,sat_or,sat_eq,sat_pair,memClause,Compiler.sat_succ,
    Option.elim,hz,ha,hb,next_iff B,exists_eq_left,Subtype.val_inj]
  constructor
  · rintro (((⟨rfl,h⟩|⟨rfl,h⟩)|⟨e,h⟩)|⟨e,h⟩)
    · rw [B.diag]; exact h
    · rw [B.turn]; exact h
    · rw [B.row e]; exact h
    · rw [B.col e]; exact h
  · have h := B.moves i j
    generalize B.move i j = p at *
    cases h <;> simp only <;> tauto

noncomputable def Base.kp (i j : Num E o) := (pairExists E B.Z i.val j.val).exists.choose
theorem Base.kp_spec (i j : Num E o) : kuratowski E i.val j.val (B.kp i j) :=
  (pairExists E B.Z i.val j.val).exists.choose_spec

theorem Base.kp_inj {i j a b} (h : B.kp i j = B.kp a b) : i = a ∧ j = b := by
  have k := (pairEquality E B.Z _ _ _ _ _ _ (B.kp_spec _ _) (B.kp_spec _ _)).mp h
  exact ⟨Subtype.ext k.1,Subtype.ext k.2⟩

def lastForm (r n : α) : Form α :=
  Core.exist (Core.successor (↑₁ n) none ⊓ Core.functionGraph (↑₁ r) none)

theorem last_spec (v : α → M) (r n : α) (i : Num E o) (g : graphOn E (v r) (B.s i).val)
    (hn : E (v n) o) : Core.satisfies E (lastForm r n) v ↔ v n = i.val := by
  rw [lastForm,sat_ex]
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨s,k⟩ := (sat_inf ..).mp h
    have u : nextSet E (v n) d := (Compiler.sat_succ ..).mp s
    have t : graphOn E (v r) d := (graphFormulas E (fun j : Option α => j.elim d v)
      (some r) none none).2.2.1.mp k
    have e := (extensionalitySemantics E).mp (B.Z _ (by simp [memZF])) d _
      (fun x => (t.1.1 x).trans (g.1.1 x).symm)
    exact congrArg Subtype.val (B.inj (show B.s ⟨v n,hn⟩ = B.s i from
      Subtype.ext ((nextEq B.Z (B.hs _) u).trans e)))
  · intro h
    refine ⟨(B.s i).val,(sat_inf ..).mpr ⟨(Compiler.sat_succ ..).mpr ?_,?_⟩⟩
    · change nextSet E (v n) _
      rw [h]; exact B.hs _
    · exact (graphFormulas E (fun j : Option α => j.elim (B.s i).val v)
        (some r) none none).2.2.1.mpr g

def coords (f i a b : α) : Form α :=
  Core.exist (Core.eval (↑₁ f) (↑₁ i) none ⊓ Core.pair (↑₁ a) (↑₁ b) none)

theorem coords_spec (s : α → M) (f i a b : α) :
    Core.satisfies E (coords f i a b) s ↔
    ∃ p, graphValue E (s f) (s i) p ∧ kuratowski E (s a) (s b) p := by
  simp only [coords,sat_ex,sat_inf,sat_eval,sat_pair,Option.elim]

theorem coords_unique (s : α → M) (f i a b : α) {d : M} (g : graphOn E (s f) d)
    (x y : Num E o) (h : graphValue E (s f) (s i) (B.kp x y)) :
    Core.satisfies E (coords f i a b) s ↔ s a = x.val ∧ s b = y.val := by
  rw [coords_spec]
  constructor
  · rintro ⟨p,hp,kp⟩
    exact (pairEquality E B.Z _ _ _ _ _ _ kp (B.kp_spec x y)).mp
      ((g.1.2 _ ((g.1.1 _).mpr ⟨_,h⟩)).unique hp h)
  · rintro ⟨u,v⟩
    rw [u,v]
    exact ⟨_,h,B.kp_spec _ _⟩

def advance (r o z y : α) :=
  Core.exist (Core.mem none (↑₁ o) ⊓ (lastForm (↑₁ r) none ⊓
    Core.exist (Core.exist (coords (↑₃ r) (some (some none)) (some none) none ⊓
      moveForm (↑₃ z) (some none) none (↑₃ y)))))

def advanceStep : Step 2 := advance (some none) (some (some 0)) (some (some 1)) none

theorem advance_spec (n a b : Num E o) (r : M) (g : graphOn E r (B.s n).val)
    (h : graphValue E r n.val (B.kp a b)) (y : M) :
    instanceRel E advanceStep ![o,B.z.val] r y ↔ y = B.kp (B.move a b).1 (B.move a b).2 := by
  let s := fun i : Option (Option (Fin 2)) => i.elim y (fun j => j.elim r ![o,B.z.val])
  change Core.satisfies E (advance (some none) (some (some 0)) (some (some 1)) none) s ↔ _
  simp only [advance,sat_ex,sat_inf,memClause]
  let u := fun (i : M) (k : Option _) => k.elim i s
  let v := fun (i x z : M) (k : Option (Option _)) => k.elim z (fun l => l.elim x (u i))
  have last (i : M) (hi : E i o) := last_spec B (u i) (some (some none)) none n g hi
  have cr (x z : M) := coords_unique B (v n.val x z) (↑₃ (some none))
    (some (some none)) (some none) none g a b h
  have mv := move_spec B (v n.val a.val b.val) (↑₃ (some (some 1))) (some none) none
    (↑₃ none) a b rfl rfl rfl
  constructor
  · rintro ⟨i,hi,l,x,z,c,m⟩
    have e : i = n.val := (last i hi).mp l
    subst i
    obtain ⟨ex,ez⟩ : x = a.val ∧ z = b.val := (cr x z).mp c
    subst x z
    exact (pairExists E B.Z _ _).unique (mv.mp m) (B.kp_spec _ _)
  · intro e
    exact ⟨_,n.property,(last _ n.property).mpr rfl,_,_,(cr a.val b.val).mpr ⟨rfl,rfl⟩,
      mv.mpr (show kuratowski E _ _ y from e.symm ▸ B.kp_spec _ _)⟩

theorem indN (P : Num E o → Prop) {k} (p : Form (Option (Fin k))) (v : Fin k → M)
    (spec : ∀ n : Num E o, Core.satisfies E p (fun i => i.elim n.val v) ↔ P n)
    (base : P B.z) (step : ∀ i, P i → P (B.s i)) (n) : P n := by
  apply (spec n).mp
  refine indBy B.Z B.ho (fun x => Core.satisfies E p (fun i => i.elim x v))
    p v (fun _ => Iff.rfl) ?_ ?_ _ n.property
  · intro z hz
    rw [voidEq B.Z hz B.hz]
    exact (spec _).mpr base
  · intro x y hx s h
    rw [nextEq B.Z s (B.hs ⟨x,hx⟩)]
    exact (spec _).mpr (step _ ((spec ⟨x,hx⟩).mp h))

def Hist (B : Base E o) (f : M) :=
  historyRec E (total advanceStep) (Fin.cons (B.kp B.z B.z) ![o,B.z.val]) (B.kp B.z B.z) o f

variable {f : M}
theorem hist_zero (hf : Hist B f) : graphValue E f B.z.val (B.kp B.z B.z) := by
  obtain ⟨y,hy,_,_,k⟩ := hf.2 _ B.z.property
  rwa [← (k.resolve_right (fun h => h.1 B.hz)).2]

theorem hist_next (hf : Hist B f) (n a b : Num E o) (h : graphValue E f n.val (B.kp a b)) :
    graphValue E f (B.s n).val (B.kp (B.move a b).1 (B.move a b).2) := by
  obtain ⟨y,hy,r,hr,k⟩ := hf.2 _ (B.s n).property
  have u := (k.resolve_left (fun q => q.1 _ (B.self n))).2
  have g := restrOn B.Z hf.1 ((omegaOrder E B.Z o B.ho).1 _ (B.s n).property) hr
  have w : graphValue E r n.val (B.kp a b) := by
    obtain ⟨p,hp,kp⟩ := h
    exact ⟨p,(hr p).mpr ⟨hp,_,B.self n,_,kp⟩,kp⟩
  have a' := advance_spec B n a b r g w
  have e := (total_unique (E := E) advanceStep (B.kp B.z B.z) ![o,B.z.val] r).unique u
    ((total_spec ..).mpr (.inl ⟨(a' _).mpr rfl,fun t => (a' t).mp⟩))
  rwa [← e]

def boundedForm (o f n : α) :=
  Core.bex o (Core.bex (some o) (coords (↑₂ f) (↑₂ n) (some none) none ⊓
    ((Core.mem (↑₂ n) (some none)).not ⊓ (Core.mem (↑₂ n) none).not)))

theorem sat_bex (s : α → M) (a : α) (p : Form (Option α)) :
    Core.satisfies E (Core.bex a p) s ↔ ∃ x, E x (s a) ∧ Core.satisfies E p (fun i => i.elim x s) := by
  simp only [Core.bex,sat_ex,sat_inf,memClause,Option.elim]

theorem histBound (hf : Hist B f) (n : Num E o) :
    ∃ a b : Num E o, graphValue E f n.val (B.kp a b) ∧ ¬ n ≺ a ∧ ¬ n ≺ b := by
  refine indN B (fun n => ∃ a b : Num E o, graphValue E f n.val (B.kp a b) ∧
    ¬ n ≺ a ∧ ¬ n ≺ b) (boundedForm (some 0) (some 1) none) ![o,f] ?_
    ⟨_,_,hist_zero B hf,B.hz _,B.hz _⟩ ?_ n
  · intro i
    simp only [boundedForm,sat_bex,sat_inf,sat_not,memClause,coords_spec,Option.elim]
    constructor
    · rintro ⟨a,ha,b,hb,⟨p,hp,kp⟩,u,v⟩
      have e := (pairExists E B.Z _ _).unique kp (B.kp_spec ⟨a,ha⟩ ⟨b,hb⟩)
      exact ⟨⟨a,ha⟩,⟨b,hb⟩,e ▸ hp,u,v⟩
    · rintro ⟨a,b,h,u,v⟩
      exact ⟨_,a.property,_,b.property,⟨_,h,B.kp_spec a b⟩,u,v⟩
  · rintro i ⟨a,b,h,u,v⟩
    refine ⟨_,_,hist_next B hf i a b h,?_⟩
    have keep (x : Num E o) (hx : ¬ i ≺ x) : ¬ B.s i ≺ x :=
      fun t => hx ((B.gap i x).mpr (.inr t))
    have k := B.moves a b
    generalize B.move a b = p at k ⊢
    cases k <;> simp only [B.sLt] <;> exact ⟨by first | exact B.hz _ | exact keep a u | exact keep b v | assumption,
      by first | exact B.hz _ | exact keep b v | assumption⟩

structure Enumeration (B : Base E o) where
  f : M
  hist : Hist B f
  atN : Num E o → Num E o × Num E o
  val : ∀ n : Num E o, graphValue E f n.val (B.kp (atN n).1 (atN n).2)
  bound : ∀ n, ¬ n ≺ (atN n).1 ∧ ¬ n ≺ (atN n).2

theorem enumerate : Nonempty (Enumeration B) := by
  obtain ⟨f,hf,_⟩ := (omegaRecursion E B.Z o B.ho (total advanceStep)
    (Fin.cons (B.kp B.z B.z) ![o,B.z.val]) (B.kp B.z B.z)
    (fun _ _ _ r _ => total_unique _ _ _ r)).2.1
  choose a b h using histBound B hf
  exact ⟨f,hf,fun n => (a n,b n),fun n => (h n).1,fun n => (h n).2⟩

namespace Enumeration
variable {B} (U : Enumeration B)

theorem equalAt (n : Num E o) (a b) (h : graphValue E U.f n.val (B.kp a b)) :
    U.atN n = (a,b) :=
  Prod.ext (B.kp_inj ((U.hist.1.1.2 _ n.property).unique (U.val n) h)).1
    (B.kp_inj ((U.hist.1.1.2 _ n.property).unique (U.val n) h)).2

theorem start : U.atN B.z = (B.z,B.z) := U.equalAt _ _ _ (hist_zero B U.hist)

theorem succ (n) : U.atN (B.s n) = B.move (U.atN n).1 (U.atN n).2 :=
  U.equalAt _ _ _ (hist_next B U.hist n _ _ (U.val n))

def uniqueForm (o f n : α) := Core.ball o
  ((Core.exist (Core.eval (↑₂ f) (↑₂ n) none ⊓ Core.eval (↑₂ f) (some none) none)).imp
    (Core.eq (↑₁ n) none))

theorem inj : Function.Injective U.atN := by
  intro n
  refine indN B (fun i => ∀ j, U.atN i = U.atN j → i = j)
    (uniqueForm (some 0) (some 1) none) ![o,U.f] ?_ ?_ ?_ n
  · intro i
    simp only [uniqueForm,Core.ball,sat_all,sat_imp,sat_ex,sat_inf,sat_eval,sat_eq,
      memClause,Option.elim]
    constructor
    · intro h j e
      apply Subtype.ext
      apply h _ j.property
      refine ⟨_,U.val i,?_⟩
      rw [e]; exact U.val j
    · rintro h j hj ⟨p,hp,kp⟩
      have l := (U.hist.1.1.2 _ i.property).unique hp (U.val i)
      have r := (U.hist.1.1.2 _ hj).unique kp (U.val ⟨j,hj⟩)
      have e := B.kp_inj (l.symm.trans r)
      exact congrArg Subtype.val (h ⟨j,hj⟩ (Prod.ext e.1 e.2))
  · intro j e
    rcases B.casesN j with rfl|⟨k,rfl⟩
    · rfl
    rw [U.start,U.succ] at e
    exact (B.moveNZ _ _ e.symm).elim
  · intro i ih j e
    rcases B.casesN j with rfl|⟨k,rfl⟩
    · rw [U.start,U.succ] at e
      exact (B.moveNZ _ _ e).elim
    rw [U.succ,U.succ] at e
    have l := B.moveInj e
    exact congrArg B.s (ih k (Prod.ext l.1 l.2))

def Hit (x y : Num E o) := ∃ n, U.atN n = (x,y)

def hitForm (f a b : α) := Core.exist (coords (some f) none (some a) (some b))

theorem hit_spec (v : α → M) (f a b : α) (x y : Num E o)
    (hf : v f = U.f) (ha : v a = x.val) (hb : v b = y.val) :
    Core.satisfies E (hitForm f a b) v ↔ U.Hit x y := by
  simp only [hitForm,sat_ex,coords_spec,Option.elim,hf,ha,hb]
  constructor
  · rintro ⟨n,p,hp,kp⟩
    have hn := (U.hist.1.1.1 n).mpr ⟨_,hp⟩
    rw [(pairExists E B.Z _ _).unique kp (B.kp_spec x y)] at hp
    exact ⟨⟨n,hn⟩,U.equalAt _ _ _ hp⟩
  · rintro ⟨n,e⟩
    have h := U.val n
    rw [e] at h
    exact ⟨_,_,h,B.kp_spec x y⟩

theorem advanceHit {x y a b : Num E o} (h : U.Hit x y) (e : B.move x y = (a,b)) :
    U.Hit a b := by
  obtain ⟨n,hn⟩ := h
  exact ⟨B.s n,by rw [U.succ,hn]; exact e⟩

theorem rowHit (y) (h : U.Hit B.z y) (i : Num E o) : i ≺ y → U.Hit i y := by
  refine indN B (fun x => x ≺ y → U.Hit x y)
    ((Core.mem none (some 1)).imp (hitForm (some 0) none (some 1))) ![U.f,y.val] ?_
    (fun _ => h) ?_ i
  · intro x
    simp only [sat_imp,memClause]
    exact imp_congr_right fun _ => U.hit_spec _ _ _ _ x y rfl rfl rfl
  · intro x ih l
    exact U.advanceHit (ih ((B.gap x y).mpr (.inr l))) (B.row l)

theorem colHit (x) (h : U.Hit x B.z) (i : Num E o) : ¬ x ≺ i → U.Hit x i := by
  refine indN B (fun y => ¬ x ≺ y → U.Hit x y)
    ((Core.mem (some 1) none).not.imp (hitForm (some 0) (some 1) none)) ![U.f,x.val] ?_
    (fun _ => h) ?_ i
  · intro y
    simp only [sat_imp,sat_not,memClause]
    exact imp_congr_right fun _ => U.hit_spec _ _ _ _ x y rfl rfl rfl
  · intro y ih l
    rw [B.ltS] at l
    have k := (B.cmp x y).resolve_left (fun t => l (.inl t))
    exact U.advanceHit (ih (fun t => l (.inl t))) (B.col (k.resolve_left (fun t => l (.inr t))))

theorem axes (x) : U.Hit B.z x ∧ U.Hit x B.z := by
  refine indN B (fun y => U.Hit B.z y ∧ U.Hit y B.z)
    (hitForm (some 0) (some 1) none ⊓ hitForm (some 0) none (some 1))
    ![U.f,B.z.val] ?_ ⟨⟨_,U.start⟩,⟨_,U.start⟩⟩ ?_ x
  · intro y
    rw [sat_inf]
    exact and_congr (U.hit_spec _ _ _ _ B.z y rfl rfl rfl) (U.hit_spec _ _ _ _ y B.z rfl rfl rfl)
  · intro y ih
    have d := U.colHit y ih.2 y (noLoop B.Z _)
    have l := U.advanceHit d (B.diag y)
    exact ⟨l,U.advanceHit (U.rowHit _ l y (B.self y)) (B.turn y)⟩

theorem onto : Function.Surjective U.atN := by
  rintro ⟨x,y⟩
  by_cases h : x ≺ y
  · exact U.rowHit _ (U.axes y).1 _ h
  · exact U.colHit _ (U.axes x).2 _ h
end Enumeration

def Base.num (i : ℕ) : Num E o := i.rec B.z (fun _ => B.s)

theorem Base.num_inj : Function.Injective B.num := by
  intro i j
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => exact fun h => (B.nz (B.num j) h.symm).elim
  | succ i ih =>
    cases j with
    | zero => exact fun h => (B.nz (B.num i) h).elim
    | succ j => exact fun h => congrArg Nat.succ (ih (j := j) (B.inj h))

theorem Base.num_lt (i j) : B.num i ≺ B.num j ↔ i < j := by
  induction j with
  | zero => exact iff_of_false (B.hz _) (Nat.not_lt_zero _)
  | succ j ih =>
    change B.num i ≺ B.s (B.num j) ↔ _
    rw [B.ltS,ih,B.num_inj.eq_iff]
    omega

theorem Base.moveNum (i j : ℕ) :
    ∃ a b, Nat.pair a b = Nat.pair i j + 1 ∧
      B.move (B.num i) (B.num j) = (B.num a,B.num b) := by
  rcases lt_trichotomy i j with h|rfl|h
  · by_cases e : i+1 = j
    · subst j
      refine ⟨i+1,0,?_,B.turn (B.num i)⟩
      simp [Nat.pair,Nat.add_assoc]
    · have l : i+1 < j := by omega
      exact ⟨i+1,j,by simp [Nat.pair,l,h,Nat.add_assoc],B.row ((B.num_lt _ _).mpr l)⟩
  · refine ⟨0,i+1,?_,B.diag (B.num i)⟩
    simp [Nat.pair,Nat.mul_succ,Nat.succ_mul,Nat.add_assoc]
  · exact ⟨i,j+1,by simp [Nat.pair,not_lt.mpr (show j+1 ≤ i from h),not_lt.mpr h.le,Nat.add_assoc],
      B.col ((B.num_lt _ _).mpr h)⟩

namespace Enumeration
variable {B} (U : Enumeration B)

theorem standard (i j : ℕ) : U.atN (B.num (Nat.pair i j)) = (B.num i,B.num j) := by
  suffices ∀ n, ∃ a b, Nat.pair a b = n ∧ U.atN (B.num n) = (B.num a,B.num b) by
    obtain ⟨a,b,h,e⟩ := this (Nat.pair i j)
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp h
    exact e
  intro n
  induction n with
  | zero => exact ⟨0,0,rfl,U.start⟩
  | succ n ih =>
    obtain ⟨a,b,rfl,e⟩ := ih
    obtain ⟨x,y,h,k⟩ := B.moveNum a b
    refine ⟨x,y,h,?_⟩
    exact (U.succ (B.num (Nat.pair a b))).trans (by rw [e]; exact k)

noncomputable def back (i j : Num E o) := (U.onto (i,j)).choose

theorem at_back (i j) : U.atN (U.back i j) = (i,j) := (U.onto (i,j)).choose_spec

open scoped Classical in
noncomputable def arithmetic : Arithmetic E o := by
  letI : Nonempty (Num E o) := ⟨B.z⟩
  refine ⟨⟨B.z,B.s,fun x => if x = B.z then B.z else Function.invFun B.s x,
    U.back,fun i => (U.atN i).1,fun i => (U.atN i).2,
    fun x y => if x ≺ y then y else x,fun x y a b => if x = y then a else b⟩,
    B.hz,B.hs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · intro x
    simp [B.nz,Function.leftInverse_invFun B.inj x]
  · intro x y
    exact ⟨fun h => ite_eq_left h,fun h => ite_eq_right h⟩
  · intro x y a b
    exact ⟨fun h => ite_eq_left h,fun h => ite_eq_right h⟩
  · intro x y
    exact congrArg Prod.fst (U.at_back x y)
  · intro x y
    exact congrArg Prod.snd (U.at_back x y)
  · intro c
    exact U.inj (U.at_back _ _)
  · intro x y
    have h := U.bound (U.back x y)
    rw [U.at_back] at h
    exact h
  · intro i j
    exact U.inj ((U.at_back (B.num i) (B.num j)).trans (U.standard i j).symm)
end Enumeration

/-- The square enumeration, given by an omega recursion starting at (0,0). -/
def grid (o c x y : α) :=
  Core.exist (Core.empty none ⊓
    Core.exist (Core.pair (some none) (some none) none ⊓
      Core.exist (iteration advanceStep (some none) (↑₃ o) (↑₃ c) none
        ![↑₃ o,some (some none)] ⊓ Core.pair (↑₃ x) (↑₃ y) none)))

def pairingForms : Instr → TupleForm 5
  | .left => Core.exist (grid (some 0) (some 3) (some 4) none)
  | .right => Core.exist (grid (some 0) (some 3) none (some 4))
  | _ => grid 0 4 1 2

theorem sat_empty (v : α → M) (x : α) :
    Core.satisfies E (Core.empty x) v ↔ voidSet E (v x) := by
  rw [Core.empty,sat_all]
  exact forall_congr' fun _ => Iff.rfl

namespace Enumeration
variable {B} (U : Enumeration B)

theorem histUnique {f : M} (hf : Hist B f) : f = U.f :=
  (omegaRecursion E B.Z o B.ho (total advanceStep)
    (Fin.cons (B.kp B.z B.z) ![o,B.z.val]) (B.kp B.z B.z)
    (fun _ _ _ r _ => total_unique _ _ _ r)).2.1.unique hf U.hist

theorem grid_spec (v : α → M) (d c x y : α) (hd : v d = o) :
    Core.satisfies E (grid d c x y) v ↔
    ∃ t, graphValue E U.f (v c) t ∧ kuratowski E (v x) (v y) t := by
  let s := fun (z a t : M) (i : Option (Option (Option α))) =>
    i.elim t (fun j => j.elim a (fun k => k.elim z v))
  have aux (z a t : M) : Core.satisfies E
      (iteration advanceStep (some none) (↑₃ d) (↑₃ c) none ![↑₃ d,some (some none)])
      (s z a t) ↔ Iterates E o a advanceStep ![o,z] (v c) t := by
    have e : s z a t ∘ ![↑₃ d,some (some none)] = ![o,z] := by
      funext i
      exact Fin.cases hd (Fin.cases rfl (fun k => Fin.elim0 k)) i
    rw [iteration_spec,e]
    change Iterates E (v d) a advanceStep ![o,z] (v c) t ↔ _
    rw [hd]
  simp only [grid,sat_ex,sat_inf,sat_empty,sat_pair]
  constructor
  · rintro ⟨z,hz,a,ha,t,h,k⟩
    have ez := voidEq B.Z (show voidSet E z from hz) B.hz
    subst z
    have ea := (pairExists E B.Z _ _).unique
      (show kuratowski E B.z.val B.z.val a from ha) (B.kp_spec _ _)
    subst a
    obtain ⟨f,hf,w⟩ := (aux _ _ _).mp h
    rw [U.histUnique hf] at w
    exact ⟨t,w,k⟩
  · rintro ⟨t,w,k⟩
    exact ⟨B.z.val,B.hz,B.kp B.z B.z,B.kp_spec _ _,t,
      (aux _ _ _).mpr ⟨U.f,U.hist,w⟩,k⟩

theorem project (v : α → M) (d c x y : α) (hd : v d = o) (n : Num E o) (hc : v c = n.val) :
    Core.satisfies E (grid d c x y) v ↔
      v x = (U.atN n).1.val ∧ v y = (U.atN n).2.val := by
  rw [U.grid_spec _ _ _ _ _ hd,hc]
  constructor
  · rintro ⟨t,h,k⟩
    exact (pairEquality E B.Z _ _ _ _ _ _ k (B.kp_spec _ _)).mp
      ((U.hist.1.1.2 _ n.property).unique h (U.val n))
  · rintro ⟨l,r⟩
    rw [l,r]
    exact ⟨_,U.val n,B.kp_spec _ _⟩

theorem forms : PairForms U.arithmetic pairingForms := by
  intro i j c y
  let v := ![o,i.val,j.val,c.val,y]
  let s := fun (t : M) (k : Option (Fin 5)) => k.elim t v
  refine ⟨?_,?_,?_⟩
  · change Core.satisfies E (grid 0 4 1 2) v ↔ y = (U.back i j).val
    rw [U.grid_spec _ _ _ _ _ rfl]
    change (∃ t, graphValue E U.f y t ∧ kuratowski E i.val j.val t) ↔ _
    constructor
    · rintro ⟨t,h,k⟩
      have hy := (U.hist.1.1.1 _).mpr ⟨_,h⟩
      rw [(pairExists E B.Z _ _).unique k (B.kp_spec i j)] at h
      exact congrArg Subtype.val (U.inj ((U.equalAt ⟨y,hy⟩ i j h).trans (U.at_back i j).symm))
    · rintro rfl
      have h := U.val (U.back i j)
      rw [U.at_back] at h
      exact ⟨_,h,B.kp_spec _ _⟩
  · rw [pairingForms,sat_ex]
    have e (t : M) := U.project (s t) (some 0) (some 3) (some 4) none rfl c rfl
    exact ⟨fun ⟨t,h⟩ => ((e t).mp h).1,fun h => ⟨_,(e (U.atN c).2.val).mpr ⟨h,rfl⟩⟩⟩
  · rw [pairingForms,sat_ex]
    have e (t : M) := U.project (s t) (some 0) (some 3) none (some 4) rfl c rfl
    exact ⟨fun ⟨t,h⟩ => ((e t).mp h).2,fun h => ⟨_,(e (U.atN c).1.val).mpr ⟨rfl,h⟩⟩⟩
end Enumeration
end JointFoundations.FND02.Codes.Grid

namespace JointFoundations.FND02
open Codes Codes.Grid

theorem internalCodes : Specs.JointFoundations.FND02.internalCodes_type.{w} := by
  apply internalOfPairing pairingForms
  intro M _ E Z o ho
  obtain ⟨B⟩ := baseExists Z ho
  obtain ⟨U⟩ := enumerate B
  exact ⟨U.arithmetic,U.forms⟩
end JointFoundations.FND02

namespace JointFoundations.FND02.Codes
variable {α : Type} {n : ℕ}

theorem term_injective {f : α → ℕ} (hf : Function.Injective f) :
    Function.Injective (term (n := n) f) := by
  intro a b
  cases a with
  | func g => cases g
  | var x =>
    cases b with
    | func g => cases g
    | var y => cases x <;> cases y <;> simp [term,hf.eq_iff,Fin.val_inj]

theorem tree_injective {f : α → ℕ} (hf : Function.Injective f) :
    Function.Injective (tree (n := n) f) := by
  intro p
  induction p <;> intro q <;> cases q <;>
    simp only [tree,Tree.equal.injEq,Tree.mem.injEq,Tree.imp.injEq,Tree.all.injEq,
      (term_injective hf).eq_iff] <;> try (intro h; contradiction)
  · simp
  · rintro ⟨rfl,rfl⟩; rfl
  · rename_i k r ts l s us
    obtain ⟨rfl⟩ := r
    obtain ⟨rfl⟩ := s
    rintro ⟨h,k⟩
    have e : ts = us := by
      funext i
      exact Fin.cases h (Fin.cases k (fun j => Fin.elim0 j)) i
    rw [e]
  · rename_i p q ih jh a b
    rintro ⟨h,k⟩
    rw [ih h,jh k]
  · rename_i p ih a
    intro h
    rw [ih h]

theorem decode_unique (c n : ℕ) (h : valid false n c) :
    ∃! p : L.BoundedFormula ℕ n, code (tree id p) = c := by
  obtain ⟨t,rfl,k⟩ := (treeAgreement.2.2 _ _ _).mp h
  obtain ⟨p,rfl⟩ := decodePlain _ _ k
  exact ⟨p,rfl,fun _ e => tree_injective Function.injective_id (code_inj e)⟩

theorem occurs_free (i : ℕ) (p : L.BoundedFormula ℕ n) :
    run .occurs i 0 (code (tree id p)) ≠ 0 ↔ i ∈ p.freeVarFinset := by
  have atom {k} (t : L.Term (ℕ ⊕ Fin k)) :
      varStat .occurs i (term id t) ≠ 0 ↔ i ∈ t.varFinsetLeft := by
    cases t with
    | func g => cases g
    | var x => cases x <;> simp [term,varStat,Term.varFinsetLeft,eq_comm]
  rw [run_code]
  change stat .occurs i (tree id p) ≠ 0 ↔ _
  have mx (x y : ℕ) : max x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by omega
  induction p with
  | falsum => simp [tree,stat,BoundedFormula.freeVarFinset]
  | equal => simp only [tree,stat,mx,atom,BoundedFormula.freeVarFinset,Finset.mem_union]
  | imp p q ih jh =>
    simp only [tree,stat,reduceCtorEq,↓reduceIte,mx,ih,jh,BoundedFormula.freeVarFinset,Finset.mem_union]
  | all p ih => simpa [tree,stat,BoundedFormula.freeVarFinset] using ih
  | rel r ts =>
    obtain ⟨rfl⟩ := r
    simp only [tree,stat,mx,atom,BoundedFormula.freeVarFinset,Finset.mem_biUnion,
      Finset.mem_univ,true_and]
    exact ⟨fun h => h.elim (fun k => ⟨0,k⟩) (fun k => ⟨1,k⟩),
      fun ⟨x,h⟩ => Fin.cases (motive := fun j => i ∈ (ts j).varFinsetLeft → _)
        Or.inl (Fin.cases Or.inr (fun j => Fin.elim0 j)) x h⟩

theorem tuple_section (k : ℕ) (p : TupleForm (k+1)) :
    let c := sectionCode k (tree Fin.val p)
    c.unpair.1 = k ∧ valid false 0 c.unpair.2 ∧ run .width 0 0 c.unpair.2 ≤ k + 1 := by
  simp only [sectionCode,Nat.unpair_pair,run_code,result]
  exact ⟨trivial,(treeAgreement.2.2 _ _ _).mpr ⟨_,rfl,plain _ _⟩,width p⟩
end JointFoundations.FND02.Codes
