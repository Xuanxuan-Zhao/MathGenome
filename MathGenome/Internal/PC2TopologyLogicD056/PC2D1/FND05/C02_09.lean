import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_04
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

namespace PC2D1.FND05.C02_09
open Tape
open private tick chain from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.FieldShifts


private def rename {n h k l : ℕ} (w : Fin n → Fin k) (z : Fin h → Fin l) :
    Tape.State n h → Tape.State k l
  | .work i => .work (w i)
  | .halt i => .halt (z i)

private def liftRow {n h k l : ℕ} (w : Fin n → Fin k) (z : Fin h → Fin l)
    (a : Action n h) : Action k l :=
  ⟨a.write, a.move, rename w z a.next⟩

private theorem simulate (m M : Machine) (w : Fin m.n → Fin M.n) (z : Fin m.h → Fin M.h)
    (row : ∀ i a, M.table (w i) a = liftRow w z (m.table i a))
    (x t : ℕ) (start : run M (initial M 0) t = ⟨rename w z m.start, input x⟩)
    {y : ℕ} (hy : y ∈ eval m x) : y ∈ eval M 0 := by
  classical
  let liftC : Config m → Config M := fun c => ⟨rename w z c.state, c.cells⟩
  have stepEq (c : Config m) : step M (liftC c) = (step m c).map liftC := by
    rcases c with ⟨i,d⟩
    cases i <;> simp [step, liftC, rename, row, liftRow]
  have sim (s : ℕ) : run M (initial M 0) (t+s) = liftC (run m (initial m x) s) := by
    induction s with
    | zero => exact start
    | succ s ih =>
      rw [← Nat.add_assoc, run, ih, stepEq, run]
      cases step m (run m (initial m x) s) <;> rfl
  rcases hy with ⟨h,rfl⟩
  change ∃ s, haltsAt m (initial m x) s at h
  have stop : haltsAt M (initial M 0) (t + Nat.find h) := by
    unfold haltsAt
    rw [sim, stepEq]
    exact congrArg (Option.map liftC) (show step m (run m (initial m x) (Nat.find h)) = none from Nat.find_spec h)
  have H : ∃ s, haltsAt M (initial M 0) s := ⟨_,stop⟩
  refine ⟨H, ?_⟩
  change output (run M (initial M 0) (Nat.find H)).cells =
    output (run m (initial m x) (Nat.find h)).cells
  have eq : run M (initial M 0) (t + Nat.find h) = run M (initial M 0) (Nat.find H) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.find_min' H stop)
    rw [hd, chain (s := Nat.find H) rfl, run_of_halt _ _ (Nat.find_spec H)]
  rw [← eq, sim]

private abbrev Table (n : ℕ) := Tape.State n 1 × (Fin n → Tape.Symbol → Action n 1)

private def machine (n : ℕ) (p : Table n) : Machine := ⟨n,1,p.1,p.2⟩

private theorem normalize (n : ℕ) (m : Machine) (hn : m.n ≤ n) {y : ℕ}
    (hy : y ∈ eval m 0) : ∃ p : Table n, y ∈ eval (machine n p) 0 := by
  let w : Fin m.n → Fin n := Fin.castLE hn
  let z : Fin m.h → Fin 1 := fun _ => 0
  let p : Table n := (rename w z m.start, fun i a =>
    if h : i.val < m.n then liftRow w z (m.table ⟨i.val,h⟩ a)
    else ⟨.blank,.stay,.halt 0⟩)
  refine ⟨p, simulate m (machine n p) w z ?_ 0 0 rfl hy⟩
  intro i a
  simp [machine,p,w,i.isLt]

theorem finite_scores (n : ℕ) : (scores n).Finite := by
  classical
  letI : Fintype Tape.Symbol :=
    ⟨{.blank,.stroke,.leftMarker,.separator,.rightMarker}, by intro a; cases a <;> simp⟩
  letI : Fintype Motion := ⟨{.left,.right,.stay}, by intro a; cases a <;> simp⟩
  letI : Fintype (Tape.State n 1) := Fintype.ofSurjective
    (Sum.elim Tape.State.work Tape.State.halt : Fin n ⊕ Fin 1 → Tape.State n 1)
    (by rintro (i|i); exact ⟨.inl i,rfl⟩; exact ⟨.inr i,rfl⟩)
  letI : Fintype (Action n 1) := Fintype.ofSurjective
    (fun a : Tape.Symbol × Motion × Tape.State n 1 => Action.mk a.1 a.2.1 a.2.2)
    (by rintro ⟨a,b,c⟩; exact ⟨(a,b,c),rfl⟩)
  let value (p : Table n) := eval (machine n p) 0
  let total (p : Table n) := if h : (value p).Dom then (value p).get h else 0
  apply ((Set.finite_range total).insert 0).subset
  rintro y (rfl|⟨m,hm,hy⟩)
  · exact Set.mem_insert _ _
  obtain ⟨p,hp⟩ := normalize n m hm hy
  have hd : (value p).Dom := hp.choose
  exact Set.mem_insert_of_mem _ ⟨p, (dif_pos hd).trans (Part.get_eq_of_mem hp hd)⟩

theorem maximum : Spec.maximum := fun n =>
  Set.Nonempty.isGreatest_csSup (s := scores n) ⟨0,Or.inl rfl⟩ (finite_scores n)

private def old (m : Machine) (k : ℕ) (i : Fin m.n) : Fin (m.n + (k+1)) :=
  finSumFinEquiv (.inl i)

private def writer (m : Machine) (k : ℕ) (i : Fin (k+1)) : Tape.State (m.n + (k+1)) m.h :=
  .work (finSumFinEquiv (.inr i))

private def writeRow (m : Machine) (k : ℕ) (i : Fin (k+1)) :
    Action (m.n + (k+1)) m.h :=
  if i.val = 0 then ⟨.stroke,.stay,rename (old m k) id m.start⟩
  else ⟨.stroke,.left,writer m k ⟨i.val-1,by omega⟩⟩

private def prefixMachine (m : Machine) (k : ℕ) : Machine :=
  ⟨m.n + (k+1), m.h, writer m k (Fin.last k), fun i a =>
    Sum.elim (fun j => liftRow (old m k) id (m.table j a)) (writeRow m k)
      (finSumFinEquiv.symm i)⟩

private def writing (m : Machine) (k : ℕ) (i : Fin (k+1)) (r : ℕ) :
    Config (prefixMachine m k) :=
  ⟨writer m k i, ⟨[],.blank,List.replicate r .stroke⟩⟩

private theorem prepare (m : Machine) (k j r : ℕ) (h : j < k+1) :
    run (prefixMachine m k) (writing m k ⟨j,h⟩ r) (j+1) =
      ⟨rename (old m k) id m.start,input (r+j+1)⟩ := by
  induction j generalizing r with
  | zero =>
    simp [run,step,writing,writer,prefixMachine,writeRow,writeMove,input]
  | succ j ih =>
    have hs : step (prefixMachine m k) (writing m k ⟨j+1,h⟩ r) =
        some (writing m k ⟨j,by omega⟩ (r+1)) := by
      simp only [step,writing,writer,prefixMachine,Equiv.symm_apply_apply,Sum.elim_inr]
      simp [writeRow,writer,writeMove,List.replicate_succ]
    rw [tick hs, ih, show r+1+j = r+(j+1) by omega]

theorem blank_run (m : Machine) (k : ℕ) {y : ℕ} (hy : y ∈ eval m (k+1)) :
    ∃ M : Machine, M.n = m.n + (k+1) ∧ y ∈ eval M 0 := by
  refine ⟨prefixMachine m k,rfl,simulate m (prefixMachine m k) (old m k) id ?_ (k+1) (k+1) ?_ hy⟩
  · intro i a
    simp only [prefixMachine,old,Equiv.symm_apply_apply,Sum.elim_inl]
  · have h := prepare m k k 0 (by omega)
    rw [Nat.zero_add] at h
    exact h

theorem uncomputable : Spec.uncomputable := by
  intro hb
  have proj : Computable (fun x : Fin 1 → ℕ => x 0) :=
    (Primrec.fin_app.comp .id (.const 0)).to_comp
  have hc : Computable (fun x : Fin 1 → ℕ => busyBeaver (x 0 + x 0) + 1) :=
    Computable.succ.comp (hb.comp (Primrec.nat_add.to_comp.comp proj proj))
  obtain ⟨e,he⟩ := (C01_02.total _).mpr hc
  obtain ⟨m,hm⟩ := (C01_04.equivalence (Register.eval (Register.decodeProgram e))).mpr
    ⟨_,rfl⟩
  let x := m.n+1
  have hx : busyBeaver (x+x) + 1 ∈ eval m x := by
    rw [hm]
    have hh : Register.eval (Register.decodeProgram e) x =
        Part.some (busyBeaver (x+x) + 1) := by
      simpa [Register.phiTuple,Register.phi,List.ofFn_succ,FND04.PairData.tupleT]
        using he (fun _ => x)
    rw [hh]
    exact Part.mem_some _
  obtain ⟨M,hs,hy⟩ := blank_run m m.n hx
  exact Nat.not_succ_le_self _ ((maximum (x+x)).2
    (show busyBeaver (x+x) + 1 ∈ scores (x+x) from
      Or.inr ⟨M,by unfold x; omega,hy⟩))

end PC2D1.FND05.C02_09
