import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.TapeDecode
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Tape
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_02

namespace PC2D1.FND05.TapeDecode
open Tape
open Primrec (fst snd nat_add nat_mul nat_div nat_mod nat_lt list_cons list_tail list_getD)
noncomputable section

private def boot (e x : Nat) : Record :=
  (StringCodes.read e 2, [], if x = 0 then 0 else 1,
    (List.range (x-1)).map fun _ => 1)

private def move (u : Nat) (r : Record) : Record :=
  let l := r.2.1
  let t := r.2.2.2
  let a := u % 5
  let d := u / 5 % 3
  (u / 15, if d = 0 then (l.tail, l.getD 0 0, a :: t)
    else if d = 1 then (a :: l, t.getD 0 0, t.tail)
    else (l, a, t))

private def tick (e : Nat) (r : Record) : Record :=
  if r.1 < StringCodes.read e 0 then
    move (StringCodes.read e (3 + 5*r.1 + r.2.2.1)) r
  else r

private def scan (r : Record) : Nat :=
  ((r.2.2.1 :: r.2.2.2).takeWhile (· == 1)).length

private theorem boot_pr : Primrec₂ boot := by
  unfold Primrec₂ boot
  exact (StringCodes.read_pr.comp fst (.const 2)).pair
    ((Primrec.const []).pair ((Primrec.ite (Primrec.eq.comp snd (.const 0))
      (.const 0) (.const 1)).pair (Primrec.list_map
        (Primrec.list_range.comp (Primrec.nat_sub.comp snd (.const 1))) (Primrec.const 1))))

private theorem move_pr : Primrec₂ move := by
  have l : Primrec (fun p : Nat × Record => p.2.2.1) := fst.comp (snd.comp snd)
  have t : Primrec (fun p : Nat × Record => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have a : Primrec (fun p : Nat × Record => p.1 % 5) := nat_mod.comp fst (.const 5)
  have d : Primrec (fun p : Nat × Record => p.1 / 5 % 3) :=
    nat_mod.comp (nat_div.comp fst (.const 5)) (.const 3)
  exact (nat_div.comp fst (.const 15)).pair (Primrec.ite (Primrec.eq.comp d (.const 0))
    ((list_tail.comp l).pair (((list_getD 0).comp l (.const 0)).pair (list_cons.comp a t)))
    (Primrec.ite (Primrec.eq.comp d (.const 1))
      ((list_cons.comp a l).pair (((list_getD 0).comp t (.const 0)).pair (list_tail.comp t)))
      (l.pair (a.pair t))))

private theorem tick_pr : Primrec₂ tick := by
  have q : Primrec (fun p : Nat × Record => p.2.1) := fst.comp snd
  exact Primrec.ite (nat_lt.comp q (StringCodes.read_pr.comp fst (.const 0)))
    (move_pr.comp (StringCodes.read_pr.comp fst (nat_add.comp
      (nat_add.comp (.const 3) (nat_mul.comp (.const 5) q))
      (fst.comp (snd.comp (snd.comp snd))))) snd) snd

private theorem scan_pr : Primrec scan :=
  Primrec.list_length.comp ((Primrec.list_takeWhile
    (Primrec.beq.comp .id (.const 1))).comp
      (list_cons.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))

private theorem row (m : Machine) (i : Fin m.n) (a : Symbol) :
    StringCodes.read (encode m) (3 + 5*i.val + symbolCode a) = actionCode (m.table i a) := by
  let f := fun j : Fin m.n =>
    [Symbol.blank, .stroke, .leftMarker, .separator, .rightMarker].map
      fun b => actionCode (m.table j b)
  have aux (l : List (Fin m.n)) (k : Nat) (h : l[k]? = some i) :
      (l.flatMap f).getD (5*k + symbolCode a) 0 = actionCode (m.table i a) := by
    induction l generalizing k with
    | nil => simp at h
    | cons j l ih =>
      rw [List.flatMap_cons]
      cases k with
      | zero =>
        simp at h
        subst j
        cases a <;> rfl
      | succ k =>
        rw [show 5*(k+1) + symbolCode a = 5*k + symbolCode a + 5 by omega]
        exact ih k h
  rw [Tape.encode, StringCodes.read_code,
    show 3 + 5*i.val + symbolCode a = 5*i.val + symbolCode a + 3 by omega]
  apply aux
  rw [List.getElem?_eq_getElem (by simp)]
  simp

private theorem header (m : Machine) : StringCodes.read (encode m) 0 = m.n := by
  rw [Tape.encode, StringCodes.read_code]
  rfl

private theorem boot_ok (m : Machine) (x : Nat) :
    boot (encode m) x = record (initial m x) := by
  unfold boot
  rw [Tape.encode, StringCodes.read_code, List.map_const', List.length_range]
  cases x <;> simp [record, initial, input, symbolCode, List.getD]

private theorem move_ok (m : Machine) (c : Cells) (q : State m.n m.h)
    (a : Action m.n m.h) :
    move (actionCode a) (record (m := m) ⟨q,c⟩) =
      record (m := m) ⟨a.next, writeMove c a.write a.move⟩ := by
  have w : symbolCode a.write < 5 := by cases a.write <;> decide
  have d : motionCode a.move < 3 := by cases a.move <;> decide
  have h₁ : actionCode a % 5 = symbolCode a.write := by unfold actionCode; omega
  have h₂ : actionCode a / 5 % 3 = motionCode a.move := by unfold actionCode; omega
  have h₃ : actionCode a / 15 = stateCode a.next := by unfold actionCode; omega
  simp only [move, h₁, h₂, h₃]
  rcases c with ⟨l,b,t⟩
  cases a.move <;> cases l <;> cases t <;> rfl

private theorem tick_ok (m : Machine) (c : Config m) :
    tick (encode m) (record c) = record ((step m c).getD c) := by
  unfold tick
  rw [header]
  rcases c with ⟨q,c⟩
  cases q with
  | halt i =>
    split
    · rename_i h
      change m.n + i.val < m.n at h
      omega
    · rfl
  | work i =>
    split
    case isFalse h => exact (h i.isLt).elim
    change move (StringCodes.read (encode m) (3 + 5*i.val + symbolCode c.head)) _ = _
    rw [row]
    exact move_ok m c (.work i) (m.table i c.head)

private theorem scan_ok (m : Machine) (c : Config m) :
    scan (record c) = output c.cells := by
  suffices ∀ l : List Symbol, ((l.map symbolCode).takeWhile (· == 1)).length =
      (l.takeWhile (· == Symbol.stroke)).length from this (c.cells.head :: c.cells.right)
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> first | rfl | exact congrArg Nat.succ ih

theorem simulation : Spec.simulation := by
  refine ⟨boot, tick, scan, boot_pr, tick_pr, scan_pr, boot_ok, tick_ok, ?_⟩
  intro m c
  rw [scan_ok]
  exact ⟨rfl, (List.takeWhile_sublist (l := c.cells.head :: c.cells.right) (· == Symbol.stroke)).length_le⟩

private def atTime (p : Nat × Nat) (s : Nat) :=
  (tick p.1)^[s] (boot p.1 p.2)

private theorem time_pr : Primrec₂ atTime :=
  Primrec.nat_iterate (h := fun p : (Nat × Nat) × Nat => tick p.1.1)
    snd (boot_pr.comp (fst.comp fst) (snd.comp fst))
    (tick_pr.comp (fst.comp (fst.comp fst)) snd)

private theorem time_ok (m : Machine) (x s : Nat) :
    atTime (encode m,x) s = record (run m (initial m x) s) := by
  induction s with
  | zero => exact boot_ok m x
  | succ s ih =>
    unfold atTime at *
    rw [Function.iterate_succ_apply', ih]
    exact tick_ok m _

private def stopped (p : Nat × Nat) (s : Nat) : Bool :=
  decide (StringCodes.read p.1 0 ≤ (atTime p s).1)

private theorem stopped_pr : Primrec₂ stopped :=
  (Primrec.nat_le.comp (StringCodes.read_pr.comp (fst.comp fst) (.const 0))
    (fst.comp time_pr)).decide

private theorem stopped_ok (m : Machine) (x s : Nat) :
    stopped (encode m,x) s = true ↔ haltsAt m (initial m x) s := by
  unfold stopped haltsAt
  simp only [header, time_ok, decide_eq_true_eq]
  generalize run m (initial m x) s = c
  rcases c with ⟨q,c⟩
  cases q with
  | halt i => simp [record, stateCode, step]
  | work i => simp [record, stateCode, step, i.isLt]

private def simulate (p : Nat × Nat) : Part Nat :=
  Part.map (fun s => scan (atTime p s)) (Nat.rfind fun s => Part.some (stopped p s))

private theorem simulate_pr : Partrec simulate :=
  Partrec.map (g := fun p s => scan (atTime p s))
    (Partrec.rfind (p := fun p s => Part.some (stopped p s)) stopped_pr.to_comp.partrec)
    (scan_pr.comp time_pr).to_comp

private theorem simulate_ok (m : Machine) (x : Nat) :
    simulate (encode m,x) = eval m x := by
  classical
  let P := haltsAt m (initial m x)
  have hm (s : Nat) :
      s ∈ Nat.rfind (fun j => Part.some (stopped (encode m,x) j)) ↔
        P s ∧ ∀ j < s, ¬ P j := by
    erw [Nat.mem_rfind]
    simp only [Part.mem_some_iff, eq_comm (a := true), eq_comm (a := false),
      Bool.eq_false_iff, ne_eq, stopped_ok, P]
    <;> exact ⟨fun h => ⟨h.1, fun _ hj => h.2 hj⟩, fun h => ⟨h.1, fun {_} hj => h.2 _ hj⟩⟩
  apply Part.ext
  intro y
  rw [simulate, Part.mem_map_iff]
  change _ ↔ ∃ h : ∃ s, P s, output (run m (initial m x) (Nat.find h)).cells = y
  constructor
  · rintro ⟨s, hs, hy⟩
    have ht := (hm s).mp hs
    refine ⟨⟨s, ht.1⟩, ?_⟩
    rw [(Nat.find_eq_iff (show ∃ j, P j from ⟨s,ht.1⟩)).mpr ht]
    rwa [time_ok, scan_ok] at hy
  · rintro ⟨h, hy⟩
    refine ⟨Nat.find h, (hm _).mpr ((Nat.find_eq_iff h).mp rfl), ?_⟩
    rwa [time_ok, scan_ok]

open Nat.Partrec (Code)

theorem translation : Spec.translation := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp
    (Partrec.nat_iff.mp (simulate_pr.comp Primrec.unpair.to_comp))
  obtain ⟨tree,ht,he⟩ := PartBridge.backwardBridge
  obtain ⟨emit,hf,hg,_⟩ := C01_02.forward
  refine ⟨fun e => emit (tree 1 (c.curry e)).code,
    hf.comp (ht.comp (.const 1) (Code.primrec₂_curry.comp (.const c) .id).to_comp), ?_⟩
  intro m x
  rw [hg, PartialTree.packedEval, he]
  have one : FND04.PairData.tupleT (List.ofFn (PartialTree.unpackTuple 1 x)) = x := by
    simp [List.ofFn_succ, PartialTree.unpackTuple, FND04.PairData.tupleT]
  rw [one, Code.eval_curry, hc]
  simp [simulate_ok]

end
end PC2D1.FND05.TapeDecode
