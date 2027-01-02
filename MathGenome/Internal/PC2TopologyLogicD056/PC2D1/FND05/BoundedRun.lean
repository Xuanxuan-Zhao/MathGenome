import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BoundedRun
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Register
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_01

namespace PC2D1.FND05.BoundedRun
open Register StringCodes PC2D1.FND04 PairData
noncomputable section

namespace Impl
abbrev transition := BoundedRun.transition
abbrev sim := BoundedRun.sim
abbrev H := BoundedRun.H
abbrev V := BoundedRun.V
end Impl

def table (e : ℕ) (f : Registers) := code ((List.range (e+1)).map (fun i => f i))

theorem table_read (e : ℕ) (f : Registers) (r : ℕ) (hr : r ≤ e) :
    read (table e f) r = f r := by
  have h : r < ((List.range (e+1)).map (fun i => f i)).length := by simp; omega
  rw [table, read_code, List.getD, List.getElem?_eq_getElem h]
  simp

theorem table_replace (e : ℕ) (f : Registers) (r a : ℕ) :
    replace (table e f) r a = table e (f.update r a) := by
  unfold table
  rw [edits.1]
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi hj
  by_cases h : i = r
  · subst i
    simp [Finsupp.update_apply]
  · simp [Finsupp.update_apply, h, Ne.symm h]

theorem read_le (u i : ℕ) : read u i ≤ u := by
  have ht : tails u i ≤ u := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [tails]
      refine le_trans ?_ ih
      cases tails u i with
      | zero => exact le_rfl
      | succ n => exact (tail_lt _ (Nat.succ_pos n)).le
  unfold StringCodes.read
  refine le_trans ?_ ht
  cases tails u i with
  | zero => exact le_rfl
  | succ n => exact Nat.le_succ_of_le (Pair.reconstruction n).2.1

theorem fetch (e i : ℕ) :
    (decodeProgram e)[i]? =
    if i < length (fstT e) then some (decodeInstr (read (fstT e) i)) else none := by
  unfold decodeProgram decode
  split
  · next h => rw [List.getElem?_eq_getElem (by simpa using h)]; simp
  · next h => rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]

theorem one_step (e : ℕ) (c : Config) (h : ∀ i, e < i → c.regs i = 0) :
    transition e (pack e c) = pack e (step (decodeProgram e) c) ∧
    ∀ i, e < i → (step (decodeProgram e) c).regs i = 0 := by
  obtain ⟨pc,f,t⟩ := c
  change ∀ i, e < i → f i = 0 at h
  have hu (r a : ℕ) (hr : r ≤ e) (i : ℕ) (hi : e < i) : f.update r a i = 0 := by
    rw [Finsupp.update_apply, if_neg (by omega), h i hi]
  cases t with
  | halted | looping => exact ⟨rfl,h⟩
  | running =>
    change transition e (0,pc,table e f) = _ ∧ _
    simp only [transition, if_true, step, fetch]
    split
    · have hn : read (fstT e) pc ≤ e := (read_le _ _).trans (Pair.reconstruction e).2.1
      generalize read (fstT e) pc = n at hn ⊢
      by_cases hz : n = 0
      · simp only [decodeInstr, hz, if_true]; exact ⟨rfl,h⟩
      by_cases ho : n % 2 = 1
      · have hr : fstT (n / 2) ≤ e :=
          (Pair.reconstruction _).2.1.trans ((Nat.div_le_self _ _).trans hn)
        simp only [decodeInstr, hz, ho, if_false, if_true, execute,
          table_read _ _ _ hr, table_replace]
        exact ⟨rfl,hu _ _ hr⟩
      · have hr : fstT ((n-2) / 2) ≤ e :=
          (Pair.reconstruction _).2.1.trans ((Nat.div_le_self _ _).trans
            ((Nat.sub_le _ _).trans hn))
        simp only [decodeInstr, hz, ho, if_false, execute, table_read _ _ _ hr, table_replace]
        split
        · exact ⟨rfl,h⟩
        · exact ⟨rfl,hu _ _ hr⟩
    · exact ⟨rfl,h⟩

theorem correspondence : Spec.correspondence := by
  intro e x s
  induction s with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro i hi
    simp [run, initial, start, Finsupp.single_apply, show 0 ≠ i by omega]
  | succ s ih =>
    simp only [sim, run, ih.1]
    exact one_step e _ ih.2

theorem permanent : Spec.permanent := by
  intro p c s t h ht
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    rw [run, ih, step]
    cases he : (run p c s).tag with
    | running => exact False.elim (ht he)
    | halted | looping => rfl

theorem missing : Spec.missing := by
  intro p c ht hp s
  have h : run p c 1 = {c with tag := .looping} := by
    simp [run, step, ht, List.getElem?_eq_none hp]
  exact (permanent p c 1 (s+1) (by omega) (by rw [h]; simp)).trans h

theorem correct : Spec.correct := by
  intro e x s
  unfold H V
  rw [(correspondence e x s).1]
  generalize run (decodeProgram e) (initial x) s = c
  obtain ⟨pc,f,t⟩ := c
  have h := table_read e f 0 (Nat.zero_le e)
  unfold table at h
  cases t <;> simp [pack, h]

theorem stable : Spec.stable := by
  intro e x s t h hs
  rw [(correct e x s).1] at hs
  split at hs
  · next ht =>
      have he := permanent (decodeProgram e) (initial x) s t h (by rw [ht]; decide)
      rw [(correct e x t).1, (correct e x t).2, (correct e x s).2, he, if_pos ht]
      exact ⟨rfl,rfl⟩
  · contradiction

theorem execute_pr : Primrec₂ execute := by
  have u : Primrec (fun a : ℕ × ℕ => a.1 / 2) := Primrec.nat_div.comp .fst (.const 2)
  have v : Primrec (fun a : ℕ × ℕ => (a.1 - 2) / 2) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp .fst (.const 2)) (.const 2)
  have r := Pair.fstT_pr.comp u
  have d := Pair.fstT_pr.comp v
  have j := Pair.sndT_pr.comp v
  have z := read_pr.comp (Primrec.snd (α := ℕ)) d
  exact (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const 2)) (.const 1))
    (.pair (.const 0) (.pair (Pair.sndT_pr.comp u)
      (replace_pr.comp .snd (r.pair (Primrec.succ.comp (read_pr.comp .snd r))))))
    (Primrec.ite (Primrec.eq.comp z (.const 0))
      (.pair (.const 0) (.pair (Pair.sndT_pr.comp j) .snd))
      (.pair (.const 0) (.pair (Pair.fstT_pr.comp j)
        (replace_pr.comp .snd (d.pair (Primrec.nat_sub.comp z (.const 1)))))))).to₂

theorem transition_pr : Primrec₂ transition := by
  have pc : Primrec (fun a : ℕ × State => a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have u : Primrec (fun a : ℕ × State => fstT a.1) := Pair.fstT_pr.comp .fst
  have n := read_pr.comp u pc
  exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .snd) (.const 0))
    (Primrec.ite (Primrec.nat_lt.comp pc (length_pr.comp u))
      (Primrec.ite (Primrec.eq.comp n (.const 0))
        (.pair (.const 1) (Primrec.snd.comp .snd))
        (execute_pr.comp n (Primrec.snd.comp (Primrec.snd.comp .snd))))
      (.pair (.const 2) (Primrec.snd.comp .snd))) .snd).to₂

theorem initial_pr : Primrec (fun a : ℕ × ℕ => pack a.1 (initial a.2)) := by
  have entry : Primrec₂ (fun a : ℕ × ℕ => fun i : ℕ => if 0 = i then a.2 else 0) :=
    (Primrec.ite (Primrec.eq.comp (.const 0) .snd) (Primrec.snd.comp .fst) (.const 0)).to₂
  have b : Primrec (fun a : ℕ × ℕ => a.1 + 1) := Primrec.succ.comp .fst
  apply (Primrec.pair (.const 0) (Primrec.pair (.const 0) (tabulation b entry))).of_eq
  intro a
  simp [pack, initial, start, Finsupp.single_apply]

theorem sim_pr : Primrec (fun a : State => sim a.1 a.2.1 a.2.2) := by
  have stepPR : Primrec₂ (fun a : ℕ × ℕ => fun q : ℕ × State => transition a.1 q.2) :=
    (transition_pr.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .snd)).to₂
  have it : Primrec₂ (fun a : ℕ × ℕ => sim a.1 a.2) := by
    apply (Primrec.nat_rec initial_pr stepPR).of_eq
    intro a s
    induction s with
    | zero => rfl
    | succ s ih => exact congrArg (transition a.1) ih
  exact it.comp (.pair .fst (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)

theorem H_pr : Primrec (fun a : State => H a.1 a.2.1 a.2.2) :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp sim_pr) (.const 1)) (.const 1) (.const 0)

theorem V_pr : Primrec (fun a : State => V a.1 a.2.1 a.2.2) :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp sim_pr) (.const 1))
    (read_pr.comp (Primrec.snd.comp (Primrec.snd.comp sim_pr)) (.const 0)) (.const 0)

theorem primitive : Spec.primitive := ⟨transition_pr, sim_pr, H_pr, V_pr⟩

theorem schemes : Spec.schemes := by
  have h (i : Fin 3) : Primrec (fun a : Fin 3 → ℕ => a i) :=
    Primrec.fin_app.comp .id (.const i)
  have triple := (h 0).pair ((h 1).pair (h 2))
  exact ⟨(PRScheme.tuple_iff _).mpr (H_pr.comp triple),
    (PRScheme.tuple_iff _).mpr (V_pr.comp triple)⟩

end
end PC2D1.FND05.BoundedRun
