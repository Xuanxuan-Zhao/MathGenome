import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RegisterToExpr
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BoundedRun
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PartialTrees

namespace PC2D1.FND05.RegisterToExpr
open FND04 PairData PartialTree
open PRScheme (pack)
noncomputable section

private def two {α : Type} (a b : α) : Fin 2 → α :=
  Fin.cons a (Fin.cons b Fin.elim0)

private theorem compTwo {k} (f : PartialTree 2) (a b : PartialTree k)
    (x : Fin k → ℕ) (u v : ℕ) (ha : a.eval x = Part.some u)
    (hb : b.eval x = Part.some v) :
    (comp f (two a b)).eval x = f.eval (two u v) := by
  have h : gather (fun i => (two a b i).eval x) = Part.some (two u v) := by
    apply Part.eq_some_iff.mpr
    rw [mem_gather]
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.elim0 l) j) i
    · exact Part.eq_some_iff.mp ha
    · exact Part.eq_some_iff.mp hb
  rw [eval, h, Part.bind_some]

private theorem universal : ∃ f : PartialTree 2, ∀ e x,
    f.eval (two e x) = Register.phi e x := by
  classical
  have hp : Primrec (fun a : Fin 3 → ℕ => 1 - BoundedRun.H (a 0) (a 1) (a 2)) := by
    have h (i : Fin 3) : Primrec (fun a : Fin 3 → ℕ => a i) :=
      Primrec.fin_app.comp .id (.const i)
    exact Primrec.nat_sub.comp (.const 1)
      (BoundedRun.H_pr.comp ((h 0).pair ((h 1).pair (h 2))))
  obtain ⟨g,hg⟩ := (PRScheme.tuple_iff _).mpr hp
  obtain ⟨v,hv⟩ := BoundedRun.schemes.2
  let t : PartialTree 2 := mu (liftPR g)
  let args : Fin 3 → PartialTree 2 := Fin.snoc (fun i => proj i) t
  refine ⟨comp (liftPR v) args, fun e x => ?_⟩
  let a := two e x
  let c := Register.initial x
  let p := Register.decodeProgram e
  let R := Register.haltsAt p c
  have test (s : ℕ) : (liftPR g).eval (Fin.snoc a s) =
      Part.some (if R s then 0 else 1) := by
    rw [eval_liftPR, hg]
    change Part.some (1 - BoundedRun.H ((Fin.snoc (α := fun _ => ℕ) a s) (Fin.castSucc 0))
      ((Fin.snoc (α := fun _ => ℕ) a s) (Fin.castSucc 1)) ((Fin.snoc (α := fun _ => ℕ) a s) (Fin.last 2))) = _
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    change Part.some (1 - BoundedRun.H e x s) = _
    rw [(BoundedRun.correct e x s).1]
    unfold R Register.haltsAt p c
    split <;> rfl
  have search (s : ℕ) : s ∈ t.eval a ↔ R s ∧ ∀ i < s, ¬ R i := by
    unfold t
    rw [mem_mu]
    simp [test, Part.mem_some_iff]
  have output (s : ℕ) (hs : s ∈ t.eval a) :
      (comp (liftPR v) args).eval a = Part.some ((Register.run p c s).regs 0) := by
    have h : gather (fun i => (args i).eval a) = Part.some (Fin.snoc a s) := by
      apply Part.eq_some_iff.mpr
      rw [mem_gather]
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · unfold args; rw [Fin.snoc_last, Fin.snoc_last]; exact hs
      · simp [args, eval]
    rw [eval, h, Part.bind_some, eval_liftPR, hv]
    change Part.some (BoundedRun.V ((Fin.snoc (α := fun _ => ℕ) a s) (Fin.castSucc 0))
      ((Fin.snoc (α := fun _ => ℕ) a s) (Fin.castSucc 1)) ((Fin.snoc (α := fun _ => ℕ) a s) (Fin.last 2))) = _
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    change Part.some (BoundedRun.V e x s) = _
    have halt : (Register.run p c s).tag = .halted := ((search s).mp hs).1
    rw [(BoundedRun.correct e x s).2, ite_eq_left halt]
  change (comp (liftPR v) args).eval a = Register.eval p x
  by_cases h : ∃ s, R s
  · rw [output (Nat.find h) ((search _).mpr ⟨Nat.find_spec h, fun _ => Nat.find_min h⟩)]
    symm; apply Part.eq_some_iff.mpr; exact ⟨h, rfl⟩
  · apply Part.ext
    intro z
    rw [mem_comp]
    constructor
    · rintro ⟨y,hy,_⟩
      have ht := hy (Fin.last 2)
      simp only [args, Fin.snoc_last] at ht
      exact (h ⟨_, ((search _).mp ht).1⟩).elim
    · exact fun hz => (h hz.1).elim

private def numeral (k : ℕ) : ℕ → PartialTree k
  | 0 => zero
  | n+1 => comp succ (fun _ => numeral k n)

private theorem numeral_eval (k n : ℕ) (x : Fin k → ℕ) :
    (numeral k n).eval x = Part.some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : gather (fun _ : Fin 1 => (numeral k n).eval x) = Part.some (fun _ => n) := by
      apply Part.eq_some_iff.mpr
      rw [mem_gather]
      exact fun _ => Part.eq_some_iff.mp ih
    rw [numeral, eval, h, Part.bind_some]
    rfl

private theorem numeral_pr : Primrec₂ (fun k n => (numeral k n).code) := by
  have step : Primrec₂ (fun k : ℕ => fun q : ℕ × ℕ => pack (k, 3, succ.code, [q.2])) :=
    (PRScheme.compCodePR.comp (.pair .fst (.pair (.const _)
      (Primrec.list_cons.comp (Primrec.snd.comp .snd) (.const []))))).to₂
  have base : Primrec (fun k : ℕ => pack (k,0,0,[])) :=
    PRScheme.syntaxPR.1.comp (.pair .id (.const _))
  apply (Primrec.nat_rec base step).of_eq
  intro k n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numeral]
    exact congrArg (fun r => pack (k,3,succ.code,[r])) ih

private def tupleExpr (b : PartialTree 2) {k : ℕ} :
    {n : ℕ} → (Fin n → Fin k) → PartialTree k
  | 0, _ => zero
  | 1, i => proj (i 0)
  | n+2, i => comp b (two (proj (i 0)) (tupleExpr b (fun j : Fin (n+1) => i j.succ)))

private theorem tuple_eval (b : PartialTree 2)
    (hb : ∀ u v, b.eval (two u v) = Part.some (pairT u v))
    {k : ℕ} (x : Fin k → ℕ) : ∀ {n} (i : Fin n → Fin k),
    (tupleExpr b i).eval x = Part.some (tupleT (List.ofFn (fun j => x (i j))))
  | 0, _ => by rw [List.ofFn_zero]; rfl
  | 1, i => by rw [List.ofFn_succ, List.ofFn_zero]; rfl
  | n+2, i => by
    rw [tupleExpr, compTwo _ _ _ _ (x (i 0)) _ rfl (tuple_eval b hb x _), hb]
    rw [List.ofFn_succ (f := fun j => x (i j)), List.ofFn_succ, tupleT]

private def prepend (b k n r : ℕ) :=
  let a := pack (k, 2, k - (n+1), [])
  if n = 0 then a else pack (k, 3, b, [a,r])

private def suffixCode (b k : ℕ) : ℕ → ℕ
  | 0 => pack (k,0,0,[])
  | n+1 => prepend b k n (suffixCode b k n)

private theorem suffix_pr (b : ℕ) : Primrec₂ (suffixCode b) := by
  have step : Primrec₂ (fun k : ℕ => fun q : ℕ × ℕ => prepend b k q.1 q.2) := by
    have a : Primrec (fun p : ℕ × ℕ × ℕ => pack (p.1,2,p.1 - (p.2.1+1),[])) :=
      PRScheme.syntaxPR.1.comp (.pair .fst (.pair (.const 2) (.pair
        (Primrec.nat_sub.comp .fst (Primrec.succ.comp (Primrec.fst.comp .snd))) (.const []))))
    exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .snd) (.const 0)) a
      (PRScheme.compCodePR.comp (.pair .fst (.pair (.const b)
        (Primrec.list_cons.comp a (Primrec.list_cons.comp (Primrec.snd.comp .snd)
          (.const []))))))).to₂
  have base : Primrec (fun k : ℕ => pack (k,0,0,[])) :=
    PRScheme.syntaxPR.1.comp (.pair .id (.const _))
  apply (Primrec.nat_rec base step).of_eq
  intro k n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (prepend b k n) ih

private theorem code_two {k} (f : PartialTree 2) (a b : PartialTree k) :
    (comp f (two a b)).code = pack (k,3,f.code,[a.code,b.code]) := by
  rw [code, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

private theorem tuple_code (b : PartialTree 2) {k : ℕ} :
    ∀ {n} (i : Fin n → Fin k), n ≤ k → (∀ j, (i j).val = k - n + j.val) →
    (tupleExpr b i).code = suffixCode b.code k n
  | 0, _, _, _ => rfl
  | 1, i, _, hi => by
    rw [tupleExpr, code, hi]
    rfl
  | n+2, i, h, hi => by
    rw [tupleExpr, code_two, code.eq_3, hi, tuple_code b _ (by omega) (by
      intro j
      rw [hi, Fin.val_succ]
      omega)]
    rfl

private theorem roundtrip (p : Register.Program) (tag : ℕ) :
    Register.decodeProgram (Register.encodeProgram p tag) = p := by
  have inv (i : Register.Instr) : Register.decodeInstr (Register.encodeInstr i) = i := by
    cases i with
    | halt => rfl
    | inc r j =>
      rw [Register.encodeInstr, Register.decodeInstr]
      split <;> try omega
      split <;> try omega
      rw [
        show (2 * pairT r j + 1) / 2 = pairT r j by omega,
        (Pair.projections _ _).1, (Pair.projections _ _).2]
    | dec r j l =>
      rw [Register.encodeInstr, Register.decodeInstr]
      split <;> try omega
      split <;> try omega
      rw [
        show (2 * pairT r (pairT j l) + 2 - 2) / 2 = pairT r (pairT j l) by omega]
      simp only [(Pair.projections _ _).1, (Pair.projections _ _).2]
  rw [Register.decodeProgram, Register.encodeProgram, (Pair.projections _ _).1,
    StringCodes.decode_code, List.map_map, show Register.decodeInstr ∘ Register.encodeInstr = id
      from funext inv, List.map_id]

theorem effective : translation := by
  obtain ⟨f,hf⟩ := universal
  have pairPR : Primrec (fun a : Fin 2 → ℕ => pairT (a 0) (a 1)) :=
    Pair.pairT_pr.comp (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1))
  obtain ⟨g,hg⟩ := (PRScheme.tuple_iff _).mpr pairPR
  let b := liftPR g
  have hb (u v : ℕ) : b.eval (two u v) = Part.some (pairT u v) := by
    rw [eval_liftPR, hg]
    rfl
  let compile (k e : ℕ) := comp f (two (numeral k e) (tupleExpr b (id : Fin k → Fin k)))
  have he (k e : ℕ) (x : Fin k → ℕ) :
      (compile k e).eval x = Register.phi e (tupleT (List.ofFn x)) := by
    unfold compile
    rw [compTwo _ _ _ _ _ _ (numeral_eval _ _ _) (tuple_eval b hb x _), hf]
    rfl
  refine ⟨compile, ?_, he, ?_⟩
  · have pr : Primrec (fun p : ℕ × ℕ =>
        pack (p.1,3,f.code,[(numeral p.1 p.2).code, suffixCode b.code p.1 p.1])) :=
      PRScheme.compCodePR.comp (.pair .fst (.pair (.const _) (Primrec.list_cons.comp
        (numeral_pr.comp .fst .snd) (Primrec.list_cons.comp
          ((suffix_pr b.code).comp .fst .fst) (.const [])))))
    apply pr.to₂.of_eq
    intro k e
    unfold compile
    rw [code_two, tuple_code b _ (le_refl _) (by simp)]
  · intro k p tag x
    rw [he, Register.phi, roundtrip]

end
end PC2D1.FND05.RegisterToExpr
