import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PolyCodes
import Mathlib.Tactic.Ring
import Mathlib.Data.List.OfFn

namespace PC2D1.FND05.PolyCodes
open Primrec

@[simp] theorem val_repr (z : ℤ) : val (reprZ z) = z := by
  simp only [val, reprZ]
  omega

private theorem run {n} (p : ZExpr (Fin n)) (x : Fin n → Signed) (s : List Signed) :
    ∃ z, (emit p).foldl (step (List.ofFn x)) s = z :: s ∧ val z = p.eval (val ∘ x) := by
  induction p generalizing s with
  | var i =>
    refine ⟨x i, ?_, rfl⟩
    simp [emit, step, List.getD, i.isLt]
  | const z => exact ⟨_, rfl, val_repr z⟩
  | sub p q hp hq =>
    obtain ⟨u, hu, eu⟩ := hp s
    obtain ⟨v, hv, ev⟩ := hq (u :: s)
    simp only [emit, List.foldl_append, hu, hv, ZExpr.eval, ← eu, ← ev]
    refine ⟨diff u v, rfl, ?_⟩
    simp [diff, val]
    ring
  | mul p q hp hq =>
    obtain ⟨u, hu, eu⟩ := hp s
    obtain ⟨v, hv, ev⟩ := hq (u :: s)
    simp only [emit, List.foldl_append, hu, hv, ZExpr.eval, ← eu, ← ev]
    refine ⟨times u v, rfl, ?_⟩
    simp [times, val]
    ring

theorem evaluation : Expected.evaluation := by
  intro n p
  have h (x : Fin n → Signed) : val (evalZ (pack p) (List.ofFn x)) = p.eval (val ∘ x) := by
    obtain ⟨z, hz, ez⟩ := run p x []
    simp only [evalZ, pack, hz]
    exact ez
  refine ⟨h, ?_, ?_⟩
  · intro x
    rw [evalN, List.map_ofFn, h]
    simp [Function.comp_def, val]
  · intro x
    rw [h]
    simp [Function.comp_def]

private theorem emit_subst {m n} (f : Fin m → ZExpr (Fin n)) (g : ℕ → List Op)
    (h : ∀ i, g i.val = emit (f i)) (p : ZExpr (Fin m)) :
    (emit p).flatMap (replace g) = emit (subst f p) := by
  induction p with
  | var i => simpa [emit, subst, replace] using h i
  | const z => rfl
  | sub p q hp hq | mul p q hp hq =>
    simp only [emit, subst, List.flatMap_append, hp, hq]
    rfl

private theorem eval_subst {α β} (f : α → ZExpr β) (p : ZExpr α) (x : β → ℤ) :
    (subst f p).eval x = p.eval (fun i => (f i).eval x) := by
  induction p <;> simp_all [subst, ZExpr.eval]

theorem numeral : Expected.numeral := by
  intro n a p
  constructor
  · unfold plug pack plugExpr
    refine Prod.ext rfl (emit_subst _ _ ?_ p)
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [emit]
  · intro x
    unfold plugExpr
    rw [eval_subst]
    apply congrArg (fun y => p.eval y)
    funext i
    cases i using Fin.cases <;> simp [ZExpr.eval]

theorem substitution : Expected.substitution := by
  intro n p
  constructor
  · unfold squares pack squaresExpr
    exact Prod.ext rfl (emit_subst _ _ (fun i => rfl) p)
  · intro x
    simp [squaresExpr, eval_subst, four, plus, ZExpr.eval, pow_two]

private theorem prDiff : Primrec₂ diff :=
  to₂ <| pair (nat_add.comp (fst.comp fst) (snd.comp snd))
    (nat_add.comp (snd.comp fst) (fst.comp snd))

private theorem prTimes : Primrec₂ times :=
  to₂ <| pair
    (nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
      (nat_mul.comp (snd.comp fst) (snd.comp snd)))
    (nat_add.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
      (nat_mul.comp (snd.comp fst) (fst.comp snd)))

private theorem prStep {α : Type} [Primcodable α] {x s : α → List Signed} {o : α → Op}
    (hx : Primrec x) (hs : Primrec s) (ho : Primrec o) :
    Primrec (fun a => step (x a) (s a) (o a)) := by
  unfold step
  have u := (list_getD (0,0)).comp hs (const 1)
  have v := (list_getD (0,0)).comp hs (const 0)
  refine sumCasesOn ho (Primrec₂.mk ?_) (Primrec₂.mk ?_)
  · exact list_cons.comp ((list_getD (0,0)).comp (hx.comp fst) snd) (hs.comp fst)
  · refine sumCasesOn snd (Primrec₂.mk ?_) (Primrec₂.mk ?_)
    · exact list_cons.comp snd (hs.comp (fst.comp fst))
    · exact list_cons.comp (Primrec.cond snd
        ((prTimes.comp u v).comp (fst.comp fst))
        ((prDiff.comp u v).comp (fst.comp fst)))
        ((list_tail.comp (list_tail.comp hs)).comp (fst.comp fst))

theorem prEvalZ : Primrec₂ evalZ := by
  unfold evalZ
  apply Primrec₂.mk
  refine ((list_getD (0,0)).comp ?_ (const 0))
  exact list_foldl (snd.comp fst) (const [])
    (to₂ (prStep (snd.comp fst) (fst.comp snd) (snd.comp snd)))

theorem prEvalN : Primrec₂ evalN :=
  to₂ <| prEvalZ.comp fst (list_map snd (to₂ (pair snd (const 0))))

private theorem single {α β : Type} [Primcodable α] [Primcodable β] {f : α → β}
    (h : Primrec f) : Primrec fun a => [f a] := list_cons.comp h (const [])

private theorem prReplace {α : Type} [Primcodable α] {f : α → ℕ → List Op}
    {l : α → List Op} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun a => (l a).flatMap (replace (f a)) := by
  refine list_flatMap hl (Primrec₂.mk ?_)
  unfold replace
  exact sumCasesOn snd (to₂ (hf.comp (fst.comp fst) snd))
    (to₂ (single (sumInr.comp snd)))

theorem prPlug : Primrec₂ plug := by
  have h (a : ℕ) : lit a = Sum.inr (Sum.inl (a,0)) := by simp [lit, reprZ]
  unfold plug
  simp only [h]
  apply Primrec₂.mk
  refine (pair (nat_sub.comp (fst.comp snd) (const 1))
    (prReplace (snd.comp snd) (Primrec₂.mk ?_)))
  exact Primrec.ite (Primrec.eq.comp snd (const 0))
    (single (sumInr.comp (sumInl.comp (pair (fst.comp fst) (const 0)))))
    (single (sumInl.comp (nat_sub.comp snd (const 1))))

private theorem prSqOps : Primrec sqOps := by
  have sq (j : ℕ) : Primrec fun i : ℕ =>
      [Sum.inl (4*i+j), Sum.inl (4*i+j), bin true] := by
    have h : Primrec fun i : ℕ => (Sum.inl (4*i+j) : Op) :=
      sumInl.comp (nat_add.comp (nat_mul.comp (const 4) .id) (const j))
    exact list_cons.comp h (list_cons.comp h (const [bin true]))
  unfold sqOps
  exact list_append.comp (list_append.comp (list_append.comp (list_append.comp
    (list_append.comp (list_append.comp (list_append.comp (list_append.comp
      (list_append.comp (sq 0) (const _)) (sq 1)) (const _)) (const _))
        (sq 2)) (const _)) (const _)) (sq 3)) (const _)

theorem prSquares : Primrec squares :=
  pair (nat_mul.comp (const 4) fst) (prReplace snd (to₂ (prSqOps.comp snd)))

theorem effective : Expected.effective := ⟨prEvalZ, prEvalN, prPlug, prSquares⟩

private theorem prTest : Primrec₂ test := by
  apply Primrec₂.mk
  unfold test
  have e : Primrec (fun a : Code × List ℕ => evalN a.1 a.2) := prEvalN
  exact (PrimrecPred.and (Primrec.eq.comp (list_length.comp snd) (fst.comp fst))
    (Primrec.eq.comp (fst.comp e) (snd.comp e))).decide

private theorem dom (c : Code) :
    (search c).Dom ↔ ∃ l : List ℕ, l.length = c.1 ∧ val (evalN c l) = 0 := by
  have ht (l : List ℕ) : true ∈ Part.some (test c l) ↔
      l.length = c.1 ∧ val (evalN c l) = 0 := by
    simp only [Part.mem_some_iff, test, val, sub_eq_zero, Int.natCast_inj]
    rw [eq_comm, decide_eq_true_eq]
  refine Iff.trans (Nat.rfind_dom (p := fun k => Part.some (test c (Denumerable.ofNat (List ℕ) k)))) ?_
  constructor
  · rintro ⟨k,hk,_⟩
    exact ⟨_, (ht _).mp hk⟩
  · rintro ⟨l,hl⟩
    refine ⟨Encodable.encode l, ?_, fun {_} _ => trivial⟩
    rw [Denumerable.ofNat_encode]
    exact (ht _).mpr hl

theorem semidecision : Expected.semidecision := by
  refine ⟨?_, ?_, ?_⟩
  · unfold search
    apply Partrec.rfind
    exact (prTest.comp fst ((Primrec.ofNat (List ℕ)).comp snd)).to_comp.partrec.to₂
  · intro c
    rw [dom]
    constructor
    · rintro ⟨l,hl,h⟩
      unfold SolN
      rw [← hl]
      exact ⟨l.get, by simpa using h⟩
    · rintro ⟨x,hx⟩
      exact ⟨List.ofFn x, List.length_ofFn, hx⟩
  · intro c hc
    simp [dom, hc]

end PC2D1.FND05.PolyCodes
