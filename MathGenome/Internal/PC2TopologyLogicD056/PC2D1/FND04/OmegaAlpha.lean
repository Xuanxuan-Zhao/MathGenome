import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaAlpha

namespace PC2D1.FND04.OmegaAlpha
open OmegaCalc Arithmetic FOL.Formula
variable {d : Nat}

/-- On entering a binder, even codes keep their free name, odd codes
refer one binder further out, and code 1 denotes the new variable. -/
private def extend (σ : Nat → Term d) (n : Nat) : Term (d+1) :=
  if n = 1 then .inr (.var 0)
  else shift (σ (if n % 2 = 0 then n else n - 2))

private theorem extend_leaf (σ : Nat → Term d) (Γ : List Nat) (x : Nat) :
    (fun y => extend σ (leafCode (x :: Γ) y)) =
      bindName (fun y => σ (leafCode Γ y)) x := by
  funext y
  by_cases e : y = x
  · subst y
    simp [leafCode, bindName, extend]
  by_cases h : y ∈ Γ
  · simp only [bindName, leafCode, List.mem_cons, e, h, or_true,
      ite_true, List.idxOf_cons_ne Γ (Ne.symm e), extend]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 2
  · simp only [bindName, leafCode, List.mem_cons, e, h, or_self,
      ite_false, extend]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem norm_relabel (σ : Nat → Term d) (f : Nat → Nat) (t : Tm [1]) :
    normTerm σ (t.relabel f) = normTerm (fun y => σ (f y)) t := by
  induction t <;> simp_all [normTerm]

/-- Interpret the fragment of codes in the image of Hilbert formulas.
Bottom gives none so that implication to bottom computes negation. -/
private def decode : {d : Nat} → (Nat → Term d) → FOL.WithEq (lang [1]) → Option (Form d)
  | _, σ, .atom r ts => some (.pred true (normTerm σ (ts (argIndex r))))
  | _, σ, .equal _ a b => some (.eq true (normTerm σ a) (normTerm σ b))
  | _, σ, .imp a b =>
    (decode σ a).map fun A =>
      match decode σ b with
      | none => dual A
      | some B => .bin false (dual A) B
  | _, σ, .all _ a => (decode (extend σ) a).map (.quant true)
  | _, _, _ => none

private theorem decode_code (σ : Nat → Term d) (Γ : List Nat) (a : Fm [1]) :
    decode σ (a.toFOL.alphaCode Γ) =
      some (nnf (fun y => σ (leafCode Γ y)) a) := by
  induction a generalizing d Γ <;>
    simp_all [HilbertSyntax.Formula.toFOL, FOL.Formula.neg, alphaCode,
      decode, nnf, norm_relabel, extend_leaf]

theorem alpha_nnf (ρ : Nat → Term d) (a b : Fm [1]) (h : a.Alpha b) :
    nnf ρ a = nnf ρ b := by
  change a.toFOL.alphaCode [] = b.toFOL.alphaCode [] at h
  have he := congrArg (decode (fun n => ρ (n / 2))) h
  rw [decode_code, decode_code] at he
  simpa [leafCode] using he

end PC2D1.FND04.OmegaAlpha
