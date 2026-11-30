import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompatibleRelations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.TermConditions

universe s u

namespace UniversalAlgebra.IsDaySequence

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}
  {n : ℕ} {m : Fin (n + 1) → Term S (Fin 4)}

/-- If the first and fourth inputs and the second and third inputs are related,
the Day evaluation is related to the first input. -/
private theorem eval_rel_first
    (h : ∀ i x y, (m i).eval M ![x, y, y, x] = x)
    (θ : Congruence M) {a b c d : A} (hac : θ a c) (hbd : θ b d)
    (i : Fin (n + 1)) : θ ((m i).eval M ![a, b, d, c]) a := by
  have hEval : θ ((m i).eval M ![a, b, d, c]) ((m i).eval M ![a, b, b, a]) := by
    apply θ.compatible.eval
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, and_true]
    exact ⟨θ.iseqv.refl a, θ.iseqv.refl b, θ.iseqv.symm hbd, θ.iseqv.symm hac⟩
  simpa only [h i a b] using hEval

/-- When the middle entries are congruent, the Day evaluations characterize
congruence of the outer entries. -/
theorem rel_iff_eval (h : IsDaySequence M m)
    (δ : Congruence M) {a b c d : A} (hbd : δ b d) :
    δ a c ↔ ∀ i : Fin (n + 1),
      δ ((m i).eval M ![a, a, c, c]) ((m i).eval M ![a, b, d, c]) := by
  obtain ⟨hFirst, hLast, hDiagonal, hEven, hOdd⟩ := h
  let r (i : Fin (n + 1)) := (m i).eval M ![a, a, c, c]
  let t (i : Fin (n + 1)) := (m i).eval M ![a, b, d, c]
  change δ a c ↔ ∀ i, δ (r i) (t i)
  constructor
  · intro hac i
    exact δ.iseqv.trans (eval_rel_first hDiagonal δ hac hac i)
      (δ.iseqv.symm (eval_rel_first hDiagonal δ hac hbd i))
  · intro hrt
    have hReplace (i : Fin (n + 1)) : δ (t i) ((m i).eval M ![a, b, b, c]) := by
      dsimp only [t]
      apply δ.compatible.eval
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, and_true]
      exact ⟨δ.iseqv.refl a, δ.iseqv.refl b, δ.iseqv.symm hbd, δ.iseqv.refl c⟩
    have hChain : ∀ i, δ (r 0) (r i) := by
      refine Fin.induction (motive := fun i => δ (r 0) (r i)) (δ.iseqv.refl _) ?_
      intro i ih
      obtain he | ho := Nat.even_or_odd i.val
      · have hStep : r i.castSucc = r i.succ := hEven i he a c
        rwa [← hStep]
      · have hMove := hReplace i.castSucc
        rw [hOdd i ho a b c] at hMove
        have ht : δ (t i.castSucc) (t i.succ) :=
          δ.iseqv.trans hMove (δ.iseqv.symm (hReplace i.succ))
        exact δ.iseqv.trans (δ.iseqv.trans ih (hrt i.castSucc))
          (δ.iseqv.trans ht (δ.iseqv.symm (hrt i.succ)))
    simpa only [r, hFirst, hLast] using hChain (Fin.last n)

/-- Day's shifting argument for a reflexive compatible relation. -/
theorem shift (h : IsDaySequence M m) {R : A → A → Prop}
    (hRefl : ∀ x, R x x) (hCompat : Compatible M R)
    (θ δ : Congruence M) {a b c d : A}
    (hab : R a b) (hcd : R c d) (hac : θ a c) (hbd : θ b d)
    (hInter : ∀ ⦃x y : A⦄, R x y ∧ θ x y → δ x y) (hδbd : δ b d) : δ a c := by
  have hDiagonal := h.2.2.1
  apply (h.rel_iff_eval δ hδbd).2
  intro i
  refine hInter ⟨hCompat.eval (m i) ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, and_true]
    exact ⟨hRefl a, hab, hcd, hRefl c⟩
  · exact θ.iseqv.trans (eval_rel_first hDiagonal θ hac hac i)
      (θ.iseqv.symm (eval_rel_first hDiagonal θ hac hbd i))

end UniversalAlgebra.IsDaySequence
