import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaNamedSub
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

namespace PC2D1.FND04.OmegaNamedSub
open OmegaCalc Arithmetic
variable {d : Nat}

theorem norm_congr (ρ τ : Nat → Term d) (t : Tm [1])
    (h : ∀ i ∈ t.varFinset, ρ i = τ i) : normTerm ρ t = normTerm τ t := by
  induction t with
  | var i => exact h i (by simp)
  | func op ts ih =>
    rw [normTerm, normTerm]
    congr 1
    funext i
    exact ih i fun z hz => h z (by simp; exact ⟨i,hz⟩)

theorem norm_subst (σ : Nat → Tm [1]) (ρ : Nat → Term d) (t : Tm [1]) :
    normTerm ρ (t.subst σ) = normTerm (fun i => normTerm ρ (σ i)) t := by
  induction t <;> simp_all [normTerm]

theorem nnf_congr (ρ τ : Nat → Term d) (a : Fm [1])
    (h : ∀ i ∈ a.fv, ρ i = τ i) : nnf ρ a = nnf τ a := by
  induction a generalizing d with
  | atom r ts =>
    rw [nnf, nnf, norm_congr ρ τ _ (fun i hi => h i (by
      simp [HilbertSyntax.Formula.fv, HilbertSyntax.Formula.toFOL, FOL.Formula.fv]
      exact ⟨_,hi⟩))]
  | equal s t =>
    change ∀ i ∈ s.varFinset ∪ t.varFinset, _ at h
    rw [nnf, nnf, norm_congr ρ τ s (fun i hi => h i (Finset.mem_union_left _ hi)),
      norm_congr ρ τ t (fun i hi => h i (Finset.mem_union_right _ hi))]
  | neg a ih =>
    rw [nnf, nnf, ih ρ τ (fun i hi => h i (Finset.mem_union_left _ hi))]
  | imp a b ih ij =>
    rw [nnf, nnf, ih ρ τ (fun i hi => h i (Finset.mem_union_left _ hi)),
      ij ρ τ (fun i hi => h i (Finset.mem_union_right _ hi))]
  | all x a ih =>
    rw [nnf, nnf]
    congr 1
    apply ih
    intro i hi
    by_cases e : i = x
    · simp [bindName, e]
    · simp [bindName, e, h i (Finset.mem_erase.mpr ⟨e,hi⟩)]

private theorem shift_next (t : Term d) : shift (OmegaCalc.next t) = OmegaCalc.next (shift t) := by
  cases t <;> rfl

private theorem shift_binary (op : Op 2) (s t : Term d) :
    shift (binary op s t) = binary op (shift s) (shift t) := by
  cases s <;> cases t <;> rfl

theorem shift_norm (ρ : Nat → Term d) (t : Tm [1]) :
    shift (normTerm ρ t) = normTerm (fun i => shift (ρ i)) t := by
  induction t with
  | var => rfl
  | func op ts ih =>
    cases op <;> simp only [normTerm, evalOp, shift_next, shift_binary, ih]
    rfl

/-- Freshness is needed only on images of names free outside the binder. -/
theorem nnf_subst (ρ : Nat → Term d) (a : Fm [1]) (σ : Nat → Tm [1]) :
    nnf ρ (a.subst σ) = nnf (fun i => normTerm ρ (σ i)) a := by
  induction a generalizing d ρ σ with
  | atom | equal => simp only [HilbertSyntax.Formula.subst, nnf, norm_subst]
  | neg a ih => simp only [HilbertSyntax.Formula.subst, nnf, ih]
  | imp a b ih ij => simp only [HilbertSyntax.Formula.subst, nnf, ih, ij]
  | all x a ih =>
    simp only [HilbertSyntax.Formula.subst, nnf, ih]
    congr 1
    apply nnf_congr
    intro i hi
    by_cases e : i = x
    · simp [e, normTerm, bindName]
    · have away (τ : Nat → Term d) : bindName τ x i = shift (τ i) := ite_eq_right e
      rw [Function.update_of_ne e, away, shift_norm]
      apply norm_congr
      intro j hj
      have h := FOL.SubProof.fresh a.toFOL x σ i (Finset.mem_erase.mpr ⟨e, hi⟩)
      exact ite_eq_right (show j ≠ a.toFOL.binderName x σ from fun eq => h (eq ▸ hj))

theorem nnf_inst (ρ : Nat → Term d) (a : Fm [1]) (x : Nat) (t : Tm [1]) :
    nnf ρ (a.inst x t) = nnf (Function.update ρ x (normTerm ρ t)) a := by
  rw [HilbertSyntax.Formula.inst, nnf_subst]
  apply nnf_congr
  intro i _
  by_cases e : i = x <;> simp [FOL.single, e, normTerm]

end PC2D1.FND04.OmegaNamedSub
