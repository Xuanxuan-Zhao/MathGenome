import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Axioms

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core

private theorem atom {M : Type w} (E : M → M → Prop) {α : Type}
    (x y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.mem x y) s ↔ E (s x) (s y) := by
  rfl

private theorem equalityAtom {M : Type w} [L.Structure M] {α : Type}
    (x y : α) (s : α → M) :
    Formula.Realize (Core.eq x y) s ↔ s x = s y := by
  rfl

theorem closeInputSemantics : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) {n : ℕ}
    (p : Form (Option (Fin n))),
  satisfies E (closeInput p) default ↔ ∀ a (v : Fin n → M), satisfies E p (fun i => i.elim a v) := by
  intro M _ E n p
  let _ := Core.interpret E
  unfold satisfies Core.satisfies Core.closeInput
  rw [BoundedFormula.realize_alls]
  have aux (x : Fin (n+1) → M) :
      (BoundedFormula.relabel (n := n+1) (β := Empty)
        (fun i : Option (Fin n) => Sum.inr (i.elim 0 Fin.succ)) p).Realize
        (default : Empty → M) x ↔
      Formula.Realize p (fun i => i.elim (x 0) (fun j => x j.succ)) := by
    rw [BoundedFormula.realize_relabel, Formula.Realize]
    apply iff_of_eq
    congr 1
    · funext i
      cases i <;> rfl
    · exact Subsingleton.elim _ _
  constructor
  · intro h a v
    simpa only [Fin.cons_zero, Fin.cons_succ] using (aux (Fin.cons a v)).mp (h _)
  · intro h x
    exact (aux x).mpr (h _ _)

theorem memZF : ∀ σ : L.Sentence, σ ∈ ZF ↔
  σ = extensionalityAx ∨ σ = emptySetAx ∨ σ = pairingAx ∨ σ = unionAx ∨
  σ = powerSetAx ∨ σ = infinityAx ∨ σ = foundationAx ∨
  (∃ n, ∃ φ : Form (Option (Fin n)), σ = separation φ) ∨
  (∃ n, ∃ ψ : Form (Option (Option (Fin n))), σ = replacement ψ) := by
  intro σ
  simp only [Core.ZF, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    or_assoc]

theorem memZFC : ∀ σ : L.Sentence, σ ∈ ZFC ↔ σ = choiceAx ∨ σ ∈ ZF := by
  intro σ
  exact Set.mem_insert_iff

theorem schemeFreshness : ∀ n : ℕ,
  (∀ i : Option (Fin n), i.elim none (fun j => some (some (some j))) ≠ some none) ∧
  (∀ i : Option (Option (Fin n)),
    i.elim (some none) (fun k => k.elim none (fun j => some (some (some (some j))))) ≠
      some (some none)) ∧
  (∀ i : Option (Option (Fin n)),
    i.elim none (fun k => k.elim (some (some none)) (fun j => some (some (some (some j))))) ≠
      some none) := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i) <;> simp [Option.elim]
  · rintro (_ | _ | i) <;> simp [Option.elim]
  · rintro (_ | _ | i) <;> simp [Option.elim]

theorem extensionalitySemantics : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E extensionalityAx default ↔
  ∀ a b, (∀ t, E t a ↔ E t b) → a = b := by
  intro M _ E
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.extensionalityAx, univClause, Formula.realize_imp,
    Formula.realize_iff, atom, equalityAtom, Option.elim]

theorem emptySetSemantics : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E emptySetAx default ↔
  ∃ a, ∀ t, ¬ E t a := by
  intro M _ E
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.emptySetAx, Core.empty, univClause, existClause,
    Formula.realize_not, atom, Option.elim]

theorem pairingSemantics : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E pairingAx default ↔
  ∀ a b, ∃ c, ∀ t, E t c ↔ t = a ∨ t = b := by
  intro M _ E
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.pairingAx, Core.unordered, univClause, existClause,
    Formula.realize_iff, Formula.realize_sup, atom, equalityAtom, Option.elim]

theorem unionSemantics : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E unionAx default ↔
  ∀ a, ∃ b, ∀ t, E t b ↔ ∃ u, E u a ∧ E t u := by
  intro M _ E
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.unionAx, Core.bex, univClause, existClause, Formula.realize_iff,
    Formula.realize_inf, atom, Option.elim]

theorem powerSetSemantics : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E powerSetAx default ↔
  ∀ a, ∃ b, ∀ t, E t b ↔ ∀ u, E u t → E u a := by
  intro M _ E
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.powerSetAx, Core.ball, Core.subset, univClause, existClause,
    Formula.realize_imp, Formula.realize_iff, atom, Option.elim]

theorem infinitySemantics : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E infinityAx default ↔
  ∃ a, (∃ e, E e a ∧ ∀ t, ¬ E t e) ∧
    ∀ t, E t a → ∃ u, E u a ∧ ∀ s, E s u ↔ E s t ∨ s = t := by
  intro M _ E
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.infinityAx, Core.ball, Core.bex, Core.empty, Core.successor,
    univClause, existClause, Formula.realize_imp, Formula.realize_iff, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_not, atom, equalityAtom, Option.elim]

theorem foundationSemantics : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E foundationAx default ↔
  ∀ a, (∃ x, E x a) → ∃ t, E t a ∧ ∀ x, E x t → ¬ E x a := by
  intro M _ E
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.foundationAx, Core.ball, Core.bex, Core.empty, univClause,
    existClause, Formula.realize_imp, Formula.realize_inf, Formula.realize_not, atom, Option.elim,
    not_forall, Classical.not_not]

theorem choiceSemantics : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E choiceAx default ↔
  ∀ I A, (graphOn E A I ∧ ∀ i, E i I → ∀ y, graphValue E A i y → ∃ x, E x y) →
    ∃ f, graphOn E f I ∧ ∀ i, E i I → ∀ y, graphValue E A i y →
      ∃ x, E x y ∧ graphValue E f i x := by
  intro M _ E
  let _ := Core.interpret E
  simp only [Core.satisfies, Core.choiceAx, Core.ball, Core.bex, Core.empty, Core.unordered,
    Core.functionGraph, Core.domain, Core.uniqueValue, Core.eval, Core.pair, graphOn, graphValue,
    kuratowski, twoSet, ExistsUnique, univClause, existClause, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_inf, Formula.realize_sup, Formula.realize_not, atom,
    equalityAtom, Option.elim, not_forall, Classical.not_not]

theorem separationSemantics : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) {n : ℕ}
    (φ : Form (Option (Fin n))),
  satisfies E (separation φ) default ↔ ∀ a (v : Fin n → M), ∃ b, ∀ t,
    E t b ↔ E t a ∧ satisfies E φ (fun i => i.elim t v) := by
  intro M _ E n p
  let _ := Core.interpret E
  unfold separation Core.separation
  rw [closeInputSemantics]
  simp only [Core.satisfies, univClause, existClause, Formula.realize_iff, Formula.realize_inf,
    atom, Formula.realize_relabel, Function.comp_def, Option.elim]
  repeat' first
    | rfl
    | (apply forall_congr'; intro)
    | (apply exists_congr; intro)
    | apply and_congr | apply iff_congr
  all_goals
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> rfl

theorem replacementSemantics : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) {n : ℕ}
    (ψ : Form (Option (Option (Fin n)))),
  satisfies E (replacement ψ) default ↔ ∀ a (v : Fin n → M),
    (∀ t, E t a → ∃! u, satisfies E ψ (fun i => i.elim u (fun j => j.elim t v))) →
    ∃ b, ∀ u, E u b ↔ ∃ t, E t a ∧ satisfies E ψ (fun i => i.elim u (fun j => j.elim t v)) := by
  intro M _ E n p
  let _ := Core.interpret E
  unfold replacement Core.replacement
  rw [closeInputSemantics]
  simp only [Core.satisfies, Core.ball, Core.bex, Core.applyReplacement, ExistsUnique, univClause,
    existClause, Formula.realize_imp, Formula.realize_iff, Formula.realize_inf, atom,
    equalityAtom, Formula.realize_relabel, Function.comp_def, Option.elim]
  repeat' first
    | rfl
    | (apply forall_congr'; intro)
    | (apply exists_congr; intro)
    | apply imp_congr | apply and_congr | apply iff_congr
  all_goals
    apply iff_of_eq
    congr 1
    funext i
    rcases i with (_ | _ | i) <;> rfl

end JointFoundations.FND02
