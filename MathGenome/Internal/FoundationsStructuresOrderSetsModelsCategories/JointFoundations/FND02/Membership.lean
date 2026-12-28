import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Membership
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Syntax

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02

/- The shared syntax lives in Core so that other independent specifications
can also refer to these very same formula trees. -/
abbrev language := @L
abbrev interpret := @Core.interpret
abbrev satisfies := @Core.satisfies
abbrev classSet := @Core.classSet
abbrev entails := @Core.entails
abbrev empty := @Core.empty
abbrev relation := @Core.relation
abbrev mem := @Core.mem
abbrev eq := @Core.eq
abbrev subset := @Core.subset
abbrev successor := @Core.successor
abbrev domain := @Core.domain
abbrev uniqueValue := @Core.uniqueValue
abbrev functionGraph := @Core.functionGraph
abbrev unordered := @Core.unordered
abbrev pair := @Core.pair
abbrev eval := @Core.eval
abbrev restriction := @Core.restriction
abbrev bind := @Core.bind
abbrev numeral := @Core.numeral
noncomputable abbrev tuple := @Core.tuple
abbrev guarded := @Core.guarded
abbrev relativize := @Core.relativize
abbrev univ := @Core.univ
abbrev exist := @Core.exist
abbrev ball := @Core.ball
abbrev bex := @Core.bex

theorem memClause {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (x y : α) : satisfies E (mem x y) s ↔ E (s x) (s y) := by
  rfl

theorem guardSlot {M : Type w} [L.Structure M] {α : Type}
    (s : α → M) (D : Form (Option α)) {n : ℕ} (xs : Fin n → M) (a : M) :
    (BoundedFormula.relabel (n := n+1)
      (fun i => i.elim (.inr (Fin.last n)) Sum.inl) D).Realize s (Fin.snoc xs a) ↔
      Formula.Realize D (fun i => i.elim a s) := by
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  apply iff_of_eq
  congr 1
  · funext i
    cases i <;> simp [Option.elim]
  · exact Subsingleton.elim _ _

theorem univClause {M : Type w} [L.Structure M] {α : Type}
    (s : α → M) (p : Form (Option α)) :
    Formula.Realize (univ p) s ↔ ∀ a : M, Formula.Realize p (fun i => i.elim a s) := by
  rw [Formula.Realize, univ, Core.univ, BoundedFormula.realize_all]
  exact forall_congr' (guardSlot s p (default : Fin 0 → M))

theorem existClause {M : Type w} [L.Structure M] {α : Type}
    (s : α → M) (p : Form (Option α)) :
    Formula.Realize (exist p) s ↔ ∃ a : M, Formula.Realize p (fun i => i.elim a s) := by
  rw [Formula.Realize, exist, Core.exist, BoundedFormula.realize_ex]
  exact exists_congr (guardSlot s p (default : Fin 0 → M))

theorem entailsAt {M : Type w} [L.Structure M] [Nonempty M]
    (T : L.Theory) [M ⊨ T] {α : Type} (p : Form α) (s : α → M) :
    entails T p → Formula.Realize p s :=
  FND03.consequenceAt T p s

end JointFoundations.FND02
