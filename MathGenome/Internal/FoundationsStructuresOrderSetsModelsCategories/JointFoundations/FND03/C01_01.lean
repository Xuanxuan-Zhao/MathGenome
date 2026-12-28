import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Syntax

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w z u' v'
namespace JointFoundations.FND03

theorem syntaxSmall (L : Language.{u,v}) (α : Type z) :
  Small.{max u z} (L.Term α) ∧ ∀ n, Small.{max u v z} (L.BoundedFormula α n) := by
  exact ⟨inferInstance, fun _ => inferInstance⟩

theorem evaluationUnique (L : Language.{u,v}) (α : Type z) (M : Type w)
    [L.Structure M] [Nonempty M] :
  Evaluates (L := L) (α := α) (M := M) Term.realize ∧
  ∀ E : (α → M) → L.Term α → M, Evaluates E → E = Term.realize := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_⟩
  intro E h
  funext s t
  induction t with
  | var x => exact h.1 s x
  | func f ts ih =>
    rw [h.2 s f ts, Term.realize]
    exact congrArg (funMap f) (funext ih)

theorem satisfactionUnique (L : Language.{u,v}) (α : Type z) (M : Type w)
    [L.Structure M] [Nonempty M] :
  Satisfies (L := L) (α := α) (M := M) (fun _ => BoundedFormula.Realize) ∧
  ∀ S : Satisfaction L α M, Satisfies S → S = fun _ => BoundedFormula.Realize := by
  constructor
  · intro n s b
    exact ⟨fun h => h, fun _ _ => Iff.rfl, fun {_} _ _ => Iff.rfl,
      fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  intro S h
  funext n p s b
  apply propext
  induction p with
  | falsum => exact iff_false_intro (h _ s b).1
  | equal t r => exact (h _ s b).2.1 t r
  | rel R ts => exact (h _ s b).2.2.1 R ts
  | imp p q ip iq =>
    exact ((h _ s b).2.2.2.1 p q).trans (imp_congr (ip b) (iq b))
  | all p ih =>
    exact ((h _ s b).2.2.2.2 p).trans (forall_congr' fun a => ih (Fin.snoc b a))

theorem derivedClauses {L : Language.{u,v}} {α : Type z} {M : Type w}
    [L.Structure M] [Nonempty M] {n} (s : α → M) (b : Fin n → M)
    (p q : L.BoundedFormula α n) (r : L.BoundedFormula α (n+1)) :
  (⊤ : L.BoundedFormula α n).Realize s b ∧
  (p.not.Realize s b ↔ ¬p.Realize s b) ∧
  ((p ⊓ q).Realize s b ↔ p.Realize s b ∧ q.Realize s b) ∧
  (r.ex.Realize s b ↔ ∃ a : M, r.Realize s (Fin.snoc b a)) := by
  exact ⟨BoundedFormula.realize_top.mpr trivial, BoundedFormula.realize_not,
    BoundedFormula.realize_inf, BoundedFormula.realize_ex⟩

theorem termLocal {L : Language.{u,v}} {α : Type z} [DecidableEq α]
    {M : Type w} [L.Structure M] [Nonempty M] (t : L.Term α) (s s' : α → M) :
  (∀ x ∈ t.varFinset, s x = s' x) → t.realize s = t.realize s' := by
  intro h
  have e := Term.realize_restrictVar (t := t) (f := Subtype.val) (v := s) s
    (fun _ => rfl)
  exact e.symm.trans (Term.realize_restrictVar s' (fun a => h a a.property))

theorem formulaLocal {L : Language.{u,v}} {α : Type z} [DecidableEq α]
    {M : Type w} [L.Structure M] [Nonempty M] {n} (p : L.BoundedFormula α n)
    (s s' : α → M) (b : Fin n → M) :
  (∀ x ∈ p.freeVarFinset, s x = s' x) → (p.Realize s b ↔ p.Realize s' b) := by
  intro h
  have e := BoundedFormula.realize_restrictFreeVar (φ := p) (f := Subtype.val)
    (v := s) (xs := b) s (fun _ => rfl)
  exact e.symm.trans (BoundedFormula.realize_restrictFreeVar s' (fun a => h a a.property))

theorem finiteSignatureSupport {L : Language.{u,v}} {K : Language.{u',v'}}
    {α : Type z} (f g : L →ᴸ K) :
  (∀ t : L.Term α, AgreeSymbols f g (termSymbols t) → f.onTerm t = g.onTerm t) ∧
  (∀ {n} (p : L.BoundedFormula α n), AgreeSymbols f g (formulaSymbols p) →
    f.onBoundedFormula p = g.onBoundedFormula p) := by
  exact ⟨termSupport f g, formulaSupport f g⟩

end JointFoundations.FND03
