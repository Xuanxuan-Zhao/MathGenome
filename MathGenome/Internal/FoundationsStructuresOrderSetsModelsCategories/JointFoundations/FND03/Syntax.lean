import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Syntax

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w z u' v'
namespace JointFoundations.FND03

def existsName {L : Language.{u,v}} (x : ℕ) (p : NamedFormula L) : NamedFormula L :=
  (bindName x p).ex

theorem binding {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (x : ℕ) (p : NamedFormula L) (a : M) :
    (bindName x p).Realize s (fun _ => a) ↔ p.Realize (Function.update s x a) := by
  unfold bindName
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  have h : (Sum.elim s ((fun _ : Fin 1 => a) ∘ Fin.castAdd 0) ∘
      (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y)) = Function.update s x a := by
    funext y
    by_cases e : y = x <;> simp [e]
  rw [h]
  exact iff_of_eq (congrArg (BoundedFormula.Realize p (Function.update s x a))
    (Subsingleton.elim _ _))

theorem opening {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (x : ℕ) (p : L.BoundedFormula ℕ 1) :
    (openName x p).Realize s ↔ p.Realize s (fun _ => s x) := by
  unfold openName
  rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
  rfl

theorem exName {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (x : ℕ) (p : NamedFormula L) :
    Formula.Realize (bindName x p).ex s ↔ ∃ a : M, p.Realize (Function.update s x a) := by
  rw [Formula.Realize, BoundedFormula.realize_ex]
  apply exists_congr
  intro a
  have h : Fin.snoc (default : Fin 0 → M) a = fun _ : Fin 1 => a := by
    funext i
    rw [Subsingleton.elim (α := Fin 1) i (Fin.last 0)]
    exact Fin.snoc_last ..
  rw [h, binding]

theorem allName {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (x : ℕ) (p : NamedFormula L) :
    Formula.Realize (bindName x p).all s ↔ ∀ a : M, p.Realize (Function.update s x a) := by
  rw [Formula.Realize, BoundedFormula.realize_all]
  apply forall_congr'
  intro a
  have h : Fin.snoc (default : Fin 0 → M) a = fun _ : Fin 1 => a := by
    funext i
    rw [Subsingleton.elim (α := Fin 1) i (Fin.last 0)]
    exact Fin.snoc_last ..
  rw [h, binding]

theorem termClauses {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (x : ℕ) {n : ℕ} (f : L.Functions n) (ts : Fin n → NamedTerm L) :
    (Term.var x : NamedTerm L).realize s = s x ∧
    (Term.func f ts).realize s = funMap f (fun i => (ts i).realize s) := by
  exact ⟨rfl, rfl⟩

theorem atomicClauses {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (t r : NamedTerm L) {n : ℕ} (R : L.Relations n) (ts : Fin n → NamedTerm L) :
    ((t.equal r).Realize s ↔ t.realize s = r.realize s) ∧
    ((R.formula ts).Realize s ↔ RelMap R (fun i => (ts i).realize s)) := by
  exact ⟨Formula.realize_equal, Formula.realize_rel⟩

theorem booleanClauses {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (p q : NamedFormula L) :
    (⊤ : NamedFormula L).Realize s ∧ ¬(⊥ : NamedFormula L).Realize s ∧
    (Formula.Realize p.not s ↔ ¬p.Realize s) ∧
    ((p ⊓ q).Realize s ↔ p.Realize s ∧ q.Realize s) ∧
    (Formula.Realize (p.imp q) s ↔ (p.Realize s → q.Realize s)) := by
  exact ⟨Formula.realize_top.mpr trivial, Formula.realize_bot.mp,
    Formula.realize_not, Formula.realize_inf, Iff.rfl⟩

theorem logicalConstants {L : Language.{u,v}} :
    (⊤ : L.Sentence).IsQF ∧ (⊥ : L.Sentence).IsQF := by
  exact ⟨BoundedFormula.IsQF.top, BoundedFormula.isQF_bot⟩

theorem substitution {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (f : ℕ → NamedTerm L) (t : NamedTerm L) (p : NamedFormula L) :
    (t.subst f).realize s = t.realize (fun i => (f i).realize s) ∧
    (Formula.Realize (p.subst f) s ↔ p.Realize (fun i => (f i).realize s)) := by
  exact ⟨Term.realize_subst, BoundedFormula.realize_subst⟩

theorem consequenceAt {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (T : L.Theory) [M ⊨ T] {α : Type z} (p : L.Formula α) (s : α → M) :
    Consequence T p → p.Realize s := by
  exact fun h => Theory.ModelsBoundedFormula.realize_formula h M

theorem modelExists {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (T : L.Theory) [M ⊨ T] :
    T.IsSatisfiable := by
  exact Theory.Model.isSatisfiable M

theorem theoryClauses {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] (T : L.Theory) (p : L.Sentence) :
    (p ∈ L.completeTheory M ↔ M ⊨ p) ∧
    (M ⊨ T ↔ T ⊆ L.completeTheory M) ∧
    (ElementarilyEquivalent L M N ↔ L.completeTheory M = L.completeTheory N) ∧
    (Complete T ↔ T.IsSatisfiable ∧ ∀ q : L.Sentence, Consequence T q ∨ Consequence T q.not) := by
  exact ⟨Iff.rfl, Theory.model_iff_subset_completeTheory, Iff.rfl, Iff.rfl⟩


theorem AgreeSymbols.mono {L : Language.{u,v}} {K : Language.{u',v'}} {f g : L →ᴸ K}
    {s t : Finset L.Symbols} (h : AgreeSymbols f g s) (ht : t ⊆ s) : AgreeSymbols f g t :=
  ⟨fun a ha => h.1 a (ht ha), fun a ha => h.2 a (ht ha)⟩

theorem termSupport {L : Language.{u,v}} {K : Language.{u',v'}} {α : Type z} (f g : L →ᴸ K) (t : L.Term α) :
    AgreeSymbols f g (termSymbols t) → f.onTerm t = g.onTerm t := by
  classical
  induction t with
  | var => exact fun _ => rfl
  | func a ts ih =>
    intro h
    rw [termSymbols] at h
    rw [LHom.onTerm, LHom.onTerm, h.1 a (Finset.mem_insert_self ..)]
    congr 1
    funext i
    exact ih i (h.mono fun b hb => Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hb⟩))

theorem formulaSupport {L : Language.{u,v}} {K : Language.{u',v'}} {α : Type z} (f g : L →ᴸ K) {n} (p : L.BoundedFormula α n) :
    AgreeSymbols f g (formulaSymbols p) → f.onBoundedFormula p = g.onBoundedFormula p := by
  classical
  induction p with
  | falsum => exact fun _ => rfl
  | equal t r =>
    intro h
    rw [formulaSymbols] at h
    rw [LHom.onBoundedFormula, LHom.onBoundedFormula,
      termSupport f g t (h.mono Finset.subset_union_left),
      termSupport f g r (h.mono Finset.subset_union_right)]
  | rel R ts =>
    intro h
    rw [formulaSymbols] at h
    have e : f.onTerm ∘ ts = g.onTerm ∘ ts := by
      funext i
      exact termSupport f g _ (h.mono fun b hb => Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hb⟩))
    rw [LHom.onBoundedFormula, LHom.onBoundedFormula, e, h.2 R (Finset.mem_insert_self ..)]
  | imp p q ip iq =>
    intro h
    rw [formulaSymbols] at h
    rw [LHom.onBoundedFormula, LHom.onBoundedFormula,
      ip (h.mono Finset.subset_union_left), iq (h.mono Finset.subset_union_right)]
  | all p ih =>
    intro h
    rw [formulaSymbols] at h
    rw [LHom.onBoundedFormula, LHom.onBoundedFormula, ih h]


private theorem substLeft {L : Language.{u,v}} {α : Type z} [DecidableEq α]
    (f g : α → L.Term ℕ) {n} (t : L.Term (α ⊕ Fin n))
    (h : ∀ x ∈ t.varFinsetLeft, f x = g x) :
    t.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)) =
    t.subst (Sum.elim (Term.relabel Sum.inl ∘ g) (Term.var ∘ Sum.inr)) := by
  induction t with
  | var x =>
    cases x with
    | inl x => simp [Term.subst, h x (by simp [Term.varFinsetLeft])]
    | inr => rfl
  | func a ts ih =>
    rw [Term.subst, Term.subst]
    congr 1
    funext i
    exact ih i fun x hx => h x (by
      rw [Term.varFinsetLeft]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)

theorem substSupport {L : Language.{u,v}} {α : Type z} [DecidableEq α] (f g : α → L.Term ℕ) {n} (p : L.BoundedFormula α n) :
    (∀ x ∈ p.freeVarFinset, f x = g x) → p.subst f = p.subst g := by
  intro h
  induction p with
  | falsum => rfl
  | equal t r =>
    rw [BoundedFormula.freeVarFinset] at h
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel,
      substLeft f g t (fun x hx => h x (Finset.mem_union_left _ hx)),
      substLeft f g r (fun x hx => h x (Finset.mem_union_right _ hx))]
  | rel R ts =>
    rw [BoundedFormula.freeVarFinset] at h
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel]
    congr 1
    funext i
    exact substLeft f g _ fun x hx => h x
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  | imp p q ip iq =>
    rw [BoundedFormula.freeVarFinset] at h
    exact congrArg₂ BoundedFormula.imp (ip fun x hx => h x (Finset.mem_union_left _ hx))
      (iq fun x hx => h x (Finset.mem_union_right _ hx))
  | all p ih => exact congrArg BoundedFormula.all (ih h)

end JointFoundations.FND03
