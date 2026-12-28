import Mathlib.ModelTheory.Complexity

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w z u' v' w' z'
namespace JointFoundations.FND03

theorem simultaneousSubst {L : Language.{u,v}} {α : Type z} {M : Type w}
    [L.Structure M] [Nonempty M] {β : Type z'} (σ : α → L.Term β)
    (s : β → M) (t : L.Term α) {n : ℕ} (p : L.BoundedFormula α n) (b : Fin n → M) :
    (t.subst σ).realize s = t.realize (fun x => (σ x).realize s) ∧
    ((p.subst σ).Realize s b ↔ p.Realize (fun x => (σ x).realize s) b) := by
  exact ⟨Term.realize_subst, BoundedFormula.realize_subst⟩

theorem reductTruth {L : Language.{u,v}} {α : Type z} {M : Type w}
    [L.Structure M] [Nonempty M] {K : Language.{u',v'}} [K.Structure M]
    (i : L →ᴸ K) [i.IsExpansionOn M] {n : ℕ} (p : L.BoundedFormula α n)
    (s : α → M) (b : Fin n → M) :
    (i.onBoundedFormula p).Realize s b ↔ p.Realize s b := by
  exact i.realize_onBoundedFormula p

theorem isomorphismTruth {L : Language.{u,v}} {α : Type z} {M : Type w}
    [L.Structure M] [Nonempty M] {N : Type w'} [L.Structure N] [Nonempty N]
    (e : M ≃[L] N) {n : ℕ} (p : L.BoundedFormula α n)
    (s : α → M) (b : Fin n → M) :
    p.Realize (e ∘ s) (e ∘ b) ↔ p.Realize s b := by
  exact StrongHomClass.realize_boundedFormula e p

theorem embeddingQFTruth {L : Language.{u,v}} {α : Type z} {M : Type w}
    [L.Structure M] [Nonempty M] {N : Type w'} [L.Structure N] [Nonempty N]
    (f : M ↪[L] N) {n : ℕ} (p : L.BoundedFormula α n)
    (s : α → M) (b : Fin n → M) (h : p.IsQF) :
    p.Realize (f ∘ s) (f ∘ b) ↔ p.Realize s b := by
  exact h.realize_embedding f

theorem namesToVariables {L : Language.{u,v}} {α : Type z} {M : Type w}
    [L.Structure M] [Nonempty M] {ι : Type z'}
    [L[[ι]].Structure M] [(L.lhomWithConstants ι).IsExpansionOn M]
    {n : ℕ} (s : α → M) (b : Fin n → M) (p : L[[ι]].BoundedFormula α n) :
    (BoundedFormula.constantsVarsEquiv p).Realize (Sum.elim (fun a => ↑(L.con a)) s) b ↔
      p.Realize s b := by
  exact BoundedFormula.realize_constantsVarsEquiv

theorem variablesToNames {L : Language.{u,v}} {α : Type z} {M : Type w}
    [L.Structure M] [Nonempty M] {ι : Type z'}
    [L[[ι]].Structure M] [(L.lhomWithConstants ι).IsExpansionOn M]
    {n : ℕ} (s : α → M) (b : Fin n → M) (q : L.BoundedFormula (ι ⊕ α) n) :
    (BoundedFormula.constantsVarsEquiv.symm q).Realize s b ↔
      q.Realize (Sum.elim (fun a => ↑(L.con a)) s) b := by
  have hp := namesToVariables (L := L) s b (BoundedFormula.constantsVarsEquiv.symm q)
  rw [Equiv.apply_symm_apply] at hp
  exact hp.symm

end JointFoundations.FND03
