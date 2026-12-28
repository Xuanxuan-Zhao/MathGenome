import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Acl

open FirstOrder FirstOrder.Language
universe u v w z

namespace JointFoundations.FND03

/-- Algebraic closure in the ambient structure, allowing the empty parameter tuple. -/
def acl (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) : Set M :=
  {x | ∃ (n : ℕ) (φ : TupleFormula L (n + 1)) (b : Fin n → M),
    Set.range b ⊆ A ∧ x ∈ unarySolutions φ b ∧ (unarySolutions φ b).Finite}

/-- Strong minimality of δ(x;c). The extension parameters d are unrestricted. -/
def StronglyMinimal {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {n : ℕ} (δ : TupleFormula L (n + 1)) (c : Fin n → M) : Prop :=
  (unarySolutions δ c).Infinite ∧
  ∀ (N : Type (max u v w)) [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    (k : ℕ) (ψ : TupleFormula L (k + 1)) (d : Fin k → N),
    (unarySolutions δ (e ∘ c) ∩ unarySolutions ψ d).Finite ∨
    (unarySolutions δ (e ∘ c) \ unarySolutions ψ d).Finite

def ClIndependent {α : Type w} (cl : Set α → Set α) (I : Set α) : Prop :=
  ∀ x ∈ I, x ∉ cl (I \ {x})

def ClBasis {α : Type w} (cl : Set α → Set α) (D B : Set α) : Prop :=
  B ⊆ D ∧ ClIndependent cl B ∧ D ⊆ cl B

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type z} [L.Structure N] [Nonempty N]

private theorem smallHull (L : Language.{u,v}) [L.Structure N]
    (s : Set N) [Small.{max u v w} s] :
    ∃ (P : Type (max u v w)) (_ : L.Structure P) (f : P ↪ₑ[L] N), s ⊆ Set.range f := by
  let K := L.sum L.skolem₁
  let S := (Substructure.closure (L.sum L.skolem₁) s).elementarySkolem₁Reduct
  have : Small.{max u v w} S := by
    dsimp [S]
    rw [Substructure.coeSort_elementarySkolem₁Reduct, ← SetLike.coe_sort_coe,
      Substructure.coe_closure_eq_range_term_realize]
    have : Small.{max u v w} (K.Term s) :=
      small_of_injective (Term.relabelEquiv (L := K) (equivShrink.{max u v w} s)).injective
    exact small_range _
  let g := (Equiv.bundledInducedEquiv L (equivShrink.{max u v w} S))
  refine ⟨_, _, S.subtype.comp g.symm.toElementaryEmbedding, ?_⟩
  intro x hx
  let a : S := ⟨x, Substructure.subset_closure hx⟩
  exact ⟨g a, congrArg S.subtype (g.symm_apply_apply a)⟩

omit [Nonempty N] in
private theorem infinitePreimage {α : Type*} {s : Set N} (h : s.Infinite)
    (f : α → N) (hf : Set.range (fun i => (h.natEmbedding s i).val) ⊆ Set.range f) :
    (f ⁻¹' s).Infinite := by
  intro fin
  apply Set.infinite_range_of_injective (Subtype.val_injective.comp (h.natEmbedding s).injective)
  apply (fin.image f).subset
  rintro _ ⟨i, rfl⟩
  obtain ⟨a, ha⟩ := hf ⟨i, rfl⟩
  exact ⟨a, show f a ∈ s from ha.symm ▸ (h.natEmbedding s i).property, ha⟩

omit [Nonempty N] in
private theorem preimageSolutions {P : Type*} [L.Structure P] (f : P ↪ₑ[L] N)
    {k : ℕ} (ψ : TupleFormula L (k + 1)) (b : Fin k → P) :
    f ⁻¹' unarySolutions ψ (f ∘ b) = unarySolutions ψ b := by
  ext x
  change ψ.Realize (Fin.cons (f x) (f ∘ b)) ↔ ψ.Realize (Fin.cons x b)
  rw [← Fin.comp_cons, f.map_formula]

/-- The test for strong minimality applies to extensions in arbitrary universes.
A split would persist in the Skolem hull of the base, the cutting parameters,
and countably many witnesses on each side. -/
theorem StronglyMinimal.inExtension {n : ℕ} {δ : TupleFormula L (n + 1)} {c : Fin n → M}
    (h : StronglyMinimal δ c) (e : M ↪ₑ[L] N)
    {k : ℕ} (ψ : TupleFormula L (k + 1)) (d : Fin k → N) :
    (unarySolutions δ (e ∘ c) ∩ unarySolutions ψ d).Finite ∨
    (unarySolutions δ (e ∘ c) \ unarySolutions ψ d).Finite := by
  by_contra! bad
  obtain ⟨h₁, h₂⟩ := bad
  let a := fun i => (h₁.natEmbedding _ i).val
  let b := fun i => (h₂.natEmbedding _ i).val
  obtain ⟨P, inst, f, hf⟩ := smallHull.{u,v,w,z} L
    (Set.range e ∪ Set.range d ∪ (Set.range a ∪ Set.range b))
  have he : ∀ x, ∃ y, f y = e x := fun x => hf (.inl (.inl ⟨x,rfl⟩))
  have hd : ∀ i, ∃ y, f y = d i := fun i => hf (.inl (.inr ⟨i,rfl⟩))
  choose g hg using he
  choose t ht using hd
  let j : M ↪ₑ[L] P := {
    toFun := g
    map_formula' := by
      intro m φ x
      rw [← f.map_formula, ← Function.comp_assoc, show f ∘ g = e from funext hg,
        e.map_formula] }
  have : Nonempty P := Nonempty.map g inferInstance
  have hA := infinitePreimage h₁ f (fun _ hx => hf (.inr (.inl hx)))
  have hB := infinitePreimage h₂ f (fun _ hx => hf (.inr (.inr hx)))
  have hc : e ∘ c = f ∘ (j ∘ c) := funext fun i => (hg (c i)).symm
  rw [Set.preimage_inter, hc, ← show f ∘ t = d from funext ht,
    preimageSolutions, preimageSolutions] at hA
  rw [Set.preimage_sdiff, hc, ← show f ∘ t = d from funext ht,
    preimageSolutions, preimageSolutions] at hB
  exact (h.2 P j k ψ t).elim hA hB

end JointFoundations.FND03
