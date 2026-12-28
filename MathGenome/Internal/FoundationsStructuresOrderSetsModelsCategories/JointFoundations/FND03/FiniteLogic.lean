import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FiniteLogic

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w z

namespace JointFoundations.FND03
noncomputable section

abbrev quantifierRank {L : Language.{u,v}} {α : Type z} : ∀ {n}, L.BoundedFormula α n → ℕ :=
  Specs.JointFoundations.FND03.quantifierRank_value (L := L) (α := α)

abbrev rankType (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M] {m : ℕ} (q : ℕ) (a : Fin m → M) : Set (TupleFormula L m) :=
  Specs.JointFoundations.FND03.rankType_value L q a

/-- All index maps are allowed, including the empty map for nullary symbols. -/
abbrev tuplePartialIso (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {N : Type z} [L.Structure N] [Finite N] [Nonempty N] {m : ℕ} (a : Fin m → M) (b : Fin m → N) : Prop :=
  Specs.JointFoundations.FND03.tuplePartialIso_value L a b

/-- The starting tuples include any named elements. Moves append to both tuples. -/
abbrev efWin (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {N : Type z} [L.Structure N] [Finite N] [Nonempty N] : ℕ → ∀ {m : ℕ}, (Fin m → M) → (Fin m → N) → Prop :=
  Specs.JointFoundations.FND03.efWin_value L

abbrev gaifmanGraph (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)] (M : Type w) [L.Structure M] [Finite M] [Nonempty M] : SimpleGraph M :=
  Specs.JointFoundations.FND03.gaifmanGraph_value L M

abbrev gaifmanBall (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M] (x : M) (r : ℕ) : Set M :=
  Specs.JointFoundations.FND03.gaifmanBall_value L x r

/-- Unary size with a terminator, followed by one truth table per symbol. -/
abbrev relationCode (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {d : ℕ} (symbols : Fin d ≃ (Σ k, L.Relations k)) {n : ℕ} (label : Fin n ≃ M) : List Bool :=
  Specs.JointFoundations.FND03.relationCode_value L symbols label

abbrev labelInvariant (M : Type w) (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {d : ℕ} (symbols : Fin d ≃ (Σ k, L.Relations k)) (P : List Bool → Prop) : Prop :=
  Specs.JointFoundations.FND03.labelInvariant_value M L symbols P

variable (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
  {M : Type w} [L.Structure M] [Finite M] [Nonempty M]

theorem relationCode_length {d : ℕ} (symbols : Fin d ≃ (Σ k, L.Relations k))
    {n : ℕ} (label : Fin n ≃ M) :
    n ≤ (relationCode L symbols label).length := by
  simp only [relationCode, Specs.JointFoundations.FND03.relationCode_value,
    List.length_append, List.length_replicate]
  exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem mem_gaifmanBall (x y : M) (r : ℕ) :
    y ∈ gaifmanBall L x r ↔ ∃ p : (gaifmanGraph L M).Walk x y, p.length ≤ r := by
  change (gaifmanGraph L M).edist x y ≤ (r : ℕ∞) ↔ _
  constructor
  · intro h
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (lt_of_le_of_lt h (WithTop.coe_lt_top r)).ne
    exact ⟨p, by exact_mod_cast hp.trans_le h⟩
  · rintro ⟨p, hp⟩
    exact p.edist_le.trans (by exact_mod_cast hp)

end
end JointFoundations.FND03
