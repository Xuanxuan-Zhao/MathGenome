import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Rank

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w z
namespace JointFoundations.FND03

def IsDefinableBinaryTree
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}
    (X : List Bool → Set (Fin n → M)) : Prop :=
  ∀ s, (X s).Nonempty ∧ (Set.univ : Set M).Definable L (X s) ∧
    X (s ++ [false]) ⊆ X s ∧ X (s ++ [true]) ⊆ X s ∧
    Disjoint (X (s ++ [false])) (X (s ++ [true]))

/-- Total transcendence in the chosen ambient model, in all finite arities. -/
def IsTotallyTranscendental
    (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] : Prop :=
  ∀ (n : ℕ) (X : List Bool → Set (Fin n → M)), ¬ IsDefinableBinaryTree L X

/-- Lower bounds with splitting parameters allowed from B. -/
def rankGEOver
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}
    (B : Set M) (X : Set (Fin n → M)) (α : Ordinal.{z}) : Prop :=
  Ordinal.limitRecOn (motive := fun _ => Set (Fin n → M) → Prop) α
    (fun Y => Y.Nonempty)
    (fun _ prev Y => ∃ D : ℕ → Set (Fin n → M),
      (∀ i, D i ⊆ Y ∧ B.Definable L (D i) ∧ prev (D i)) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)))
    (fun _ _ prev Y => ∀ β h, prev β h Y) X

def morleyRankGE
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}) : Prop :=
  rankGEOver L Set.univ X α

def HasMorleyRank
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}) : Prop :=
  morleyRankGE L X α ∧ ¬ morleyRankGE L X (α + 1)

/-- The rank −∞. -/
def HasBottomMorleyRank
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) : Prop :=
  X = ∅

/-- The rank +∞. -/
def HasInfiniteMorleyRank
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) : Prop :=
  ∀ α : Ordinal.{w}, morleyRankGE L X α

def morleyDegreeWitness
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}) (d : ℕ) : Prop :=
  ∃ D : Fin d → Set (Fin n → M),
    (∀ i, D i ⊆ X ∧ (Set.univ : Set M).Definable L (D i) ∧ HasMorleyRank L (D i) α) ∧
    Pairwise (fun i j => Disjoint (D i) (D j))

/-- Degree d at ordinal rank α, expressed by an attained maximum. -/
def HasMorleyDegree
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}) (d : ℕ) : Prop :=
  HasMorleyRank L X α ∧ morleyDegreeWitness L X α d ∧
    ∀ k, morleyDegreeWitness L X α k → k ≤ d

def formulaMorleyRankGE
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {n : ℕ} (φ : L[[A]].Formula (Fin n)) (α : Ordinal.{w}) : Prop :=
  morleyRankGE L {x : Fin n → M | φ.Realize x} α

/-- Lower bounds for the minimum of the ranks of the formulas in p. -/
def typeMorleyRankGE
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {n : ℕ} (p : TypesOver L A n) (α : Ordinal.{w}) : Prop :=
  ∀ φ : L[[A]].Formula (Fin n), Formula.equivSentence φ ∈ p.toTheory →
    formulaMorleyRankGE L φ α

def HasTypeMorleyRank
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {n : ℕ} (p : TypesOver L A n) (α : Ordinal.{w}) : Prop :=
  typeMorleyRankGE L p α ∧ ¬ typeMorleyRankGE L p (α + 1)

def HasInfiniteTypeMorleyRank
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {n : ℕ} (p : TypesOver L A n) : Prop :=
  ∀ α : Ordinal.{w}, typeMorleyRankGE L p α

section
variable (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    {n : ℕ} (X : Set (Fin n → M))

theorem morleyRankGE_zero : morleyRankGE L X 0 ↔ X.Nonempty := by
  simp only [morleyRankGE, rankGEOver, Ordinal.limitRecOn_zero]

theorem morleyRankGE_add_one (α : Ordinal.{w}) :
    morleyRankGE L X (α + 1) ↔ ∃ D : ℕ → Set (Fin n → M),
      (∀ i, D i ⊆ X ∧ (Set.univ : Set M).Definable L (D i) ∧ morleyRankGE L (D i) α) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) := by
  simp only [morleyRankGE, rankGEOver, Ordinal.limitRecOn_add_one]

theorem morleyRankGE_limit (α : Ordinal.{w}) (h : Order.IsSuccLimit α) :
    morleyRankGE L X α ↔ ∀ β < α, morleyRankGE L X β := by
  unfold morleyRankGE rankGEOver
  rw [Ordinal.limitRecOn_limit _ _ _ _ h]

/-- At an ordinal rank the common lower bound is attained. -/
theorem hasTypeMorleyRank_iff_min {A : Set M} (p : TypesOver L A n) (α : Ordinal.{w}) :
    HasTypeMorleyRank L p α ↔ typeMorleyRankGE L p α ∧
      ∃ φ : L[[A]].Formula (Fin n), Formula.equivSentence φ ∈ p.toTheory ∧
        HasMorleyRank L {x : Fin n → M | φ.Realize x} α := by
  constructor
  · rintro ⟨lo, hi⟩
    refine ⟨lo, ?_⟩
    by_contra h
    apply hi
    intro φ hφ
    by_contra hφ'
    exact h ⟨φ, hφ, lo φ hφ, hφ'⟩
  · rintro ⟨lo, φ, hφ, _, hi⟩
    exact ⟨lo, fun h => hi (h φ hφ)⟩

end
end JointFoundations.FND03
