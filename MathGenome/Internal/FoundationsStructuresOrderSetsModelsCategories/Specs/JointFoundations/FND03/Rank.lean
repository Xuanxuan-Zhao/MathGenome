import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types
import Mathlib.ModelTheory.Definability
import Mathlib.SetTheory.Ordinal.Arithmetic

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w z

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

/- M is the chosen ambient model. The calculation itself also makes sense
in smaller structures. Saturation and homogeneity enter comparison results.
The main rank uses ordinals in the universe of M, which also contains
the power set of each finite tuple space. -/

def IsDefinableBinaryTree_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}
    (X : List Bool → Set (Fin n → M)), Prop

def IsDefinableBinaryTree_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}
    (X : List Bool → Set (Fin n → M)) : Prop :=
  ∀ s, (X s).Nonempty ∧ (Set.univ : Set M).Definable L (X s) ∧
    X (s ++ [false]) ⊆ X s ∧ X (s ++ [true]) ⊆ X s ∧
    Disjoint (X (s ++ [false])) (X (s ++ [true]))

def IsTotallyTranscendental_type :=
  ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M], Prop

/-- Total transcendence in the chosen ambient model, in all finite arities. -/
def IsTotallyTranscendental_value
    (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] : Prop :=
  ∀ (n : ℕ) (X : List Bool → Set (Fin n → M)), ¬ IsDefinableBinaryTree_value L X

def rankGEOver_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}
    (B : Set M) (X : Set (Fin n → M)) (α : Ordinal.{z}), Prop

/-- Lower bounds with splitting parameters allowed from B. -/
def rankGEOver_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}
    (B : Set M) (X : Set (Fin n → M)) (α : Ordinal.{z}) : Prop :=
  Ordinal.limitRecOn (motive := fun _ => Set (Fin n → M) → Prop) α
    (fun Y => Y.Nonempty)
    (fun _ prev Y => ∃ D : ℕ → Set (Fin n → M),
      (∀ i, D i ⊆ Y ∧ B.Definable L (D i) ∧ prev (D i)) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)))
    (fun _ _ prev Y => ∀ β h, prev β h Y) X

def morleyRankGE_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}), Prop

def morleyRankGE_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}) : Prop :=
  rankGEOver_value L Set.univ X α

def HasMorleyRank_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}), Prop

def HasMorleyRank_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}) : Prop :=
  morleyRankGE_value L X α ∧ ¬ morleyRankGE_value L X (α + 1)

def HasBottomMorleyRank_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)), Prop

/-- The rank −∞. -/
def HasBottomMorleyRank_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) : Prop :=
  X = ∅

def HasInfiniteMorleyRank_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)), Prop

/-- The rank +∞. -/
def HasInfiniteMorleyRank_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) : Prop :=
  ∀ α : Ordinal.{w}, morleyRankGE_value L X α

def morleyDegreeWitness_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}) (d : ℕ), Prop

def morleyDegreeWitness_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}) (d : ℕ) : Prop :=
  ∃ D : Fin d → Set (Fin n → M),
    (∀ i, D i ⊆ X ∧ (Set.univ : Set M).Definable L (D i) ∧ HasMorleyRank_value L (D i) α) ∧
    Pairwise (fun i j => Disjoint (D i) (D j))

def HasMorleyDegree_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}) (d : ℕ), Prop

/-- Degree d at ordinal rank α, expressed by an attained maximum. -/
def HasMorleyDegree_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} (X : Set (Fin n → M)) (α : Ordinal.{w}) (d : ℕ) : Prop :=
  HasMorleyRank_value L X α ∧ morleyDegreeWitness_value L X α d ∧
    ∀ k, morleyDegreeWitness_value L X α k → k ≤ d

def formulaMorleyRankGE_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {n : ℕ} (φ : L[[A]].Formula (Fin n)) (α : Ordinal.{w}), Prop

def formulaMorleyRankGE_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {n : ℕ} (φ : L[[A]].Formula (Fin n)) (α : Ordinal.{w}) : Prop :=
  morleyRankGE_value L {x : Fin n → M | φ.Realize x} α

def typeMorleyRankGE_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {n : ℕ} (p : TypesOver L A n) (α : Ordinal.{w}), Prop

/-- Lower bounds for the minimum of the ranks of the formulas in p. -/
def typeMorleyRankGE_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {n : ℕ} (p : TypesOver L A n) (α : Ordinal.{w}) : Prop :=
  ∀ φ : L[[A]].Formula (Fin n), Formula.equivSentence φ ∈ p.toTheory →
    formulaMorleyRankGE_value L φ α

def HasTypeMorleyRank_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {n : ℕ} (p : TypesOver L A n) (α : Ordinal.{w}), Prop

def HasTypeMorleyRank_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {n : ℕ} (p : TypesOver L A n) (α : Ordinal.{w}) : Prop :=
  typeMorleyRankGE_value L p α ∧ ¬ typeMorleyRankGE_value L p (α + 1)

def HasInfiniteTypeMorleyRank_type :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {n : ℕ} (p : TypesOver L A n), Prop

def HasInfiniteTypeMorleyRank_value
    (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {n : ℕ} (p : TypesOver L A n) : Prop :=
  ∀ α : Ordinal.{w}, typeMorleyRankGE_value L p α

end Specs.JointFoundations.FND03
