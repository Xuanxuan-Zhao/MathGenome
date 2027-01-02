import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ProjectiveScale

namespace PC2D1.FND06.D01_03
open PC2D1.FND05.SequenceTrees Projective ProjectiveScale Spaces
universe u v w r

/-- Only the scale hypothesis on real-witness relations over X is needed. -/
def Scaled (n : ℕ+) (X : Type u) [TopologicalSpace X] [PolishSpace X] : Prop :=
  ∀ B : Set (X × Baire), pi n B → ∃ φ : ℕ → B → Ordinal.{r}, IsGammaScale (pi n) B φ

def Conclusions (n : ℕ+) (X : Type u) [TopologicalSpace X] [PolishSpace X] : Prop :=
  (∀ A : Set X, sigma (n+1) A →
    (∃ φ : ℕ → A → Ordinal.{u}, IsGammaScale (sigma (n+1)) A φ) ∧
    ∃ ρ : A → Ordinal.{u},
      sigma (n+1) {p : X × X | ∃ h : p.1 ∈ A, p.2 ∉ A ∨
        ∃ k : p.2 ∈ A, ρ ⟨p.1,h⟩ ≤ ρ ⟨p.2,k⟩} ∧
      sigma (n+1) {p : X × X | ∃ h : p.1 ∈ A, p.2 ∉ A ∨
        ∃ k : p.2 ∈ A, ρ ⟨p.1,h⟩ < ρ ⟨p.2,k⟩}) ∧
  (∀ {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] (P : Set (X × Y)),
    (pi n P → ∃ G, pi n G ∧ IsUniformization P G) ∧
    (sigma (n+1) P → ∃ G, sigma (n+1) G ∧ IsUniformization P G)) ∧
  (∀ {ι : Type w} [Countable ι] (A : ι → Set X), (∀ i, sigma (n+1) (A i)) →
    ∃ D : ι → Set X, (∀ i, sigma (n+1) (D i) ∧ D i ⊆ A i) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = ⋃ i, A i) ∧
  (∀ {ι : Type w} [Countable ι] (A : ι → Set X), (∀ i, pi (n+1) (A i)) →
    (⋂ i, A i) = ∅ → ∃ D : ι → Set X, (∀ i, pi (n+1) (D i) ∧ A i ⊆ D i) ∧
      (⋂ i, D i) = ∅)

def Expected.projection : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (n : ℕ+),
    Scaled.{u,r} n X → Conclusions.{u,v,w} n X

def Expected.secondLevel : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X], Conclusions.{u,v,w} 1 X

/-- Simultaneous separation requires enlargements in both pointclasses. -/
def DeltaSeparation (m : ℕ+) (X : Type u) [TopologicalSpace X] [PolishSpace X] : Prop :=
  ∀ {ι : Type w} [Countable ι] (A : ι → Set X), (∀ i, pi m (A i)) →
    (⋂ i, A i) = ∅ → ∃ D : ι → Set X, (∀ i, delta m (D i) ∧ A i ⊆ D i) ∧
      (⋂ i, D i) = ∅

def Expected.deltaSeparation : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (n : ℕ+),
    Scaled.{u,r} n X → DeltaSeparation.{u,w} (n+1) X

def Expected.secondLevelSeparation : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X], DeltaSeparation.{u,w} 2 X

end PC2D1.FND06.D01_03
