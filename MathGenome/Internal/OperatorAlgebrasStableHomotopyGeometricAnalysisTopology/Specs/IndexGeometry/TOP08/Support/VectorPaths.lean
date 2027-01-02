import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Grassmann

noncomputable section
open JointTopology JointTopology.Bundles.Grass Set unitInterval
namespace IndexGeometry.TOP08.VectorSpec
variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]

abbrev Maps (W : VBundle ℝ X) (P : Type) :=
  P → ∀ x, W.E x →ₗ[ℝ] (ℕ → ℝ)

def base (W : VBundle ℝ X) (z : P × W.Total) := (z.1,z.2.1)

def ValidOn (W : VBundle ℝ X) (S : Set (P × X)) (j : Maps W P) : Prop :=
  ContinuousOn (fun z : P × W.Total => j z.1 z.2.1 z.2.2) (base W ⁻¹' S) ∧
  (∀ p x, (p,x) ∈ S → Function.Injective (j p x)) ∧
  ∃ N : ℕ, ∀ p x, (p,x) ∈ S → ∀ v n, N ≤ n → j p x v n = 0

structure Family (W : VBundle ℝ X) (P : Type) [TopologicalSpace P] where
  j : Maps W P
  valid : ValidOn W univ j

abbrev G (W : VBundle ℝ X) := Plane ℝ W.rank ⊤

def Over {W : VBundle ℝ X} (j : Family W P) (f : C(P × X,G W)) : Prop :=
  ∀ p x, LinearMap.range (j.j p x) = (f (p,x)).space

def extension : Prop :=
  ∀ {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    [CompactSpace X] [T2Space X] [CompactSpace P] [T2Space P]
    (W : VBundle ℝ X) (S : Set (P × X)), IsClosed S →
    ∀ j, ValidOn W S j → ∃ (k : Family W P) (f : C(P × X,G W)),
      Over k f ∧ ∀ p x, (p,x) ∈ S → k.j p x = j p x

/-- Transport of a specified initial identification, stationary on constant paths. -/
def lifting : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (W : VBundle ℝ X) (f : C(I × X,G W)) (a : Family W Unit),
    (∀ x, LinearMap.range (a.j () x) = (f (0,x)).space) →
    ∃ b : Family W I, Over b f ∧ (∀ x, b.j 0 x = a.j () x) ∧
      ∀ x, (∀ t, f (t,x) = f (0,x)) → ∀ t, b.j t x = a.j () x

def realization : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (W : VBundle ℝ X) (A : Set X), IsClosed A →
    ∀ a b : Family W Unit, (∀ x ∈ A, a.j () x = b.j () x) →
    ∃ (c : Family W I) (f : C(I × X,G W)), Over c f ∧
      (∀ x, c.j 0 x = a.j () x) ∧ (∀ x, c.j 1 x = b.j () x) ∧
      ∀ t x, x ∈ A → c.j t x = a.j () x

/-- Identifications with the terminal tautological fibre are linear injections
onto that plane. The left hand side varies those identifications continuously. -/
def comparison : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (W : VBundle ℝ X) (A : Set X), IsClosed A →
    ∀ (a b : Family W I) (f g : C(I × X,G W)), Over a f → Over b g →
    (∀ x, a.j 0 x = b.j 0 x) → (∀ x, f (1,x) = g (1,x)) →
    (∀ t x, x ∈ A → a.j t x = b.j t x) →
    ((∃ c : Family W I, (∀ x, c.j 0 x = a.j 1 x) ∧ (∀ x, c.j 1 x = b.j 1 x) ∧
      (∀ s x, LinearMap.range (c.j s x) = (f (1,x)).space) ∧
      ∀ s x, x ∈ A → c.j s x = a.j 1 x) ↔
    ∃ H : C((I × I) × X,G W), (∀ t x, H ((0,t),x) = f (t,x)) ∧
      (∀ t x, H ((1,t),x) = g (t,x)) ∧ (∀ s x, H ((s,0),x) = f (0,x)) ∧
      (∀ s x, H ((s,1),x) = f (1,x)) ∧
      ∀ s t x, x ∈ A → H ((s,t),x) = f (t,x))

/-- Compare parametrized identifications with any chosen model of the target bundle. -/
def identification : Prop :=
  ∀ {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    (V W : VBundle ℝ X) (a : Family V P) (b : Family W P),
    (∀ p x, LinearMap.range (a.j p x) = LinearMap.range (b.j p x)) →
    ∃ d : P → V.Iso W, (∀ p x v, b.j p x ((d p).equiv x v) = a.j p x v) ∧
      Continuous (fun z : P × V.Total =>
        (⟨z.2.1,(d z.1).equiv z.2.1 z.2.2⟩ : W.Total)) ∧
      Continuous (fun z : P × W.Total =>
        (⟨z.2.1,((d z.1).equiv z.2.1).symm z.2.2⟩ : V.Total))

def compose : Prop :=
  ∀ {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    (V W : VBundle ℝ X) (b : Family W P) (d : P → V.Iso W),
    Continuous (fun z : P × V.Total =>
      (⟨z.2.1,(d z.1).equiv z.2.1 z.2.2⟩ : W.Total)) →
    ∃ a : Family V P, (∀ p x v, a.j p x v = b.j p x ((d p).equiv x v)) ∧
      ∀ p x, LinearMap.range (a.j p x) = LinearMap.range (b.j p x)

/-- The transition on ranges is the one in TOP05.GrassSpec.ordinaryTower. -/
def stabilize : Prop :=
  ∀ {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    (W : VBundle ℝ X) (a : Family W P),
    ∃ b : Family ((VBundle.scalar ℝ X).sum W) P,
      (∀ p x v, b.j p x v 0 = v.1 ∧ ∀ n, b.j p x v (n+1) = a.j p x v.2 n) ∧
      ∀ p x z, z ∈ LinearMap.range (b.j p x) ↔
        (fun n => z (n+1)) ∈ LinearMap.range (a.j p x)

end IndexGeometry.TOP08.VectorSpec
