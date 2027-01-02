import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_01

namespace PC2D1.FND06.HurewiczScheme
open PC2D1.FND05.SequenceTrees Set Metric Filter
universe u
variable {X : Type u} [MetricSpace X]

def IsFSigma (A : Set X) : Prop :=
  ∃ C : Set (Set X), C.Countable ∧ (∀ s ∈ C, IsClosed s) ∧ A = ⋃₀ C

def Small (A B : Set X) : Prop :=
  ∃ D, IsFSigma D ∧ B ⊆ D ∧ D ⊆ A

def core (A B : Set X) : Set X :=
  {x ∈ B | ∀ V : Set X, IsOpen V → x ∈ V → ¬ Small A (B ∩ V)}

structure Part (A : Set X) (F : Set (X × Baire)) where
  B : Set X
  U : Set X
  t : Word ℕ
  large : ¬ Small A B
  inside : B ⊆ A
  region : B ⊆ U
  opened : IsOpen U
  witness : ∀ x ∈ B, ∃ y ∈ cylinder t, (x, y) ∈ F

structure Scheme (A : Set X) (F : Set (X × Baire)) where
  p : Word ℕ → Part A F
  q : Word ℕ → X
  root : (p []).B = A
  depth : ∀ s, (p s).t.length = s.length
  outside : ∀ s, q s ∉ A
  adherent : ∀ s, q s ∈ closure (core A (p s).B)
  refines : ∀ s i, (p (s ++ [i])).B ⊆ (p s).B
  extendsBy : ∀ s i, ∃ k, (p (s ++ [i])).t = (p s).t ++ [k]
  balls : ∀ s i, ∃ x r, (p (s ++ [i])).U = ball x r
  nested : ∀ s i, closure (p (s ++ [i])).U ⊆ (p s).U
  misses : ∀ s i, q s ∉ closure (p (s ++ [i])).U
  separate : ∀ s, Pairwise fun i j =>
    Disjoint (closure (p (s ++ [i])).U) (closure (p (s ++ [j])).U)
  bound : ∀ s i, ∀ x ∈ closure (p (s ++ [i])).U, ∀ y ∈ closure (p (s ++ [i])).U,
    dist x y ≤ (1 / 2 : ℝ) ^ (s.length + 1)
  converges : ∀ s, ∀ V : Set X, IsOpen V → q s ∈ V →
    ∀ᶠ i in atTop, closure (p (s ++ [i])).U ⊆ V

def Expected.exists_scheme : Prop :=
  ∀ {X : Type u} [MetricSpace X] [PolishSpace X] (A : Set X),
    Analytic.analytic A → ¬ IsFSigma A →
    ∃ F : Set (X × Baire), IsClosed F ∧ A = Prod.fst '' F ∧ Nonempty (Scheme A F)
end PC2D1.FND06.HurewiczScheme
