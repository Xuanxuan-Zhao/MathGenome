import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfCoverFiltration

noncomputable section
namespace IndexGeometry.TOP05.HopfSeries
open HopfRestrictionSpec
variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I] {A : Tables p I} {U V : SpaceLetter p I}

def ColumnRem (G : Generator A U V) (i n : ℕ) (y : Co p I) : Prop :=
  y ∈ F G i n ⊔ Invisible A ∨
    ∃ t b, n = t+1 ∧ b ∈ F G (i+1) t ∧ y - differential A b ∈ F G i n ⊔ Invisible A

structure ColumnLaws (G : Generator A U V) (v : ℕ → Co p I) : Prop where
  mem : ∀ i, v i ∈ F G (i+1) i
  lower : ∀ i, differential A (v i) ∈ F G i (i+1)
  span : ∀ i n y, y ∈ F G (i+1) n → differential A y ∈ Invisible A →
    ColumnRem G i n y ∨
      ∃ s x, n = s+i ∧ x ∈ Forms A U s ∧ differential A x ∈ Invisible A ∧
        ColumnRem G i n (y - cup s x (v i))
  shifts : ∀ k, Even k → 0 < k → ∀ w, Principal G w k → differential A w ∈ Invisible A →
    ∀ i s x, x ∈ Forms A U s → differential A x ∈ Invisible A →
      ColumnRem G (k+i) (s+(k+i)) (cup k w (cup s x (v i)) - cup s x (v (k+i)))

def coverColumnsSpec : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (I : Type) [Fintype I] [DecidableEq I]
    (A : Tables p I), Hopf A → ∀ U V, Extension A U V → ∀ G : Generator A U V,
      ∀ z, Principal G z (l G) → differential A z ∈ Forms A U (l G + 1) →
        ∃ v, ColumnLaws G v

end IndexGeometry.TOP05.HopfSeries
