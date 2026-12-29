import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace A056.Dyadic

structure Cube (n : ℕ) where
  base : Fin n → ℝ
  side : ℝ
  pos : 0 < side

variable {n : ℕ}

def Cube.region (Q : Cube n) : Set (E n) :=
  {x | ∀ i, Q.base i ≤ x i ∧ x i < Q.base i + Q.side}

def Cube.child (Q : Cube n) (u : Fin n → Bool) : Cube n where
  base i := if u i then Q.base i + Q.side / 2 else Q.base i
  side := Q.side / 2
  pos := half_pos Q.pos

def Cube.capacity (Q : Cube n) (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal Q.side ^ s

/-- Stop at the node, omit a vacant subtree, or cut every child subtree. -/
def Cut (K : Set (E n)) (s : ℝ) : ℕ → Cube n → ℝ≥0∞ → Prop
  | 0, Q, t => (K ∩ Q.region = ∅ ∧ t = 0) ∨ t = Q.capacity s
  | j+1, Q, t => (K ∩ Q.region = ∅ ∧ t = 0) ∨ t = Q.capacity s ∨
      ∃ w : (Fin n → Bool) → ℝ≥0∞, (∀ u, Cut K s j (Q.child u) (w u)) ∧ t = ∑ u, w u

/-- All node bounds, including the root and depth j. -/
def Fits (μ : Measure (E n)) (s : ℝ) : ℕ → Cube n → Prop
  | 0, Q => μ Q.region ≤ Q.capacity s
  | j+1, Q => μ Q.region ≤ Q.capacity s ∧ ∀ u, Fits μ s j (Q.child u)

def flowSpec : Prop :=
  ∀ (n : ℕ) (s : ℝ), 0 < s → s ≤ n → ∀ K : Set (E n), IsCompact K →
  0 < H s K → ∀ Q : Cube n, K ⊆ Q.region →
    0 < HContent s ∞ K ∧ ∀ j : ℕ, ∃ μ : Measure (E n),
      (∃ F : Set (E n), F.Finite ∧ F ⊆ K ∧ μ Fᶜ = 0) ∧
      0 < μ univ ∧ μ univ ≤ Q.capacity s ∧
      (n : ℝ≥0∞) ^ (-s / 2) * (HContent s ∞ K / c s) ≤ μ univ ∧
      IsLeast {t | Cut K s j Q t} (μ univ) ∧ Fits μ s j Q

end A056.Dyadic
