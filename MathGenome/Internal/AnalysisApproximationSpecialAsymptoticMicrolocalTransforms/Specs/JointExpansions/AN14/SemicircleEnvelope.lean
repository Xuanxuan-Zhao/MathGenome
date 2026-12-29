import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section
open Filter Set Real Topology
namespace AN14

def cap (c r x : ℝ) : ℝ := √(r^2 - (x-c)^2)

/-- Finite subdivision on every initial compact interval before b.
The endpoints of each gap are included in the piece. -/
def ArcPieces {ι : Type} (c r : ι → ℝ) (a b : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico a b, ∃ S : Set ℝ, S.Finite ∧
    ∀ u v : ℝ, a ≤ u → u < v → v ≤ t → Disjoint (Ioo u v) S →
      (∀ x ∈ Icc u v, h x = 0) ∨
      ∃ i, ∀ x ∈ Icc u v, x ∈ Icc (c i - r i) (c i + r i) ∧ h x = cap (c i) (r i) x

/-- Bound on all inscribed Euclidean polygonal lengths. -/
def GraphLengthLE (h : ℝ → ℝ) (a b L : ℝ) : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ), Monotone x → a ≤ x 0 → x n ≤ b →
    ∑ k ∈ Finset.range n, √((x (k+1) - x k)^2 + (h (x (k+1)) - h (x k))^2) ≤ L

/-- Cofinite convergence includes every finite family, even the empty one,
and allows arbitrary enumeration of the disks tending to b. -/
def EnvelopeStatement : Prop :=
  ∀ {ι : Type} (a b : ℝ) (c r : ι → ℝ), a ≤ b →
    (∀ i, 0 < r i) → (∀ i, a ≤ c i - r i) → (∀ i, c i + r i ≤ b) →
    Summable r → Tendsto c cofinite (𝓝 b) →
    ∃ h : ℝ → ℝ, (∀ x ∈ Icc a b, IsGreatest (insert 0 (range fun i => cap (c i) (r i) x)) (h x)) ∧
      h a = 0 ∧ h b = 0 ∧ ContinuousOn h (Icc a b) ∧ ArcPieces c r a b h ∧
      GraphLengthLE h a b (b - a + π * ∑' i, r i)

end AN14
