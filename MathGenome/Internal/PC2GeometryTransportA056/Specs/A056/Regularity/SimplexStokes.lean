import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralData

open TopologicalSpace
namespace A056.SimplexStokesSpec

def identification : Prop :=
  ∀ {N k : ℕ} (v : Fin (k+1) → E N), LinearIndependent ℝ (simplexEdges v) →
    ∃ (f : E k →ᵃⁱ[ℝ] E N) (P : Set (E k)), FullPolytope P ∧
      f '' P = convexHull ℝ (Set.range v) ∧
      (orderedSimplex v = polytopeCurrent f P ∨ orderedSimplex v = -polytopeCurrent f P)

def degenerate : Prop :=
  ∀ {N k : ℕ} (v : Fin (k+1) → E N), ¬ LinearIndependent ℝ (simplexEdges v) →
    orderedSimplex v = 0

def point : Prop :=
  ∀ {N : ℕ} (v : Fin 1 → E N), orderedSimplex v = pointCurrent (v 0) ∧
    currentBoundary (orderedSimplex v) = 0

def boundary : Prop :=
  ∀ {N k : ℕ} (v : Fin (k+2) → E N),
    ∀ α : TestForm (⊤ : Opens (E N)) k,
    orderedSimplex v (formD ⊤ k α) =
      ∑ i : Fin (k+2), (-1 : ℝ) ^ i.val * orderedSimplex (i.removeNth v) α

end A056.SimplexStokesSpec
