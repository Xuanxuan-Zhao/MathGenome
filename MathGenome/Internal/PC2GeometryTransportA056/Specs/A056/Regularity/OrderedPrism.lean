import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegerFlatMetric

noncomputable section
open TopologicalSpace Filter
open scoped ENNReal Topology
namespace A056.OrderedPrism

variable {N r : ℕ}

def piece (x y : Fin (r+1) → E N) (i : Fin (r+1)) (j : Fin (r+2)) : E N :=
  if h : j.val ≤ i.val then x ⟨j.val, by omega⟩ else y ⟨j.val - 1, by omega⟩

abbrev ChainCurrent (N r : ℕ) := Current (⊤ : Opens (E N)) (r : ℤ)

def sweep (x y : Fin (r+1) → E N) : ChainCurrent N (r+1) :=
  ∑ i : Fin (r+1), (-1 : ℤ) ^ i.val • orderedSimplex (piece x y i)

def sides : {r : ℕ} → (Fin (r+1) → E N) → (Fin (r+1) → E N) → ChainCurrent N r
  | 0, _, _ => 0
  | k+1, x, y => ∑ i : Fin (k+2), (-1 : ℤ) ^ i.val • sweep (i.removeNth x) (i.removeNth y)

namespace Spec

def identity : Prop :=
  ∀ {N r : ℕ} (x y : Fin (r+1) → E N),
    sweep x y ∈ polyhedralIn Set.univ ((r+1 : ℕ) : ℤ) ∧ sides x y ∈ polyhedralIn Set.univ r ∧
    ∀ α : TestForm (⊤ : Opens (E N)) r,
      sweep x y (formD ⊤ r α) = orderedSimplex y α - orderedSimplex x α - sides x y α

/-- Only the resulting pairwise bounds on each image list are needed. -/
def mass : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {N : ℕ} (x y : Fin (r+1) → E N) (a L d : ℝ), 0 ≤ a → 0 ≤ L → 0 ≤ d →
      (∀ i, dist (x i) (y i) ≤ a) →
      (∀ i j, dist (x i) (x j) ≤ L*d) → (∀ i j, dist (y i) (y j) ≤ L*d) →
      currentMass (sweep x y) ≤ ENNReal.ofReal (C * a * (L*d)^r)

def flatContinuous : Prop :=
  ∀ N r : ℕ, ∃ S : (Fin (r+1) → E N) → PolyhedralChain N r,
    (∀ x, (S x).val = orderedSimplex x) ∧
    ∀ x, Tendsto (fun y => polyhedralFlat (S y - S x)) (𝓝 x) (𝓝 0)

end Spec
end A056.OrderedPrism
