import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Cartier

noncomputable section
namespace IndexGeometry.TOP05.Lazard.Cartier
universe u
open PowerSeries

def ell (p i : ℕ) := coeff (p^i) logarithm

/-- v k denotes the generator conventionally indexed by k+1. -/
def recursion {p : ℕ} (D : Data p) (v : ℕ → D.e.range) : Prop :=
  ∀ k : ℕ, (p : Coordinates ℚ) * ell p (k+1) =
    D.chart (v k) + ∑ j ∈ Finset.range k,
      ell p (k-j) * D.chart (v j) ^ (p^(k-j))

/-- Freeness over the p-local integers via its universal property. -/
def hazewinkelType : Prop :=
  ∀ (p : ℕ) (_ : p.Prime) (D : Data p), Construction D →
    ell p 0 = 1 ∧ ∃ v : ℕ → D.e.range, recursion D v ∧
      (∀ k, (D.chart (v k)).IsWeightedHomogeneous Nat.succ (p^(k+1)-1)) ∧
      localAt p D.e.range ∧
      ∀ {A : Type u} [CommRing A], localAt p A → ∀ a : ℕ → A,
        ∃! h : D.e.range →+* A, ∀ k, h (v k) = a k

end IndexGeometry.TOP05.Lazard.Cartier
