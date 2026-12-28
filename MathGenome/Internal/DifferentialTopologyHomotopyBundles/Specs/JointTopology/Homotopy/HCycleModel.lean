import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Chains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CWTopology

open CategoryTheory P202.Cellular P202Specs.SingularChains P202Specs.RelativeSingularChains
namespace JointTopology.CycleModel
universe u

/-- The boundary of a representative is supported in the subspace.
In ordinary degree zero there is no boundary condition. -/
def RelativeCycle (P : Pair.{u}) : ∀ n, Chains ℤ P.space n → Prop
  | 0, _ => True
  | n+1, c => ∀ s ∈ (boundary ℤ ℤ P.space n c).support, InSubspace P n s

/-- Ordered simplex charts for all cells. Faces need not be distinct.
The distinguished subcomplex is a union of closed simplex charts in the subspace. -/
def SimplexPair (Q : Pair.{u}) [CWStructure Q.space] (L : Subcomplex Q.space) : Prop :=
  ∃ chart : ∀ n, Cell Q.space n → Simplex Q.space n,
    (∀ n a, ∃ e : Disk n ≃ₜ Convexity.StdSimplex ℝ (Fin (n+1)),
      ∀ z, characteristic Q.space n a z = simplexEquiv Q.space n (chart n a) (e z)) ∧
    (∀ n a (i : Fin (n+2)), ∃ b, face i (chart (n+1) a) = chart n b) ∧
    (∀ n a, a ∈ L.cells n → InSubspace Q n (chart n a))

/-- Chain-level equality before projection to relative chains. -/
def representation : Prop :=
  ∀ (P : Pair.{u}) (n : ℕ) (c : Chains ℤ P.space n), RelativeCycle P n c →
    ∃ (Q : Pair.{u}) (_ : CWStructure Q.space) (L : Subcomplex Q.space)
      (f : Q ⟶ P) (z : Chains ℤ Q.space n),
      Finite (Σ m, Cell Q.space m) ∧ L.carrier = Q.subspace ∧ SimplexPair Q L ∧
      RelativeCycle Q n z ∧ (chainMap ℤ ℤ f.map).f n z = c
end JointTopology.CycleModel
