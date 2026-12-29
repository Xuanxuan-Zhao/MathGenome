import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralRefinement
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SimplexStokes
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMeasure

noncomputable section
open MeasureTheory TopologicalSpace A056.Geometry
open scoped ENNReal
namespace A056.PolyhedralOperations

structure Piece (N k : ℕ) where
  chart : E k →ᵃⁱ[ℝ] E N
  domain : Set (E k)
  full : FullPolytope domain

variable {N k : ℕ}

def Piece.cell (p : Piece N k) := p.chart '' p.domain
def Piece.act (p : Piece N k) := polytopeCurrent p.chart p.domain

namespace Spec

def refinement : Prop :=
  ∀ {N k : ℕ} {K : Set (E N)} {T : Current (⊤ : Opens (E N)) k},
    T ∈ polyhedralIn K k →
    ∃ (D : Set (Set (E N))) (s : Finset (Set (E N))) (p : ↥s → Piece N k) (n : ↥s → ℤ),
      IsPolytopeComplex D ∧ D.PairwiseDisjoint (intrinsicInterior ℝ) ∧
      (∀ i, i.val ∈ D ∧ IsSimplex i.val ∧ i.val ⊆ K ∧ (p i).cell = i.val) ∧
      T = ∑ i, n i • (p i).act

def mass : Prop :=
  ∀ {N k : ℕ} {ι : Type} [Fintype ι] (p : ι → Piece N k) (n : ι → ℤ),
    (∀ i j, i ≠ j → H k ((p i).cell ∩ (p j).cell) = 0) →
    currentMass (∑ i, n i • (p i).act) = ∑ i, (n i).natAbs * H k (p i).cell

def isolated : Prop :=
  ∀ {N k : ℕ} {ι : Type} [Fintype ι] (p : ι → Piece N k)
    {D : Set (Set (E N))}, IsPolytopeComplex D → (∀ i, (p i).cell ∈ D) →
    Function.Injective (fun i => (p i).cell) → ∀ i,
    ∃ V : Opens (E N), ((V : Set (E N)) ∩ intrinsicInterior ℝ (p i).cell).Nonempty ∧
      ∀ j, j ≠ i → Disjoint (V : Set (E N)) (p j).cell

def recover : Prop :=
  ∀ {N k : ℕ} {ι : Type} [Fintype ι] (p : ι → Piece N k)
    (i : ι) (V : Opens (E N)), ((V : Set (E N)) ∩ (p i).cell).Nonempty →
    (∀ j, j ≠ i → Disjoint (V : Set (E N)) (p j).cell) →
    ∃ α : TestForm (⊤ : Opens (E N)) k, tsupport α ⊆ (V : Set (E N)) ∧
      ∀ n : ι → ℤ, (∑ j, n j • (p j).act : Current (⊤ : Opens (E N)) k) α = n i

def support : Prop :=
  ∀ {N : ℕ} {m : ℤ} (T : PolyhedralChain N m),
    IsCompact (currentSupport T.val) ∧ polyhedralMass T < ∞ ∧
    ∀ K : Set (E N), IsClosed K → (T.val ∈ polyhedralIn K m ↔ currentSupport T.val ⊆ K)

def boundary : Prop :=
  ∀ {N : ℕ} {m : ℤ} {K : Set (E N)} {T : Current (⊤ : Opens (E N)) m},
    T ∈ polyhedralIn K m → currentBoundary T ∈ polyhedralIn K (m-1)

def points : Prop :=
  ∀ {N : ℕ} (s : Finset (E N)) (n : E N → ℤ),
    currentMass (∑ x ∈ s, n x • pointCurrent x) = ∑ x ∈ s, ((n x).natAbs : ℝ≥0∞)

end Spec
end A056.PolyhedralOperations
