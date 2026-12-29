import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_POLYHEDRON

noncomputable section
universe u
namespace FourVolumes.AN05

/-- A polyhedral neighborhood with its outer open set and global coordinates. -/
structure PolyhedralStage {X : TopCat.{u}} (A : ComplexSpace X) where
  V : Set X
  W : Set X
  n : ℕ
  F : Fin n → GlobalHolomorphic A
  openV : IsOpen V
  openW : IsOpen W
  inside : closure W ⊆ V
  compactV : IsCompact (closure V)
  compactW : IsCompact (closure W)
  cut : W = {x | x ∈ V ∧ ∀ j, ‖tupleValue A F x j‖ < 1}
  boundary : ∀ x ∈ frontier V, ∃ j, 1 < ‖tupleValue A F x j‖
  embedding : PolydiskEmbedding A F W

/-- Coordinate retention is equality of global sections, including nilpotents. -/
def PolyhedralStage.Extends {X : TopCat.{u}} {A : ComplexSpace X}
    (s t : PolyhedralStage A) : Prop :=
  closure s.W ⊆ t.W ∧
  ∃ i : Fin s.n ↪ Fin t.n, ∃ c : Fin s.n → ℂ,
    ∀ j, c j ≠ 0 ∧ t.F (i j) = A.scalar ⊤ (c j) * s.F j

def Expected.polyExhaustion : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X), IsStein A →
    ∃ s : ℕ → PolyhedralStage A, (⋃ j, (s j).W) = Set.univ ∧
      ∀ j, (s j).Extends (s (j+1))

end FourVolumes.AN05
