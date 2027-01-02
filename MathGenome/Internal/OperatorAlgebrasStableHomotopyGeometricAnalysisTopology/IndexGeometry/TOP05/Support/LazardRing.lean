import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LazardRing

noncomputable section
namespace IndexGeometry.TOP05.Lazard.Presentation

def weight : Index → ℕ := Lazard.weight
def homotopyDegree : Index → ℕ := Lazard.homotopyDegree
def series : MvPowerSeries (Fin 2) Free := Lazard.series
def relations : Ideal Free := Lazard.relations
abbrev Ring := Free ⧸ relations
def coefficient : ℕ → ℕ → Ring := Lazard.coefficient
def weightPiece : ℕ → Submodule ℤ Ring := Lazard.weightPiece
def d : ℕ → ℕ := Lazard.d

theorem mixed_symmetry (i j : ℕ) :
    coefficient (i+1) (j+1) = coefficient (j+1) (i+1) := by
  have h (a b : ℕ) : rawCoeff (a+1) (b+1) = MvPolynomial.X (a,b) := by
    cases a <;> cases b <;> rfl
  simp only [coefficient, Lazard.coefficient, h]
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk Lazard.relations (MvPolynomial.X (i,j)) -
    Ideal.Quotient.mk Lazard.relations (MvPolynomial.X (j,i)) = 0
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_union_left _ ⟨(i,j), rfl⟩)

theorem associator_vanishes (e : Fin 3 →₀ ℕ) :
    Ideal.Quotient.mk relations (MvPowerSeries.coeff e associator) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_union_right _ ⟨e, rfl⟩)

end IndexGeometry.TOP05.Lazard.Presentation
