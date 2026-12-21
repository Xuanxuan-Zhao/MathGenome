import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactTriple
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.SpecialIsometries
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.Sl2Model
import Mathlib.Tactic.FinCases

open scoped Matrix TensorProduct

namespace Specs.GeoEleven.C05.CompactRankOneLie

open Complexification (space ofReal conjugation)
open ComplexLieBaseChange (map)
open LieAlgebrasAndRepresentations.RealForms (Conjugation)
open Specs.LieAlgebrasAndRepresentations.Sl2Model (Model E F H)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.RealRootSpace (realCartan)
open AdjointWeights (complexSubalgebra)
open RealRootComparison (imaginaryCartan)

noncomputable section

abbrev SU2Lie := ↥(SpecialIsometries.traceZeroSkewHermitian 2)
abbrev SL2Lie := Model ℂ

/-- The infinitesimal generator of the standard diagonal circle. -/
def diagonal : SU2Lie :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    change star (!![Complex.I, 0; 0, -Complex.I]) = -(!![Complex.I, 0; 0, -Complex.I]) ∧
      Matrix.trace (!![Complex.I, 0; 0, -Complex.I]) = 0
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [Matrix.trace_fin_two]⟩

def diagonalType := SU2Lie

/-- Scalar extension of the matrix compact form, with its compact conjugation. -/
def compactMatrixFormType : Prop :=
  ∃ (σ : Conjugation SL2Lie) (b : space SU2Lie ≃ₗ⁅ℂ⁆ SL2Lie),
    (∀ x, (σ.map x).val = -star x.val) ∧
    σ.map (E ℂ) = -F ℂ ∧ σ.map (F ℂ) = -E ℂ ∧ σ.map (H ℂ) = -H ℂ ∧
    (∀ z x, (b (z ⊗ₜ[ℝ] x)).val = z • x.val) ∧
    (∀ w, σ.map (b w) = b (conjugation SU2Lie w)) ∧
    b (ofReal SU2Lie diagonal) = Complex.I • H ℂ

/-- Restrict the complex homomorphism for the normalized coroot triple to
the compact matrix form, and identify its diagonal generator in the torus. -/
def compactRankOneLieType : Prop :=
  ∀ {L : Type*} [LieRing L] [LieAlgebra ℝ L],
    let D := LieAlgebra.derivedSeries ℝ L 1
    ∀ [FiniteDimensional ℂ (space D)] (A : LieSubalgebra ℝ L),
      let C := A.comap D.incl
      let B := complexSubalgebra C
      ∀ (α : rootSet_value B) (e f : space D),
        let h : space D := (coroot_value B α.val : B)
        realCartan B = imaginaryCartan C →
        ⁅h, e⁆ = (2 : ℂ) • e → ⁅h, f⁆ = (-2 : ℂ) • f → ⁅e, f⁆ = h →
        conjugation D e = -f → conjugation D f = -e → conjugation D h = -h →
        ∃ (p : SL2Lie →ₗ⁅ℂ⁆ space D) (q : SU2Lie →ₗ⁅ℝ⁆ L),
          p (E ℂ) = e ∧ p (F ℂ) = f ∧ p (H ℂ) = h ∧
          (∀ x : SU2Lie, ∀ y : SL2Lie, y.val = x.val →
            ofReal L (q x) = map D.incl (p y)) ∧
          q diagonal ∈ A ∧
          ofReal L (q diagonal) = Complex.I • map D.incl h

end

end Specs.GeoEleven.C05.CompactRankOneLie
