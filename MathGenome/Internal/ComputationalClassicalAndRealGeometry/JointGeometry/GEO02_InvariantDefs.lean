import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_InvariantDefs
import Mathlib.Algebra.Polynomial.Eval.Coeff

namespace JointGeometry.GEO02.InvariantDefs

noncomputable section

abbrev MatrixRepresentation : Specs.GEO02.InvariantDefs.matrixRepresentationType :=
  @JointGeometry.GEO02.Invariants.MatrixRepresentation

abbrev MatrixGroupInput : Specs.GEO02.InvariantDefs.matrixGroupInputType :=
  @JointGeometry.GEO02.Invariants.MatrixGroupInput

abbrev inputFintype : Specs.GEO02.InvariantDefs.inputFintypeType :=
  @JointGeometry.GEO02.Invariants.MatrixGroupInput.fintype

abbrev substitution : Specs.GEO02.InvariantDefs.substitutionType :=
  @JointGeometry.GEO02.Invariants.substitution

abbrev fixedSubalgebra : Specs.GEO02.InvariantDefs.fixedSubalgebraType :=
  @JointGeometry.GEO02.Invariants.fixedSubalgebra

abbrev degreePiece : Specs.GEO02.InvariantDefs.degreePieceType :=
  @JointGeometry.GEO02.Invariants.degreePiece

abbrev degreeFixed : Specs.GEO02.InvariantDefs.degreeFixedType :=
  @JointGeometry.GEO02.Invariants.degreeFixed

abbrev reynolds : Specs.GEO02.InvariantDefs.reynoldsType :=
  @JointGeometry.GEO02.Invariants.reynolds

abbrev hilbertCoefficient : Specs.GEO02.InvariantDefs.hilbertCoefficientType :=
  @JointGeometry.GEO02.Invariants.hilbertCoefficient

abbrev hilbertSeries : Specs.GEO02.InvariantDefs.hilbertSeriesType :=
  @JointGeometry.GEO02.Invariants.hilbertSeries

abbrev molienDenominator : Specs.GEO02.InvariantDefs.molienDenominatorType :=
  @JointGeometry.GEO02.Invariants.molienDenominator

end

end JointGeometry.GEO02.InvariantDefs

namespace JointGeometry.GEO02.Invariants

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ} {G : Type*} [Group G]

theorem MatrixGroupInput.card_fintype {effective : JointGeometry.EffectiveField k}
    (input : MatrixGroupInput k n G effective) :
    @Fintype.card G input.fintype = input.codes.length := by
  simpa only [Fintype.card_fin] using
    @Fintype.card_congr G (Fin input.codes.length) input.fintype _ input.index

@[simp]
theorem substitution_X (M : Matrix (Fin n) (Fin n) k) (j : Fin n) :
    substitution M (X j) = ∑ i : Fin n, M i j • X i := by
  simp [substitution]

/-- Recover a matrix entry by taking the coefficient of the corresponding variable
in the image of the column variable. -/
@[simp]
theorem coeff_substitution_X (M : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (substitution M (X j)).coeff (Finsupp.single i 1) = M i j := by
  classical
  simp [substitution_X, coeff_X, Finsupp.single_eq_single_iff]

@[simp]
theorem mem_fixedSubalgebra (A : MatrixRepresentation k n G) (f : MvPolynomial (Fin n) k) :
    f ∈ fixedSubalgebra A ↔ ∀ g, substitution (A g) f = f :=
  Iff.rfl

@[simp]
theorem mem_degreeFixed (A : MatrixRepresentation k n G) {d : ℕ} (f : degreePiece k n d) :
    f ∈ degreeFixed A d ↔ ∀ g, substitution (A g) f.val = f.val :=
  Iff.rfl

instance {d : ℕ} : Module.Finite k (degreePiece k n d) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg (Fin n) k d)

theorem degreeFixed_finite (A : MatrixRepresentation k n G) (d : ℕ) :
    Module.Finite k (degreeFixed A d) := inferInstance

@[simp]
theorem reynolds_apply [Fintype G] (A : MatrixRepresentation k n G) (f : MvPolynomial (Fin n) k) :
    reynolds A f = ((Fintype.card G : k)⁻¹) • ∑ g : G, substitution (A g) f := by
  simp [reynolds, LinearMap.sum_apply]

@[simp]
theorem coeff_hilbertSeries (A : MatrixRepresentation k n G) (d : ℕ) :
    PowerSeries.coeff d (hilbertSeries A) = (hilbertCoefficient A d : k) :=
  PowerSeries.coeff_mk d _

@[simp]
theorem molienDenominator_coeff_zero (M : Matrix (Fin n) (Fin n) k) :
    (molienDenominator M).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change Polynomial.evalRingHom (0 : k) (molienDenominator M) = 1
  rw [molienDenominator, RingHom.map_det, map_sub, map_one]
  have h : (Polynomial.evalRingHom (0 : k)).mapMatrix
      ((Polynomial.X : Polynomial k) • M.map Polynomial.C) = 0 := by
    ext i j
    change Polynomial.eval 0 (Polynomial.X * Polynomial.C (M i j)) = 0
    simp
  rw [h, sub_zero, Matrix.det_one]

end JointGeometry.GEO02.Invariants
