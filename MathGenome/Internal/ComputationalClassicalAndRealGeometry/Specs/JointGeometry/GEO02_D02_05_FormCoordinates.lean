import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05

namespace Specs.JointGeometry.GEO02_D02_05_FormCoordinates

open PlaneCurve PlaneCurveRiemannRoch PlaneCurveSectionsAndJets
open _root_.Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (Equation)
open _root_.JointGeometry (EffectiveField)
open _root_.JointGeometry.GEO02.IncrementalLinear (vectorValue)
open _root_.JointGeometry.GEO02.FieldLinear

/-- Pack the positive and negative parts of the numerator, and the predecessor
of the positive denominator. -/
def encodeRat (r : ℚ) : ℕ :=
  Nat.pair r.num.toNat (Nat.pair (-r.num).toNat (r.den - 1))

def RationalEffectiveField : Prop :=
  ∃ E : EffectiveField ℚ, ∀ q, E.toScalarCoding.decode (encodeRat q) = some q

/-- List the exponent triples of total degree m, in increasing order of the
first exponent and then the second. -/
def degreeExponents (m : ℕ) : List (Fin 3 → ℕ) :=
  (List.range (m + 1)).flatMap fun a =>
    (List.range (m - a + 1)).map fun b => ![a, b, m - a - b]

abbrev FormDimension (m : ℕ) := (degreeExponents m).length

def DegreeExponentsCorrect : Prop :=
  (∀ (m : ℕ) (e : Fin 3 → ℕ), e ∈ degreeExponents m ↔ ∑ i, e i = m) ∧
  ∀ m, (degreeExponents m).Nodup

def homogeneousCode (m : ℕ) (x : Fin (FormDimension m) → ℚ) : FormCode :=
  List.ofFn fun i => ((degreeExponents m).get i, x i)

/-- The columns enumerate the complementary degree, with no columns for
a negative degree. -/
def multipleExponents (input : InputCode) (m : ℕ) : List (Fin 3 → ℕ) :=
  if input.degree ≤ m then degreeExponents (m - input.degree) else []

def shiftedCoefficientMatrix (E : EffectiveField ℚ)
    (hE : ∀ q, E.toScalarCoding.decode (encodeRat q) = some q)
    (p : FormCode) (m : ℕ) (columns : List (Fin 3 → ℕ)) :
    CodedMatrix E (FormDimension m) columns.length :=
  fun j => Vector.ofFn fun i =>
    let e := (degreeExponents m).get i
    let b := columns.get j
    let q := (p.map fun (a, c) => if a + b = e then c else 0).sum
    ⟨encodeRat q, q, hE q⟩

def equationMatrix (E : EffectiveField ℚ)
    (hE : ∀ q, E.toScalarCoding.decode (encodeRat q) = some q)
    (input : InputCode) (m : ℕ) :
    CodedMatrix E (FormDimension m) (multipleExponents input m).length :=
  shiftedCoefficientMatrix E hE input.equation m (multipleExponents input m)

/-- Encode a quotient coordinate vector using the monomials at rejected rows. -/
def numeratorCode {E : EffectiveField ℚ} {m n : ℕ}
    (B : CodedMatrix E (FormDimension m) n)
    (x : Fin (rowAnalysis B).nullity → ℚ) : FormCode :=
  List.ofFn fun j => ((degreeExponents m).get ((rowAnalysis B).rejected j), x j)

/-- The same monomial coordinates interpret the codes, identify the equations'
column span with the true denominator subspace, and decode numerator vectors.
For relation vectors, take x to be vectorValue of the corresponding relation. -/
def FormCoordinatesCorrect : Prop :=
  ∀ m, ∃ e : (Fin (FormDimension m) → ℚ) ≃ₗ[ℚ] Equation ℚ m,
    (∀ x, (e x).val = (homogeneousCode m x).value) ∧
    (∀ (E : EffectiveField ℚ)
      (hE : ∀ q, E.toScalarCoding.decode (encodeRat q) = some q)
      (input : InputCode) (C : Data ℚ) (D : RationalDivisorInput C),
      RepresentsInput input C D →
      (LinearMap.range (matrix (equationMatrix E hE input m)).mulVecLin).map
        e.toLinearMap = equationMultiples C m) ∧
    ∀ {E : EffectiveField ℚ} {n : ℕ} (B : CodedMatrix E (FormDimension m) n) x,
      (numeratorCode B x).value = (e (liftCoordinates B x)).val

abbrev encodeRatType := ℚ → ℕ
abbrev degreeExponentsType := ℕ → List (Fin 3 → ℕ)
abbrev homogeneousCodeType := ∀ m, (Fin (FormDimension m) → ℚ) → FormCode
abbrev multipleExponentsType := InputCode → ℕ → List (Fin 3 → ℕ)
abbrev equationMatrixType := ∀ (E : EffectiveField ℚ), (∀ q, E.toScalarCoding.decode (encodeRat q) = some q) →
  ∀ (input : InputCode) (m : ℕ), CodedMatrix E (FormDimension m) (multipleExponents input m).length
abbrev numeratorCodeType := ∀ {E : EffectiveField ℚ} {m n : ℕ} (B : CodedMatrix E (FormDimension m) n),
  (Fin (rowAnalysis B).nullity → ℚ) → FormCode

end Specs.JointGeometry.GEO02_D02_05_FormCoordinates
