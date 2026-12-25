import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_05_Standard
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_06_Rows

/-! # Computing multiplication matrices from a Gröbner basis -/

namespace Specs.GEO02.MultiplicationMatrices

open _root_.JointGeometry
open _root_.JointGeometry.MultiplicationRows (coordinateMatrix)
open Specs.GEO02.Division
open Specs.JointGeometry.Groebner
open MvPolynomial
open scoped Matrix

universe u v

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin n) K

abbrev CoefficientCode (E : EffectiveField K) := {c : ℕ // E.toScalarCoding.Valid c}

/-- The index set is the finite set of standard exponent vectors.
Each matrix entry is given by a valid coefficient code. -/
abbrev MatrixTable (n : ℕ) (E : EffectiveField K) :=
  Σ s : Finset (Exponent n), Fin n → Matrix (↥s) (↥s) (CoefficientCode E)

def MatrixTable.decode {E : EffectiveField K} (out : MatrixTable n E)
    (i : Fin n) : Matrix (↥out.1) (↥out.1) K :=
  (out.2 i).map fun c => E.toScalarCoding.value c.val

abbrev Procedure {m : MonomialOrder.{0, v} (Fin n)} (E : EffectiveField K)
    (c : Comparison m) :=
  (G : List (Stored E c.toStorageOrder)) →
    (∀ g ∈ G, denote g ≠ 0) → Option (MatrixTable n E)

/-- For finite-dimensional quotients, the procedure succeeds and the decoded
matrices give the coordinate actions and the joint left eigenrow test. -/
def Correct {m : MonomialOrder.{0, v} (Fin n)} {E : EffectiveField K}
    {c : Comparison m} (compute : Procedure E c) : Prop :=
  ∀ (G : List (Stored E c.toStorageOrder)) (hne : ∀ g ∈ G, denote g ≠ 0)
    (I : Ideal P), isGroebnerBasisValue m I (G.map denote) →
    FiniteDimensional K (P ⧸ I) →
    ∃ out : MatrixTable n E, compute G hne = some out ∧
      (∀ a : Exponent n, a ∈ out.1 ↔ Exponent.toFinsupp a ∈ standardExponentsValue m I) ∧
      ∃ b : Module.Basis (↥out.1) K (P ⧸ I),
        (∀ j, b j = Ideal.Quotient.mk I (monomial (Exponent.toFinsupp j.val) 1)) ∧
        (∀ i, out.decode i = coordinateMatrix b i) ∧
        (∀ i j, Commute (out.decode i) (out.decode j)) ∧
        ∀ a : Fin n → AlgebraicClosure K,
          (∀ f ∈ I, aeval a f = 0) ↔
          ∃ row : (↥out.1) → AlgebraicClosure K, row ≠ 0 ∧
            ∀ i : Fin n, row ᵥ* (out.decode i).map (algebraMap K (AlgebraicClosure K)) =
              a i • row

def effectiveMultiplicationMatrices : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (E : EffectiveField K) (c : Comparison m),
    ∃ compute : Procedure E c, Correct compute

end Specs.GEO02.MultiplicationMatrices
