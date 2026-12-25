import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PlaneCurve
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.Data.Finsupp.Basic

/-! Divisor data and orders for the Riemann–Roch problem on a smooth plane curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace Specs.JointGeometry.PlaneCurve

open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

/-- A Weil divisor is a finitely supported integer coefficient at each closed point. -/
abbrev Divisor (C : Data k) := ClosedPoint C →₀ ℤ

/-- The additive order on the function field. The zero element is handled separately in L(D). -/
def functionOrder (C : Data k) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (P : ClosedPoint C) (f : functionField C) : ℤ :=
  letI : Smooth (structureMap C) := hC
  letI := LocallyOfFiniteType.isLocallyNoetherian (structureMap C)
  Scheme.ord f P.val

/-- The order of the coefficient of a section in the signed coordinate frame around P. -/
def sectionOrder (C : Data k) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (M : ProjectiveComparison (.of k) 2) (m : ℤ) (P : ClosedPoint C) (i : Fin 3)
    (hi : P.val ∈ modelOpen C M i) (s : Γ(twist C M m, ⊤)) : WithTop ℤ :=
  letI : Nonempty (modelOpen C M i) := ⟨⟨P.val, hi⟩⟩
  let sᵢ := (twist C M m).presheaf.map (homOfLE le_top : modelOpen C M i ⟶ ⊤).op s
  let f := (scheme C).germToFunctionField (modelOpen C M i) (chartCoefficient C M m i sᵢ)
  open Classical in
  if f = 0 then ⊤ else (functionOrder C hC P f : WithTop ℤ)

/-- The set underlying L(D), with the inequalities taken at all closed points. -/
def riemannRoch (C : Data k) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (D : Divisor C) : Set (functionField C) :=
  {f | f = 0 ∨ ∀ P : ClosedPoint C, 0 ≤ functionOrder C hC P f + D P}

/-- A nonzero rational homogeneous coordinate triple on the given plane curve. -/
structure RationalTriple (C : Data ℚ) where
  coordinates : Fin 3 → ℚ
  nonzero : coordinates ≠ 0
  onCurve : MvPolynomial.eval coordinates C.equation.val = 0

/-- The underlying projective point is identified by its homogeneous equations. -/
def RepresentsPoint (C : Data ℚ) (v : RationalTriple C) (P : ClosedPoint C) : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 3) ℚ), F.IsHomogeneous d →
    (F ∈ (inclusion C P.val).asHomogeneousIdeal ↔ MvPolynomial.eval v.coordinates F = 0)

/-- A finite list of rational projective triples and their integer multiplicities. -/
abbrev RationalDivisorInput (C : Data ℚ) := List (RationalTriple C × ℤ)

/-- Coefficients from repeated representatives of the same point are added. -/
def RepresentsDivisor (C : Data ℚ) (entries : RationalDivisorInput C) (D : Divisor C) : Prop :=
  open Classical in
  ∀ P : ClosedPoint C,
    D P = (entries.map fun (v, n) => if RepresentsPoint C v P then n else 0).sum

def RationalTripleHasPoint : Prop :=
  ∀ (C : Data ℚ) (v : RationalTriple C), ∃! P : ClosedPoint C, RepresentsPoint C v P

def RationalInputHasDivisor : Prop :=
  ∀ (C : Data ℚ) (entries : RationalDivisorInput C), ∃! D : Divisor C,
    RepresentsDivisor C entries D

/-- At a DVR the order is the normalized additive order coming from the maximal ideal. -/
def FunctionOrderAtDVR : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (P : ClosedPoint C) [IsDiscreteValuationRing (localRing C P)]
    (f : functionField C) (_hf : f ≠ 0),
    functionOrder C hC P f =
      Multiplicative.toAdd (((IsDiscreteValuationRing.maximalIdeal (localRing C P)).valuation
        (functionField C) f)⁻¹ |>.unzeroD 1)

abbrev DivisorType := ∀ {k : Type u} [Field k], Data k → Type u
abbrev FunctionOrderType := ∀ {k : Type u} [Field k] (C : Data k) [IsIntegral (scheme C)],
  IsSmooth C → ClosedPoint C → functionField C → ℤ
abbrev SectionOrderType := ∀ {k : Type u} [Field k] (C : Data k) [IsIntegral (scheme C)],
  IsSmooth C → (M : ProjectiveComparison (.of k) 2) → (m : ℤ) → (P : ClosedPoint C) →
    (i : Fin 3) → P.val ∈ modelOpen C M i → Γ(twist C M m, ⊤) → WithTop ℤ
abbrev RiemannRochType := ∀ {k : Type u} [Field k] (C : Data k) [IsIntegral (scheme C)],
  IsSmooth C → Divisor C → Set (functionField C)
abbrev RationalTripleType := Data ℚ → Type
abbrev rationalTripleValue : RationalTripleType := RationalTriple
abbrev RepresentsPointType := ∀ (C : Data ℚ), RationalTriple C → ClosedPoint C → Prop
abbrev RationalDivisorInputType := Data ℚ → Type
abbrev RepresentsDivisorType := ∀ (C : Data ℚ), RationalDivisorInput C → Divisor C → Prop

end Specs.JointGeometry.PlaneCurve
