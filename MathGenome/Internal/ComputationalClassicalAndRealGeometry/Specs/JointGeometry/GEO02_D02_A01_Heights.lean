import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Cubic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace Specs.JointGeometry.ShortWeierstrass.Heights

variable {k : Type u} [Field k] (E : Data k) [IsIntegral (scheme E)]

abbrev FunctionField := (scheme E).functionField
abbrev ClosedPoint := PlaneCurve.ClosedPoint (planeCurve E)

/-- Scalar functions coming from the ground field. -/
def constantMap : k →+* FunctionField E :=
  letI : Nonempty ((⊤ : (scheme E).Opens)) := ⟨⟨genericPoint (scheme E), by simp⟩⟩
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (structureMap E).appTop ≫
    (scheme E).germToFunctionField ⊤).hom

abbrev FunctionFieldPoint :=
  letI := (constantMap E).toAlgebra
  Point E (FunctionField E)

/-- The quadratic addition-subtraction coordinates over the function field. -/
def addSubCoordinates (v : Fin 3 → FunctionField E) : Fin 3 → FunctionField E :=
  fun i ↦ ((weierstrass E.A E.B).map (constantMap E) |>.addSubMap i).eval v

variable [IsLocallyNoetherian (scheme E)]

/-- Minimum of the orders of the nonzero coordinates at a closed point.
The zero tuple has a junk value of zero. -/
def minimumOrder {n : ℕ} (v : Fin n → FunctionField E) (p : ClosedPoint E) : ℤ := by
  classical
  let s := Finset.univ.filter (fun i ↦ v i ≠ 0)
  exact if hs : s.Nonempty then s.inf' hs (fun i ↦ Scheme.ord (v i) p.val) else 0

/-- The degree of a tuple of homogeneous coordinates over the curve's function field. -/
def height {n : ℕ} (v : Fin n → FunctionField E) : ℤ :=
  - ∑ᶠ p : ClosedPoint E, minimumOrder E v p

def FiniteSupport : Prop :=
  ∀ {k : Type u} [Field k] (E : Data k) [IsIntegral (scheme E)]
    [IsLocallyNoetherian (scheme E)] {n : ℕ} (v : Fin n → FunctionField E),
    v ≠ 0 → (minimumOrder E v).HasFiniteSupport

def Scaling : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (E : Data k) [IsIntegral (scheme E)]
    [IsLocallyNoetherian (scheme E)] {n : ℕ} (v : Fin n → FunctionField E)
    (a : FunctionField E), v ≠ 0 → a ≠ 0 → height E (a • v) = height E v

def SymmetricSquare : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (E : Data k) [IsIntegral (scheme E)]
    [IsLocallyNoetherian (scheme E)] (P Q : FunctionFieldPoint E),
    height E (P.sym2x Q) = height E P.xRep + height E Q.xRep

def AdditionSubtraction : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (E : Data k) [IsIntegral (scheme E)]
    [IsLocallyNoetherian (scheme E)] (P Q : FunctionFieldPoint E),
    let v := P.sym2x Q
    height E (addSubCoordinates E v) = 2 * height E v

abbrev MinimumOrderType := declarationType (@minimumOrder.{u})
abbrev HeightType := declarationType (@height.{u})
abbrev AddSubCoordinatesType := declarationType (@addSubCoordinates.{u})

end Specs.JointGeometry.ShortWeierstrass.Heights
