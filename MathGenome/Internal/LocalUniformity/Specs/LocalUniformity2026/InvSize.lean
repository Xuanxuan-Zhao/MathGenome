import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace LocalUniformity.InvSizeSpec

noncomputable section

universe u

/-- The polynomial size bound, also used for dimensions and numbers of constraints. -/
def power (A : ℝ) (C : ℕ) : ℝ := A ^ C

/-- The common bound for heights, norms, output coordinate counts, and losses. -/
def Q (A : ℝ) (C : ℕ) : ℝ := Real.exp (power A C)

/-- Initial size convention for a dimension, a nonnegative bound on input magnitudes,
and a positive average threshold. Real trajectory coefficients have no ambient size bound. -/
def AdmissibleInput (A : ℝ) (d : ℕ) (M δ : ℝ) : Prop :=
  0 ≤ M ∧ 0 < δ ∧ 2 ≤ A ∧ (d : ℝ) ≤ A ∧ Real.log (2 + M) ≤ A ∧ Real.log (2 / δ) ≤ A

/-- The parameter in the initial inverse problem, where the threshold satisfies `0 < δ < 1/2`. -/
def inverseParameter (δ : ℝ) : ℝ := 2 + Real.log (1 / δ)

def LongEnough (A : ℝ) (C N : ℕ) : Prop :=
  0 < N ∧ power A C ≤ Real.log (N : ℝ)

def ControlledCount (A : ℝ) (C n : ℕ) : Prop := (n : ℝ) ≤ power A C

def ControlledSize (A : ℝ) (C : ℕ) (x : ℝ) : Prop := x ≤ Q A C

def precision (A : ℝ) (C : ℕ) : ℝ := 1 / Q A C

def LargeMean (A : ℝ) (C : ℕ) (mean : ℂ) : Prop :=
  precision A C ≤ ‖mean‖

def Dense (A : ℝ) (C count total : ℕ) : Prop :=
  0 < total ∧ count ≤ total ∧ (total : ℝ) / Q A C ≤ (count : ℝ)

/-- A Lipschitz bound includes the supremum bound with the same exponent. -/
def ControlledLipschitz {X : Type u} [PseudoMetricSpace X]
    (A : ℝ) (C : ℕ) (F : X → ℂ) : Prop :=
  (∀ x, ‖F x‖ ≤ Q A C) ∧
    ∀ x y, dist (F x) (F y) ≤ Q A C * dist x y

/-- Fixed structural parameters such as degree and number of variables are chosen before
applying this convention. The exponent families are fixed before choosing the output exponent. -/
def UniformlyControlled {i p : ℕ}
    (P : (Fin i → ℕ) → (Fin p → ℕ) → ℕ → ℝ → Prop) : Prop :=
  ∀ inputExponent requestedPrecision, ∃ outputExponent : ℕ,
    ∀ A : ℝ, 2 ≤ A → P inputExponent requestedPrecision outputExponent A

/-- The version with a length requirement chooses its length exponent before varying `A` or `N`. -/
def UniformlyControlledAtScale {i p : ℕ}
    (P : (Fin i → ℕ) → (Fin p → ℕ) → ℕ → ℝ → ℕ → Prop) : Prop :=
  ∀ inputExponent requestedPrecision, ∃ outputExponent lengthExponent : ℕ,
    ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A lengthExponent N →
      P inputExponent requestedPrecision outputExponent A N

/-- Height of a rational in reduced form. -/
def rationalHeight (q : ℚ) : ℕ := max q.num.natAbs q.den

/-- The column vectors of the rational matrix give a basis in the ambient coordinates. -/
def ControlledSubspace {d : ℕ} (A : ℝ) (C : ℕ) (W : Submodule ℝ (Fin d → ℝ)) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin d) (Fin m) ℚ),
    ControlledCount A C d ∧ ControlledCount A C m ∧
    (∀ i t, (rationalHeight (B i t) : ℝ) ≤ Q A C) ∧
    LinearIndependent ℝ (fun t i => (B i t : ℝ)) ∧
    Submodule.span ℝ (Set.range (fun t i => (B i t : ℝ))) = W

/-- Small modulo rationals at positive order `j`. One positive denominator works in all
coordinates, and the integral numerators can have arbitrary size. -/
def Rj {d : ℕ} (A : ℝ) (C N j : ℕ) (z : Fin d → ℝ) : Prop :=
  0 < N ∧ 0 < j ∧
    ∃ (q : ℕ) (a : Fin d → ℤ) (e : Fin d → ℝ),
      0 < q ∧ (q : ℝ) ≤ Q A C ∧
        ∀ i, z i = (a i : ℝ) / (q : ℝ) + e i ∧ |e i| ≤ Q A C / (N : ℝ) ^ j

/-- A controlled quotient coordinate map is a surjective real map given by a rational matrix
of controlled height with kernel `W`. Its target dimension may be zero. -/
def IsQuotientCoordinateMap {d m : ℕ} (A : ℝ) (C : ℕ)
    (W : Submodule ℝ (Fin d → ℝ)) (T : Matrix (Fin m) (Fin d) ℚ) : Prop :=
  let L := (T.map (fun q : ℚ => (q : ℝ))).mulVecLin
  ControlledCount A C d ∧ ControlledCount A C m ∧
    (∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C) ∧
    Function.Surjective L ∧ LinearMap.ker L = W

/-- Membership in `W + ℛⱼ` in controlled rational quotient coordinates. The bound may
be enlarged when changing coordinates. -/
def RjInQuotient {d : ℕ} (A : ℝ) (C N j : ℕ)
    (W : Submodule ℝ (Fin d → ℝ)) (z : Fin d → ℝ) : Prop :=
  ∃ (m : ℕ) (T : Matrix (Fin m) (Fin d) ℚ),
    IsQuotientCoordinateMap A C W T ∧ Rj A C N j ((T.map (fun q : ℚ => (q : ℝ))).mulVecLin z)

def powerType := ℝ → ℕ → ℝ
def qType := ℝ → ℕ → ℝ
def admissibleInputType := ℝ → ℕ → ℝ → ℝ → Prop
def inverseParameterType := ℝ → ℝ
def longEnoughType := ℝ → ℕ → ℕ → Prop
def controlledCountType := ℝ → ℕ → ℕ → Prop
def controlledSizeType := ℝ → ℕ → ℝ → Prop
def precisionType := ℝ → ℕ → ℝ
def largeMeanType := ℝ → ℕ → ℂ → Prop
def denseType := ℝ → ℕ → ℕ → ℕ → Prop
def controlledLipschitzType :=
  ∀ {X : Type u} [PseudoMetricSpace X], ℝ → ℕ → (X → ℂ) → Prop
def uniformlyControlledType :=
  ∀ {i p : ℕ}, ((Fin i → ℕ) → (Fin p → ℕ) → ℕ → ℝ → Prop) → Prop
def uniformlyControlledAtScaleType :=
  ∀ {i p : ℕ}, ((Fin i → ℕ) → (Fin p → ℕ) → ℕ → ℝ → ℕ → Prop) → Prop
def rationalHeightType := ℚ → ℕ
def controlledSubspaceType :=
  ∀ {d : ℕ}, ℝ → ℕ → Submodule ℝ (Fin d → ℝ) → Prop
def rjType := ∀ {d : ℕ}, ℝ → ℕ → ℕ → ℕ → (Fin d → ℝ) → Prop
def isQuotientCoordinateMapType :=
  ∀ {d m : ℕ}, ℝ → ℕ → Submodule ℝ (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℚ → Prop
def rjInQuotientType :=
  ∀ {d : ℕ}, ℝ → ℕ → ℕ → ℕ → Submodule ℝ (Fin d → ℝ) → (Fin d → ℝ) → Prop

/-- The two size bounds permit an increase of exponent. -/
def boundsMonotoneStatement : Prop :=
  ∀ (A : ℝ) (C D : ℕ), 2 ≤ A → C ≤ D → power A C ≤ power A D ∧ Q A C ≤ Q A D

/-- A larger length exponent absorbs all fixed exponential bounds below it. -/
def scaleExceedsBoundStatement : Prop :=
  ∀ (A : ℝ) (C D N : ℕ), 2 ≤ A → C < D → LongEnough A D N → Q A C < (N : ℝ)

end

end LocalUniformity.InvSizeSpec
