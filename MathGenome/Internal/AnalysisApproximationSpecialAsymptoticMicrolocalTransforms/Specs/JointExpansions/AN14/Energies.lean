import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_EQUATIONS

noncomputable section
namespace JointExpansions.AN14.Painleve

inductive EnergyRow where
  | I | II | III | III₀ | IV | IV₀ | IVInf | V | V₀ | V₁
  | VI (κ : ℂ)
  | VI₀

namespace EnergyRow

def equation : EnergyRow → Equation
  | .I => .I
  | .II => .II
  | .III | .III₀ => .III
  | .IV | .IV₀ | .IVInf => .IV
  | .V | .V₀ | .V₁ => .V
  | .VI _ | .VI₀ => .VI

/-- The extra reference pole of a full energy. -/
def reference : EnergyRow → Option ℂ
  | .I | .II => some 0
  | .III => some 1
  | .IV | .V => some (-1)
  | .VI κ => some κ
  | _ => none

def admissibleBase (e : EnergyRow) (x : ℂ) : Prop :=
  x ∈ base e.equation ∧
    match e with
    | .VI κ => κ ≠ 0 ∧ κ ≠ 1 ∧ x ≠ κ
    | _ => True

/-- Common domain for the equation and the uncancelled formulas below.
Values of totalized division outside this domain do not define extensions. -/
def regular (e : EnergyRow) (x y : ℂ) : Prop :=
  e.admissibleBase x ∧ ordinary e.equation x y ∧ some y ≠ e.reference

def m (e : EnergyRow) (x y : ℂ) : ℂ :=
  match e.equation with
  | .I | .II => 1
  | .III => x^2/y^2
  | .IV => 1/y
  | .V => x^2/(y*(y-1)^2)
  | .VI => x^2*(x-1)^2/(2*y*(y-1)*(y-x))

def n (e : EnergyRow) (x y : ℂ) : ℂ :=
  match e with
  | .I | .II => 1/y
  | .III₀ => -2*x/y
  | .III => -2*x/y + 4*x/(y-1)
  | .IV₀ | .V₀ => 0
  | .IV => 4/(y+1)
  | .IVInf => 4/y
  | .V => -4*x/((y-1)*(y+1))
  | .V₁ => -2*x/(y*(y-1))
  | .VI₀ => x^2*(x-1)/((y-1)*(y-x))
  | .VI κ => -(x*(x-1)*(x-κ))/((y-κ)*(y-x))

def c (e : EnergyRow) (p : Parameters) (x y : ℂ) : ℂ :=
  match e.equation with
  | .I => -4*y^3 - 2*x*y
  | .II => -(y^4) - x*y^2 - 2*p.α*y
  | .III => -2*p.α*x*y - p.γ*x^2*y^2 + 2*p.β*x/y + p.δ*x^2/y^2
  | .IV => -(y^3) - 4*x*y^2 - 4*(x^2-p.α)*y + 2*p.β/y
  | .V => -2*p.α*y + 2*p.β/y + 2*p.γ*x/(y-1) + 2*p.δ*x^2*y/(y-1)^2
  | .VI => -p.α*y + p.β*x/y + p.γ*(x-1)/(y-1) + p.δ*x*(x-1)/(y-x)

def E (e : EnergyRow) (p : Parameters) (x y z : ℂ) : ℂ :=
  e.m x y * z^2 + e.n x y * z + e.c p x y

def L (e : EnergyRow) (x y : ℂ) : ℂ :=
  (deriv (fun t => e.m t y) x + 2 * e.m x y * B e.equation x y +
    deriv (e.n x) y + e.n x y * A e.equation x y) / e.m x y

def D (e : EnergyRow) (p : Parameters) (x y : ℂ) : ℂ :=
  deriv (fun t => e.n t y) x + e.n x y * B e.equation x y +
    deriv (e.c p x) y + 2 * e.m x y * C e.equation p x y - e.L x y * e.n x y

def R (e : EnergyRow) (p : Parameters) (x y : ℂ) : ℂ :=
  deriv (fun t => e.c p t y) x + e.n x y * C e.equation p x y - e.L x y * e.c p x y

def PrimitiveAt (e : EnergyRow) (p : Parameters) (P : ℂ → ℂ → ℂ) (x y : ℂ) : Prop :=
  HasDerivAt (P x) (e.D p x y) y

/-- The inhomogeneous term J_* of the corrected equation. -/
def J (e : EnergyRow) (p : Parameters) (P : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  e.R p x y + e.L x y * P x y - deriv (fun t => P t y) x

def corrected (e : EnergyRow) (p : Parameters) (P : ℂ → ℂ → ℂ) (y : ℂ → ℂ) (x : ℂ) : ℂ :=
  e.E p x (y x) (deriv y x) - P x (y x)

/-- Pointwise version of (*) on an ordinary branch, before extension. -/
def CorrectedEquationAt (e : EnergyRow) (p : Parameters) (P : ℂ → ℂ → ℂ)
    (y : ℂ → ℂ) (x : ℂ) : Prop :=
  e.regular x (y x) ∧ e.PrimitiveAt p P x (y x) ∧
  DifferentiableAt ℂ (fun t => P t (y x)) x ∧
  HasDerivAt (e.corrected p P y)
    (e.L x (y x) * e.corrected p P y x + e.J p P x (y x)) x

namespace Spec

def equationType := EnergyRow → Equation
def referenceType := EnergyRow → Option ℂ
def baseType := EnergyRow → ℂ → Prop
def regularType := EnergyRow → ℂ → ℂ → Prop
def coefficientType := EnergyRow → ℂ → ℂ → ℂ
def parameterType := EnergyRow → Parameters → ℂ → ℂ → ℂ
def energyType := EnergyRow → Parameters → ℂ → ℂ → ℂ → ℂ
def primitiveType := EnergyRow → Parameters → (ℂ → ℂ → ℂ) → ℂ → ℂ → Prop
def forcingType := EnergyRow → Parameters → (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ
def correctedType := EnergyRow → Parameters → (ℂ → ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ
def predicateType := EnergyRow → Parameters → (ℂ → ℂ → ℂ) → (ℂ → ℂ) → ℂ → Prop

end Spec
end EnergyRow
end JointExpansions.AN14.Painleve
