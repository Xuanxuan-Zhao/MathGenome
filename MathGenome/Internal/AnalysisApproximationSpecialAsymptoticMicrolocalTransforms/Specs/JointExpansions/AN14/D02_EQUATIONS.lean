import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Basic

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve

inductive Equation where
  | I | II | III | IV | V | VI
  deriving DecidableEq

structure Parameters where
  α : ℂ
  β : ℂ
  γ : ℂ
  δ : ℂ

def A (q : Equation) (x y : ℂ) : ℂ :=
  match q with
  | .I | .II => 0
  | .III => 1/y
  | .IV => 1/(2*y)
  | .V => 1/(2*y) + 1/(y-1)
  | .VI => 1/2 * (1/y + 1/(y-1) + 1/(y-x))

def B (q : Equation) (x y : ℂ) : ℂ :=
  match q with
  | .I | .II | .IV => 0
  | .III | .V => -1/x
  | .VI => -1/x - 1/(x-1) - 1/(y-x)

def C (q : Equation) (p : Parameters) (x y : ℂ) : ℂ :=
  match q with
  | .I => 6*y^2 + x
  | .II => 2*y^3 + x*y + p.α
  | .III => (p.α*y^2 + p.β)/x + p.γ*y^3 + p.δ/y
  | .IV => 3*y^3/2 + 4*x*y^2 + 2*(x^2-p.α)*y + p.β/y
  | .V => (y-1)^2/x^2 * (p.α*y + p.β/y) + p.γ*y/x + p.δ*y*(y+1)/(y-1)
  | .VI => y*(y-1)*(y-x)/(x^2*(x-1)^2) *
      (p.α + p.β*x/y^2 + p.γ*(x-1)/(y-1)^2 + p.δ*x*(x-1)/(y-x)^2)

def rhs (q : Equation) (p : Parameters) (x y z : ℂ) : ℂ :=
  A q x y * z^2 + B q x y * z + C q p x y

def field (q : Equation) (p : Parameters) (x : ℂ) (s : ℂ × ℂ) : ℂ × ℂ :=
  (s.2, rhs q p x s.1 s.2)

def base (q : Equation) : Set ℂ :=
  match q with
  | .I | .II | .IV => Set.univ
  | .III | .V => {x | x ≠ 0}
  | .VI => {x | x ≠ 0 ∧ x ≠ 1}

/-- Sphere coordinates with none denoting infinity. -/
def exceptional (q : Equation) (x : ℂ) : Set (Option ℂ) :=
  match q with
  | .I | .II => {none}
  | .III | .IV => {none, some 0}
  | .V => {none, some 0, some 1}
  | .VI => {none, some 0, some 1, some x}

def ordinary (q : Equation) (x y : ℂ) : Prop :=
  x ∈ base q ∧ some y ∉ exceptional q x

structure Datum (q : Equation) where
  x : ℂ
  y : ℂ
  z : ℂ
  regular : ordinary q x y

/-- A holomorphic representative of a solution germ at a regular point. -/
def RegularAt (q : Equation) (p : Parameters) (a : ℂ) (y : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ y a ∧ ∀ᶠ x in 𝓝 a, ordinary q x (y x) ∧
    deriv (deriv y) x = rhs q p x (y x) (deriv y x)

def SolvesData (q : Equation) (p : Parameters) (d : Datum q) (y : ℂ → ℂ) : Prop :=
  RegularAt q p d.x y ∧ y d.x = d.y ∧ deriv y d.x = d.z

/-- Local identity for a continued branch. All rational denominators are
nonzero off the center on a sufficiently small punctured disk. -/
def MeromorphicSolutionAt (q : Equation) (p : Parameters) (a : ℂ) (y : ℂ → ℂ) : Prop :=
  a ∈ base q ∧ MeromorphicAt y a ∧ ∀ᶠ x in 𝓝[≠] a, ordinary q x (y x) ∧
    deriv (deriv y) x = rhs q p x (y x) (deriv y x)

namespace Spec

def coefficientType := Equation → ℂ → ℂ → ℂ
def forceType := Equation → Parameters → ℂ → ℂ → ℂ
def rhsType := Equation → Parameters → ℂ → ℂ → ℂ → ℂ
def fieldType := Equation → Parameters → ℂ → ℂ × ℂ → ℂ × ℂ
def baseType := Equation → Set ℂ
def exceptionalType := Equation → ℂ → Set (Option ℂ)
def ordinaryType := Equation → ℂ → ℂ → Prop
def datumType := Equation → Type
def datumValue := Datum
def germType := Equation → Parameters → ℂ → (ℂ → ℂ) → Prop
def dataType := (q : Equation) → Parameters → Datum q → (ℂ → ℂ) → Prop

def regularToMeromorphic : Prop :=
  ∀ (q : Equation) (p : Parameters) (a : ℂ) (y : ℂ → ℂ),
    RegularAt q p a y → MeromorphicSolutionAt q p a y

/-- After clearing a local pole, both sides represent one analytic germ. -/
def clearPole : Prop :=
  ∀ (q : Equation) (p : Parameters) (a : ℂ) (y : ℂ → ℂ),
    MeromorphicSolutionAt q p a y →
    ∃ (n : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g a ∧
      ∀ᶠ x in 𝓝[≠] a, ordinary q x (y x) ∧
        (x-a)^n * deriv (deriv y) x = g x ∧
        (x-a)^n * rhs q p x (y x) (deriv y x) = g x

end Spec
end JointExpansions.AN14.Painleve
