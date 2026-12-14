import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace LocalUniformity.SpLatticeExampleSpec

noncomputable section

/-- Entries 12, 23 and 13 of a real upper unitriangular matrix. -/
@[ext] structure U where
  x : ℝ
  y : ℝ
  w : ℝ

private def unit : U := ⟨0, 0, 0⟩
private def multiply (g h : U) : U := ⟨g.x + h.x, g.y + h.y, g.w + h.w + g.x * h.y⟩
private def inverse (g : U) : U := ⟨-g.x, -g.y, -g.w + g.x * g.y⟩

instance : Group U where
  one := unit
  mul := multiply
  inv := inverse
  mul_assoc g h j := by
    change multiply (multiply g h) j = multiply g (multiply h j)
    ext <;> simp [multiply] <;> ring
  one_mul g := by
    change multiply unit g = g
    ext <;> simp [multiply, unit]
  mul_one g := by
    change multiply g unit = g
    ext <;> simp [multiply, unit]
  inv_mul_cancel g := by
    change multiply (inverse g) g = unit
    ext <;> simp [multiply, inverse, unit]

def toMatrix (g : U) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, g.x, g.w; 0, 1, g.y; 0, 0, 1]

def matrixModelStatement : Prop :=
  Function.Injective toMatrix ∧ toMatrix (1 : U) = 1 ∧
    ∀ g j, toMatrix (g * j) = toMatrix g * toMatrix j

def lattice : Subgroup U where
  carrier := Set.range (fun p : ℤ × ℤ × ℤ => U.mk p.1 p.2.1 p.2.2)
  one_mem' := ⟨(0, 0, 0), by change _ = unit; ext <;> norm_num [unit]⟩
  mul_mem' := by
    rintro _ _ ⟨⟨i,j,k⟩, rfl⟩ ⟨⟨l,m,n⟩, rfl⟩
    exact ⟨(i+l, j+m, k+n+i*m), by ext <;> push_cast <;> rfl⟩
  inv_mem' := by
    rintro _ ⟨⟨i,j,k⟩, rfl⟩
    exact ⟨(-i,-j,-k+i*j), by ext <;> push_cast <;> rfl⟩

def xi : U →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (2 * g.y)
  map_one' := by change 2 * (0 : ℝ) = 0; ring
  map_mul' g j := by change 2 * (g.y + j.y) = 2 * g.y + 2 * j.y; ring

abbrev H : Subgroup U := xi.ker
abbrev X := U ⧸ lattice
abbrev q : U → X := QuotientGroup.mk

def a : U := ⟨0, 1/2, 0⟩
def h : U := ⟨1, 0, 0⟩
def z (t : ℝ) : U := ⟨0, 0, t⟩

/-- Sup norm of ordered coordinates in the order E₂₃, E₁₂, E₁₃.
In this order the ordered coordinates are the three matrix entries. -/
def size (g : U) : ℝ := max |g.x| (max |g.y| |g.w|)

def step (g : U) : ℝ := min (size g) (size g⁻¹)
def cost (l : List U) : ℝ := (l.map step).sum

/-- The paper's right-invariant chain cost on the quotient, using the list
of successive differences of lifts in place of the list of vertices. -/
def costs (x y : X) : Set ℝ :=
  {r | ∃ l : List U, l.prod • y = x ∧ r = cost l}

def distance (x y : X) : ℝ := sInf (costs x y)

/-- Chain cost in vertex form, as in the geometric conventions of the paper. -/
def chainCost (g : U) (vertices : List U) (j : U) : ℝ :=
  match vertices with
  | [] => step (g * j⁻¹)
  | v :: rest => step (g * v⁻¹) + chainCost v rest j

def chainDistance (g j : U) : ℝ := ⨅ vertices, chainCost g vertices j

def metricStatement : Prop :=
  (∀ x y w : ℝ, U.mk 0 y 0 * U.mk x 0 0 * z w = U.mk x y w) ∧
  ∀ x y : X, distance x y =
    sInf {r : ℝ | ∃ g j : U, q g = x ∧ q j = y ∧ r = chainDistance g j}

def lipschitzNorm (F : X → ℂ) : ℝ :=
  (⨆ x, ‖F x‖) + sInf {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * distance x y}

/-- The central Fourier projection with the paper's sign convention. -/
def project (ψ : X → ℝ) (x : X) : ℂ :=
  ∫ t in (0 : ℝ)..1, (ψ (z t • x) : ℂ) * additivePhase (-t)

def algebraStatement : Prop :=
  h ∈ H ⊓ lattice ∧ a⁻¹ * h * a = U.mk 1 0 (1/2) ∧ a⁻¹ * h * a ∉ lattice ∧
  (∀ t s, z (t + s) = z t * z s) ∧ (∀ t g, z t * g = g * z t) ∧
  (∀ t : ℝ, z t ∈ lattice ↔ ∃ n : ℤ, t = n) ∧
  q (h * a) = z (1/2) • q a

def exampleStatement : Prop :=
  ∃ ψ : X → ℝ,
    (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ 0 < ψ (q a) ∧
    (∀ x, 1/16 ≤ distance x (q a) → ψ x = 0) ∧
    (∀ x y, |ψ x - ψ y| ≤ distance x y) ∧
    (∀ t, ψ (z t • q a) ≠ 0 → 0 < Real.cos (2 * Real.pi * t)) ∧
    let F := project ψ
    (∀ t x, F (z t • x) = additivePhase t * F x) ∧
    (∀ x, ‖F x‖ ≤ 1) ∧
    (∀ x y, ‖F x - F y‖ ≤ distance x y) ∧ lipschitzNorm F ≤ 2 ∧
    0 < (F (q a)).re ∧ F (q (h * a)) = -F (q a) ∧
    ¬ ∃ f : H ⧸ lattice.subgroupOf H → ℂ,
      ∀ x : H, f (QuotientGroup.mk x) = F (q ((x : U) * a))

end

end LocalUniformity.SpLatticeExampleSpec
