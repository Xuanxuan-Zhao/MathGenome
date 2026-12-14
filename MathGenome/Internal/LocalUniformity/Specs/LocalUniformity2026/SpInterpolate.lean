import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpInvariant

open Filter
open scoped BigOperators

namespace LocalUniformity.SpInterpolateSpec

universe w u v

noncomputable section

open SpInvariantSpec

/-- Exponential polynomials with both indices allowed to start at zero. -/
def ExponentialPolynomial (J M : ℕ) (δ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a : Fin (J + 1) → Fin (M + 1) → ℝ,
    ∀ x, f x = ∑ j : Fin (J + 1), ∑ m : Fin (M + 1),
      a j m * x ^ (j : ℕ) * Real.exp ((m : ℝ) * δ * x)

def scalarInterpolationStatement : Prop :=
  ∀ J M : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (δ B R : ℝ) (f : ℝ → ℝ), |δ| ≤ η → 0 ≤ B → 1 ≤ R → |δ| * R ≤ 1 →
        ExponentialPolynomial J M δ f →
        (∀ j < (M + 1) * (J + 1), |f (j : ℕ)| ≤ B) →
        ∀ x, |x| ≤ R →
          |iteratedDeriv k f x| ≤ C * B * R ^ ((M + 1) * (J + 1) - 1)

variable {ι : Type w} {R : RootData.{w,u,v} ι}

def sigma (A : DescentData R) (U : ι → ℝ) (i : ι) (e : ↥(A.retained i)) : ℝ :=
  SpGapsSpec.normalizedGap (R.scale i) (R.positions i) (A.center i) (A.sign i) (U i) e

def W (A : DescentData R) (U : ι → ℝ) (i : ι) (e : ↥(A.retained i)) :
    (R.group i).Algebra :=
  (sigma A U i e)⁻¹ • (R.group i).log (A.latticeConstant i e)

def L₀ (A : DescentData R) (U : ι → ℝ) (i : ι) (e : ↥(A.retained i)) (x : ℝ) :
    (R.group i).G :=
  A.g i (R.root i * Real.exp (U i / R.scale i * x)) *
    (R.group i).exp ((-x) • W A U i e)

def L₁ (A : DescentData R) (U : ι → ℝ) (i : ι) (e : ↥(A.retained i)) (t : ℝ) :
    (R.group i).G :=
  L₀ A U i e (R.scale i / U i * Real.log (t / R.root i))

def IsSelected (l : Filter ι) (A : DescentData R) (D : ℕ) (U : ι → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l,
    SpGapsSpec.IsSelectionScale D C (R.scale i) (R.radius i) (A.center i) (A.sign i) (U i) ∧
    ∀ e, sigma A U i e ∈ Set.Icc (1 : ℝ) 2

/-- Ordered product of the left errors in the iterated identity. -/
def iteratedError (A : DescentData R) (U : ι → ℝ) (i : ι) (e : ↥(A.retained i)) :
    ℕ → (R.group i).G
  | 0 => 1
  | j + 1 =>
    A.error i e (R.root i * Real.exp (U i / R.scale i * ((j : ℝ) * sigma A U i e))) *
      iteratedError A U i e j

def exactIterationStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
    (D : ℕ) (U : ι → ℝ), IsDescentState l R A → IsSelected l A D U →
    ∀ᶠ i in l, ∀ (e : ↥(A.retained i)) (j : ℕ),
      L₀ A U i e ((j : ℝ) * sigma A U i e) = iteratedError A U i e j * A.g i (R.root i)

def factorizationStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
    (D : ℕ) (U : ι → ℝ), IsRootScale l R → IsSelected l A D U →
    ∀ᶠ i in l, ∀ (e : ↥(A.retained i)) (t : ℝ), 0 < t →
      A.g i t = L₁ A U i e t *
        (R.group i).exp ((R.scale i / U i * Real.log (t / R.root i)) • W A U i e)

/-- The correction and the one-parameter subgroup both stay in the descent subgroup. -/
def subgroupStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R) (U : ι → ℝ),
    IsDescentState l R A →
    ∀ᶠ i in l, ∀ (e : ↥(A.retained i)) (x : ℝ),
      (R.group i).exp (x • W A U i e) ∈ A.subgroup i ∧
      L₀ A U i e x ∈ A.subgroup i ∧ L₁ A U i e x ∈ A.subgroup i

/-- The descent state carries the ambient structure-constant height bound. -/
def descentInterpolationStatement : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
    (D : ℕ) (U : ι → ℝ), IsDescentState l R A → IsSelected l A D U →
    (∃ b : ℕ, ∀ᶠ i in l, ∀ e,
      ‖(R.basis i).basis.equivFun (W A U i e)‖ ≤ R.scale i ^ b) ∧
    (∃ J M : ℕ, ∀ᶠ i in l, ∀ e (m : Fin R.dimension),
      ExponentialPolynomial J M (U i / R.scale i)
        (fun x => ChartSpec.logCoords (R.basis i).basis (L₀ A U i e x) m)) ∧
    (∀ q : ℕ, ∃ b : ℕ, ∀ᶠ i in l, ∀ e (j : ℕ), j ≤ q →
      ‖ChartSpec.logCoords (R.basis i).basis (L₀ A U i e ((j : ℝ) * sigma A U i e))‖ ≤
        Real.log (R.scale i) ^ b) ∧
    Controlled l R (L₁ A U)

end

end LocalUniformity.SpInterpolateSpec
