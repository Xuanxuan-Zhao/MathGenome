import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CFibonacci
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulusDef

noncomputable section

open Filter Set
open scoped Topology Function

namespace Specs.YeChenExp.CEdgeExample

open Limits CReturnDef CAnnulusDef

def EdgeExampleAt (θ s e : ℝ) (f chart : ℂ → ℂ) (p q : ℕ) (A B : Set ℂ) : Prop :=
  let P := fun z : ℂ => z + (e : ℂ)*z^2
  let H := returnHeight p q 1 θ
  let Φ := annulusPhi f chart A B p q 1 θ
  let Z := annulusSliceCoordinate f chart A B p q 1 θ
  let height := annulusBaseHeight p q 1 θ
  let ell := annulusSliceHeight p q 1 θ
  let x := 1 - e ^ 2
  returnGCD p q = 1 ∧ x ∈ Ioo (0 : ℝ) 1 ∧
  s * H = 2 * Real.pi ∧ Topology.IsEmbedding (annulusCylinderMap Φ 0 1) ∧
  (∀ (j : ℕ), j < returnSliceCount p q → ∀ X ∈ Icc (0 : ℝ) 1,
    let angle := fun v => s * (height j + (P (Z j X v)).im)
    StrictMonoOn angle (Icc 0 (ell j)) ∧
    angle 0 = s * height j ∧ angle (ell j) = s * height ((j : ℤ) + 1) ∧
    ∀ v ∈ Icc 0 (ell j),
      Φ X (↑(height j + v)) =
        Complex.exp (((s * (P (Z j X v)).re : ℝ) : ℂ) +
          (angle v : ℂ) * Complex.I)) ∧
  (∀ X ∈ Icc (0 : ℝ) 1, ∀ y : AddCircle H,
    (∃ r : ℝ, 0 < r ∧ Φ X y = (r : ℂ)) ↔ y = 0) ∧
  (∃ t ∈ Ioo (0 : ℝ) 1, |t - θ| ≤ 16 * e ^ 2 ∧
    (P (Z 0 x t)).im = θ ∧ (P (1 : ℂ)).re < (P (Z 0 x t)).re ∧
    ∃ r : ℝ, Real.exp (s * (P (1 : ℂ)).re) < r ∧
      (f^[q]) (Φ x (↑t : AddCircle H)) = (r : ℂ) ∧
      (r : ℂ) ∉ range (annulusCylinderMap Φ 0 1))

/-- Moving interior sections of the quadratic Fibonacci charts can leave the
closed annulus. The angular lifts are measured from the initial positive seam. -/
def fibonacci_edgeExample_type : Prop :=
  ∀ (U : FreeUltrafilter) (k : ℕ → ℕ) (ε : ℕ → ℝ),
    Tendsto k (freeFilter U) atTop →
    (∀ᶠ n in freeFilter U, Odd (k n)) →
    (∀ᶠ n in freeFilter U, 0 < ε n) →
    Tendsto ε (freeFilter U) (𝓝 0) →
    let θ : ℝ := (Real.sqrt 5 - 1) / 2
    let f : ℂ → ℂ := fun z => Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) * z
    let p := fun n => Nat.fib (k n)
    let q := fun n => Nat.fib (k n + 1)
    let s := fun n => 2 * Real.pi * θ ^ k n
    let chart := fun n (z : ℂ) => Complex.exp ((s n : ℂ) * (z + (ε n : ℂ) * z ^ 2))
    ∃ (A B : ℕ → Set ℂ),
      ∀ᶠ n in freeFilter U,
        EdgeExampleAt θ (s n) (ε n) f (chart n) (p n) (q n) (A n) (B n)

end Specs.YeChenExp.CEdgeExample
