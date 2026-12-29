import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RotationData

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace A056.HaarGeometrySpec

def haar_geometry : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H], CompactSpace (Orthogonal H) ∧
    IsProbabilityMeasure (orthogonalHaar H) ∧ ∀ g : Orthogonal H,
    (orthogonalHaar H).map (g * ·) = orthogonalHaar H ∧
    (orthogonalHaar H).map (· * g) = orthogonalHaar H

def unit_orbit : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H],
    let S := Metric.sphere (0 : H) 1
    let a := fun (g : Orthogonal H) (x : S) => (⟨g x.val, by simp [S]⟩ : S)
    ∀ x : S, let μ := (orthogonalHaar H).map (fun g => a g x)
    (∀ y : S, ∃ g, a g x = y) ∧ IsProbabilityMeasure μ ∧
    (∀ g, μ.map (a g) = μ) ∧
    (∀ y : S, (orthogonalHaar H).map (fun g => a g y) = μ) ∧
    ∀ ν : Measure S, IsProbabilityMeasure ν → (∀ g, ν.map (a g) = ν) → ν = μ

def sphere_geometry : Prop := ∀ {n : ℕ} (x : UnitSphere n),
    (∀ g : O n, (sphereLaw x).map (fun y => rotateSphere y g) = sphereLaw x) ∧
    (∀ y : UnitSphere n, sphereLaw y = sphereLaw x) ∧
    ∀ ν : Measure (UnitSphere n), IsProbabilityMeasure ν →
      (∀ g : O n, ν.map (fun y => rotateSphere y g) = ν) → ν = sphereLaw x

def plane_geometry : Prop := ∀ {n m : ℕ} (V : G n m),
    (∀ g : O n, (planeLaw V).map (fun U => rotatePlane U g) = planeLaw V) ∧
    (∀ U : G n m, planeLaw U = planeLaw V) ∧
    ∀ ν : Measure (G n m), IsProbabilityMeasure ν →
      (∀ g : O n, ν.map (fun U => rotatePlane U g) = ν) → ν = planeLaw V

def complement_law : Prop := ∀ {n m : ℕ} (V : G n m) (c : G n m → G n (n-m)),
    (∀ U, (c U).val = perpProj U) →
    (∀ g, c (rotatePlane V g) = rotatePlane (c V) g) ∧
    (planeLaw V).map c = planeLaw (c V)

def stabilizer_geometry : Prop := ∀ {n : ℕ} (W : Submodule ℝ (E n)),
    (∀ k : Orthogonal ↥Wᗮ, (∀ x : W, extendRotation W k x = x) ∧
      ∀ y : Wᗮ, extendRotation W k y = (k y : E n)) ∧
    ∀ g : O n, (∀ x : W, g x = x) →
      (∃ k, extendRotation W k = g) ∧
      (stabilizerLaw W).map (g * ·) = stabilizerLaw W ∧
      (stabilizerLaw W).map (· * g) = stabilizerLaw W

end A056.HaarGeometrySpec
