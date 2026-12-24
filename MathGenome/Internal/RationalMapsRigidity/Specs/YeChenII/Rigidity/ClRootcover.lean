import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClParamdefs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.Basic

open Set D12Complex
open scoped unitInterval

namespace YeChenII.ClRootcoverSpec

open DiskSpec (S)
open ClParamdefsSpec (ParameterSpace ParameterSphereHolomorphicOn)

variable {n : ℕ} {U : Set (ParameterSpace n)}

abbrev RootRelation (n : ℕ) := ParameterSpace n → S → Prop

/-- Incidence in the product of the parameter domain and the sphere. -/
def incidence (U : Set (ParameterSpace n)) (R : RootRelation n) : Set (U × S) :=
  {p | R p.1.val p.2}

def projection (R : RootRelation n) : incidence U R → U := fun p => p.val.1

/-- In a sphere chart a local equation cuts out the given incidence,
and its derivative in the root coordinate is nonzero. -/
def SimpleAt (R : RootRelation n) (b₀ : U) (z₀ : S) : Prop :=
  ∃ (c : SphereCoordinate) (V : Set (ParameterSpace n)) (W : Set ℂ)
    (P : ParameterSpace n × ℂ → ℂ),
    IsOpen V ∧ IsOpen W ∧ b₀.val ∈ V ∧ V ⊆ U ∧
    z₀ ∈ (sphereCoordinate c).source ∧ (sphereCoordinate c) z₀ ∈ W ∧
    W ⊆ (sphereCoordinate c).target ∧ DifferentiableOn ℂ P (V ×ˢ W) ∧
    deriv (fun w => P (b₀.val, w)) ((sphereCoordinate c) z₀) ≠ 0 ∧
    ∀ b ∈ V, ∀ w ∈ W, R b ((sphereCoordinate c).symm w) ↔ P (b, w) = 0

/-- A label is a section on the entire parameter domain. The extension in
the holomorphy condition merely supplies values outside that domain. -/
def IsRootLabel (R : RootRelation n) (g : U → S) : Prop := by
  classical
  exact
  (∀ b : U, R b.val (g b)) ∧ ParameterSphereHolomorphicOn U
    (fun b => if h : b ∈ U then g ⟨b, h⟩ else sphereInfty)

def holomorphicLocalRoot_type : Prop :=
  ∀ {n : ℕ} {U : Set (ParameterSpace n)} {R : RootRelation n}
    {b₀ : U} {z₀ : S}, R b₀.val z₀ → SimpleAt R b₀ z₀ →
    ∃ (c : SphereCoordinate) (V : Set (ParameterSpace n)) (W : Set ℂ)
      (g : ParameterSpace n → ℂ),
      IsOpen V ∧ IsOpen W ∧ b₀.val ∈ V ∧ V ⊆ U ∧
      z₀ ∈ (sphereCoordinate c).source ∧ (sphereCoordinate c) z₀ ∈ W ∧
      W ⊆ (sphereCoordinate c).target ∧ g b₀.val = (sphereCoordinate c) z₀ ∧
      DifferentiableOn ℂ g V ∧ MapsTo g V W ∧
      ∀ b ∈ V, ∀ w ∈ W, R b ((sphereCoordinate c).symm w) ↔ w = g b

def finiteRootCovering_type : Prop :=
  ∀ {n : ℕ} {U : Set (ParameterSpace n)} {R : RootRelation n},
    IsClosed (incidence U R) →
    (∀ b : U, {z : S | R b.val z}.Finite) →
    (∀ b : U, ∀ z, R b.val z → SimpleAt R b z) →
    IsProperMap (projection (U := U) R) ∧ IsCoveringMap (projection (U := U) R) ∧
      (∀ b : U, ((projection R) ⁻¹' {b}).Finite) ∧
      ((∀ b : U, ∃ z, R b.val z) → Function.Surjective (projection (U := U) R))

def rootPathContinuation_type : Prop :=
  ∀ {n : ℕ} {U : Set (ParameterSpace n)} {R : RootRelation n},
    IsClosed (incidence U R) →
    (∀ b : U, {z : S | R b.val z}.Finite) →
    (∀ b : U, ∀ z, R b.val z → SimpleAt R b z) →
    ∀ (γ : C(I, U)) (z₀ : S), R (γ 0).val z₀ →
      ∃! g : C(I, S), g 0 = z₀ ∧ ∀ t, R (γ t).val (g t)

def holomorphicRootLabelsOnBall_type : Prop :=
  ∀ {n : ℕ} {a : ParameterSpace n} {r : ℝ} {R : RootRelation n},
    let U := Metric.ball a r
    IsClosed (incidence U R) →
    (∀ b : U, {z : S | R b.val z}.Finite) →
    (∀ b : U, ∀ z, R b.val z → SimpleAt R b z) →
    ∀ b₀ : U,
      ∃! g : {z : S // R b₀.val z} → U → S,
        (∀ z, IsRootLabel R (g z) ∧ g z b₀ = z.val) ∧
        ∀ b : U, Function.Injective (fun z => g z b) ∧
          ∀ w : S, R b.val w → ∃ z, g z b = w

end YeChenII.ClRootcoverSpec
