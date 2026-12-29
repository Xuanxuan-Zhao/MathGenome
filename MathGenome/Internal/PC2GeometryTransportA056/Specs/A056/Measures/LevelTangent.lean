import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FiberData
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

open MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace A056.LevelTangentSpec

def finitePatch : Prop :=
  ∀ {m q : ℕ}, 1 ≤ q → q ≤ m → ∀ {A : Set (E m)} {f : E m → E q} {L : ℝ≥0},
    Bornology.IsBounded A → LipschitzOnWith L f A →
    ∀ᵐ y ∂euclideanVolume q, H (↑(m-q) : ℝ) (fiber A f y) < ∞

def levelTangent : Prop :=
  ∀ {m q : ℕ}, 1 ≤ q → q ≤ m → ∀ {U : Set (E m)} {f : E m → E q},
    IsOpen U → LocallyLipschitzOn U f →
    ∀ᵐ y ∂euclideanVolume q,
      let S := fiber U f y
      let d := m-q
      CountablyRectifiable d S ∧
      (∀ x ∈ U, ∃ V ∈ 𝓝 x, H d (S ∩ V) < ∞) ∧
      ∀ᵐ x ∂(H d).restrict S, DifferentiableAt ℝ f x ∧
        Function.Surjective (fderiv ℝ f x) ∧
        ∃ P : G m d, HasApproxTangent S x P ∧
          planeSubspace P = (fderiv ℝ f x).ker ∧
          ∀ Q : G m d, HasApproxTangent S x Q → Q = P

end A056.LevelTangentSpec
