import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrames
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Projection

noncomputable section
open Bundle Matrix Module
open scoped Topology Filter
namespace JointTopology.Bundles.Projection
open Frames
universe u
variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

/-- Local frame characterization of a vector subbundle with possibly varying rank. -/
def Subbundle (V : VBundle 𝕜 X) (D : ∀ x, Submodule 𝕜 (V.E x)) : Prop :=
  ∀ x : X, ∃ (U : Set X) (n : ℕ) (s : Fin n → ∀ y, V.E y),
    IsOpen U ∧ x ∈ U ∧
    (∀ i, ContinuousOn (fun y => (⟨y, s i y⟩ : V.Total)) U) ∧
    ∀ y ∈ U, LinearIndependent 𝕜 (fun i => s i y) ∧
      Submodule.span 𝕜 (Set.range fun i => s i y) = D y

def Splits (V : VBundle 𝕜 X) (P : ∀ x, Module.End 𝕜 (V.E x)) : Prop :=
  Subbundle V (fun x => LinearMap.range (P x)) ∧
  Subbundle V (fun x => LinearMap.ker (P x)) ∧
  ∀ x, IsCompl (LinearMap.range (P x)) (LinearMap.ker (P x))

variable {m n : ℕ}
def ortho (A : Matrix (Fin m) (Fin n) 𝕜) := A * (Aᴴ * A)⁻¹ * Aᴴ

namespace Expected
def projection : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [TopologicalSpace X],
  ∀ (V : VBundle 𝕜 X) (P : ∀ x, Module.End 𝕜 (V.E x)),
    Continuous (fun p : V.Total => (⟨p.1, P p.1 p.2⟩ : V.Total)) →
    (∀ x v, P x (P x v) = P x v) →
    (∀ x, ∀ᶠ y in 𝓝 x, finrank 𝕜 (LinearMap.range (P y)) =
      finrank 𝕜 (LinearMap.range (P x))) → Splits V P

def independent : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {m n : ℕ},
  ∀ (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin n) 𝕜),
    Function.Injective A.mulVec → Function.Injective B.mulVec →
    LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin → ortho A = ortho B

def orthogonal : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] {m n : ℕ},
  ∀ (A : X → Matrix (Fin m) (Fin n) 𝕜), Continuous A →
    (∀ x, Function.Injective (A x).mulVec) →
    Continuous (fun x => ortho (A x)) ∧
    Splits (VBundle.trivial 𝕜 X m) (fun x => (ortho (A x)).mulVecLin) ∧
    ∀ x, let P := (ortho (A x)).mulVecLin
         (∀ v, P (P v) = P v) ∧
         LinearMap.range P = LinearMap.range (A x).mulVecLin ∧
         ∀ v, v ∈ LinearMap.ker P ↔
           ∀ w ∈ LinearMap.range (A x).mulVecLin, pairing w v = 0
end Expected
end JointTopology.Bundles.Projection
