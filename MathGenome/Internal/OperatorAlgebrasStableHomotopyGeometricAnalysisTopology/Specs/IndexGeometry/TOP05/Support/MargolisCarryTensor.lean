import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisCarryPolynomial

noncomputable section
namespace IndexGeometry.TOP05.CarryTensor
open scoped TensorProduct
open TensorAlgebra
variable (p : ℕ) [Fact p.Prime] {B : Type} [CommRing B] [Algebra (ZMod p) B]
local notation "F" => ZMod p
local notation "T" => TensorAlgebra F B

def J : B ⊗[F] B →ₗ[F] T :=
  TensorProduct.lift ((LinearMap.mul F T).compl₁₂ (ι F) (ι F))

def carry (x : B) : T :=
  ∑ i ∈ Finset.Ico 1 p, ((i.factorial : F) * ((p-i).factorial : F))⁻¹ •
    (ι F (x^i) * ι F (x^(p-i)))

def coassoc (Δ : B →ₐ[F] B ⊗[F] B) : Prop :=
  ∀ a, Algebra.TensorProduct.assoc F F F B B B
    (Algebra.TensorProduct.map Δ (AlgHom.id F B) (Δ a)) =
    Algebra.TensorProduct.map (AlgHom.id F B) Δ (Δ a)

def Spec.result : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ {B : Type} [CommRing B] [Algebra (ZMod p) B]
    (Δ : B →ₐ[ZMod p] B ⊗[ZMod p] B), coassoc p Δ →
  ∀ (u : ℕ), 0 < u → ∀ (y z : B),
    let x := y^(p^u)
    x^p = 0 →
    Δ y = y ⊗ₜ[ZMod p] 1 + 1 ⊗ₜ[ZMod p] y →
    Δ z = z ⊗ₜ[ZMod p] 1 + 1 ⊗ₜ[ZMod p] z + x ⊗ₜ[ZMod p] y →
    ∃ (σ : TensorAlgebra (ZMod p) B →ₐ[ZMod p] TensorAlgebra (ZMod p) B)
      (d : Module.End (ZMod p) (TensorAlgebra (ZMod p) B)),
      (∀ a, σ (ι (ZMod p) a) = -ι (ZMod p) a) ∧
      (∀ v, σ (σ v) = v) ∧
      (∀ a, d (ι (ZMod p) a) = ι (ZMod p) (1 : B) * ι (ZMod p) a -
        J p (Δ a) + ι (ZMod p) a * ι (ZMod p) (1 : B)) ∧
      (∀ v w, d (v*w) = d v*w + σ v*d w) ∧
      ∃ n : ℕ, 0 < n ∧ ∃ g, d g = carry p x ^ n

end IndexGeometry.TOP05.CarryTensor
