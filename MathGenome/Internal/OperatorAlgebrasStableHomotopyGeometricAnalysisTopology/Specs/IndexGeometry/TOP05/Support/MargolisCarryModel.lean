import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisQuotient
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section
namespace IndexGeometry.TOP05.MargolisCarryModelSpec
open MargolisLineSpec
open scoped TensorProduct

variable {K B : Type} [CommRing K] [CommRing B] [Algebra K B]

def coassoc (d : B →ₐ[K] B ⊗[K] B) : Prop :=
  ∀ a, Algebra.TensorProduct.assoc K K K B B B
    (Algebra.TensorProduct.map d (AlgHom.id K B) (d a)) =
      Algebra.TensorProduct.map (AlgHom.id K B) d (d a)

def pairing (f g : B →ₗ[K] K) : B ⊗[K] B →ₗ[K] K :=
  TensorProduct.lift (f.smulRight g)

def result : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A : Steenrod p} {C : Set (Op p)} {x : Op p} {u k : ℕ},
    p ≠ 2 → FiniteHopf A C → MargolisQuotientSpec.choice A C x p →
    0 < u → u ≤ k → x.2.val = (List.replicate (p^k) u,[]) →
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (ZMod p) B)
      (d : B →ₐ[ZMod p] B ⊗[ZMod p] B) (y z : B)
      (E : B →ₗ[ZMod p] Alg p →ₗ[ZMod p] ZMod p),
      let X := y^(p^u)
      coassoc d ∧ X^p = 0 ∧
      d y = y ⊗ₜ[ZMod p] 1 + 1 ⊗ₜ[ZMod p] y ∧
      d z = z ⊗ₜ[ZMod p] 1 + 1 ⊗ₜ[ZMod p] z + X ⊗ₜ[ZMod p] y ∧
      (∀ i ∈ C, E 1 (basis p i) = basis p i (oneOp p)) ∧
      (∀ a, ∀ i ∈ C, ∀ j ∈ C, E a (A.mul (basis p i) (basis p j)) =
        pairing (E.flip (basis p i)) (E.flip (basis p j)) (d a)) ∧
      ∀ i : ℕ, 1 ≤ i → i < p → ∃ b : Op p, b.2.val = (List.replicate (p^k*i) u,[]) ∧
        ∀ j ∈ C, E (X^i) (basis p j) = basis p j b
end IndexGeometry.TOP05.MargolisCarryModelSpec
