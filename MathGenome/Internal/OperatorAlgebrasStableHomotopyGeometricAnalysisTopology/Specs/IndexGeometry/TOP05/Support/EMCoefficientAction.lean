import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Linearize

open CategoryTheory HomologicalComplex
open scoped TensorProduct
namespace IndexGeometry.TOP05.EMCoefficientActionSpec
open OrdinarySpec LinearizeSpec
universe u

def realize : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (n : ℕ) (g : H A n ≃+ H A n),
    ∃ (b : A ≃+ A) (c : cov.{u,u} A ≅ cov.{u,u} A),
      (∀ (K : Ch.{u}) (i : ℤ) (x : K.X i) (v : A),
        (c.hom.app K).f i (x ⊗ₜ[ℤ] v) = x ⊗ₜ[ℤ] b v) ∧
      ∀ z : H A n, homologyMap (c.hom.app (red (S.{u} n))) (n : ℤ) z = g z

end IndexGeometry.TOP05.EMCoefficientActionSpec
