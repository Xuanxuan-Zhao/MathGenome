import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMAssembly

open CategoryTheory JointGeometry.Spectra.Specs HomotopicalAlgebra
open scoped MonoidalCategory
namespace IndexGeometry.TOP05.EMSphereAssemblySpec
open OrthogonalSpec OrthogonalComparison ConvolutionSpec TheoriesSpec LinearizeSpec
open Cohomology ExactSpec EMAssemblySpec
universe u

def spheres : Prop := ∀ (A : Type u) [AddCommGroup A] (c : Construction A)
    (P : Presentation.{u}),
  letI := P.model
  letI := P.strict
  ∀ (Q : Sp.{u}) (q : Q ⟶ (⟨HB A,c.coeff⟩ : Sp)), IsCofibrant Q → orthWeak q →
  ∀ (n : ℕ) (X : CW.{u}) (e : X.val ≃ₜ S.{u} n), e X.val.point = (S n).point →
  let F : Sp := ⟨free 0 (space X),c.freeValid _⟩
  orthWeak (show Q ⊗ F ⟶ (⟨target A (space X),c.valid _⟩ : Sp) from
    c.assembly Q q (space X) (Q ⊗ F) (P.d Q F))

end IndexGeometry.TOP05.EMSphereAssemblySpec
