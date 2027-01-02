import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_3

noncomputable section
open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed
open JointGeometry.Spectra.Specs
open scoped OnePoint
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
namespace IndexGeometry.TOP05.EuclideanSphereUnitSpec
open OrthogonalComparison ConvolutionSpec OrthogonalSpec LevelSpec DualTestSpec DiagonalSpec

def result : Prop :=
  ∀ (_ : ModelCategory Sp.{0}) (_ : MonoidalCategory Sp.{0})
    (_ : SymmetricCategory Sp.{0}) (_ : MonoidalClosed Sp.{0})
    (_ : (cofibrantObjects Sp.{0}).IsMonoidal)
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n),
    (∀ n, s n ⟨∞⟩ = ((𝟙_ Sp.{0}).val.level n).point) →
    (∀ m n (j : J m n) k, (𝟙_ Sp.{0}).val.act j (s m ⟨k⟩) = s n ⟨compose j k⟩) →
    (∀ {A B C D : Sp.{0}} (i : A ⟶ C) (j : B ⟶ D),
      PushoutProductSpec.induced (d A B) (d C D) i j (i ⊗ₘ j)) →
    weakEquivalences Sp.{0} = orthWeak → cofibrations Sp.{0} = cof orth →
    ∀ (_ : MonoidalCategory Ho.{0}) (_ : SymmetricCategory Ho.{0})
      (_ : (CofibrantObject.ι ⋙ orthQ.{0}).Braided) (_ : MonoidalClosed Ho.{0}),
      ∀ q (R : AtiyahSpec.Suspension (Euclidean q)),
        ∃ I : Ho.{0}, Nonempty (R.obj ⊗ I ≅ 𝟙_ Ho.{0})

end IndexGeometry.TOP05.EuclideanSphereUnitSpec
