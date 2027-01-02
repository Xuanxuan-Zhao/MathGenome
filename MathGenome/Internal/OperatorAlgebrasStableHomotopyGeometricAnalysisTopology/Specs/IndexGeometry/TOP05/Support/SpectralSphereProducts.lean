import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ModuleStability
noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MonObj
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.SpectralSphereProductsSpec
open ModuleStabilitySpec
open TelescopeSpec TriangleSpec ConvolutionSpec OrthogonalComparison LevelSpec
universe u v w
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

structure Products [Preadditive H.{u}] [MonoidalCategory H.{u}] [SymmetricCategory H.{u}]
    (s : ConvenientSpectrum.{u}) where
  unit : sphere s 0 ≅ 𝟙_ H
  prod : ∀ i j : ℤ, sphere s (i+j) ≅ sphere s i ⊗ sphere s j
  sign : ∀ i j, (prod i j).hom ≫ (β_ (sphere s i) (sphere s j)).hom =
    (if Even (i*j) then (1 : ℤ) else -1) •
      (eqToHom (congrArg (sphere s) (add_comm i j)) ≫ (prod j i).hom)
  associative : ∀ i j k, (prod (i+j) k).hom ≫ (prod i j).hom ▷ sphere s k ≫ (α_ _ _ _).hom =
    eqToHom (congrArg (sphere s) (add_assoc i j k)) ≫ (prod i (j+k)).hom ≫ sphere s i ◁ (prod j k).hom

  baseObj : ∀ n E, (tensorLeft (sphere s n)).obj (L.obj E) ≅ L.obj (convenientShift n E)
  suspend : suspensionFunctor ⋙ L ≅ L ⋙ tensorLeft (sphere s 1)
  cones : ∀ n {X Y Z : H} (f : X ⟶ Y) (g : Y ⟶ Z), conePair f g →
    conePair ((tensorLeft (sphere s n)).map f) ((tensorLeft (sphere s n)).map g)

open scoped OnePoint
def Expected.products : Prop :=
  ∀ [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [MonoidalClosed Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]
    (d : ∀ X Y : Sp.{u}, Day X Y (X ⊗ Y))
    (s₀ : ∀ n, OrthogonalSpec.homSpace.{u} 0 n ≃ₜ (𝟙_ Sp.{u}).val.level n),
    (∀ n, s₀ n ⟨∞⟩ = ((𝟙_ Sp.{u}).val.level n).point) →
    (∀ m n (j : OrthogonalSpec.J m n) k, (𝟙_ Sp.{u}).val.act j (s₀ m ⟨k⟩) =
      s₀ n ⟨OrthogonalSpec.compose j k⟩) →
    (∀ {X Y Z T : Sp.{u}} (f : X ⟶ Y) (g : Z ⟶ T),
      PushoutProductSpec.induced (d X Z) (d Y T) f g (f ⊗ₘ g)) →
    weakEquivalences Sp.{u} = orthWeak → cofibrations Sp.{u} = cof orth →
    ∃ (_ : Preadditive H.{u}) (_ : MonoidalCategory H.{u}) (_ : SymmetricCategory H.{u})
      (_ : (CofibrantObject.ι ⋙ underlying.{u}).Braided) (s : ConvenientSpectrum.{u}),
      s.obj = sphereSpectrum ∧ Nonempty (Products s)
end IndexGeometry.TOP05.SpectralSphereProductsSpec
