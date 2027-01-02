import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ModuleStability
noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MonObj
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.ModuleCofiberTrianglesSpec
open ModuleStabilitySpec
open TelescopeSpec TriangleSpec ConvolutionSpec OrthogonalComparison LevelSpec
universe u v w
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open scoped OnePoint
def Expected.cofibers : Prop :=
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
    ∀ (A : Sp.{u}) [MonObj A] [IsCommMonObj A] [ModelCategory (CategoryTheory.Mod Sp A)],
    (∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom) →
    (∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom) →
    ∀ [MonoidalCategory (CategoryTheory.Mod Sp A)] [SymmetricCategory (CategoryTheory.Mod Sp A)]
      [(cofibrantObjects (CategoryTheory.Mod Sp A)).IsMonoidal],
    Nonempty (Relative A) →
    ∀ [MonoidalCategory (W A).Localization] [SymmetricCategory (W A).Localization]
      [(CofibrantObject.ι ⋙ (W A).Q).Braided]
      (F : H.{u} ⥤ (W A).Localization) (V : (W A).Localization ⥤ H.{u})
      (adj : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ underlying),
    ∀ [Preadditive H.{u}] [Preadditive (W A).Localization] [V.Additive]
      (s : ConvenientSpectrum.{u}), s.obj = sphereSpectrum →
    ∀ [MonoidalCategory H.{u}] [SymmetricCategory H.{u}]
      [(CofibrantObject.ι ⋙ underlying.{u}).Braided] [F.Braided]
      (_ : R A ≅ 𝟙_ (W A).Localization),
    let B := tensorLeft (sphere s 1)
    let S := tensorLeft (F.obj (sphere s 1))
    B.IsEquivalence → S.IsEquivalence →
    Nonempty (suspensionFunctor ⋙ L ≅ L ⋙ B) → Nonempty (S ⋙ V ≅ V ⋙ B) →
    S.Additive →
    ∃ (σ : suspensionFunctor ⋙ L ≅ L ⋙ B) (c : S ⋙ V ≅ V ⋙ B),
    ∀ {X Y Z : CategoryTheory.Mod Sp A} (f : X ⟶ Y) (g : Y ⟶ Z),
      SmashSpec.cofiber f g →
      ∃ d, triangle S ((W A).Q.map f) ((W A).Q.map g) d ∧
        coneTriangle B σ (V.map ((W A).Q.map f)) (V.map ((W A).Q.map g))
          (V.map d ≫ c.hom.app _)
end IndexGeometry.TOP05.ModuleCofiberTrianglesSpec
