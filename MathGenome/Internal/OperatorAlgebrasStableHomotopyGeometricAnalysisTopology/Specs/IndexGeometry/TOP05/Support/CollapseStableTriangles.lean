import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_3
noncomputable section
open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed
open JointGeometry.Spectra.Specs
open scoped OnePoint
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
namespace IndexGeometry.TOP05.CollapseStableTrianglesSpec
open OrthogonalComparison ConvolutionSpec OrthogonalSpec LevelSpec DualTestSpec DiagonalSpec
open AtiyahSpec

def result : Prop :=
  ∃ (_ : ModelCategory Sp.{0}) (_ : MonoidalCategory Sp.{0})
    (_ : SymmetricCategory Sp.{0}) (_ : MonoidalClosed Sp.{0})
    (_ : (cofibrantObjects Sp.{0}).IsMonoidal)
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n),
    (∀ n, s n ⟨∞⟩ = ((𝟙_ Sp.{0}).val.level n).point) ∧
    (∀ m n (j : J m n) k, (𝟙_ Sp.{0}).val.act j (s m ⟨k⟩) = s n ⟨compose j k⟩) ∧
    (∀ {A B C D : Sp.{0}} (i : A ⟶ C) (j : B ⟶ D),
      PushoutProductSpec.induced (d A B) (d C D) i j (i ⊗ₘ j)) ∧
    weakEquivalences Sp.{0} = orthWeak ∧ cofibrations Sp.{0} = cof orth ∧
    ∃ (_ : MonoidalCategory Ho.{0}) (_ : SymmetricCategory Ho.{0})
      (_ : (CofibrantObject.ι ⋙ orthQ.{0}).Braided) (_ : MonoidalClosed Ho.{0}),
      ∀ {n q : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
      (S : SmoothManifold n .euclidean M)
      (U : SmoothManifold q .euclidean (Euclidean q)),
      euclideanChart q ∈ U.smoothStructure.val →
      ∀ j : M → Euclidean q, IsSmoothEmbedding S U j →
      ∀ (X : AtiyahSpec.Suspension M) (D : Tubes S j),
      Continuous (coev D) → Continuous (evalMap D) → coev D ∞ = ∞ → evalMap D ∞ = ∞ →
      (∃ F G : C(OnePoint (M × Euclidean q),OnePoint (Euclidean q × M)),
        ⇑F = triangle D ∧ ⇑G = OnePoint.map Prod.swap ∧ F.HomotopicRel G {∞}) →
      (∃ F G : C(OnePoint (Euclidean q × NormalTotal S j),OnePoint (NormalTotal S j × Euclidean q)),
        ⇑F = TwistedSpec.composite D ∧ ⇑G = OnePoint.map (fun p => (p.2,-p.1)) ∧
          F.HomotopicRel G {∞}) →
      ∃ (T : AtiyahSpec.Suspension (NormalTotal S j)) (R : AtiyahSpec.Suspension (Euclidean q))
        (e : X.obj ⊗ T.obj ⟶ R.obj) (c : R.obj ⟶ T.obj ⊗ X.obj),
        geometric d D X T R e ∧ IsIso (X.obj ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ X.obj) ∧
          IsIso (c ▷ T.obj ≫ (α_ _ _ _).hom ≫ T.obj ◁ e)

end IndexGeometry.TOP05.CollapseStableTrianglesSpec
