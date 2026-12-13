import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDay
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtension
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverse

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversionTensor
open Mot Mot.Extension

abbrev R {C : SSet.{u}} (m : C ⊗ C ⟶ C) (x : Vertex C) :=
  lift (𝟙 C) (SSet.const x) ≫ m

namespace Expected

def tensor : Prop :=
  ∀ (F : SM.{u}) (m : base F ⊗ base F ⟶ base F), Day.Tensor F m →
    Extension.Tensor F m (𝟙 _) ∧
    ∀ x : Vertex (base F), NaturallyEquivalent (R m x) (lift (SSet.const x) (𝟙 _) ≫ m)

def preserves : Prop :=
  ∀ (F G : SM.{u}) (a : Vertex (strong F G)) (f : base F ⟶ base G), Underlying a f →
    ∀ x, Inverse.Invertible F.val x → Inverse.Invertible G.val (f.app _ x)

def comparison : Prop :=
  ∀ (F G : SM.{u}) (a : Vertex (strong F G)) (f : base F ⟶ base G), Underlying a f →
    ∀ (m : base F ⊗ base F ⟶ base F) (n : base G ⊗ base G ⟶ base G),
    Day.Tensor F m → Day.Tensor G n →
    ∀ x, NaturallyEquivalent (f ≫ R n (f.app _ x)) (R m x ≫ f)

def closure : Prop :=
  ∀ (F G : SM.{u}) (a : Vertex (strong F G)) (f : base F ⟶ base G), Underlying a f →
    ∀ n, Day.Tensor G n → ∀ b c : Vertex (base F), ∃ d : Vertex (base F),
    NaturallyEquivalent (R n (f.app _ d)) (R n (f.app _ b) ≫ R n (f.app _ c))

end Expected
end GeoVolumeTwo.MotInversionTensor
