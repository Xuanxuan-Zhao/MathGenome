import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StableModel

open CategoryTheory CategoryTheory.Limits
open scoped OnePoint
namespace IndexGeometry.TOP05.PushoutProductSpec
open ConvolutionSpec OrthogonalSpec LevelSpec StableModelSpec
universe u

def sphereCofibrant : Prop :=
  ∀ (S : Sp.{u}) (s : ∀ n, homSpace.{u} 0 n ≃ₜ S.val.level n),
    (∀ n, s n ⟨∞⟩ = (S.val.level n).point) →
    (∀ m n (j : J m n) k, S.val.act j (s m ⟨k⟩) = s n ⟨compose j k⟩) →
    ∀ (O : Sp.{u}), IsInitial O → ∀ f : O ⟶ S, cof orth f

def induced {A B C D X Y : Sp.{u}} (d : Day A B X) (e : Day C D Y)
    (f : A ⟶ C) (g : B ⟶ D) (h : X ⟶ Y) : Prop :=
  ∀ a b x y, (show Map X Y from h).level _ (d.p a b x y) =
    e.p a b ((show Map A C from f).level a x) ((show Map B D from g).level b y)

def axiomType : Prop :=
  ∀ {A B C D : Sp.{u}} (i : A ⟶ B) (j : C ⟶ D), cof orth i → cof orth j →
  ∀ {W X Y Z P : Sp.{u}} (w : Day A C W) (x : Day B C X) (y : Day A D Y) (z : Day B D Z)
    {f : W ⟶ X} {g : W ⟶ Y} {l : X ⟶ P} {r : Y ⟶ P} (k : P ⟶ Z),
    induced w x i (𝟙 C) f → induced w y (𝟙 A) j g → IsPushout f g l r →
    induced x z (𝟙 B) j (l ≫ k) → induced y z i (𝟙 D) (r ≫ k) →
    cof orth k ∧ (stable restriction i ∨ stable restriction j → stable restriction k)

end IndexGeometry.TOP05.PushoutProductSpec
