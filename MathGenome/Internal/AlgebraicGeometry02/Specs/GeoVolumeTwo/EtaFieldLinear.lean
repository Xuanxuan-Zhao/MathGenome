import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines

open CategoryTheory Limits AlgebraicGeometry
open SchemeFoundations.LineBundleSpecs (unit)
open scoped TensorProduct
universe u
noncomputable section

namespace Specs.GeoVolumeTwo.EtaFieldLinear
open _root_.GeoVolumeTwo

def equivalence : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} [CompactSpace X]
    (p : X ⟶ Spec (CommRingCat.of k)) [IsSeparated p] (n : ℕ),
    let q := pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    let V := (baseCohomology p ⊤ n).obj (unit X)
    let W := (baseCohomology q ⊤ n).obj (unit _)
    Nonempty ((K ⊗[k] V) ≃ₗ[K] W)

def normalized : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} [CompactSpace X]
    (p : X ⟶ Spec (CommRingCat.of k)) [IsSeparated p] (n : ℕ),
    let q := pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    let V := (baseCohomology p ⊤ n).obj (unit X)
    let W := (baseCohomology q ⊤ n).obj (unit _)
    Module.Finite k V → ∀ A : V →+ W,
      (∀ (a : k) (x : V), A (a • x) = algebraMap k K a • A x) →
      (∀ l : K →ₗ[k] k, ∃ R : W →+ V, ∀ (b : K) (x : V), R (b • A x) = l b • x) →
      ∃ d : (K ⊗[k] V) ≃ₗ[K] W, ∀ x : V, d (1 ⊗ₜ[k] x) = A x

end Specs.GeoVolumeTwo.EtaFieldLinear
