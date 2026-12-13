import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u
namespace Specs.GeoVolumeTwo.ScalarExtensionCoordinates

def coordinates : Prop :=
  ∀ (k K C : Type u) [Field k] [Field K] [Field C] [Algebra k K] [FiniteDimensional k K]
    [Algebra k C] [IsAlgClosure k C] {Z T : Scheme.{u}}
    (c : T ⟶ Spec (CommRingCat.of C)) (q : Z ⟶ T) (d : Z ⟶ Spec (CommRingCat.of K)),
    IsPullback q d (c ≫ Spec.map (CommRingCat.ofHom (algebraMap k C)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) →
    ∀ (U : T.Opens), IsAffineOpen U →
    letI : Algebra C Γ(T,U) :=
      ((Scheme.ΓSpecIso (CommRingCat.of C)).inv ≫ c.appLE ⊤ U le_top).hom.toAlgebra
    letI := (q.app U).hom.toAlgebra
    ∃ E : Γ(T,U) ⊗[C] (C ⊗[k] K) ≃ₐ[Γ(T,U)] Γ(Z,q ⁻¹ᵁ U),
      ∀ (σ : K →ₐ[k] C) (j : T ⟶ Z) (e : j ≫ q = 𝟙 T),
      j ≫ d = c ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) →
      ∀ x, j.appLE (q ⁻¹ᵁ U) U (by rw [← Scheme.Hom.comp_preimage,e]; exact le_rfl) (E x) =
        AlgHom.liftEquiv C Γ(T,U) (C ⊗[k] K) Γ(T,U)
          ((Algebra.ofId C Γ(T,U)).comp (AlgHom.liftEquiv k C K C σ)) x

end Specs.GeoVolumeTwo.ScalarExtensionCoordinates
