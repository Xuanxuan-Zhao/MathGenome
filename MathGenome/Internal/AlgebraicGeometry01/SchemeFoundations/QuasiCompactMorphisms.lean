import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u v

namespace SchemeFoundations.QuasiCompactMorphisms

theorem quasiCompact_iff_affineOpen_preimages {X Y : Scheme.{u}} (f : X ⟶ Y) :
    QuasiCompact f ↔ ∀ V : Y.Opens, IsAffineOpen V → IsCompact (f ⁻¹ᵁ V : Set X) :=
  quasiCompact_iff_forall_isAffineOpen

set_option backward.isDefEq.respectTransparency.types false in
theorem quasiCompact_iff_affineCover_preimages {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type v} (V : ι → Y.Opens) (hAffine : ∀ i, IsAffineOpen (V i))
    (hCover : (⨆ i, V i) = ⊤) :
    QuasiCompact f ↔ ∀ i, IsCompact (f ⁻¹ᵁ V i : Set X) := by
  simp only [isCompact_iff_compactSpace]
  exact HasAffineProperty.iff_of_iSup_eq_top (P := @QuasiCompact) (f := f)
    (fun i => ⟨V i, hAffine i⟩) hCover

theorem isCompact_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    (hf : QuasiCompact f) (hV : IsCompact (V : Set Y)) :
    IsCompact (f ⁻¹ᵁ V : Set X) :=
  @Scheme.Hom.isCompact_preimage X Y f hf V hV

theorem quasiCompact_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : QuasiCompact f) (hg : QuasiCompact g) : QuasiCompact (f ≫ g) :=
  @AlgebraicGeometry.quasiCompact_comp X Y Z f g hf hg

theorem quasiCompact_baseChange {X S T P : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (p : P ⟶ X) (q : P ⟶ T) (h : IsPullback p q f g) (hf : QuasiCompact f) :
    QuasiCompact q :=
  MorphismProperty.of_isPullback (P := @QuasiCompact) h hf

end SchemeFoundations.QuasiCompactMorphisms
