import Mathlib.AlgebraicGeometry.Morphisms.Flat

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace SchemeFoundations.SchemeFlatness

/-- A morphism is flat exactly when its maps on compatible affine opens are flat. -/
theorem flat_iff_affine_maps {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Flat f ↔ ∀ (U : Y.affineOpens) (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U.1),
      RingHom.Flat (f.appLE U.1 V.1 e).hom :=
  HasRingHomProperty.iff_appLE (P := @Flat)

/-- One compatible affine pair for each member of a source cover suffices. -/
theorem flat_iff_affine_cover {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type v}
    (U : ι → Y.affineOpens) (V : ι → X.affineOpens) (e : ∀ i, (V i).1 ≤ f ⁻¹ᵁ (U i).1)
    (hcover : ∀ x : X, ∃ i, x ∈ (V i).1) :
    Flat f ↔ ∀ i, RingHom.Flat (f.appLE (U i).1 (V i).1 (e i)).hom := by
  refine ⟨fun hf i ↦ (flat_iff_affine_maps f).mp hf (U i) (V i) (e i), ?_⟩
  intro hflat
  apply (HasRingHomProperty.iff_exists_appLE (P := @Flat) (f := f)
    (RingHom.Flat.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Flat.holdsForLocalizationAway).1).mpr
  intro x
  obtain ⟨i, hi⟩ := hcover x
  exact ⟨U i, V i, hi, e i, hflat i⟩

/-- A morphism is flat exactly when all of its stalk maps are flat. -/
theorem flat_iff_stalk_maps {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Flat f ↔ ∀ x : X, RingHom.Flat (f.stalkMap x).hom :=
  Flat.iff_flat_stalkMap f

/-- Flat scheme morphisms are closed under composition. -/
theorem flat_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Flat f) (hg : Flat g) : Flat (f ≫ g) :=
  MorphismProperty.comp_mem (@Flat) f g hf hg

/-- The pullback of a flat scheme morphism along any morphism is flat. -/
theorem flat_base_change {X T S W : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p : W ⟶ X} {q : W ⟶ T} (h : IsPullback p q f g) (hf : Flat f) : Flat q :=
  MorphismProperty.of_isPullback (P := @Flat) h hf

end SchemeFoundations.SchemeFlatness
