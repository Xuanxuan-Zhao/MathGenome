import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Analysis.Complex.Basic

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace GeoVolumeTwo.EtaleAmbientChart

abbrev Variety := SchemeOverRing ℂ
abbrev base := Spec (CommRingCat.of ℂ)
abbrev space (d : ℕ) : Variety := Over.mk (AffineSpace (Fin d) base ↘ base)
abbrev good (X : Variety) : Prop :=
  LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧ IsSeparated X.hom

end GeoVolumeTwo.EtaleAmbientChart

namespace Specs.GeoVolumeTwo.EtaleAmbientChart
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.EtaleAmbientChart

def existsChart : Prop :=
  ∀ {X Y : Variety} (f : X ⟶ Y), good X → good Y → Etale f.left →
    ∀ x : FieldPoint X ℂ,
    ∃ (U V : Variety) (j : U ⟶ X) (k : V ⟶ Y) (u : FieldPoint U ℂ)
      (g : U ⟶ V) (d : ℕ) (W : Variety) (i : V ⟶ space d)
      (l : W ⟶ space d) (H : space d ⟶ space d) (a : U ⟶ W),
      good U ∧ good V ∧ good W ∧ IsOpenImmersion j.left ∧ IsOpenImmersion k.left ∧
      u ≫ j = x ∧ j ≫ f = g ≫ k ∧ IsClosedImmersion i.left ∧ IsOpenImmersion l.left ∧
      Etale (l.left ≫ H.left) ∧ IsPullback a.left g.left (l.left ≫ H.left) i.left

end Specs.GeoVolumeTwo.EtaleAmbientChart
