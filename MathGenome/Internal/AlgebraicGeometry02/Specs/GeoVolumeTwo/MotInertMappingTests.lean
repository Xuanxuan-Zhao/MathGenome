import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategories
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.InertMappingTests
open GeoVolumeTwo.MotYonedaFree.Transport

open GeoVolumeTwo.Mot

def Expected.comparisons : Prop :=
  ∃ r : ℕ → ℕ → Relations.Arrow (Mapping (nerve PointedArity.{u+1}) Categories.{u}),
  ∃ d : ℕ → Vertex Categories.{u}, (∀ m, underlying (d m) = Δ[m]) ∧
    ∀ x : Vertex (Mapping (nerve PointedArity.{u+1}) Categories.{u}), ∀ n, ∃ a : Relations.Arrow Categories.{u},
      (∃ (s : (a.ob 0).val = value (unname x) n)
          (t : (a.ob 1).val = power (value (unname x) 1) n),
          eqToHom s.symm ≫ edgeFunctor a ≫ eqToHom t = segalMap (unname x) n) ∧
      ∀ m, Relations.Orthogonal (r n m) x ↔
        ∃ (p : mappingSpace (d m) (Categories.δ 1 a) ⟶ mappingSpace (d m) (Categories.δ 0 a))
          (h : mappingSpace (d m) (Categories.δ 1 a) ⟶ Mapping Δ[2] Categories),
          WeakEquivalence p ∧ h ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ∧
          h ≫ edgeRestriction _ 0 = SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
          h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _

end GeoVolumeTwo.Mot.InertMappingTests
