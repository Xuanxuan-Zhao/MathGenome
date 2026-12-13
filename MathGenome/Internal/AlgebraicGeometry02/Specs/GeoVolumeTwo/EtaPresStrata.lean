import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBasis
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZMT

open AlgebraicGeometry CategoryTheory GeoVolumeTwo.Etale
universe u

namespace Specs.GeoVolumeTwo.EtaPresStrata

def strata : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] [X.IsSeparated]
    {m : ℕ} (U : Fin m → X.Etale), (∀ a, IsAffine (U a).left) → (∀ a, qcqs X (U a)) →
    ∃ (n : ℕ) (T : Fin n → Scheme.{u}) (i : ∀ j, T j ⟶ X),
      (∀ j, IsImmersion (i j)) ∧
      Pairwise (fun j k => Disjoint (Set.range (i j)) (Set.range (i k))) ∧
      (⋃ j, Set.range (i j)) = Set.univ ∧
      ∀ j a, IsFinite ((change (i j)).obj (U a)).hom

end Specs.GeoVolumeTwo.EtaPresStrata
