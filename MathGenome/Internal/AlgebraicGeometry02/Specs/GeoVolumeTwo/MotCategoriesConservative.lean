import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces

open CategoryTheory
open scoped Simplicial
universe u

namespace GeoVolumeTwo.Mot.CategoriesConservative.Expected

def conservative : Prop :=
  ∀ (K : ∀ C : SSet.{u}, C.Subcomplex),
    (∀ (C : SSet.{u}) n (σ : C.obj n), σ ∈ (K C).obj n ↔
      ∀ a : ⦋1⦌ ⟶ n.unop,
        IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.map a.op σ)))) →
    ∀ (X Y : SSet.{u}), X.Quasicategory → Y.Quasicategory → ∀ f : X ⟶ Y,
      (∀ m : ℕ, ∃ p : (K (Mapping Δ[m] X)).toSSet ⟶ (K (Mapping Δ[m] Y)).toSSet,
        WeakEquivalence p ∧
        p ≫ (K (Mapping Δ[m] Y)).ι = (K (Mapping Δ[m] X)).ι ≫ (ihom Δ[m]).map f) →
      CategoricalEquivalence f

end GeoVolumeTwo.Mot.CategoriesConservative.Expected
