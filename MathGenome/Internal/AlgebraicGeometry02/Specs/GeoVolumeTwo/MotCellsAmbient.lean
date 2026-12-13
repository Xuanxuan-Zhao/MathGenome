import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
open scoped Simplicial
universe u v
namespace GeoVolumeTwo.Mot.Ambient

def contraction {K : SSet.{u}} (r : Vertex K) (D : K ⊗ Δ[1] ⟶ K) : Prop :=
  SSet.ι₀ ≫ D = SSet.const r ∧ SSet.ι₁ ≫ D = 𝟙 K ∧
  lift (SSet.const r) (𝟙 Δ[1]) ≫ D = SSet.const r

def expected : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (x : Vertex C)
    (W : C _⦋1⦌ → Prop) (R : ∀ {y z : Vertex C}, Edge y z → Prop),
    (∀ y : Vertex C, W (Edge.id y).edge) →
    (∀ {y z t : Vertex C} {e : Edge y z} {f : Edge z t} {g : Edge y t},
      Edge.CompStruct e f g → W e.edge → W f.edge → W g.edge) →
    (∀ y : Vertex C, ∃ (z : Vertex C) (e : Edge y z), R e ∧ W e.edge) →
    (∀ (K : SSet.{u}), Small.{v} K.N → ∀ (r : Vertex K) (D : K ⊗ Δ[1] ⟶ K),
      contraction r D → ∀ f : K ⟶ C,
      (∀ j : Vertex K, W (yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ D ≫ f))) →
      ∃ (a : K ⟶ Mapping Δ[1] C) (y : Vertex C),
        a ≫ evalAt C 1 0 = f ∧ a ≫ evalAt C 1 1 = SSet.const y ∧
        W (yonedaEquiv ((ρ_ Δ[1]).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) (a.app _ r))))) →
    ∃ (J : SSet.{u}), J.Quasicategory ∧ ∃ (p : J ⟶ C) (o : Vertex J) (H : J ⊗ Δ[1] ⟶ J),
      p.app _ o = x ∧ contraction o H ∧
      (∀ j : Vertex J, W (yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ H ≫ p))) ∧
      (∀ j : Vertex J, ∃ (k : Vertex J) (e : Edge j k), R (e.map p)) ∧
      (∀ A : J.Subcomplex, (∀ m, Small.{v} ((A : SSet).obj m)) →
        ∃ (a : (A : SSet) ⟶ Mapping Δ[1] J) (t : Vertex J),
          a ≫ evalAt J 1 0 = A.ι ∧ a ≫ evalAt J 1 1 = SSet.const t)
end GeoVolumeTwo.Mot.Ambient
