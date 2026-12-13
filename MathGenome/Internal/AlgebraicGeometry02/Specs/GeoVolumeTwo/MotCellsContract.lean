import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.Mot.CellsContract.Expected

local notation "Arr" => Mapping Δ[1]

def contracted : Prop :=
  ∀ {K C : SSet.{u}} [C.Quasicategory] (o : Vertex K) (H : K ⊗ Δ[1] ⟶ K),
  SSet.ι₀ ≫ H = SSet.const o → SSet.ι₁ ≫ H = 𝟙 K →
  lift (SSet.const o) (𝟙 Δ[1]) ≫ H = SSet.const o →
  ∀ (f : K ⟶ C) (z : Vertex C),
  (∀ j : Vertex K,
    let a := Named (lift (SSet.const j) (𝟙 Δ[1]) ≫ H ≫ f)
    let c := Named (SSet.const (X := Δ[1]) z)
    let p := evalAt C 1 0
    ∀ ⦃T : SSet.{u}⦄ (L : T.Subcomplex) (r : (L : SSet) ⟶ Arr (Arr C)) (s : T ⟶ Arr C),
    r ≫ evalAt (Arr C) 1 0 = SSet.const a → r ≫ evalAt (Arr C) 1 1 = SSet.const c →
    s ≫ evalAt C 1 0 = SSet.const (p.app _ a) → s ≫ evalAt C 1 1 = SSet.const (p.app _ c) →
    r ≫ (ihom Δ[1]).map p = L.ι ≫ s →
    ∃ e : T ⟶ Arr (Arr C), e ≫ evalAt (Arr C) 1 0 = SSet.const a ∧
      e ≫ evalAt (Arr C) 1 1 = SSet.const c ∧ L.ι ≫ e = r ∧ e ≫ (ihom Δ[1]).map p = s) →
  ∀ ⦃U T : SSet.{u}⦄ (i : U ⟶ T) [Mono i] (w : U ⊗ K ⟶ Arr C) (d : T ⟶ Arr C),
  (w ≫ evalAt C 1 0 = snd _ _ ≫ f ∧ w ≫ evalAt C 1 1 = SSet.const z) →
  d ≫ evalAt C 1 0 = SSet.const (f.app _ o) → d ≫ evalAt C 1 1 = SSet.const z →
  lift (𝟙 U) (SSet.const o) ≫ w = i ≫ d →
  ∃ v : T ⊗ K ⟶ Arr C,
    (v ≫ evalAt C 1 0 = snd _ _ ≫ f ∧ v ≫ evalAt C 1 1 = SSet.const z) ∧
    (i ▷ K) ≫ v = w ∧ lift (𝟙 T) (SSet.const o) ≫ v = d

end GeoVolumeTwo.Mot.CellsContract.Expected
