import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingPointwise

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based
open Motivic SSet.HomotopyCategory

def Expected.rawCalculation : Prop :=
  ∀ {k : Type u} [Field k] (_M : Model k) (t : Vertex (P k)), Terminal t →
    let A := Under t
    (∀ f : (∂Δ[1] : SSet.{u+1}) ⟶ A, (∃ c, IsLimit f c) ∧
      ∀ c, IsLimit f c ↔ ∃ d, MappingPointwise.imageCone (forget t) f c d ∧ IsLimit _ d) →
    ∀ p : P k ⊗ P k ⟶ P k, Adj (lift (𝟙 _) (𝟙 _)) p → Separate p →
    ∀ G : P k ⟶ A, Adj G (forget t) →
    ∀ (raw : A ⊗ A ⟶ A) (z : Vertex A), Initial z → Terminal z →
    let C := Mapping (A ⊗ A) A
    let x := Named (fst A A)
    let y := Named (snd A A)
    let Z : Vertex C := Named (SSet.const z)
    ∀ (w v : Vertex C) (i : mk x ⟶ mk w) (j : mk y ⟶ mk w)
      (r : mk v ⟶ mk x) (q : mk v ⟶ mk y),
    (∀ (B : Vertex C) (a : mk x ⟶ mk B) (d : mk y ⟶ mk B),
      ∃! h : mk w ⟶ mk B, i ≫ h = a ∧ j ≫ h = d) →
    (∀ (B : Vertex C) (a : mk B ⟶ mk x) (d : mk B ⟶ mk y),
      ∃! h : mk B ⟶ mk v, h ≫ r = a ∧ h ≫ q = d) →
    ∀ (a : SSet.Edge w v) (b : SSet.Edge w Z)
      (f : Span ⟶ C) (c : Vertex (cocones f)),
    i ≫ homMk a ≫ r = 𝟙 _ → j ≫ homMk a ≫ q = 𝟙 _ →
    (∃ (l : mk Z ⟶ mk x) (m : mk Z ⟶ mk y),
      i ≫ homMk a ≫ q = i ≫ homMk b ≫ m ∧ j ≫ homMk a ≫ r = j ≫ homMk b ≫ l) →
    SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = a.edge →
    SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = b.edge →
    IsColimit f c → Nonempty (mk (apex f c) ≅ mk (Named raw)) →
    Separate raw ∧ NaturallyEquivalent ((G ⊗ₘ G) ≫ raw) (p ≫ G)

end GeoVolumeTwo.Mot.Based
