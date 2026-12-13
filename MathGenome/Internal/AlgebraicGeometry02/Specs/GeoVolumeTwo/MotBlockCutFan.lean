import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockProductCriterion

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Calculation

def FiniteFan {C : SSet.{u+1}} {m : ℕ} (z : Vertex C) (y : Fin m → Vertex C)
    (e : Fin m → Vertex (Mapping Δ[1] C)) : Prop :=
  ∃ c : Vertex (cones (productFamily fun b => SSet.const (y b))),
    c.val.1 = z ∧ coneLegs _ c = productFamily (fun b => SSet.const (e b)) ∧ IsLimit _ c

namespace Expected
def cutFan : Prop :=
  ∀ {C : SSet.{u+1}} [C.Quasicategory] {n m : ℕ}, 2 ≤ m →
    ∀ (p : K n ⟶ C), Terminal (p.app _ (root n)) → ProductTest n p →
    ∀ (S : Fin m → Set (Fin n)), Pairwise (fun b c => Disjoint (S b) (S c)) →
    ∀ (U : Set (Fin n)), U = ⋃ b, S b →
    ∀ (D : Listing (⟨n⟩ : PointedArity.{u+2}))
      (E : Fin m → Listing (⟨n⟩ : PointedArity.{u+2}))
      (q : atoms _ ⟶ D) (i : D ⟶ atoms _)
      (r : ∀ b, atoms _ ⟶ E b) (j : ∀ b, E b ⟶ atoms _),
      i ≫ q = 𝟙 D → (∀ b, j b ≫ r b = 𝟙 (E b)) →
      (∀ t, (q ≫ i).run t = U ∩ t) →
      (∀ b t, (r b ≫ j b).run t = S b ∩ t) →
      FiniteFan (p.app _ (nerveEquiv.symm D)) (fun b => p.app _ (nerveEquiv.symm (E b)))
        (fun b => Named (SSet.yonedaEquiv.symm (nerve.edgeMk (i ≫ r b)).edge ≫ p))
end Expected
end GeoVolumeTwo.Mot.Based.Blocks.Calculation
