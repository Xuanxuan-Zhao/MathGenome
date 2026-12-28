import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.FractionOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C05_04

namespace JointFoundations.FND07.C05_04
open FractionOrder PositiveFractions
universe u v w

theorem ordered_fraction_field (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R]
    [IsOrderedAddMonoid R] (prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b)
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] :
    (∃! o : LinearOrder K, Extends R K o) ∧
    ∀ o : LinearOrder K, Extends R K o → ∀ a b c d : R, 0 < b → 0 < d →
      (o.le (algebraMap R K a / algebraMap R K b) (algebraMap R K c / algebraMap R K d) ↔
        a * d ≤ c * b) := by
  refine ⟨unique_order R prod K, ?_⟩
  intro o ho a b c d hb hd
  exact comparison R K o ho (a, ⟨b, hb⟩) (c, ⟨d, hd⟩)

theorem unique_extension (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R]
    [IsOrderedAddMonoid R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (o : LinearOrder K) (ho : Extends R K o)
    (L : Type w) [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (f : R →+* L) (hf : ∀ a b, f a ≤ f b ↔ a ≤ b) :
    ∃! g : K →+* L, (∀ a, g (algebraMap R K a) = f a) ∧
      Function.Injective g ∧ ∀ x y, g x ≤ g y ↔ o.le x y := by
  have hi : Function.Injective f := by
    intro a b h
    exact le_antisymm ((hf a b).mp h.le) ((hf b a).mp h.ge)
  let g : K →+* L := IsFractionRing.lift hi
  have hg (a : R) : g (algebraMap R K a) = f a := IsFractionRing.lift_algebraMap hi a
  refine ⟨g, ⟨hg, g.injective, ?_⟩, fun h hh => (IsFractionRing.lift_unique hi hh.1).symm⟩
  intro x y
  obtain ⟨p, rfl⟩ := positive_rep R K x
  obtain ⟨q, rfl⟩ := positive_rep R K y
  rw [comparison R K o ho p q]
  simp only [evalPair, map_div₀, hg]
  let : Algebra R L := f.toAlgebra
  exact comparison R L inferInstance ⟨inferInstance, hf⟩ p q

end JointFoundations.FND07.C05_04
