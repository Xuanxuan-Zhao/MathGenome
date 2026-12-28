import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C02_02

namespace JointFoundations.FND01.C02_03

universe u v
variable {X : Type u} {Y : Type v}

theorem imageEquiv_mk (f : X → Y) (x : X) :
    (Setoid.quotientKerEquivRange f (Quotient.mk (Setoid.ker f) x)).val = f x :=
  rfl

theorem unique_imageEquiv (f : X → Y) :
    ∃! b : Quotient (Setoid.ker f) ≃ Set.range f,
      ∀ x : X, (b (Quotient.mk (Setoid.ker f) x)).val = f x := by
  refine ⟨Setoid.quotientKerEquivRange f, imageEquiv_mk f, ?_⟩
  intro b hb
  apply Equiv.ext
  intro z
  obtain ⟨x, rfl⟩ := C02_02.projection_surjective (Setoid.ker f) z
  exact Subtype.ext ((hb x).trans (imageEquiv_mk f x).symm)

theorem image_factorization (f : X → Y) :
    (Subtype.val : Set.range f → Y) ∘ Setoid.quotientKerEquivRange f ∘
      Quotient.mk (Setoid.ker f) = f :=
  funext (imageEquiv_mk f)

end JointFoundations.FND01.C02_03
