import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces

namespace PC2D1.FND06.C01_05.Expected
universe u v

def image_isomorphism : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] {f : X → Y} {s : Set X},
    Measurable f → MeasurableSet s → Set.InjOn f s →
      MeasurableSet (f '' s) ∧ ∃ e : s ≃ᵐ (f '' s), ∀ x : s, (e x).val = f x.val

def borel_cantor_bernstein : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] {f : X → Y} {g : Y → X},
    Measurable f → Function.Injective f → Measurable g → Function.Injective g →
      Nonempty (X ≃ᵐ Y)

end PC2D1.FND06.C01_05.Expected
