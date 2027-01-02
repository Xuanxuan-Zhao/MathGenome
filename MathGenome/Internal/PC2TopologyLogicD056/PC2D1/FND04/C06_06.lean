import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C06_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.NegativeArithmetic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ClassicalBridge

namespace PC2D1.FND04.C06_06
open Negative NegativeArithmetic

theorem comparison (Γ : Set (HA.Form [])) (C : HA.Form []) :
    HA.PA Γ C ↔ HA.HA (translate '' Γ) (translate C) :=
  NegativeArithmetic.comparison Γ C

theorem equiconsistency : (¬ HA.PA ∅ .bot) ↔ (¬ HA.HA ∅ .bot) := by
  simpa only [Set.image_empty, translate] using (comparison ∅ .bot).not

private theorem weaken {Γ : Set (HA.Form [])} {A : HA.Form []}
    (h : HA.HA ∅ A) : HA.HA Γ A := by
  apply cutSet h
  intro B hb
  exact assumptionOf (.inl (by simpa using hb))

theorem conservativity (Γ : Set (HA.Form [])) (C : HA.Form [])
    (hΓ : ∀ A ∈ Γ, HA.Negative A) (hC : HA.Negative C) :
    HA.PA Γ C ↔ HA.HA Γ C := by
  rw [comparison]
  constructor
  · intro d
    apply modus (weaken (Γ := Γ) (negativeEquiv C hC).2)
    apply cutSet d
    rintro _ (ha | ⟨A,hA,rfl⟩)
    · exact assumptionOf (.inl ha)
    · exact modus (weaken (Γ := Γ) (negativeEquiv A (hΓ A hA)).1)
        (assumptionOf (.inr hA))
  · intro d
    apply modus (weaken (Γ := translate '' Γ) (negativeEquiv C hC).1)
    apply cutSet d
    rintro A (ha | hA)
    · exact assumptionOf (.inl ha)
    · exact modus (weaken (Γ := translate '' Γ) (negativeEquiv A (hΓ A hA)).2)
        (assumptionOf (.inr ⟨A,hA,rfl⟩))

theorem paHilbert : Expected.paHilbert := ClassicalBridge.pa

theorem paxHilbert : Expected.paxHilbert := ClassicalBridge.pax

end PC2D1.FND04.C06_06
