import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_02

namespace PC2D1.FND06.C04_01
open PC2D1.FND05.SequenceTrees
universe u v

namespace Realization
abbrev BorelHomomorphism := @PC2D1.FND06.C04_01.BorelHomomorphism.{u,v}
abbrev BorelReduction := @PC2D1.FND06.C04_01.BorelReduction.{u,v}
abbrev BorelReducible := @PC2D1.FND06.C04_01.BorelReducible.{u,v}
abbrev BorelEmbedding := @PC2D1.FND06.C04_01.BorelEmbedding.{u,v}
abbrev BorelIsomorphism := @PC2D1.FND06.C04_01.BorelIsomorphism.{u,v}
abbrev Smooth := @PC2D1.FND06.C04_01.Smooth.{u}
abbrev HasSeparatingFamily := @PC2D1.FND06.C04_01.HasSeparatingFamily.{u}
end Realization


theorem smooth_of_invariant {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (E : Setoid X) (f : X → Y) (hf : Measurable f)
    (h : ∀ x y, E.r x y ↔ f x = f y) : Smooth E := by
  obtain ⟨g, hg, _⟩ := C01_02.cantor_embedding Y
  exact ⟨Cantor, inferInstance, inferInstance, g ∘ f, hg.measurable.comp hf,
    fun x y => (h x y).trans hg.injective.eq_iff.symm⟩

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

theorem cantor_invariant (E : Setoid X) (h : HasSeparatingFamily E) :
    ∃ f : X → Cantor, Measurable f ∧ ∀ x y, E.r x y ↔ f x = f y := by
  classical
  obtain ⟨A, hA, hsep⟩ := h
  refine ⟨fun x n => decide (x ∈ A n), measurable_pi_iff.mpr ?_, ?_⟩
  · intro n
    apply measurable_to_bool
    simpa [Set.preimage] using hA n
  · intro x y
    rw [hsep, funext_iff]
    simp

theorem smooth_iff (E : Setoid X) : Smooth E ↔ HasSeparatingFamily E := by
  constructor
  · rintro ⟨Y, m, s, f, hf, h⟩
    obtain ⟨g, hg, _⟩ := C01_02.cantor_embedding Y
    refine ⟨fun n => {x | g (f x) n = true}, fun n => ?_, fun x y => ?_⟩
    · exact ((measurable_pi_apply n).comp (hg.measurable.comp hf))
        (measurableSet_singleton true)
    · rw [h, ← hg.injective.eq_iff, funext_iff]
      apply forall_congr'
      intro n
      change g (f x) n = g (f y) n ↔ (g (f x) n = true ↔ g (f y) n = true)
      cases g (f x) n <;> cases g (f y) n <;> decide
  · intro h
    obtain ⟨f, hf, he⟩ := cantor_invariant E h
    exact ⟨Cantor, inferInstance, inferInstance, f, hf, he⟩

end PC2D1.FND06.C04_01
