import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Seed

universe w
namespace JointFoundations.FND02
open Core

theorem measurableEmbedding : Specs.JointFoundations.FND02.measurableEmbedding_type.{w} := by
  obtain ⟨r, s, t, d, B, q, J, build⟩ := ultrapowers.{w}.2
  refine ⟨J, ?_⟩
  intro V _ E Z k U hk hu
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have ac := Z _ ((memZFC _).mpr (.inl rfl))
  have cc := measureCountable E H k k U hk hu.2
  obtain ⟨_, laws, dom, _, _, collapse⟩ := build E Z k U hu.1.1
  obtain ⟨_, _, iso, _, j, emb, defj, constants, _⟩ := collapse cc
  have moved := (measureEmbedding E H ac k k U hk hu.1.1 hu.2
    _ _ _ _ _ _ j laws dom iso emb constants).2 rfl hu.1
  exact ⟨_, j, emb, defj, moved.1⟩

theorem measurabilityEquivalences :
    Specs.JointFoundations.FND02.measurabilityEquivalences_type.{w} := by
  intro V _ E Z k hk
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have ac := Z _ ((memZFC _).mpr (.inl rfl))
  have forward (h : measurableCardinal E k) :
      ∃ (M : Set V) (j : V → M), classEmbedding E M j ∧ criticalPoint E M j k := by
    obtain ⟨U, hu⟩ := h.2
    obtain ⟨_, build⟩ := measurableEmbedding.{w}
    obtain ⟨M, j, emb, _, crit⟩ := build E Z k U hk hu
    exact ⟨M, j, emb, crit⟩
  have seed (M : Set V) (j : V → M) (emb : classEmbedding E M j)
      (crit : criticalPoint E M j k) :
      ∃ U, normalMeasure E k U ∧ ∀ A, E A U ↔ boolSubset E A k ∧ E k (j A).val := by
    obtain ⟨_, U, test, _, _, normal⟩ := criticalSeed E M j k H emb crit
    exact ⟨U, normal hk, test⟩
  have forget : (∃ U, normalMeasure E k U) → measurableCardinal E k := by
    rintro ⟨U, h⟩
    exact ⟨hk, U, h.2.1⟩
  refine ⟨measurableInaccessible E H ac k, ⟨forward, ?_⟩, ⟨?_, forget⟩, seed⟩
  · rintro ⟨M, j, emb, crit⟩
    obtain ⟨U, h, _⟩ := seed M j emb crit
    exact forget ⟨U, h⟩
  · intro h
    obtain ⟨M, j, emb, crit⟩ := forward h
    obtain ⟨U, hn, _⟩ := seed M j emb crit
    exact ⟨U, hn⟩

end JointFoundations.FND02
