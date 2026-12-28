import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Pointwise
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C01_03
import Mathlib.CategoryTheory.Adjunction.Limits

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08

universe i w a b u v

theorem fullyFaithfulReflectsLimitsAndColimits :
    Specs.JointFoundations.FND08.fullyFaithfulReflectsLimitsAndColimits.{i,w,a,b,u,v} := by
  intro J _ C _ D _ F full faithful K
  exact ⟨inferInstanceAs (ReflectsLimit K F), inferInstanceAs (ReflectsColimit K F)⟩

theorem equivalenceTransport :
    Specs.JointFoundations.FND08.equivalenceTransport.{i,w,a,b,u,v} := by
  intro J _ C _ D _ F h K
  obtain ⟨full, faithful, ess⟩ := (hasQuasiInverse_iff F).mp h
  have : F.IsEquivalence := ⟨faithful, full, ess⟩
  have r := fullyFaithfulReflectsLimitsAndColimits F full faithful K
  refine ⟨inferInstanceAs (PreservesLimit K F), inferInstanceAs (PreservesColimit K F),
    ⟨r.1, ?_⟩, ⟨r.2, ?_⟩, ?_, ?_⟩
  · intro t ht
    exact ⟨liftLimit ht, ⟨liftedLimitMapsToOriginal ht⟩⟩
  · intro t ht
    exact ⟨liftColimit ht, ⟨liftedColimitMapsToOriginal ht⟩⟩
  · intro t ht s e
    exact ⟨isLimitOfReflects F (ht.ofIsoLimit e.symm)⟩
  · intro t ht s e
    exact ⟨isColimitOfReflects F (ht.ofIsoColimit e.symm)⟩

theorem functorCategoryTransport :
    Specs.JointFoundations.FND08.functorCategoryTransport.{i,w,a,b,u,v} := by
  refine ⟨pointwiseLimits, pointwiseColimits, ?_⟩
  intro J _ A _ C _ D
  constructor
  · intro h
    obtain ⟨unique, limiting, _⟩ := pointwiseLimits D
      (fun x => limit.cone (D ⋙ (evaluation A C).obj x)) (fun _ => limit.isLimit _)
    obtain ⟨s, hs⟩ := unique.exists
    exact ⟨⟨⟨s, (limiting s hs).some⟩⟩⟩
  · intro h
    obtain ⟨unique, limiting, _⟩ := pointwiseColimits D
      (fun x => colimit.cocone (D ⋙ (evaluation A C).obj x)) (fun _ => colimit.isColimit _)
    obtain ⟨s, hs⟩ := unique.exists
    exact ⟨⟨⟨s, (limiting s hs).some⟩⟩⟩

end JointFoundations.FND08
