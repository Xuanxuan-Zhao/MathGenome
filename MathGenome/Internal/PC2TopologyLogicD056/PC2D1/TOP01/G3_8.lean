import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G3_8
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G3_7

namespace PC2D1.TOP01.G3_8
universe u v

theorem convexTargets :
  ∀ {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    [T2Space L] [ContinuousAdd L] [ContinuousSMul ℝ L] [LocallyConvexSpace ℝ L]
    (Q : Set L), Q.Nonempty → Convex ℝ Q →
    ∀ {X : Type u} [MetricSpace X] (A : Set X), IsClosed A →
      ∀ f : A → Q, Continuous f →
        ∃ F : X → Q, Continuous F ∧ ∀ a : A, F a.val = f a := by
  intro L _ _ _ _ _ _ _ Q hQ hconv X _ A hclosed f hf
  by_cases hA : A.Nonempty
  · let g : C(↥A, L) := ⟨fun a => (f a).val, continuous_subtype_val.comp hf⟩
    obtain ⟨φ, sample, _, hext⟩ := G3_7.dugundjiExtension A hA hclosed
    obtain ⟨hc, hagree, hrange⟩ := hext g
    have hg : Set.range g ⊆ Q := by
      rintro _ ⟨a, rfl⟩
      exact (f a).property
    have hmem : ∀ x, SampleAverage.average φ sample g x ∈ Q :=
      fun x => convexHull_min hg hconv (hrange ⟨x, rfl⟩)
    exact ⟨_, hc.subtype_mk hmem, fun a => Subtype.ext (hagree a)⟩
  · obtain ⟨q, hq⟩ := hQ
    exact ⟨fun _ => ⟨q, hq⟩, continuous_const, fun a => (hA ⟨a.val, a.property⟩).elim⟩

end PC2D1.TOP01.G3_8
