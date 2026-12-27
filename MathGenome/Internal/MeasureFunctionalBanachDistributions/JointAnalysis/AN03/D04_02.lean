import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_01
import Mathlib.MeasureTheory.Constructions.Polish.Basic

universe u

namespace JointAnalysis.AN03.D04_02

theorem continuous_surjection (X : Type u) [TopologicalSpace X] [PolishSpace X] [Nonempty X] :
    ∃ f : (ℕ → ℕ) → X, Continuous f ∧ Function.Surjective f :=
  PolishSpace.exists_nat_nat_continuous_surjective X

variable {X : Type u} [TopologicalSpace X] [PolishSpace X]

theorem analyticSet_iff_range {A : Set X} (hA : A.Nonempty) :
    D04_01.analyticSet A ↔ ∃ f : (ℕ → ℕ) → X, Continuous f ∧ Set.range f = A := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨_, p, hp, _⟩ := hA
    let : Nonempty F := ⟨⟨p, hp⟩⟩
    let : PolishSpace F := hF.polishSpace
    obtain ⟨g, hg, hsurj⟩ := continuous_surjection F
    refine ⟨(Prod.fst ∘ Subtype.val) ∘ g,
      (continuous_fst.comp continuous_subtype_val).comp hg, ?_⟩
    rw [hsurj.range_comp, Set.image_eq_range]
    rfl
  · rintro ⟨f, hf, rfl⟩
    refine ⟨{p | p.1 = f p.2}, isClosed_eq continuous_fst (hf.comp continuous_snd), ?_⟩
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(f u, u), rfl, rfl⟩
    · rintro ⟨⟨y, u⟩, hy, rfl⟩
      exact ⟨u, Eq.symm hy⟩

theorem analyticSet_iff_mathlib (A : Set X) :
    D04_01.analyticSet A ↔ MeasureTheory.AnalyticSet A := by
  rw [MeasureTheory.AnalyticSet]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact iff_of_true ⟨∅, isClosed_empty, by simp⟩ (Or.inl rfl)
  · rw [or_iff_right hA.ne_empty]
    exact analyticSet_iff_range hA

end JointAnalysis.AN03.D04_02
