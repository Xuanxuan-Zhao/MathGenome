import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language
universe u v w
namespace JointFoundations.FND03

theorem compactness {L : Language.{u,v}} (T : L.Theory) :
    T.IsSatisfiable ↔ ∀ S : L.Theory, S ⊆ T → S.Finite → S.IsSatisfiable := by
  refine ⟨fun h _ hs _ => h.mono hs, fun h => ?_⟩
  exact Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr fun s hs =>
    h _ hs s.finite_toSet

theorem compactnessOfModels {L : Language.{u,v}} (T : L.Theory) :
    (∀ S : L.Theory, S ⊆ T → S.Finite →
      ∃ M : Type w, ∃ _ : Nonempty M, ∃ _inst : L.Structure M, M ⊨ S) →
    T.IsSatisfiable := by
  intro h
  apply (compactness T).mpr
  intro S hs hf
  obtain ⟨M, hM, str, modS⟩ := h S hs hf
  exact Theory.Model.isSatisfiable M

theorem finiteConsequence {L : Language.{u,v}} (T : L.Theory) (σ : L.Sentence) :
    T ⊨ᵇ σ ↔ ∃ S : L.Theory, S ⊆ T ∧ S.Finite ∧ S ⊨ᵇ σ := by
  rw [Theory.models_iff_finset_models]
  constructor
  · rintro ⟨s, hs, hσ⟩
    exact ⟨_, hs, s.finite_toSet, hσ⟩
  · rintro ⟨S, hs, hf, hσ⟩
    exact ⟨hf.toFinset, by simpa only [hf.coe_toFinset] using hs,
      by simpa only [hf.coe_toFinset] using hσ⟩

theorem finiteConsequenceRealized {L : Language.{u,v}} (T : L.Theory)
    (σ : L.Sentence) : T ⊨ᵇ σ → ∃ S : L.Theory, S ⊆ T ∧ S.Finite ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ S], M ⊨ σ := by
  intro h
  obtain ⟨S, hs, hf, hσ⟩ := (finiteConsequence T σ).mp h
  exact ⟨S, hs, hf, fun M _ _ _ => hσ.realize_sentence M⟩

end JointFoundations.FND03
