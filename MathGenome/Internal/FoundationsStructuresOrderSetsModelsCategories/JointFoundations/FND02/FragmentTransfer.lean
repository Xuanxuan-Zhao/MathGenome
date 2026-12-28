import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.FragmentTransfer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Relativize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Metatheory

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02

noncomputable abbrev fragmentSentence := Core.fragmentSentence

/-- The induction on standard formulas is setInterpretation, applied
separately to each conjunct at the very same domain parameter. -/
theorem fragmentSentence_iff {M : Type w} (E : M → M → Prop) (Φ : Finset L.Sentence) :
    Core.truth E (fragmentSentence Φ) default ↔
      ∃ a : M, (∃ x, E x a) ∧ ∀ p ∈ Φ, Core.inside E {x | E x a} p default := by
  let _ := Core.interpret E
  unfold Core.truth fragmentSentence Core.fragmentSentence
  rw [existClause]
  apply exists_congr
  intro a
  rw [Formula.realize_inf, existClause, Formula.realize_iInf]
  refine and_congr Iff.rfl ?_
  have h (p : L.Sentence) := setInterpretation E a p default
  have hv : Subtype.val ∘ (default : Empty → {x : M | E x a}) = (default : Empty → M) :=
    Subsingleton.elim _ _
  simp only [hv] at h
  constructor
  · intro H p hp
    exact (h p).mpr (H ⟨p,hp⟩)
  · intro H p
    exact (h p.val).mp (H p.val p.property)

/-- Recover the binary relation even when the model came from completeness. -/
private theorem asMembership {M : Type w} (I : L.Structure M) :
    ∃ E : M → M → Prop, I = Core.interpret E := by
  refine ⟨fun x y => I.RelMap symbol ![x,y], ?_⟩
  apply Language.Structure.ext
  · funext n f
    exact nomatch f
  · funext n r v
    obtain ⟨rfl⟩ := r
    change I.RelMap symbol v = I.RelMap symbol ![v 0, v 1]
    congr 1
    funext i
    fin_cases i <;> rfl

theorem fragmentTransfer (S T : L.Theory) (hs : Core.Con S)
    (produce : ∀ Φ : Finset L.Sentence, (Φ : L.Theory) ⊆ T →
      Core.entails S (fragmentSentence Φ)) : Core.Con T := by
  obtain ⟨A⟩ := (con_iff_satisfiable S).mp hs
  apply con_of_finitelySatisfiable
  intro Φ hΦ
  have h := entailsAt (M := A) S (fragmentSentence Φ) default (produce Φ hΦ)
  obtain ⟨E, hE⟩ := asMembership A.struc
  rw [hE] at h
  obtain ⟨a, ⟨x,hx⟩, ha⟩ := (fragmentSentence_iff E Φ).mp h
  let D := {y : A // E y a}
  let _ : Nonempty D := ⟨⟨x,hx⟩⟩
  let _ : L.Structure D := Core.interpret (fun y z : D => E y.val z.val)
  have _ : D ⊨ (Φ : L.Theory) := ⟨fun p hp => ha p hp⟩
  exact Theory.Model.isSatisfiable D

end JointFoundations.FND02
